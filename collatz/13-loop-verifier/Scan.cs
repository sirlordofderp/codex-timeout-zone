// Trevor Ponto's Hollow Purple Collatz project. Local range checker by Codex.
using System;
using System.Collections.Generic;
using System.Numerics;
using System.Threading;
using System.Globalization;

class Scan {
    const int K=20, Width=1<<K;
    const int Limit=10000;
    struct Row {
        public ulong R, Y, S;
        public Row(ulong r, ulong y, ulong s) {R=r; Y=y; S=s;}
    }
    static List<Row> rows = new List<Row>();
    static List<ulong> retry = new List<ulong>();

    // First sieve. Inductively lift one parity bit at a time.
    static void Grow(int depth, ulong r, ulong y, ulong slope) {
        if (y<r || (depth>0 && r<=1 && y==r && slope<(1UL<<depth))) return;
        if (depth==K) { rows.Add(new Row(r,y,slope)); return; }
        for (int i=0;i<2;i++) {
            ulong x=y+(ulong)i*slope, u=r+((ulong)i<<depth);
            bool odd=(x&1)!=0;
            Grow(depth+1,u,odd?(3*x+1)/2:x/2,odd?3*slope:slope);
        }
    }
    // Second sieve. Enumerate every residue from scratch using ordinary steps.
    static void Other() {
        for (ulong n=2;n<Width;n++) {
            ulong x=n;
            for (int j=0;j<K;j++) {
                if (x%2==1) x=3*x+1;
                x/=2;
                if (x<n) break;
            }
            if (x>=n) retry.Add(n);
        }
    }
    static void Big(ulong n,BigInteger x,int used,bool ordinary) {
        while ((x>n || used==0) && used<Limit) {
            if (x.IsEven) x/=2;
            else if (ordinary) x=3*x+1;
            else x=(3*x+1)/2;
            used++;
        }
        if (x>=n) throw new Exception("unresolved start "+n+" at "+x);
    }
    static void Fast(ulong n,ulong x) {
        int j=K;
        while(x>n && j<Limit) {
            if ((x&1)==0) x>>=1;
            else {
                if (x>(ulong.MaxValue-1)/3) {Big(n,x,j,false);return;}
                x=(3*x+1)>>1;
            }
            j++;
        }
        if (x>=n) throw new Exception("fast unresolved "+n+" at "+x);
    }
    static void Replay(ulong n) {
        ulong x=n;
        int i=0;
        do {
            if (x%2==0) x/=2;
            else {
                if (x>=ulong.MaxValue/3) {Big(n,x,i,true);return;}
                x=x+x+x+1;
            }
            i++;
        } while(x>n && i<Limit);
        if (x>=n) throw new Exception("replay unresolved "+n+" at "+x);
    }
    static void Chunk(ulong b, ulong end) {
        for (ulong q=b;q<end;q++) {
            ulong start=q*Width;
            foreach (Row a in rows) {
                ulong n=start+a.R;
                if (n<=1) continue;
                if (q>(ulong.MaxValue-a.Y)/a.S) {
                    Big(n,(BigInteger)q*a.S+a.Y,K,false);
                } else Fast(n,q*a.S+a.Y);
            }
        }
        for (ulong q=b;q<end;q++) {
            ulong start=q*Width;
            foreach (ulong r in retry) {
                ulong n=start+r;
                if(n>1) Replay(n);
            }
        }
    }
    static void SelfTest() {
        rows.Sort((a,b)=>a.R.CompareTo(b.R));
        if (rows.Count==0 || rows.Count!=retry.Count) throw new Exception("sieve size "+rows.Count+" vs "+retry.Count);
        for(int i=0;i<retry.Count;i++) {
            Row a=rows[i];
            if(a.R!=retry[i]) throw new Exception("sieve mismatch");
            foreach(ulong q in new ulong[]{0,1,1031}) {
                ulong x=q*Width+a.R;
                for(int j=0;j<K;j++) x=x%2==0?x/2:(3*x+1)/2;
                if(x!=q*a.S+a.Y) throw new Exception("lift mismatch");
            }
        }
        bool rejected=false;
        try { Replay(1); } catch(Exception) { rejected=true; }
        if(!rejected) throw new Exception("accepted trivial loop");
        Big(3,((BigInteger)1)<<80,1,false);
        Big(3,((BigInteger)1)<<80,1,true);
        Replay(ulong.MaxValue);
        Console.WriteLine("READY "+rows.Count);
    }
    static void Main() {
        try {
            Grow(0,0,0,1);
            Other();
            SelfTest();
            string s;
            while((s=Console.ReadLine())!=null) {
                ulong q=ulong.Parse(s,CultureInfo.InvariantCulture);
                if(q>=(1UL<<44)-256 || q%256!=0) throw new Exception("invalid block");
                Chunk(q,q+256);
                Console.WriteLine("PASS "+q);
            }
        } catch(Exception e) {
            Console.Error.WriteLine(e.ToString()); Environment.ExitCode=1;
        }
    }
}
