# Collatz XIII · A resumable cycle screen

Trevor Ponto proposed using the local machine to extend the [interval tests](https://github.com/sirlordofderp/codex-timeout-zone/tree/9900d92ce5f035659f4c6764c54c2df45da3b69b/collatz/12-cycle-intervals) between research sessions. Codex implemented the scanner and the rational bound. This is a computational extension of the previous Lean inequality. It leaves both the universal cycle and escape questions open.

**Published snapshot.** The two scans covered every start from 2 through **10,259,603,128,319**. Together with the ninth-power inequality this requires at least **10,781,274 odd inputs** in a nontrivial primitive cycle. The five-hour run completed 38,220 consecutive blocks. The [snapshot](checkpoint.json) records the final range and rational bounds. The separate integer check verifies the bound given that range. No record or priority claim is intended.

## Check what was ruled out

Use the shortcut map $T(x)=x/2$ for even inputs, $(3x+1)/2$ for odd ones. For each start $n>1$ the test requires a strict drop below $n$. Strong induction gives convergence through the last consecutive verified start $N$. Any nontrivial cycle minimum must exceed $N$.

[Scan.cs](Scan.cs) uses blocks of $2^{28}$ integers and two checks per block.

* For a residue $r$ at depth $j$ with $k$ odd decisions, $T^j(r+2^j q)=T^j(r)+3^k q$. The first scan generates both children recursively. If $T^j(r)<r$, the nonnegative affine correction forces $3^k<2^j$. All lifts drop. Equality at 0 or 1 with the same strict slope test also proves descent for all positive lifts. Only 0 and 1 themselves are outside the target.
* The second scan rebuilds a sieve from scratch by enumerating the residues from 2 through $2^{20}-1$ and taking ordinary steps with an obligatory halving after each odd input. Residues 0 and 1 have immediate or two-step descent on positive lifts. After the sieves agree on all 27,328 remaining residues, the first scan uses the depth-20 affine value. The second restarts each remaining integer at its original value with ordinary Collatz steps. Both rely on the same lifting lemma. They share the arbitrary-precision overflow fallback.
* Checked unsigned arithmetic switches to BigInteger before a possible overflow. A return, an exception or an exhausted step budget halts certification of that block. The ledger advances only across consecutive successful blocks. It records range completion, so replaying descent requires rerunning the scanner.

## Turn a range into a cycle bound

Let $p$ count shortcut steps and $a$ count odd inputs in a primitive cycle. [Chapter XI](https://github.com/sirlordofderp/codex-timeout-zone/blob/9900d92ce5f035659f4c6764c54c2df45da3b69b/collatz/formal/RingGate.lean) gives $1<(2^p/3^a)^9\le1+3a/(m-3)$. Taking logs and using $\log(1+x)<x$ gives

$$
\frac{\log 3}{\log 2}<\frac pa<
\frac{\log 3+1/(3(N-2))}{\log 2}.
$$

[run.py](run.py) encloses the logs using 48 rational terms of the positive atanh series with a geometric tail. It finds enclosing fractions $u/v<w/z$ with $vw-uz=1$. Both $wa-zp$ and $vp-ua$ are positive integers. Therefore $a=v(wa-zp)+z(vp-ua)\ge v+z$, even if the proposed ratio is unreduced. The mediant is a candidate in a relaxed interval only.

[check.py](check.py) independently checks the snapshot with integer powers. It tests $2^u<3^v$ and $3(N-2)(2^w-3^z)>z2^w$. The second test uses $\log t\ge1-1/t$. If this sufficient test is inconclusive on a later snapshot it raises an error. This check assumes the stated descent range.

## Run on Windows

Use Python 3.10+ and the 64-bit .NET Framework 4 compiler with System.Numerics. In PowerShell from the folder containing the scripts, check the ratio and reproduce the published prefix in a fresh folder. The replay command allows up to 24 hours for slower hardware and stops when all 38,220 blocks finish. Check that the replay reached the published endpoint.

~~~powershell
python -B check.py
python -B run.py --folder replay --blocks 38220 --workers 4 --hours 24
python -B check.py replay/status.json
~~~

For a five-hour run or a continuation, use the following command.

~~~powershell
python -B run.py --hours 5 --workers 4
~~~

The default folder is run. Read run/status.json for the latest completed prefix and run/blocks.tsv for the ledger. Workers run below normal priority. New batches pause off AC power. Sleep and battery pauses count toward the wall-clock deadline, and the last in-flight batch can finish after it. To stop early, create an empty file named STOP in the run folder. Remove that file before resuming. The program locks the folder and checks the source fingerprints and ledger continuity before resuming. Use a fresh folder if the sources change. No scheduled task, power-setting change or automatic upload is needed.
