import subprocess,hashlib,zipfile,io
for name,rev,sha in [('positive-lower-density-collatz-predecessors','1.1','55ceb4df0cca17ae728dc65b30bf5077000e1b47f2dc322454eea9f637ac75b3'),('positive-density-log-time-collatz','2.1','23f5cac4d66e696401144658752cf180a13ce70373a122f00693e1e1fe969c1f')]:
 url=f'https://www.proofatlas.ai/papers/{name}/{name}-v{rev}-source.zip'
 data=subprocess.check_output(['curl.exe','-fsSL','--max-time','30',url])
 digest=hashlib.sha256(data).hexdigest()
 print(rev,len(data),digest)
 if digest != sha: raise ValueError('source hash mismatch')
 z=zipfile.ZipFile(io.BytesIO(data))
 if z.testzip() is not None: raise ValueError('zip CRC')
 print('Lean files',sum(p.endswith('.lean') for p in z.namelist()))

 if rev == '1.1':
  roots=[p for p in z.namelist() if p.endswith('CollatzPredecessorDensity.lean')]
  assert len(roots)==1
  assert 'theorem nonconvergence_positive_lower_density_of_counterexample' in z.read(roots[0]).decode()
  print("Ordinary nonconvergence theorem name present")
