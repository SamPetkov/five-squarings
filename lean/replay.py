from pathlib import Path
import subprocess as sp
import hashlib
root=Path(__file__).resolve().parent
modules=[]
for line in (root/'verified.txt').read_text('utf8').splitlines()[:-1]:
    name,digest,count=line.split()
    if hashlib.sha256((root/(name+'.lean')).read_bytes()).hexdigest()!=digest:
        raise RuntimeError('Source mismatch in '+name)
    modules.append(name)
if len(modules)!=30 or modules[-1]!='Paper46Tower':
    raise RuntimeError('Unexpected module list')
sp.run(['lake','build'],cwd=root,check=True)
sp.run(['lake','env','leanchecker','--verbose',*modules],cwd=root,check=True)
