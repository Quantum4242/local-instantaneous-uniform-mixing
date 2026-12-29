"""Build a source closure in dependency order; no imported project objects
are reused. External Mathlib dependencies may already be compiled."""
import concurrent.futures as cf
from pathlib import Path
import os, re, subprocess, sys, time
src=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
target=sys.argv[3:]
legacy='--stock-check' in target
if legacy:target.remove('--stock-check')
external='--external' in target
if external:target.remove('--external')
workers=int(os.environ.get('QW_JOBS','2'))
out.mkdir(parents=True,exist_ok=True)
logs=out/'logs';logs.mkdir(exist_ok=True)
sources={};deps={}
def visit(m):
    if m in sources:return
    f=src/(m.replace('.','/')+'.lean')
    if not f.is_file():raise RuntimeError(f'missing {f}')
    sources[m]=f
    names=re.findall(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',f.read_text())
    deps[m]={d for d in names if (src/(d.replace('.','/')+'.lean')).is_file()}
    for d in deps[m]:visit(d)
for m in target:visit(m)
print('CLOSURE',len(sources),flush=True)
env=dict(os.environ);env['LEAN_PATH']=str(out)+os.pathsep+env.get('LEAN_PATH','')
def run(m):
    op=out/(m.replace('.','/')+'.olean');op.parent.mkdir(parents=True,exist_ok=True)
    start=time.time()
    cmd=['lean']+(['-DautoImplicit=false'] if external else [])+['-o',str(op),str(sources[m])]
    with (logs/(m+'.compile.log')).open('w') as f:
        rc=subprocess.run(cmd,cwd=src,stdout=f,stderr=subprocess.STDOUT,env=env).returncode
    if rc:return m,rc,'compile'
    if legacy:
        with (logs/(m+'.replay.log')).open('w') as f:
            rc=subprocess.run(['leanchecker','--verbose',m],cwd=src,stdout=f,stderr=subprocess.STDOUT,env=env).returncode
        if rc:return m,rc,'replay'
    return m,0,round(time.time()-start,2)
done=set();running={}
with cf.ThreadPoolExecutor(max_workers=workers) as pool:
    while len(done)<len(sources):
        ready=sorted(m for m in sources if m not in done and m not in running and deps[m]<=done)
        for m in ready[:max(0,workers-len(running))]:running[m]=pool.submit(run,m)
        if not running:raise RuntimeError('dependency closure stalled')
        finished,_=cf.wait(running.values(),return_when=cf.FIRST_COMPLETED)
        for task in finished:
            m,rc,t=task.result();del running[m]
            if rc:raise RuntimeError(f'{m} failed {t}; see {logs}')
            done.add(m);print(len(done),'/',len(sources),m,t,flush=True)
print('DONE',len(done),flush=True)
