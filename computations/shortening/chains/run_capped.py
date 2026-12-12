#!/usr/bin/env python3
"""Root-owned capped selected GAP/Python runner with immutable run receipts."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent
GAP = os.environ.get('GAP', 'gap')  # the certificates were produced with GAP 4.13.1 from SageMath 10.5

def main():
    p=argparse.ArgumentParser()
    p.add_argument('label')
    p.add_argument('source',type=Path)
    p.add_argument('--timeout',type=int,default=60)
    p.add_argument('--python',action='store_true')
    p.add_argument('args',nargs=argparse.REMAINDER)
    a=p.parse_args()
    source=a.source.resolve()
    output=ROOT/'runs'/a.label
    output.mkdir(parents=True,exist_ok=False)
    digest=hashlib.sha256(source.read_bytes()).hexdigest()
    dependencies={}
    def pin(path):
        path=path.resolve()
        if str(path) in dependencies:return
        dependencies[str(path)]=hashlib.sha256(path.read_bytes()).hexdigest()
        if path.suffix=='.g':
            for rel in re.findall(r'Read\("([^"\n]+)"\)',path.read_text()):
                child=ROOT/rel
                if child.exists():pin(child)
    pin(source)
    cmd=(['python3',str(source)]+a.args if a.python else
         [GAP,'-q','-r','-m','128m','-o','1g','-K','2g','--quitonbreak',str(source)])
    start=time.monotonic(); timed_out=False
    with (output/'stdout.log').open('w') as out,(output/'stderr.log').open('w') as err:
        proc=subprocess.Popen(cmd,stdout=out,stderr=err,cwd=ROOT,start_new_session=True)
        try:
            rc=proc.wait(timeout=a.timeout)
        except subprocess.TimeoutExpired:
            timed_out=True
            os.killpg(proc.pid,signal.SIGTERM)
            try: rc=proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait()
    receipt={'source':str(source),'source_sha256':digest,'command':cmd,
             'literal_Read_dependency_sha256':dependencies,
             'pinned_sources_unchanged_during_run':all(hashlib.sha256(Path(p).read_bytes()).hexdigest()==h for p,h in dependencies.items()),
             'wall_timeout_seconds':a.timeout,'GAP_workspace_MiB':None if a.python else 2048,
             'elapsed_seconds':time.monotonic()-start,'returncode':rc,
             'timed_out':timed_out,'runner_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    for name in ('stdout.log','stderr.log'):
        receipt[name+'_sha256']=hashlib.sha256((output/name).read_bytes()).hexdigest()
    (output/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))
    print((output/'stdout.log').read_text()[-16000:])
    print((output/'stderr.log').read_text()[-4000:])
    if rc or timed_out: raise SystemExit(1)

if __name__=='__main__':main()
