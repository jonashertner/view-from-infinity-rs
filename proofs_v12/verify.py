"""Read-only replay. No dependencies outside the Python standard library."""
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
from subprocess import check_output
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
PIN = '7381a37570c4d0101b74551e788078762c039788eae628d3a03fd06493e4d577'
JOBS = ('flow.py','families.py','rank12.py','rankplus.py','quadratic.py','linear.py','ewres.py','pure.py','tables.py')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def audit():
    assert __debug__, "run without optimization"
    assert digest(ROOT.joinpath('koala_v11.zip'))==PIN
    for s in sorted(ROOT.rglob('*')):
        if s.suffix not in ('.py','.sh','.md','.txt','.csv'):
            continue
        data = s.read_text(encoding='utf8')
        assert not {chr(8211),chr(8212)}.intersection(data),s
        if s.suffix=='.py':
            for x in ast.walk(ast.parse(data)):
                assert not isinstance(x,ast.Div),s
                if isinstance(x,ast.Name):
                    assert x.id not in ('float','complex'),s
                if isinstance(x,ast.Constant):
                    assert not type(x.value).__name__ in ('float','complex'),s
                if isinstance(x,ast.Call):
                    assert getattr(x.func,'id','')!='float' and getattr(x.func,'attr','')!='float',s
    sources = {s.relative_to(ROOT).as_posix() for s in ROOT.rglob('*.py') if s.name!='verify.py'}
    assert set(JOBS)<=sources
    with ZipFile(ROOT.joinpath('koala_v11.zip')) as archive:
        for name in sources-set(JOBS):
            assert archive.read('koala_v11/'+name)==ROOT.joinpath(name).read_bytes(),name
    manifest=ROOT.joinpath('SHA256SUMS').read_text().splitlines()
    names={line.split('  ',1)[1] for line in manifest}
    assert len(names)==len(manifest)
    assert names=={p.name for p in ROOT.iterdir() if p.is_file() and p.name!='SHA256SUMS'}
    for line in manifest:
        h,name = line.split('  ',1)
        assert digest(ROOT.joinpath(name))==h,name

def replay(work):
    with ZipFile(ROOT.joinpath('koala_v11.zip')) as prev:
        assert all(n.startswith('koala_v11/') and '..' not in Path(n).parts for n in prev.namelist())
        prev.extractall(work)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONHASHSEED='1')
    print('Replaying pinned v11 including controls 1-6',flush=True)
    def one(job):
        return check_output([sys.executable,'-B',str(ROOT.joinpath(job))],cwd=work,env=env)
    with ThreadPoolExecutor(max_workers=3) as pool:
        prior=pool.submit(check_output,['sh','run.sh'],cwd=work.joinpath('koala_v11'),env=env)
        runs=[(job,pool.submit(one,job)) for job in JOBS]
        output = [b'koala_v11.zip '+PIN.encode()+b'\n']
        tail = []
        for job,future in runs:
            tail.extend((job.encode()+b'\n',future.result()))
            print('Verified computation',job,flush=True)
        old=prior.result()
        assert old.endswith(b'EXACT_DIFF_ZERO\n')
        output.append(old)
        output.extend(tail)
    return b''.join(output)

def main():
    audit()
    print('Integrity and exact source audit OK',flush=True)
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        log=replay(work)
        assert ROOT.joinpath('verification.txt').read_bytes()==log,'verification.txt'
        for name in ('centibits.csv','grid.csv'):
            assert work.joinpath(name).read_bytes()==ROOT.joinpath(name).read_bytes(),name
        print('Compared two tables and verification.txt')
    print('EXACT_DIFF_ZERO')

if __name__=='__main__':
    main()
