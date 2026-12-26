#!/usr/bin/env python3
"""Rebuild the ten studies with Rocq 8.20.1. All compilation uses temporary directories."""
from pathlib import Path
import argparse, collections, concurrent.futures, hashlib, re, subprocess, tempfile

HERE = Path(__file__).resolve().parent

X = 'research/extensions/'
groups = [
    'atlas/mtt_ranta/Ranta atlas/mtt_ranta/DTS atlas/mtt_ranta/DTS_Resolution atlas/mtt_ranta/Ranta_GQ atlas/mtt_ranta/Donkey_Sums',
    'atlas/inquisitive/InqB atlas/inquisitive/Questions_Partitions atlas/dynamic/Heim1982 atlas/dynamic/DPL',
    'atlas/ttr/TTR atlas/ttr/TTR_Model atlas/model_theoretic/GQ_Properties',
    'atlas/probabilistic/RSA batch/V1_Veltman_spec',
    'batch/ACG_Unicorn_spec atlas/type_logical/Lambek atlas/type_logical/Lambek_Count deep/PTQ_deep2 deep/kratzer_deep2',
    ' '.join('batch/'+v for v in 'DVE_Selection DVE_Unification Mereology Hovda Infinite_spec Infinite Inclusion_spec Inclusion Regions_spec Regions CLM_spec Link_spec AtomicSums SumExamples CLMProofs Krifka_spec Krifka KrifkaExamples Rival_spec Rival Vectors_spec VectorSums CountTransfer'.split())]
shared = {'DVE_Unification': X+'LP_Submission_2026-11-25/supplementary/DVE_Unification.v',
          'ACG_Unicorn_spec': X+'appendix/spec_skeletons/ACG_Unicorn_spec.v',
          'V1_Veltman_spec': X+'FORMALIZATIONS_AND_GREEK_HISTORY_2026-11-21/defaults/V1_Veltman_spec.v'}

def execute(cwd, *args):
    result = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    if result.returncode:
        raise RuntimeError(' '.join(args)+'\n'+result.stdout[-2500:])
    return result.stdout

def files_for(group):
    for mod in group.split():
        file=Path(mod+'.v')
        source=shared.get(file.stem, X+'mereology-vectors/proofs/'+file.name) if file.parent.name=='batch' else str(file)
        yield file,source

def commands(src, mod):
    while '(*' in src:
        bare=re.sub(r'\(\*(?:(?!\(\*|\*\)).)*\*\)', ' ', src, flags=re.S)
        if src==bare: raise ValueError('Unbalanced comments in '+mod)
        src=bare
    if re.search(r'\b(?:Axiom|Axioms|Parameter|Parameters|Admitted|admit|Abort|Conjecture|Admit|Declare)\b|Unset\s+(?:Guard|Positivity|Universe)\s+Checking',src):
        raise ValueError('Review declarations in '+mod)
    stack=[mod]
    for kind, name in re.findall(r"^\s*(?:Local\s+|Global\s+)?(Module|End|Theorem|Lemma|Example|Corollary|Proposition|Fact|Remark|Definition|Fixpoint)\s+([\w']+)",src,re.M):
        if kind=='Module':
            if not re.search(r'Module\s+'+re.escape(name)+r'\s*:=',src): stack.append(name)
        elif kind=='End':
            if stack[-1]==name: stack.pop()
        elif kind not in {'Definition','Fixpoint'} or name.endswith('_statement') or name in {'decide_rectangle','test_pair','find_clash','decide_goal','sort_dec','decide_pair'}:
            yield kind, '.'.join(stack+[name])

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,default=HERE.parents[3])
    p.add_argument('--logs',type=Path,help='Directory for one verification log per study')
    p.add_argument('targets',nargs='*',help='Two-digit study numbers, default all ten')
    opt=p.parse_args()
    version=execute(HERE,'coqc','--version').strip()
    if '8.20.1' not in version: raise ValueError(version)
    if opt.logs:opt.logs.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(prefix='atlas-studies-') as td:
        root=Path(td)
        flags=['-R',str(root/'atlas'),'', '-R',str(root/'deep'),'', '-Q',str(root/'batch'),'']
        for group in groups:
            for file,source in files_for(group):
                (root/file).parent.mkdir(parents=True,exist_ok=True)
                (root/file).write_bytes((opt.repo/source).read_bytes())
        def compile_group(group):
            for file,_ in files_for(group):execute(root,'coqc','-q',*flags,str(file))
        def verify(prefix):
            if prefix=='joint': folder=HERE/'joint'
            else: folder,=HERE.glob(prefix+'_*')
            d=root/folder.name
            d.mkdir()
            paths=sorted(folder.glob('*.v'))
            deps=[]
            if prefix=='joint':
                deps=sorted((HERE/'01_anaphora').glob('*.v'))+sorted((HERE/'04_branching').glob('*.v'))
            if not paths or not any('Proof' in f.stem for f in paths): raise ValueError('Missing proofs for '+prefix)
            log=[version,folder.name]
            for f in paths+deps:
                content=f.read_bytes()
                log.append(hashlib.sha256(content).hexdigest()+'  '+f.name)
                (d/f.name).write_bytes(content)
            for dep in sorted(deps,key=lambda f:'Proofs' in f.stem):execute(d,'coqc','-q',*flags,dep.name)
            ordered=execute(d,'coqdep',*flags,'-sort',*[f.name for f in paths]).strip().split()
            ordered=[f for f in ordered if f in {x.name for x in paths}]
            if set(ordered)!={f.name for f in paths}:raise ValueError(str(ordered))
            modules=[]; audit=[]; counts=collections.Counter()
            for filename in ordered:
                file=d/filename
                modules.append(file.stem)
                log.append('coqc -q '+filename)
                log.append(execute(d,'coqc','-q',*flags,filename))
                for kind, ident in commands(file.read_text(),file.stem):
                    if kind=='Definition' and ident.endswith('_statement'): audit.append('Print '+ident+'.')
                    else:
                        counts[kind]+=1
                        audit.extend(['Check @'+ident+'.','Print Assumptions '+ident+'.'])
            if not sum(counts.values()): raise ValueError('No declarations found')
            (d/'Audit.v').write_text('Require '+' '.join(modules)+'.\n'+'\n'.join(audit)+'\n')
            results=execute(d,'coqc','-q',*flags,'Audit.v')
            log.extend(['Audit of every named result after closing sections', (d/'Audit.v').read_text(), results])
            closed=results.count('Closed under the global context')
            if closed!=sum(counts.values()) or 'Axioms:' in results:raise ValueError(folder.name+' '+str(counts)+' '+results[-1400:])
            summary=execute(d,'coqchk','-silent','-o',*flags,*modules)
            log.extend(['coqchk -silent -o '+' '.join(modules),summary])
            for field in ['Constants/Inductives relying on type-in-type','Constants/Inductives relying on unsafe (co)fixpoints','Inductives whose positivity is assumed']:
                if not re.search(re.escape(field)+r':\s*<none>',summary):raise ValueError(summary)
            permitted={'Coq.Logic.FunctionalExtensionality.functional_extensionality_dep', 'Coq.Logic.Classical_Prop.classic'} if prefix in ('joint','01') else set()
            inherited=set(summary.split('* Axioms:')[1].split('* Constants/Inductives')[0].split())-{'<none>'}
            if inherited-permitted:raise ValueError('Unexpected imported assumptions: '+str(inherited-permitted))
            report=folder.name+' | '+str(dict(counts))+' | '+str(closed)+' closed | coqchk passed'
            log.append(report)
            if opt.logs:(opt.logs/(folder.name+'.txt')).write_text('\n'.join(log)+'\n')
            print(report,flush=True)
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            list(pool.map(compile_group,groups))
            print('Shared source modules rebuilt from this checkout',flush=True)
            list(pool.map(verify,opt.targets or ['%02d'%i for i in range(1,11)]+['joint']))

if __name__=='__main__':main()
