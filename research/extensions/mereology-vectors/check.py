"""Rebuild the mereology and vectors study in a clean directory. Use Rocq 8.20.1."""
import collections
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
base = 'DVE_Selection DVE_Unification'.split()
new = ('Mereology Hovda Infinite_spec Infinite Inclusion_spec Inclusion Regions_spec Regions '
       'CLM_spec Link_spec AtomicSums SumExamples CLMProofs Krifka_spec Krifka KrifkaExamples Rival_spec Rival '
       'Vectors_spec VectorSums CountTransfer Piano_spec Piano').split()
legacy = 'Link1983 AB1_Alternatives_spec KE1_AdditiveKe_spec PL_Covers_spec PL_LinkBoundary'.split()
bridge = ['LegacyLinkBridge']
# Compile against the actual shared modules, without duplicating them.
atlas = root.parents[2]
shared = {
    "DVE_Unification": "research/extensions/LP_Submission_2026-11-25/supplementary/DVE_Unification.v",
    "Link1983": "extras/Link1983.v",
    "AB1_Alternatives_spec": "research/extensions/appendix/spec_skeletons/AB1_Alternatives_spec.v",
    "KE1_AdditiveKe_spec": "research/extensions/appendix/spec_skeletons/KE1_AdditiveKe_spec.v",
    "PL_Covers_spec": "research/extensions/PLURAL_COVERS_2026-11-21/PL_Covers_spec.v",
    "PL_LinkBoundary": "research/extensions/PLURAL_COVERS_2026-11-21/PL_LinkBoundary.v",
}
if sorted(set(new + base + legacy + bridge) - set(shared)) != sorted(p.stem for p in (root / 'proofs').glob('*.v')):
    raise RuntimeError('Unexpected inventory')

def run(*cmd):
    print('$', ' '.join(cmd), flush=True)
    result = subprocess.run(cmd, cwd=tmp, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=180)
    print(result.stdout, end='', flush=True)
    result.check_returncode()
    return result.stdout

def build(modules):
    for mod in modules:
        path = root / 'proofs' / (mod + '.v')
        if mod in shared:
            path = atlas / shared[mod]
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if (root / 'verification.txt').exists() and (digest, path.name) not in recorded:
            raise ValueError('Rebuild and review the verification log for ' + mod)
        print(digest, path.name)
        shutil.copy(path, tmp)
        run('coqc', '-q', path.name)

def audit(modules, name, inherited=False):
    commands=['Require ' + ' '.join(modules) + '.', 'Set Printing Width 110.']
    count=collections.Counter()
    for mod in modules:
        code=(root / 'proofs' / (mod + '.v')).read_text()
        while '(*' in code:
            bare = re.sub(r'\(\*(?:(?!\(\*|\*\)).)*\*\)', ' ', code, flags=re.S)
            if bare == code:
                raise ValueError('Unbalanced comments in ' + mod)
            code=bare
        if re.search(r'\b(?:Axiom|Axioms|Parameter|Parameters|Admitted|admit|Abort)\b', code):
            raise ValueError('Unverified declaration in ' + mod)
        for kind,d in re.findall(r"^\s*(Theorem|Lemma|Example|Corollary|Definition|Record|Inductive|Fixpoint)\s+([\w']+)",code,re.M):
            ident=mod+'.'+d
            if kind in ('Definition','Record','Inductive','Fixpoint'):
                commands.append('Print '+ident+'.')
            else:
                count[kind]+=1
                commands.extend(['Check @'+ident+'.','Print Assumptions '+ident+'.'])
    (Path(tmp)/name).write_text('\n'.join(commands)+'\n')
    out=run('coqc','-q',name)
    closed=out.count('Closed under the global context')
    if inherited:
        for decl in ("uniform_agreement", "third_breaks_fusion", "link_john_mary", "legacy_star"):
            result = out.split("LegacyLinkBridge." + decl + "\n", 1)[1].split("\nLegacyLinkBridge.", 1)[0]
            if ("Axioms:" in result) != (decl in ("link_john_mary", "legacy_star")):
                raise ValueError("Unexpected assumptions for " + decl)
    if closed != sum(count.values()) - (2 if inherited else 0):
        raise ValueError('Unexpected assumptions, see '+name)
    summary=run('coqchk','-silent','-o',*modules)
    for key in ('Constants/Inductives relying on type-in-type','Constants/Inductives relying on unsafe (co)fixpoints','Inductives whose positivity is assumed'):
        if not re.search(r'\* '+re.escape(key)+r':\s*<none>',summary):
            raise ValueError(key)
    ax=summary.split('* Axioms:')[1].split('* Constants/Inductives')[0].split()
    if inherited:
        if not ax or any(not (v.startswith('Link1983.LinkPlurals.') or
                             v=='Coq.Sets.Ensembles.Extensionality_Ensembles') for v in ax):
            raise ValueError('Unexpected global dependencies')
    elif ax != ['<none>']:
        raise ValueError('Unexpected global dependencies')
    print(name,dict(count),closed,'closed under the global context')

log = root / 'verification.txt'
recorded = set(re.findall(r'^([a-f0-9]{64}) (\w+\.v)$', log.read_text(), re.M)) if log.exists() else set()
with tempfile.TemporaryDirectory(prefix='atlas-mereology-') as tmp:
    run('coqc','--version')
    build(base+new)
    audit(new,'Audit.v')
    build(legacy+bridge)
    audit(bridge,'LegacyAudit.v',True)
    print('Both kernel checks passed.')
