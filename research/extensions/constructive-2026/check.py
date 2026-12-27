#!/usr/bin/env python3
"""Clean Rocq 8.20.1 rebuild and post-section audits for the constructive studies."""
import argparse
import collections
import concurrent.futures
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DEFAULT_REPO = HERE.parents[2]
RELATIVE = ('research/extensions/FORMALIZATIONS_AND_GREEK_HISTORY_2026-11-21/'
            'constructive/Donkey_Relative.v')
GROUPS = (
    ('mtt_ranta/Ranta', 'mtt_ranta/MTT', 'mtt_ranta/DTS', 'mtt_ranta/DTS_Resolution',
     'mtt_ranta/Ranta_GQ', 'mtt_ranta/Donkey_Sums', 'Donkey_Relative'),
    ('ttr/TTR', 'ttr/TTR_Model'),
)
EXTRA = '01_boldini_logic'
DECL = re.compile(
    r"(?m)^[ \t]*(?:#\[[^\]]+\]\s*)?(?:(?:Local|Global|Polymorphic|Monomorphic)\s+)*"
    r"(Module|Section|End|Theorem|Lemma|Example|Corollary|Proposition|Fact|Remark|"
    r"Definition|Fixpoint|CoFixpoint|Instance)\s+(?:Import\s+|Export\s+)?([\w']+)")
END_PROOF = re.compile(r'\b(?:Defined|Qed)\s*\.')


def execute(cwd, *args):
    result = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=300)
    if result.returncode:
        raise RuntimeError(f'{cwd.name}: {args!r}\n{result.stdout[-3000:]}')
    return result.stdout


def stripped(src):
    # Retain line breaks so that a comment cannot merge adjacent commands.
    src = re.sub(r'"(?:[^"]|"")*"', '""', src)
    while '(*' in src:
        src, n = re.subn(r'\(\*(?:(?!\(\*|\*\)).)*\*\)',
                         lambda m: ' ' + '\n' * m[0].count('\n'), src, flags=re.S)
        if not n:
            raise ValueError('Unbalanced comment')
    if re.search(r'\b(?:Axioms?|Parameters?|Admitted|admit|Abort|Conjecture|Admit|Declare)\b'
                 r'|Unset\s+(?:Guard|Positivity|Universe)\s+Checking', src):
        raise ValueError('Review unsupported declarations or checking flags')
    return src


def commands(src, mod, requested):
    """Track modules but omit sections from names, as required after End."""
    modules = [mod]
    blocks = []
    decls = list(DECL.finditer(src))
    closures = 0
    for i, match in enumerate(decls):
        kind, name = match.groups()
        body = src[match.end():decls[i+1].start() if i+1 < len(decls) else len(src)]
        if kind == 'Module' and body.lstrip().startswith(':='):
            continue
        if kind in ('Module', 'Section'):
            blocks.append((kind, name))
            if kind == 'Module':
                modules.append(name)
            continue
        if kind == 'End':
            if not blocks or blocks[-1][1] != name:
                raise ValueError(f'{mod}: unmatched End {name}')
            if blocks.pop()[0] == 'Module':
                modules.pop()
            continue
        ends = END_PROOF.findall(body)
        if len(ends) > 1:
            raise ValueError(f'{mod}: review proof boundaries after {name}')
        closures += len(ends)
        ident = '.'.join(modules + [name])
        if kind == 'Definition' and name.endswith('_statement'):
            yield 'Statement', ident
        if (kind not in ('Definition', 'Fixpoint', 'CoFixpoint') or ends
                or name in requested):
            yield kind, ident
    if blocks or closures != len(END_PROOF.findall(src)):
        raise ValueError(f'{mod}: incomplete proof or section audit')


def select(targets):
    folders = sorted(p for p in HERE.glob('[0-9][0-9]_*') if p.is_dir())
    if not targets:
        targets = ['01_boldini_choices', '01_boldini_logic', '02_parallelism', '03_certified_nli', '04_polyadicity', '05_gradability', '06_cooper_frames', '07_record_lattices', '08_ranta_connections', '09_piwek_alligator', '10_signatures']
    chosen = []
    for target in targets:
        matches = [p for p in folders if p.name == target or p.name.startswith(target + '_')]
        if not matches:
            raise ValueError('Missing study: ' + target)
        for p in matches:
            if p.name == EXTRA and target != EXTRA:
                if not all((p / f).is_file() for f in ('LocalSpec.v', 'LocalProofs.v')):
                    print('Skipping incomplete optional study ' + EXTRA, flush=True)
                    continue
            if p not in chosen:
                chosen.append(p)
    return chosen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=DEFAULT_REPO)
    parser.add_argument('--logs', type=Path, help='Output directory for per-study verification logs')
    parser.add_argument('--jobs', type=int, default=4, help='Concurrent isolated builds')
    parser.add_argument('targets', nargs='*', help='Two-digit numbers or exact folder names')
    args = parser.parse_args()
    studies = select(args.targets)
    version = execute(HERE, 'coqc', '--version').strip()
    if '8.20.1' not in version:
        raise ValueError(version)
    if args.logs:
        args.logs.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix='atlas-constructive-') as td:
        root = Path(td)
        core = root / 'core'
        flags = ['-R', str(core), '']
        shared = ['Shared source SHA256']
        for group in GROUPS:
            for module in group:
                file = module + '.v'
                source = RELATIVE if module == 'Donkey_Relative' else 'atlas/' + file
                content = (args.repo / source).read_bytes()
                (core / file).parent.mkdir(parents=True, exist_ok=True)
                (core / file).write_bytes(content)
                shared.append(hashlib.sha256(content).hexdigest() + '  ' + source)

        def compile_group(group):
            for mod in group:
                execute(core, 'coqc', '-q', *flags, mod + '.v')

        def verify(folder):
            wd = root / folder.name
            wd.mkdir()
            paths = sorted(folder.glob('*.v'))
            if len(paths) != 2 or not any(f.stem.endswith('Proofs') for f in paths) or not any(f.stem.endswith('Spec') for f in paths):
                raise ValueError('Missing proofs in ' + folder.name)
            deps = []
            if folder.name == EXTRA:
                deps = [HERE / '09_piwek_alligator' / f for f in ('BarnSpec.v', 'BarnProofs.v')]
                if not {'LocalSpec.v', 'LocalProofs.v'} <= {f.name for f in paths}:
                    raise ValueError('Incomplete optional study ' + EXTRA)
            log = [version, folder.name, *shared, 'Study and local dependency SHA256']
            sources = {}
            for f in deps + paths:
                data = f.read_bytes()
                (wd / f.name).write_bytes(data)
                log.append(hashlib.sha256(data).hexdigest() + '  ' + f.name)
                if f in paths:
                    sources[f.name] = stripped(data.decode())
            for dep in deps:
                log.append('coqc -q ' + dep.name + ' (local dependency)')
                log.append(execute(wd, 'coqc', '-q', *flags, dep.name))
            order = execute(wd, 'coqdep', *flags, '-sort', *sources).split()
            order = [f for f in order if f in sources]
            if sorted(order) != sorted(sources):
                raise ValueError(f'{folder.name}: invalid compile order {order}')
            # Include direct proof terms explicitly marked by the study authors.
            requested = set(re.findall(r"\bPrint\s+Assumptions\s+(?:[\w']+\.)*([\w']+)\s*\.",
                                       '\n'.join(sources.values())))
            modules, audit = [], []
            counts = collections.Counter()
            for filename in order:
                mod = Path(filename).stem
                modules.append(mod)
                log.append('coqc -q ' + filename)
                log.append(execute(wd, 'coqc', '-q', *flags, filename))
                for kind, ident in commands(sources[filename], mod, requested):
                    if kind == 'Statement':
                        audit.append('Print ' + ident + '.')
                    else:
                        counts[kind] += 1
                        audit.extend(['Check @' + ident + '.', 'Print Assumptions ' + ident + '.'])
            if not counts:
                raise ValueError('No declarations in ' + folder.name)
            source = 'Require ' + ' '.join(modules) + '.\n' + '\n'.join(audit) + '\n'
            (wd / 'Audit.v').write_text(source)
            results = execute(wd, 'coqc', '-q', *flags, 'Audit.v')
            log.extend(['Post-section audit', source, results])
            closed = results.count('Closed under the global context')
            if closed != sum(counts.values()) or 'Axioms:' in results:
                raise ValueError(f'{folder.name}: {counts}\n{results[-1800:]}')
            summary = execute(wd, 'coqchk', '-silent', '-o', *flags, *modules)
            log.extend(['coqchk -silent -o ' + ' '.join(modules), summary])
            for field in ('Axioms', 'Constants/Inductives relying on type-in-type',
                          'Constants/Inductives relying on unsafe (co)fixpoints',
                          'Inductives whose positivity is assumed'):
                if not re.search(re.escape(field) + r':\s*<none>', summary):
                    raise ValueError(folder.name + '\n' + summary)
            report = f'{folder.name} | {dict(counts)} | {closed} closed | coqchk passed'
            log.append(report)
            if args.logs:
                (args.logs / (folder.name + '.txt')).write_text('\n'.join(line.rstrip() for part in log for line in part.splitlines()) + '\n')
            print(report, flush=True)

        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(compile_group, GROUPS))
            print('Shared source modules rebuilt', flush=True)
            list(pool.map(verify, studies))


if __name__ == '__main__':
    main()
