"""Rebuild each statement file, its examples and any accompanying scratch proofs."""
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
TARGETS = {
    "Castoriadis": "Castoriadis",
    "Hegel": "Hegel",
    "Deleuze_Guattari": "Rhizome",
}


def run(cmd, cwd):
    proc = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if proc.stdout:
        print(proc.stdout.rstrip(), flush=True)
    proc.check_returncode()
    return proc.stdout


def declarations(source):
    modules = []
    for line in source.splitlines():
        opened = re.match(r"Module (\w+)\.", line)
        closed = re.match(r"End (\w+)\.", line)
        if opened:
            modules.append(opened[1])
        if closed and modules and modules[-1] == closed[1]:
            modules.pop()
        decl = re.match(r"(Example|Theorem|Lemma|Definition) (\w+)", line)
        if decl:
            yield decl[1], decl[2], ".".join([*modules, decl[2]])


def check(directory, name, work):
    folder = ROOT / directory
    sources = [folder / (name + ".v")]
    probe = folder / (name + "_proofs.v")
    if probe.exists():
        sources.append(probe)
    modules = []
    script = []
    proofs = 0
    print(f"\n{directory}", flush=True)
    for path in sources:
        script.append(f"Require Import {path.stem}.")
        modules.append(path.stem)
        shutil.copyfile(path, work / path.name)
        print(f"{path.name} SHA256 {hashlib.sha256(path.read_bytes()).hexdigest()}", flush=True)
        run(["coqc", "-q", path.name], work)
        for kind, short, local in declarations(path.read_text()):
            qualified = f"{path.stem}.{local}"
            if kind != "Definition":
                script.extend([f"Check {qualified}.", f"Print Assumptions {qualified}."])
                proofs += 1
            elif short.endswith("_statement") or short in {"M1", "M2", "M3", "M4", "M5", "old_trace"}:
                script.append(f"Print {qualified}.")
    (work / "Inspect.v").write_text("\n".join(script) + "\n")
    inspection = run(["coqc", "-q", "Inspect.v"], work)
    if inspection.splitlines().count("Closed under the global context") != proofs:
        raise RuntimeError("Unexpected assumption report")
    summary = run(["coqchk", "-silent", "-o", *modules], work)
    if "* Axioms: <none>" not in summary or "unsafe (co)fixpoints: <none>" not in summary:
        raise RuntimeError("Unexpected kernel summary")
    print(f"{proofs} proof declarations checked. Kernel recheck passed.", flush=True)


if __name__ == "__main__":
    selections = sys.argv[1:] or list(TARGETS)
    for selection in selections:
        if selection not in TARGETS:
            raise SystemExit(f"Choose from {', '.join(TARGETS)}")
    run(["coqc", "--version"], ROOT)
    for selection in selections:
        with tempfile.TemporaryDirectory() as tmp:
            check(selection, TARGETS[selection], Path(tmp))
