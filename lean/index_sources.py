"""Export declaration lines from Lean's compiler output for the static Atlas reader."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
INDEX = ROOT / "source-index.json"


def build_index():
    result = {}
    for source in sorted((ROOT / "FormalAtlas").rglob("*.lean")):
        relative = source.relative_to(ROOT)
        raw = source.read_bytes()
        lines = raw.decode().splitlines()
        metadata = ROOT / ".lake/build/lib/lean" / relative.with_suffix(".ilean")
        declarations = []
        for name, positions in json.loads(metadata.read_text())["decls"].items():
            if name.startswith("_private."):
                continue
            row, column = positions[4:6]
            prefix = lines[row][:column].split()
            if prefix and prefix[-1] in {"abbrev", "def", "inductive", "structure", "theorem"}:
                declarations.append([name, row + 1, prefix[-1]])
        result[relative.as_posix()] = {
            "sha256": hashlib.sha256(raw).hexdigest(),
            "declarations": sorted(declarations, key=lambda item: (item[1], item[0])),
        }
    return json.dumps(result, ensure_ascii=False, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    current = build_index()
    if args.check:
        if INDEX.read_text() != current:
            raise SystemExit("Lean source index has changed. Run lake build and python3 index_sources.py in lean/.")
    else:
        INDEX.write_text(current)
