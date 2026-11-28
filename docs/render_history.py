"""Rebuild the standalone reading-guide article with Pandoc."""
from pathlib import Path
import re
import subprocess
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
SITE = HERE.parent / "atlas_data/site"
SOURCE = HERE / "proof-assistants-and-linguistics.md"
APP = "../../index.html#/"
STUDIES = {
    "deep/montague_ptq/README.md": "research",
    "research/greek-double-ke/README.md": "research/greek-double-ke",
}


def site_link(match):
    path = match.group(1)
    if path.endswith((".v", ".lean")):
        route = "file/" + quote(path, safe="")
    else:
        route = STUDIES[path]
    return "](" + APP + route + ")"


def main():
    article = re.sub(r"\]\(\.\./([^()]+)\)", site_link, SOURCE.read_text())
    article = "[Formal Atlas of Semantics](../../index.html#/reading)\n\n" + article
    target = SITE / "research/proof-assistants/index.html"
    target.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["pandoc", "--from=gfm", "--to=html5", "--standalone", "--wrap=none",
                    "--metadata", "pagetitle=Proof assistants, mathematical vernacular and linguistic semantics",
                    "--metadata", "lang=en", "--output", str(target)],
                   input=article, text=True, check=True)


if __name__ == "__main__":
    main()
