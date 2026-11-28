"""Build the three-assistant lesson from the same source bytes used by the reader."""
from html import escape
from pathlib import Path
import re
from textwrap import dedent
from urllib.parse import quote

PANEL = re.compile(r"\{\{(Rocq|Lean|Agda)\|([^|\n]+)\|([^|\n]+)\|([^\n]+?)\}\}")


def build_tutorial(repo, sources):
    template = (repo / "research/three-assistants/tutorial.html").read_text()

    def panel(match):
        language, path, first, last = match.groups()
        lines = sources[path]["text"].splitlines()
        starts = [i for i, line in enumerate(lines) if line.lstrip().startswith(first)]
        if len(starts) != 1:
            raise ValueError(f"Ambiguous or missing tutorial excerpt in {path}: {first}")
        start = starts[0]
        end = next((i for i in range(start, len(lines)) if lines[i].lstrip().startswith(last)), None)
        if end is None:
            raise ValueError(f"Missing end of tutorial excerpt in {path}: {last}")
        code = dedent("\n".join(lines[start:end + 1]))
        url = "../../index.html#/file/" + quote(path, safe="") + f"?line={start + 1}"
        return (f'<article class="panel"><h3>{language}</h3><pre tabindex="0"><code>{escape(code)}</code></pre>'
                f'<a href="{url}">{escape(Path(path).name)} · line {start + 1}</a></article>')

    page = PANEL.sub(panel, template)
    if "{{" in page:
        raise ValueError("Unresolved tutorial excerpt")
    output = repo / "atlas_data/site/research/three-assistants/index.html"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(page)
