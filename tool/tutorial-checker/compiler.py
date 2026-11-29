"""Compile one draft inside a disposable, network-disabled container."""
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import tempfile

def check(request):
    path, code = request["path"], request["code"]
    allowed = json.loads(Path(__file__).with_name("paths.json").read_text())
    if path not in allowed or not isinstance(code,str) or len(code.encode()) > 480000:
        raise ValueError("Unrecognized file or invalid draft")
    filename = Path(path).name
    if path.endswith(".v") != (os.environ["ATLAS_TUTORIAL_MODE"] == "rocq"):
        raise ValueError("Wrong compiler")
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        target = work / filename
        target.write_text(code, encoding="utf-8")
        if filename.endswith(".v"):
            flags = [part for folder in ("shallow","deep","extras","ttr_mtt","atlas")
                     for part in ("-R", "/atlas/"+folder, "")]
            command = ["coqc", *flags, filename]
            artifact = target.with_suffix(".vo")
        elif filename.endswith(".lean"):
            command = ["lean", "-o", "checked.olean", filename]
            artifact = work / "checked.olean"
        else:
            command = ["agda", "--safe", "--no-libraries", "-i", scratch, filename]
            artifact = target.with_suffix(".agdai")
        resource.setrlimit(resource.RLIMIT_CPU, (23, 25))
        resource.setrlimit(resource.RLIMIT_FSIZE, (2**24, 2**24))
        with tempfile.TemporaryFile(dir=work) as log:
            proc = subprocess.Popen(command, stdout=log, stderr=log, cwd=work,
                                    env={**os.environ, "HOME":"/tmp"},start_new_session=True)
            try:
                status = proc.wait(timeout=32)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                return {"ok":False,"output":"Compilation timed out."}
            log.seek(0)
            output = log.read(16000).decode("utf-8", "replace")
        ok = status == 0 and artifact.is_file()
        if status == 0 and not ok:
            output += "\nThe compiler did not produce a checked module."
        return {"ok":ok, "output":output}

if __name__ == "__main__":
    print(json.dumps(check(json.load(sys.stdin))))
