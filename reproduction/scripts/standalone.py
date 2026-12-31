"""Expand the manuscript into one editable source and verify its build."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
NAME = "robust-wave-observability"
DESTINATION = ROOT/"output"/(NAME+".tex")
PDF = ROOT/"output"/"pdf"/(NAME+".pdf")
TMP = ROOT/".tmp"


def single_source():
    main = (ROOT/"main.tex").read_text()
    seen = set()

    def inline(match):
        file = match[1]
        if not file.endswith(".tex"):
            file += ".tex"
        path = ROOT/file
        if not path.is_file() or path.resolve() != path or path in seen:
            raise ValueError("Unexpected input "+file)
        seen.add(path)
        return "% --- "+file+" ---\n"+path.read_text().rstrip("\n")+"\n"

    source = re.sub(r"^\\input\{(unicode\.tex|sections/[a-z]+)\}$", inline, main, flags=re.M)
    if r"\input{" in source or seen != set((ROOT/"sections").glob("*.tex")) | {ROOT/"unicode.tex"}:
        raise ValueError("Unexpected set of manuscript dependencies")
    return source.encode("utf-8")


def main():
    os.umask(0o077)
    if not PDF.exists():
        raise RuntimeError("Run bash scripts/build.sh first")
    env = dict(os.environ, LC_ALL="C", TZ="UTC", SOURCE_DATE_EPOCH="1798545600",
               FORCE_SOURCE_DATE="1", TMPDIR=str(TMP), TEXMFVAR=str(TMP/"texmf-var"),
               TEXMFCONFIG=str(TMP/"texmf-config"))
    source = single_source()
    work = Path(tempfile.mkdtemp(dir=TMP, prefix="single."))
    tex = work/DESTINATION.name
    tex.write_bytes(source)
    previous = None
    for count in range(1, 6):
        result = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                                 "-interaction=nonstopmode", "-file-line-error", "-recorder", tex.name],
                                cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (work/f"pass-{count}.txt").write_bytes(result.stdout)
        if result.returncode:
            print(result.stdout.decode(errors="replace")[-2400:])
            raise RuntimeError("Standalone build failed in "+str(work))
        current = tuple(p.read_bytes() for p in sorted(work.glob(NAME+".*"))
                        if p.suffix in (".aux", ".out"))
        if current == previous:
            break
        previous = current
    else:
        raise RuntimeError("Standalone references did not stabilize")
    if re.search(r"Warning:|Overfull|Underfull|Missing character|multiply defined",
                 tex.with_suffix(".log").read_text()):
        raise RuntimeError("Standalone build diagnostics in "+str(work))
    if tex.with_suffix(".pdf").read_bytes() != PDF.read_bytes():
        raise RuntimeError("Standalone and modular PDFs differ. Compare "+str(work))
    DESTINATION.write_bytes(source)
    print(f"Standalone source compiled in isolation in {count} passes. PDF is byte-identical.")
    print("Standalone TeX SHA256", sha256(source).hexdigest())


if __name__ == "__main__":
    main()
