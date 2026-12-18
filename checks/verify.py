"""Run the supplementary checks, including negative controls."""
from pathlib import Path
import os
import shlex
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FLAGS = ["-std=c++20", "-Wall", "-Wextra", "-Werror", "-O2"]


def run(build, text):
    src = build / "exchanges.cpp"
    out = build / "test"
    src.write_text(text, encoding="utf-8")
    sp.run(shlex.split(os.environ.get("CXX", "c++")) + FLAGS +
           [str(src), "-o", str(out)], check=True)
    return sp.run([str(out)], capture_output=True, text=True)


def main():
    source = (HERE / "exchanges.cpp").read_text(encoding="utf-8")
    expected = (HERE / "counts.txt").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory() as name:
        build = Path(name)
        actual = run(build, source)
        if actual.returncode:
            raise RuntimeError(actual.stderr)
        counts = actual.stdout + sp.check_output(
            [sys.executable, "-B", str(HERE / "schedules.py")], text=True)
        if counts != expected:
            raise ValueError(f"counts differ\n{counts}")
        print(counts, end="")
        # Each mutant makes a stronger, false assertion in the local test.
        negatives = [
            ("src.lateral && ((z&R)==R || (h&R)==R)",
             "src.lateral && (z&R)==R", "one-end implication"),
            ("n==lateralException && size(w&R)==1",
             "n!=lateralException && size(w&R)==1", "ordinary bound"),
            ("size(n&I)>=2", "size(n&I)>=3", "ordinary bound"),
            ("size(n&L)>=2", "size(n&L)>=3", "anchor bound"),
        ]
        for before, after, why in negatives:
            if source.count(before) != 1:
                raise RuntimeError("mutation site missing or ambiguous")
            trial = run(build, source.replace(before, after))
            if trial.returncode != 1 or not trial.stderr.startswith("rejected: " + why):
                raise ValueError(f"unexpected control outcome for {before}: {trial.stderr}")
            print("negative control:", trial.stderr.strip())
    print("All local tests and four negative controls passed.")


if __name__ == "__main__":
    main()
