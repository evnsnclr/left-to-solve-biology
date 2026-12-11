"""Run from the pinned biology checkout with lake env python3 PATH/verify.py."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PID = "smoluchowski-self-similar-uniqueness"
ST = Path("Statements") / f"{PID}.lean"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
HASH = "c536646f2b9853167637c1d3fb65b0d66b33bae435e31e0e7f390a8f11f6f72d"
PR90_HASH = "507edf8dd79834d9b38e642d3d523d1d612384b410ee1f597389acf1b0c53e35"
APPROVED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def run(args, directory, env=None):
    return subprocess.check_output(args, text=True, cwd=directory, env=env).strip()


def verify(directory, st, digest, files):
    directory.mkdir()
    if st is not None:
        require(hashlib.sha256(st.read_bytes()).hexdigest() == digest, "Unexpected statement hash")
        (directory / ST).parent.mkdir()
        shutil.copyfile(st, directory / ST)
    shutil.copyfile("lean-toolchain", directory / "lean-toolchain")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(directory) + os.pathsep + env["LEAN_PATH"]
    lean = ["lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    if st is not None:
        print("Compiling statement", digest[:12], "(one placeholder expected)", flush=True)
        subprocess.run(lean + ["-o", str(ST.with_suffix(".olean")), str(ST)],
                       cwd=directory, env=env, check=True)
    for file in files:
        source = (HERE / file).read_text(encoding="utf-8")
        targets = set(re.findall(r"^#print axioms (\S+)$", source, re.M))
        require(targets, "No audit targets in " + file)
        require(not re.search(r"(?m)\b(sorry|admit|native_decide|axiom)\b", source), "Prohibited placeholder or axiom in " + file)
        print("Checking", file, flush=True)
        shutil.copyfile(HERE / file, directory / file)
        result = subprocess.run(lean + [file], cwd=directory, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(result.stdout.rstrip(), flush=True)
        result.check_returncode()
        found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
        require({name for name, _ in found} == targets, "Unexpected audit output for " + file)
        for name, raw in found:
            extra = {a.strip() for a in raw.split(",")} - APPROVED
            require(not extra, f"Unexpected axioms in {name}: {extra}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pr90", type=Path, help="exact unmodified PR 90 statement file")
    args = ap.parse_args()
    require(os.environ.get("LEAN_PATH"), "Use lake env python3 from the biology checkout.")
    version = run(["lean", "--version"], ".")
    require("version 4.33.1," in version, "Wrong Lean version")
    rev = run(["git", "rev-parse", "HEAD"], ".lake/packages/mathlib")
    require(rev == PIN, "Wrong Mathlib revision")
    print(version, "\nMathlib", rev, flush=True)
    st = HERE / ST if (HERE / ST).is_file() else Path.cwd() / ST
    with tempfile.TemporaryDirectory(prefix="quarter-check-") as tmp:
        verify(Path(tmp) / "quarter", st, HASH, ["QuarterMoment.lean", "Bounds.lean", "QuarterUniqueness.lean"])
        if args.pr90:
            verify(Path(tmp) / "review", args.pr90.resolve(), PR90_HASH, ["Refute90.lean"])
        else:
            print("PR 90 test skipped. Supply --pr90 to run it.")
    print("Checked the listed theorems, including log_profile_unique and reduction. The premise IsProfile -> ImageLaws remains open in Lean.")


if __name__ == "__main__":
    main()
