"""Rebuild just the project's Lean sources in a fresh directory.

Run with 'lake env python3 recheck.py' after preparing the mathlib cache.
A prebuilt mathlib and its dependencies on LEAN_PATH also suffice.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LIB = "DivisorIterations"
MODULES = """Orbit LogStar Transfer Excess Iteration Mean Worst Terminal Counting
Squares PrimeSums Omega Reduction Sieve Inverse Heavy
Mertens Rough SieveSize Poisson Rankin Prefix Local Assembly Blocks Bands
DivisorBound Multiplier Roots Distribution ErdosKatai
Tails Weights ShortIntervals Density""".split()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main():
    deps = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    if not deps:
        raise SystemExit("Run under lake env or supply a prepared LEAN_PATH.")
    lean = shutil.which("lean")
    if not lean:
        raise SystemExit("Lean is missing from PATH.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    sources = [Path(LIB, m + ".lean") for m in MODULES] + [Path(LIB + ".lean")]
    actual = {p.relative_to(ROOT) for p in (ROOT / LIB).rglob("*.lean")}
    if actual != set(sources[:-1]):
        raise SystemExit("The module list and source directory differ.")
    with tempfile.TemporaryDirectory(prefix="divisor-check-") as tmp:
        target = Path(tmp)
        (target / LIB).mkdir()
        shutil.copyfile(ROOT / "lean-toolchain", target / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + deps))
        for path in sources:
            content = (ROOT / path).read_text(encoding="utf-8")
            if re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide)\b", content):
                raise SystemExit(f"Review placeholder or extra axiom in {path}.")
            (target / path).write_text(content, encoding="utf-8")
            print(f"Checking {path}", flush=True)
            out = subprocess.run(
                [lean, "-j4", "-DwarningAsError=true", "-o", str(path.with_suffix(".olean")), str(path)],
                cwd=target, env=env, encoding="utf-8",
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(out.stdout, end="", flush=True)
            out.check_returncode()
        names = re.findall(r"^#print axioms (\S+)", content, flags=re.MULTILINE)
        seen = set()
        for name, axioms in re.findall(r"'(EK\.\w+)' depends on axioms:\s*\[([^\]]*)\]", out.stdout):
            extra = {a.strip() for a in axioms.split(",")} - STANDARD
            if extra:
                raise SystemExit(f"{name} uses extra axioms {extra}")
            seen.add(name)
        for name in re.findall(r"'(EK\.\w+)' does not depend on any axioms", out.stdout):
            seen.add(name)
        if not names or set(names) != seen:
            raise SystemExit(f"Unexpected axiom report. Missing {set(names) - seen}")
        print(f"OK. {len(sources)} files compiled and {len(seen)} axiom reports checked.")
        if "--replay" in sys.argv[1:]:
            # Replay the project's compiled declarations against their imports.
            env.setdefault("LEAN_NUM_THREADS", "2")
            check = subprocess.run(
                ["leanchecker", "--verbose", LIB], cwd=target, env=env,
                encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(check.stdout, end="", flush=True)
            check.check_returncode()
            expected = {LIB} | {LIB + "." + m for m in MODULES}
            replayed = set(re.findall(r"replaying (\S+)", check.stdout))
            if expected - replayed:
                raise SystemExit(f"Missing kernel replays {expected - replayed}")
            print(f"OK. Replayed {len(expected)} project modules.")


if __name__ == "__main__":
    main()
