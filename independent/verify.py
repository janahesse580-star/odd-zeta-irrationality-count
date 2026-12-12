"""Replay the independent counting corollary. Uses Python 3.9+ and Lean 4.34.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
OPENAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
STATEMENT = "84704a117b88c7a948674f4706ec9d60456ee515ae308cf12981888b71b7faee"
MODULE = "OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues"
SOLUTION = Path(*MODULE.split(".")).with_suffix(".olean")
AUDIT = """import FromOpenAI

open OddZetaCount Filter
example : MainCountingStatement (1730833924012 / 1000000000000) := FromOpenAI.round50
example : MainCountingStatement (172553601 / 100000000) := FromOpenAI.fifteenPrime
example : ∀ k : ℕ, oddZetaIrrationalCount (2 * k + 3) = k + 1 := FromOpenAI.exactCount
example : Tendsto (fun k : ℕ => normalizedCountRatio (2 * k + 3)) atTop atTop :=
  FromOpenAI.countRatio_tendsto_atTop
#print axioms OddZetaCount.FromOpenAI.auditedResults
"""


def expect(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*args, cwd, env=None, capture=False):
    result = subprocess.run(args, cwd=cwd, env=env, check=True, encoding="utf-8",
                            stdout=subprocess.PIPE if capture else None)
    return (result.stdout or "").strip()


def statement_path(given):
    candidates = [given] if given else [
        root / "OddZetaCount" / "Statement.lean"
        for p in (HERE, *list(HERE.parents)[:3]) for root in (p, p / "lean")]
    src = next((p.resolve() for p in candidates if p.is_file()), None)
    expect(src, "Specify --statement <path to OddZetaCount/Statement.lean>.")
    digest = hashlib.sha256(src.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    expect(digest == STATEMENT, f"Statement.lean differs from the audited version: {digest}")
    print("Statement source", src, digest, flush=True)
    return src


def source_build(root, focused=None):
    root = root.resolve()
    cwd = root / "lean"
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    head = run("git", "rev-parse", "HEAD", cwd=root, capture=True)
    expect(head == OPENAI, f"Expected OpenAI/math {OPENAI}, found {head}.")
    run("git", "diff", "--quiet", "HEAD", "--", "lean", cwd=root)
    expect((cwd / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1",
           "Unexpected toolchain.")
    manifest = json.loads((cwd / "lake-manifest.json").read_text(encoding="utf-8"))
    expect([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [MATHLIB],
           "The pinned Mathlib revision does not match.")
    if focused:
        # The target imports only OAI.NumberTheory.Transcendence, Mathlib and Lean.
        # Use a clean project to avoid downloading the other challenge libraries.
        source = cwd / "OAI" / "NumberTheory" / "Transcendence"
        cwd = focused
        shutil.copytree(source, cwd / "OAI" / "NumberTheory" / "Transcendence",
                        ignore=shutil.ignore_patterns("*.olean*", "*.ir", "*.ilean", ".lake"))
        (cwd / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n", encoding="utf-8")
        (cwd / "lakefile.toml").write_text(f'''name = "OddZetaIndependent"
version = "0.1.0"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "{MATHLIB}"

[[lean_lib]]
name = "OAI"
leanOptions = {{ autoImplicit = false }}
''', encoding="utf-8")
        run("lake", "update", cwd=cwd, env=env)
        run("lake", "exe", "cache", "get", cwd=cwd, env=env)
    run("lake", "build", "+" + MODULE, cwd=cwd, env=env)
    run("git", "diff", "--quiet", "HEAD", "--", "lean", cwd=root)
    mathlib = cwd / ".lake" / "packages" / "mathlib"
    expect(run("git", "rev-parse", "HEAD", cwd=mathlib, capture=True) == MATHLIB,
           "Unexpected Mathlib checkout.")
    probe = ("import os,json; print(json.dumps({k:os.environ[k] for k in "
             "('LEAN_PATH','PATH','LD_LIBRARY_PATH','DYLD_LIBRARY_PATH','LEAN_SYSROOT') "
             "if k in os.environ}))")
    data = run("lake", "env", sys.executable, "-B", "-c", probe, cwd=cwd, env=env, capture=True)
    env.update(json.loads(data.splitlines()[-1]))
    prefix = run("lake", "env", "lean", "--print-prefix", cwd=cwd, env=env, capture=True)
    lean = Path(prefix.splitlines()[-1]) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    return lean, cwd, env, cwd / ".lake" / "build" / "lib" / "lean" / SOLUTION


def replay(src, work, lean, base, env, expected_solution):
    roots = [(base / p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    expect(roots, "Provide LEAN_PATH with the compiled solution and its dependencies.")
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [work, *roots])
    version = run(lean, "--version", cwd=work, env=env, capture=True)
    print(version, flush=True)
    expect(re.search(r"\bversion 4\.34\.1(?:,|\s|\))", version), "Expected Lean 4.34.1.")
    local = work / "OddZetaCount" / "Statement.lean"
    local.parent.mkdir()
    shutil.copyfile(src, local)
    for name in ("CountFromOdd.lean", "FromOpenAI.lean"):
        shutil.copyfile(HERE / name, work / name)
    (work / "Replay.lean").write_text(AUDIT, encoding="utf-8")

    for source, expected in [(local, None), (work / "CountFromOdd.lean", local.with_suffix(".olean")),
                             (work / "FromOpenAI.lean", work / "CountFromOdd.olean"),
                             (work / "Replay.lean", work / "FromOpenAI.olean")]:
        rel = source.relative_to(work)
        if expected:
            lines = run(lean, "--deps", rel, cwd=work, env=env, capture=True).splitlines()
            deps = {(work / line.strip()).resolve() for line in lines if line.endswith(".olean")}
            expect(expected.resolve() in deps, f"{rel} did not import the fresh {expected}.")
            if source.name == "FromOpenAI.lean":
                solutions = [p for p in deps if p.parts[-len(SOLUTION.parts):] == SOLUTION.parts]
                expect(len(solutions) == 1, "Could not resolve the external solution module.")
                if expected_solution:
                    expect(solutions[0] == expected_solution.resolve(), "Unexpected solution path.")
                print("External solution", solutions[0], flush=True)
        if source.name == "Replay.lean":
            report = run(lean, "-j1", rel, cwd=work, env=env, capture=True)
            print(report)
            expect("auditedResults" in report and "sorryAx" not in report,
                   "The independent axiom report was not obtained.")
        else:
            run(lean, "-j1", "-o", rel.with_suffix(".olean"), rel, cwd=work, env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--statement", type=Path)
    parser.add_argument("--focused", action="store_true", help="Isolate the solution and Mathlib")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--openai", type=Path, help="Pinned openai/math checkout root")
    mode.add_argument("--lean-bin", type=Path, help="Absolute Lean executable and inherited LEAN_PATH")
    mode.add_argument("--check-inputs", action="store_true", help="Check local inputs only, without Lean")
    args = parser.parse_args()
    src = statement_path(args.statement)
    for name in ("CountFromOdd.lean", "FromOpenAI.lean"):
        expect((HERE / name).is_file(), "Missing " + name)
    if args.check_inputs:
        print("Local input check only. No theorem was verified.")
        return
    expect(not args.focused or args.openai, "--focused requires --openai.")
    with tempfile.TemporaryDirectory(prefix="odd-zeta-replay-") as tmp:
        work = Path(tmp).resolve()
        if args.openai:
            config = source_build(args.openai, work / "source" if args.focused else None)
        else:
            expect(args.lean_bin.is_absolute() and args.lean_bin.is_file(), "Invalid absolute --lean-bin.")
            print("Prebuilt mode. The caller must verify the provenance of the external .olean files.")
            config = args.lean_bin, Path.cwd(), dict(os.environ), None
        replay(src, work, *config)
    print("Independent numerical corollaries checked. No fixed-span proof is claimed.")


if __name__ == "__main__":
    main()
