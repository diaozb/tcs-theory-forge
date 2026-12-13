"""Compile the manuscript modules in a clean tempdir and replay their declarations."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
VERSION = "4.34.1"
MODULES = ["Quadratic","Quaternion","Fourier","Extension","Local","Dual","Residues","Squares","Catalyst","Twist","Stabilizer","Spectral","Audit"]
EXPECTED = set(["twoInverses","localMix","threePhases","localMatrix","matrixInverses","congruence","characterDefect","orthogonality","codeCoefficient","extendCharacter","localTwist","fullCode","lagrangian","Descent.repNonnegative","fourSquares","exactCatalyst","exactTwist","normalForm","pauliCatalyst","pauliConjugation","shortMove","nine","batches","spectralSquare"])
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def find_lean(explicit):
    if explicit:
        return Path(explicit).resolve(strict=True)
    sibling = HERE.parent.parent / "tmp/toolchain/lean-4.34.1-windows/bin/lean.exe"
    if sibling.is_file():
        return sibling
    on_path = shutil.which("lean")
    if on_path:
        return Path(on_path).absolute()
    raise FileNotFoundError("Supply the Lean 4.34.1 executable with --lean.")


def run(args, temp):
    env = dict(os.environ, LEAN_PATH=str(temp), LEAN_NUM_THREADS="2")
    result = subprocess.run(list(map(str, args)), capture_output=True, encoding="utf-8",
                            cwd=HERE, env=env, timeout=360)
    out = (result.stdout+result.stderr).strip()
    if result.returncode:
        raise RuntimeError(out or f"Exit code {result.returncode}")
    return out


def audit(lean):
    checker = lean.with_name("leanchecker" + lean.suffix)
    if not checker.is_file():
        raise FileNotFoundError("Use --lean with the compiler in a distribution that includes leanchecker.")
    with tempfile.TemporaryDirectory(prefix="pauli-") as temp:
        version = run([lean, "--version"], temp)
        if f"version {VERSION}," not in version:
            raise ValueError(f"Expected Lean {VERSION}, got {version}")
        sources = {}
        dependencies = {}
        for name in MODULES:
            file = HERE / (name + ".lean")
            source = file.read_text(encoding="utf-8")
            if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|extern)\b", source):
                raise ValueError("Unexpected proof primitive or declaration")
            sources[file.name] = hashlib.sha256(file.read_bytes()).hexdigest()
            printed = run([lean, "-DwarningAsError=true", "-o", Path(temp)/(name+".olean"), file.name], temp)
            for line in printed.splitlines():
                match = re.fullmatch(r"'Phase\.([\w.]+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line)
                if not match:
                    raise ValueError(line)
                uses = sorted(s.strip() for s in (match[2] or "").split(",") if s.strip())
                if set(uses) - STANDARD:
                    raise ValueError(f"Additional axiom in {match[1]}")
                dependencies[match[1]] = uses
        if set(dependencies) != EXPECTED:
            raise ValueError("Missing theorem dependency output")
        checks = run([checker, "-v", *MODULES], temp).splitlines()
        if set(checks) != {"replaying "+m for m in MODULES}:
            raise ValueError(checks)
        return {"lean": version, "source_sha256": sources, "theorem_axioms": dependencies,
                "leanchecker_replay": sorted(checks), "verified": True,
                "scope": "Pauli fixed-line data, phase packets, label-code and inverse-phase amplitude identities, "
                         "and an abstract additive log evaluation. No Hilbert-space library, asymptotic spectrum "
                         "implementation, Gaussian cut formula, literature or novelty check."}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", help="Full path to the Lean compiler")
    ap.add_argument("--save", action="store_true", help="Write verification.json next to the source files")
    opts = ap.parse_args()
    report = json.dumps(audit(find_lean(opts.lean)), indent=2, sort_keys=True)+"\n"
    if opts.save:
        (HERE/"verification.json").write_text(report, encoding="utf-8")
    print(report, end="")
