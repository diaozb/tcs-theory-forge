"""Replay only the finite examples supplied with the two research records."""
import json
from pathlib import Path
import subprocess
import sys


NOTES = Path(__file__).resolve().parent


def replay(folder, script, *args):
    path = NOTES / folder / "checks" / script
    result = subprocess.run(
        [sys.executable, "-I", "-X", "utf8", str(path), *args],
        cwd=path.parent, check=True, stdout=subprocess.PIPE,
    )
    if not args:
        expected = json.loads(path.with_suffix(".json").read_text(encoding="utf-8-sig"))
        if json.loads(result.stdout) != expected:
            raise ValueError(f"Output differs from the saved example for {script}")
    print(f"PASS  {folder}  {script}", flush=True)


if __name__ == "__main__":
    for name in ("mixed.py", "cycles.py", "applications.py"):
        replay("stabilizer-states", name)
    for name in ("check_mixed_layers", "check_neighbors"):
        replay("gaussian-cuts", name + ".py", "--check", name + ".json")
    replay("gaussian-cuts", "check_tables.py", "--proof", "../proof.md")
    print("Finite checks only. General proofs and originality require separate review.")
