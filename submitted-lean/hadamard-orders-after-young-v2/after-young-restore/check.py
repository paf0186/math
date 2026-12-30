"""Run with lake env python3 check.py after building the sibling port."""

from collections import Counter
from pathlib import Path
import re
import subprocess
import sys


def check_mesh():
    data = subprocess.check_output([sys.executable, "make_mesh.py"])
    original = Path("../after-young/BV/WithBV/Sharp/MeshData.lean")
    if data != original.read_bytes():
        sys.exit(f"Generated certificates differ from {original}")
    print(f"Mesh certificates match all {len(data)} bytes.")


def audit():
    requested = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
    result = subprocess.run(
        ["lean", "-j2", "-DautoImplicit=false", "Audit.lean"],
        stdout=subprocess.PIPE, text=True,
    )
    print(result.stdout, end="")
    result.check_returncode()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    seen = []
    for name, axioms in re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",
        result.stdout,
    ):
        seen.append(name)
        extra = set(axioms.replace(",", " ").split()) - allowed
        if extra:
            sys.exit(f"Unexpected axioms for {name}: {sorted(extra)}")
    if not seen or Counter(seen) != Counter(requested) or len(set(seen)) != len(seen):
        sys.exit("Audit output must contain each requested declaration exactly once.")
    print(f"Checked {len(seen)} declarations. Only standard axioms were used.")


def main():
    check_mesh()
    out = Path(".lake/build/lib/lean")
    out.mkdir(parents=True, exist_ok=True)
    # Recompile each local module unconditionally in dependency order.
    for module in ("ScalarMirror", "ReviewGreedy", "PacketChecks", "PrimesFinal",
                   "FourFinal2", "EulerStrict", "SiegelAll", "RestoreStatements"):
        print(f"Checking {module}", flush=True)
        subprocess.run(
            ["lean", "-j2", "-DautoImplicit=false", "-o", out / f"{module}.olean",
             f"{module}.lean"], check=True,
        )
    audit()


if __name__ == "__main__":
    main()
