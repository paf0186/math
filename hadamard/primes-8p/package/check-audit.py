"""Check every axiom report in one Lean audit against its source."""
import re
import sys
from pathlib import Path

source = Path(sys.argv[1])
log = Path(sys.argv[2]).read_text()
expected = len(re.findall(r"^\s*#print\s+axioms\s+", source.read_text(), re.M))
reports = re.findall(
    r"^'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    log, re.M)
if len(reports) != expected:
    sys.exit(f"{source} produced {len(reports)} of {expected} axiom reports")
for name, axioms in reports:
    unknown = set(axioms.replace(",", " ").split()) - {
        "propext", "Classical.choice", "Quot.sound"
    }
    if unknown:
        sys.exit(f"{name} uses unexpected axioms {sorted(unknown)}")
print(f"{source} passed {expected} axiom checks")
