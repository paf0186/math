#!/usr/bin/env python3
"""Use an existing after-Young build and its pinned package directories."""
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
port = Path(sys.argv[1] if len(sys.argv) > 1 else here.parent / "after-young").resolve()
manifest = json.loads((here / "lake-manifest.json").read_text())
parent = json.loads((port / "lake-manifest.json").read_text())
if (port / "lean-toolchain").read_text() != (here / "lean-toolchain").read_text():
    sys.exit("The Lean toolchains differ")
pins = {p["name"]: p["rev"] for p in parent["packages"]}
packages = []
for pkg in manifest["packages"]:
    name = pkg["name"]
    directory = port
    if name != "young":
        if pkg["rev"] != pins.get(name):
            sys.exit(f"Dependency mismatch for {name}")
        directory = port / parent["packagesDir"] / name.strip("\u00ab\u00bb")
    if not (directory / pkg["configFile"]).is_file():
        sys.exit(f"Missing {name} at {directory}")
    entry = {k: pkg[k] for k in ("name", "scope", "inherited", "configFile", "manifestFile")}
    packages.append(dict(entry, type="path", dir=str(directory)))


def configure(directory, extra):
    out = directory / ".lake" / "package-overrides.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps({"schemaVersion": manifest["version"],
                              "packages": extra + packages}, indent=1))


configure(here, [])
bridge = here / "bridge"
if (bridge / "lake-manifest.json").exists():
    table = json.loads((bridge / "lake-manifest.json").read_text())
    extra = [dict(pkg, dir=str((bridge / pkg["dir"]).resolve()))
             for pkg in table["packages"] if pkg["name"].strip("\u00ab\u00bb") in ("teravainen", "tera-primes")]
    configure(bridge, extra)
