#!/bin/sh
# Generate the five curated data sets. Run from any directory.
set -eu
cd "$(dirname "$0")"
out=${1:-data}
mkdir -p "$out"
python3 census.py --validate --direct --time --out "$out/basic.json"
python3 census.py --direct --time 15 43:6 --out "$out/larger.json"
python3 census.py --branch unit-orbit --time 7:2 13:3 19:7 21:4 31:5 37:10 43:6 49:18 --out "$out/restrict.json"
python3 census.py --branch common-orbit --time 7:2 13:3 19:7 21:4 31:5 37:10 43:6 49:18 61:13 67:29 73:8 79:23 91:9 --out "$out/common.json"
python3 census.py --branch one-opposite --time 7:2 13:3 19:7 21:4 31:5 37:10 43:6 49:18 61:13 67:29 73:8 79:23 91:9 --out "$out/opposite.json"
