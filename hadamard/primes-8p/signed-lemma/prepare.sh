#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
. ../../../tools/lean-env.sh
./imports.sh "$1"
lake exe cache get
lake build --no-build Mathlib
lake build Signed.Interface
