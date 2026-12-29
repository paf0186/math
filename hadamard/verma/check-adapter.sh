#!/bin/bash
# Both Lake projects must have been built with the same toolchain.
set -eu
base=${1:?provide the built after-young project directory}
base=$(realpath "$base")
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$base/.lake/build/lib/lean"
for p in "$base"/.lake/packages/*; do
	export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
done
lean AfterYoung.lean
