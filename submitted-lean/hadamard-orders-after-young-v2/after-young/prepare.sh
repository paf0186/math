#!/usr/bin/env bash
# Run from the package root. Use the locked upstream revisions.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-8}

# Fetch the dependencies in lake-manifest.json without updating their pins.
lake exe mathlib/cache get
lake build --no-build Mathlib

for patch in "$PWD"/compat/*.patch; do
	name=${patch##*/}
	repo=.lake/packages/${name%.patch}
	if git -C "$repo" apply --reverse --check "$patch" 2>/dev/null; then
		continue
	fi
	git -C "$repo" apply --check "$patch"
	git -C "$repo" apply "$patch"
done

# GRH's cache tools run at its own root. Share the checkouts with our
# package so both builds use exactly the same Mathlib and Tau Ceti.
(
	cd .lake/packages/GRH
	mkdir -p .lake/packages
	for repo in ../*/; do
		name=$(basename "$repo")
		if [[ $name != GRH && ! -e .lake/packages/$name ]]; then
			ln -s "../../../$name" ".lake/packages/$name"
		fi
	done
	export LAKE_CACHE_DIR="$PWD/.lake/cache"
	python3 -I scripts/tauceti-cache-get.py
	python3 -I scripts/ci-cache-get.py --jobs "$LEAN_NUM_THREADS"
)
lake build --no-build Main
