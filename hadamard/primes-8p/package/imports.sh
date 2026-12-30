#!/usr/bin/env bash
# Use private checkouts of the pinned port and of Traverso Gianini's proof.
set -euo pipefail
cd "$(dirname "$0")"
port=${1:?path to hadamard/after-young at 6cc4b6b}
frozen=../../../submitted-lean/prime-orders
link_source() {
    test -e "$1"
    ln -sfn "$(realpath "$1")" "${1##*/}"
}
for lib in Young ButsonTowers; do link_source "$port/$lib"; done
for lib in Eight OddPart BV PrimeOrders; do link_source "$frozen/$lib"; done
for lib in Signed Signed.lean; do link_source "../signed-lemma/$lib"; done
link_source ../Primes8p
cp "$frozen/lake-manifest.json" lake-manifest.json
if [ -n "${2:-}" ]; then
    link_source "$2/ThreeSquaresLib"
fi
