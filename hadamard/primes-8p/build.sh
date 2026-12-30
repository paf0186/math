#!/usr/bin/env bash
# Use the pinned prime-orders package without editing its Lake targets.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
cd ../../submitted-lean/prime-orders
. ../../tools/lean-env.sh
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-6}
if [ "$#" = 0 ]; then
    ./prepare.sh
    lake build Young.Auxiliary Young.ConferenceBlocks PrimeOrders.Primes.FullSIGrid
    set -- Primes8p/Basic Primes8p/Fill Primes8p/Mixed Primes8p/Conference \
        Primes8p/Transfer Primes8p/Assembly Primes8p/Lift \
        Primes8p/Analysis Primes8p/Orders Audit
fi
lake env bash -ec '
    root=$1
    shift
    export LEAN_PATH="$root:$LEAN_PATH"
    for name in "$@"; do
        lean -DautoImplicit=false --root="$root" -o "$root/$name.olean" "$root/$name.lean"
    done
' bash "$root" "$@"
