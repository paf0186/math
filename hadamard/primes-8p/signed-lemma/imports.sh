#!/usr/bin/env bash
# Run from this folder. The first argument is an after-Young checkout at
# 6cc4b6b8849c652d30b47942ffa18b42e065cdc1, ending in hadamard/after-young.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
frozen=../../../submitted-lean/prime-orders
port=${1:?give the path to the pinned after-young directory}
for lib in Young ButsonTowers; do
    test -d "$port/$lib"
    ln -sfn "$(realpath "$port/$lib")" "$lib"
done
for lib in Eight OddPart; do
    test -d "$frozen/$lib"
    ln -sfn "$(realpath "$frozen/$lib")" "$lib"
done
