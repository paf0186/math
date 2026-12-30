#!/bin/bash
set -eu
n=$1
jobs=$2
cap=$3
for ((j=0; j<jobs; ++j)); do
    ./refine "$cap" <"raw/hard$n.$j" >"raw/out$n.$j" &
    pids[$j]=$!
done
for pid in "${pids[@]}"; do wait "$pid"; done
for ((j=0; j<jobs; ++j)); do cat "raw/out$n.$j"; done >"raw/proof$n"
awk '$2!=$3 {print $1,$2,$3,$4}' "raw/proof$n"
