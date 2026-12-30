#!/usr/bin/env bash
# Repeat the separate Hall census with the three bases from classes.csv.gz.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
cd "$1"
gzip -dc "$src/classes.csv.gz" | awk -F, '
    $1 == 20 && $2 == 0 {
        for (i=1; i<=100; i+=5) printf "%s ", substr($9, i, 5)
        print ""
    }
' > had20.txt
test "$(wc -l <had20.txt)" -eq 3
g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra "$src/../distance_census.cpp" -o distance_census
./distance_census had20.txt >hall.txt
cat hall.txt
