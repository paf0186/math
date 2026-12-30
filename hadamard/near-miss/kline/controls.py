"""Independent Bernoulli flips on fixed, labelled Hadamards."""

import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import sys

import numpy as np

from decode import decode, gram_error, unpack

RATES = (1000, 3000, 5000, 7500, 10000, 12000, 14000, 14257, 15000, 18000)
TARGETS = Path(__file__).with_name("targets.csv")


def run(args):
    n, encoded, rate, trials = args
    h = unpack(n, encoded)
    if gram_error(h):
        raise ValueError(f"bad control at order {n}")
    flips = recovered = hadamard = solves = missed = 0
    worst_gap = 0.
    for i in range(trials):
        seed = [261207930, n, rate, i]
        rng = np.random.default_rng(seed + [0])
        mask = rng.random(h.shape) < rate/100000
        x = np.where(mask, -h, h)
        stats = []
        y = decode(x, seed + [1], diagnostics=stats)
        flips += np.count_nonzero(mask)
        recovered += int(np.array_equal(y, h))
        hadamard += int(gram_error(y) == 0)
        for solution in stats:
            solves += 1
            missed += int(solution.gap > .0002)
            worst_gap = max(worst_gap, solution.gap)
    return [n, f"{rate/100000:.5f}", trials, flips, recovered, hadamard,
            f"{100*recovered/trials:.2f}", solves, missed, f"{worst_gap:.6g}"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--orders", type=int, nargs="+", default=list(range(16, 33, 4)))
    parser.add_argument("--trials", type=int, default=100)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    with TARGETS.open() as source:
        targets = {int(row["n"]): row["x"] for row in csv.DictReader(source)}
    if args.trials < 1 or not set(args.orders) <= targets.keys():
        parser.error("choose a positive trial count and orders from targets.csv")
    jobs = [(n, targets[n], rate, args.trials) for n in args.orders for rate in RATES]
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["n", "p", "trials", "flips", "recovered", "hadamard",
                  "recovered_pct", "solves", "above_tolerance", "max_gap"])
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for row in pool.map(run, jobs):
            out.writerow(row)
            sys.stdout.flush()


if __name__ == "__main__":
    main()
