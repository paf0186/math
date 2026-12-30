# Near misses of real Hadamard matrices

Strict single flips always repair sufficiently small Gram error because
the only possible positive levels admit an improving entry. A matching
of nonorthogonal pairs can block every rectangle at the boundary.
For orders divisible by four from 16 onwards the uniform guarantee is
**E < 16n**, or E/n^2 < 16/n.

[Report](REPORT.md) gives the conclusions and literature comparison.
[Theorems](THEOREMS.md) gives the proofs.
[Tables](TABLES.md) shows the results by order and error.
[Methods](METHODS.md) specifies the samples, moves, distance search
and exhaustive ranges.

## Contributions

* The cutoff extends Henriksson v1, [Zenodo 24491094](https://doi.org/10.5281/zenodo.24491094),
  Theorem 1.1 and Question 10.2, to the next level. It determines the
  exact distance and proves convergence for every choice of strict
  single flips. At equality a family at distance n blocks all strict
  rectangle moves. This proves uniform sharpness on an infinite sequence.
* Two inequalities relate E to the distance from any Hadamard matrix.
  A disjoint-column calculation also proves optimality of the repair
  in Mark, [aiXiv 2611.03103](https://aixiv.online/pdf/2611.03103),
  Theorem 7.3. The [Lean project](lean/README.md) checks these results
  and the cutoff without paper hypotheses.
* The census classifies positive stalls and their distances through
  specified energies, including the whole order 8 range. The experiments
  compare independent starts, algebraic examples and controlled damage.
  The study covers every representative through order 28 and uses a
  systematic subset at 32. Distance is exact for every recorded input
  through 16. Above that, unresolved cases give intervals with explicit
  Hadamard witnesses. Counts of draws or search leaves do not estimate
  the proportion of equivalence classes.

## Reproduction

Run commands from this directory. The experiments used Linux x86-64,
GCC 13.3, C++20 with POPCNT, Bash, Python 3.12.3 and NumPy 1.26.4.
The non-decoder scripts use only the Python standard library.
Keep assertions enabled. Logs and intermediate files go in `raw/`.

To check recorded energies, endpoints and distance witnesses and
recreate the sampled tables without the source catalogue, use

```sh
python3 summarize.py --verify
python3 report_tables.py >TABLES.md
```

This reads [the compact records](results/runs.csv.gz). It checks the
integer Gram errors and witness distances and regenerates the grouped
CSVs. It uses the stored lower bounds and the existing census summaries.
For an independent rerun of the radius decisions and the census,
download the catalogue and run the full pipeline.

```sh
bash fetch.sh
bash run.sh
```

[fetch.sh](fetch.sh) downloads the ordinary class lists from
[McKay's catalogue](https://users.cecs.anu.edu.au/~bdm/data/hadamard.html),
streams the order 32 gzip to select 128 representatives and verifies
the checksums. [run.sh](run.sh) builds the programs, runs the independent
small-order tests and executes the following stages. The stages are
listed to allow selective reruns.

| Output | Source and rerun |
| --- | --- |
| Starts, controls and algebraic arrays | `generate.py` and `four.py` write `raw/input.csv` and `raw/four.csv` as in run.sh. |
| Endpoint errors and distance decisions | The order loops in run.sh run `experiment`, then `prepare.py`, `refine.sh`, `polish.py` and `polish`. |
| Wider rectangle paths | `bash wide.sh` extends the stored rectangle endpoints. |
| Decoder comparison on all inputs | `bash decode.sh` with the same id-based seeds. The [separate decoder tables](kline/README.md#reproduction) have their own reproduction commands. |
| Exhaustive census | `bash census.sh` after `make` and fetch. Its raw files are `c8`, `c12`, `c16`, `t8`, `t12`, `t16` and `details.csv` under `raw/`. |
| All main CSV tables and compact records | `python3 summarize.py` after the preceding stages. |
| Every table in TABLES.md | `python3 report_tables.py >TABLES.md` from the CSV results. |
| The theorem table and proofs | Follow [the Lean build and audit](lean/README.md#build-and-audit) using the stated after-Young commit. |

The experiment scripts default to three workers or fewer. Changing
the shard count does not affect seeds or integer decisions. The numerical
decoder can vary near ties across linear algebra libraries. The order
loop reruns and the independent witness checks reproduced the recorded
integer results. The finite enumerations are C++ and Python computations.
They are separate from the Lean proofs.

## Results files

Every row of `runs.csv.gz` records one trial. Fields `id,n,group,trial,class`
identify the draw. Class -1 denotes no catalogue source. `original` is
the start, `initial_e` and `initial_steps` describe the initial descent
used only for random starts, and `x,e` specify the input to all repairs.
`target` is a supplied labelled comparison when present, otherwise a dot.
`lo,hi,witness` give the distance interval and a matrix attaining hi.
`energy_lo,graph_lo,probes` give the preliminary bounds and last search
counter. The matching flag checks both Gram supports for a positive
input. The obstruction theorem also requires n >= 8. For each method
`_e` is the final Gram error and `_y` the final signs. Each descent
has `_steps`. Wide steps include the initial rectangle path.
`capped` flags the direct rectangle test limit, never hit here.

The grouped tables count trials with multiplicity. An ordinary method
column counts successes among `nonzero`, while the `_target` columns
count exact recoveries among all `labelled` trials, including direct
hits. `sum_lo` and `sum_hi` divided by `count` bound the mean distance.
The table captions specify any further filtering.

* [order](results/order.csv) and [groups](results/groups.csv) give
  coverage and counts. [local](results/local.csv) keeps only positive
  random stops. [algebraic](results/algebraic.csv) lists the individual
  named examples and four-circulant arrays.
* [by_e](results/by_e.csv) separates exact input errors.
  [by_ratio](results/by_ratio.csv) uses bucket b = floor(2E/n^2)
  for E > 0, and -1 at zero.
  [levels](results/levels.csv) separates zero, positive errors below
  16(n-2), the interval [16(n-2),16n), equality at 16n, and larger
  errors, labelled `zero`, `one`, `strip`, `boundary`, `above`.
* [census](results/census.csv) counts leaves at all attained energies.
  [low](results/low.csv) gives the non-stalled leaves through 16n,
  including zero, by exact distance and path length.
  [traps](results/traps.csv) gives each combination of order, error,
  distance, matching flag and arbitrary rectangle stall flag among
  positive single stalls, with a sample matrix and nearest witness.

## Raw archive

The large public source file is retained on Sookie. The small raw
archive there is sufficient to regenerate every main results file by
extracting it in this directory and running `python3 summarize.py`
and `python3 report_tables.py >TABLES.md`. The archive was made by
`bash archive.sh`. Both paths below are relative to
`/var/cache/ltvm/paf/hadamard-nearmiss/`.

| File | Bytes | SHA256 |
| --- | --- | --- |
| `data/had32.txt.gz` | 1118135366 | `669a46e1ddce49682e4e026cfa6dc8e2bd1a5bbee153d66fd2d95a7d0be3b480` |
| `inputs.tar.gz` | 2731302 | `a08e69b089bfe18be0a15899a613dc467a5ab61a6f24cc6827ab2630950062f4` |
