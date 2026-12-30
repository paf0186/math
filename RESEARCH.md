# Research work

How mathematical research is done in this repository, from an idea to a
deposited paper. It adjoins [AGENTS.md](AGENTS.md). Formalization and
builds are in [LEAN.md](LEAN.md), git in [GIT.md](GIT.md), deposits in
[HEXAGON.md](HEXAGON.md).

## Who decides

Patrick decides what is pursued, what is published and when. The
coordinator (a Claude session he names) runs the work: it writes
briefs, launches agents, reviews results and brings them to him. Start
no new line of work without his agreement. Extensions that strengthen a
result he has chosen are part of that work.

## Choosing a model (Patrick, 30 December 2026)

- Research runs on Codex `gpt-6.3-astra`: new ideas, choosing which
  directions to pursue, assessing results for extensions and
  connections, and the new mathematics a project sets out to find.
  Brainstorms Patrick asks Fable for are the exception.
- Labor runs on Codex `gpt-6.2-sol`, which costs much less: all Lean
  work, including the owner of a Lean task; computations and searches;
  write-ups and papers; statement checks; builds and audits.
- To save time, a research owner may hand paper proofs to Sol helpers
  as well, checking each write-up before its Lean starts.

## From idea to paper

1. **Ideas.** A brainstorm or assessment (Astra) proposes directions.
   Patrick picks. The rest go to a backlog with their source, so nothing
   is lost.
2. **Proof.** An owner proves the result on paper. It treats any sketch
   it was given as unchecked and says where a step fails.
3. **Lean.** Helpers formalize each piece; the owner agrees the exact
   statements with them, merges their commits and reruns the audits.
4. **Statement check.** A fresh agent that has seen neither the briefs
   nor the discussion compares each Lean statement, with its
   definitions unfolded, against the claim in the write-up, and
   reports MATCH or MISMATCH with the exact texts. It reads the sources
   and the Lean only, and builds nothing. Split a large result across
   several checkers, one per part. Never tell a checker what earlier
   checkers found.
5. **Fixes.** A mismatch is fixed by changing the Lean or the prose so
   that they agree; where the Lean is weaker, prefer exporting the
   stronger statement the proof already has. Small fixes can be checked
   by reading the diff instead of a full new check.
6. **Paper.** A writer (Sol) drafts it from the write-ups, the
   inventory and the statement check reports. A fresh checker then
   compares every numbered result with the Lean the appendix cites,
   checks each citation against its source, and checks the writing
   rules. Patrick reads it.
7. **Deposit**, only when Patrick asks ([HEXAGON.md](HEXAGON.md)).

Patrick may also ask, before a paper is written, for an Astra
assessment of obvious extensions or connections worth doing first. It
is not a standing step; run one only when he asks, and he chooses which
of its suggestions, if any, to pursue.

Patrick does not want a stream of small results. Fold extensions into
the paper they strengthen, and state the rest as open questions.

## What a paper says

- Its place in the line of attack, in the abstract and the
  introduction: which approach to the conjecture it serves, whose
  constructions or results it builds on (name them), and what it
  measures or adds. A paper should not read as if it stood alone.
- What it does not give, stated plainly, when a reader could assume
  more.
- Each numbered result with its hypotheses exactly as the Lean has
  them, labelled formal, certified computation in Lean, or on paper.
  An appendix maps results to declarations and audit files at a fixed
  commit.
- Claims of novelty only after a literature check (a Sol run with web
  search is enough), worded "to our knowledge" with the sources checked
  named.
- No predictions and no claims of progress beyond what is proved.

## Checking claims before making them

- Before saying a result improves on known work, check the comparison
  against `hadamard/survey/README.md` and the sources it cites. (A
  product bound was once called better than known when the survey's
  own section 1 had far stronger log-star bounds.)
- Before ranking approaches, do not treat an obstacle that has not been
  proved as evidence that an approach is promising.
- Generalized Riemann hypothesis for Dirichlet L-functions is a
  theorem here ([LEAN.md](LEAN.md)); results that use it are stated as
  theorems, citing it. A result that avoids it is still worth keeping
  as a second proof.

## Writing

Everything meant for the repository:

- Write for a working mathematician, in plain English: state the fact
  and the reason, with no slogans and no emphasis.
- ASCII only. Do not use a dash as punctuation, including joined names
  such as Cauchy-Schwarz written with `--`; use a single hyphen, a
  comma, a colon, parentheses or a new sentence.
- Cite every claim taken from a paper by identifier and section or
  theorem number. Claim novelty only against sources you have read, and
  name them.

## Agent teams

When the work uses an agent team, its private team directory is
`/home/paf/hadamard-work`: briefs, the rules every agent follows
(`briefs/COMMON.md`, also set on the IRC task board), launch scripts,
statement check reports and the backlog (`BACKLOG.md`). Agents talk in
the IRC channel `#hadamard` and per-task sub-channels; helpers stay in
their sub-channel.
