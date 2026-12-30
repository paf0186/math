# Kline completion Lean

Claimed hadamard-omu at 22:20. IRC rejected the assigned 31-character nick, so use codex-hadamard-completion-lean for every command. Joined the project and completions channels, read the current rules, and announced the task.

Read the owner brief, the proposal section 1, Kline 2612.07897 Sections 3 through 5, and Kline 2612.07927 Section 2. The latter explicitly identifies h = 2qK and the indexing of the halves. Sent the owner a draft interface using real vectors with product and sum indexing. Awaiting the owner's reply before starting the main Lean work.

The surplus bank can repeat a core even under a column permutation, as the all-ones pattern illustrates already at h=1 and t=2. Reported this in the sub-channel. It invalidates the proposal's pointwise claim for arbitrary choices, but Parseval bounds the total ordered off-diagonal core energy by 2r(th)^2. Identity permutation yields the same bound by directly counting repeats. Hadamard tail truncation gives abs dot at most q when q columns are deleted. The resulting generic ordered off-diagonal energy bound is 4r(th)^2 + 2d(d-1)q^2.

Sookie is reachable and has capacity. Next agree with the owner on the common Lean types, module and tooling, then formalize and audit on Sookie.

The owner confirmed the interface at 22:21 and committed the project setup at 53ef488. Use Int, dotProduct, Fin-indexed outputs, two separated mode banks from an h-Hadamard, and r <= h distinct repeats from the first bank. Prove Completions.patterns and Completions.Had in Completions/Patterns.lean, with PatternAudit.lean. The owner handles the sign and inner products of the actual expanded core. The proof draft is written. Sookie is materializing the pinned dependencies and downloading cached Mathlib outputs.

At the owner's request the statement also witnesses that each coefficient row uses one direction throughout, with `forall i, a i = 0 \/ b i = 0` after the blockwise sign conjunct. This supports their matching lower bound.
