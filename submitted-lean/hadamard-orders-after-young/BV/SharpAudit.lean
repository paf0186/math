import WithBV.Sharp.ReviewCutoff

#print ReviewCutoff.D
#print Young.orders
#print Young.H
#print Young.Explicit.tower
#print ReviewCutoff.BMORTheorem12
#print Young.Explicit3.HelfgottWeak
#check Young.Published.sharp_weak
#check ReviewCutoff.uniform_of_published_weak
#check ReviewCutoff.cutoff_of_published_weak
#check ReviewCutoff.uniform_of_published
#check ReviewCutoff.cutoff_of_published
#print axioms Young.Explicit3.pairCountPos
#print axioms ReviewCutoff.pairCount_weak
#print axioms ReviewCutoff.moments_weak
#print axioms ReviewCutoff.three_cutoff_weak
#print axioms MeshBound.cutoffWith_weak
#print axioms MeshBound.cutoff_of_published_weak
#print axioms MeshBound.uniform_of_published_weak
#print axioms MeshPairBound.cutoff_of_published_weak
#print axioms MeshPairBound.uniform_of_published_weak
#print axioms MeshProgressions.windows_weak
#print axioms MeshProgressions.cutoff_of_published_weak
#print axioms MeshUniform.uniform_of_published_weak
#print axioms Young.Published.cutoff_weak
#print axioms Young.Published.uniform_exact_weak
#print axioms Young.Published.golay_weak
#print axioms Young.Published.uniform_weak
#print axioms Young.Published.sharp_weak
#print axioms ReviewCutoff.uniform_of_published_weak
#print axioms ReviewCutoff.cutoff_of_published_weak
#print axioms ReviewCutoff.uniform_of_published
#print axioms ReviewCutoff.cutoff_of_published
#print Young.Explicit3.HelfgottMain
#check Young.Published.sharp
#print axioms Young.Published.cutoff
#print axioms Young.Published.uniform_exact
#print axioms Young.Published.golay
#print axioms Young.Published.block
#print axioms Young.Published.sparse
#print axioms Young.Published.good_half
#print axioms Young.Published.count_half
#print axioms Young.Published.uniform
#print axioms Young.Published.sharp

open scoped Classical in
example : ReviewCutoff.BMORTheorem12 → Young.Explicit3.HelfgottWeak →
    let D := fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter fun n =>
      ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsHadamard).card : ℝ)
    (∀ x : ℝ, 1 ≤ x → x / 2^1678 ≤ D x) ∧
      (∀ x : ℝ, (2:ℝ)^((2:ℝ)^((2:ℝ)^1769)) ≤ x → x / 3264000000 < D x) :=
  Young.Published.sharp_weak

example : ReviewCutoff.BMORTheorem12 → Young.Explicit3.HelfgottWeak →
    ∀ x : ℝ, 1 ≤ x → x / 2^29393 ≤ ReviewCutoff.D x :=
  ReviewCutoff.uniform_of_published_weak

example : ReviewCutoff.BMORTheorem12 → Young.Explicit3.HelfgottWeak →
    ∀ x : ℝ, Young.Explicit.tower 29996 ≤ x → x / 3264000000 < ReviewCutoff.D x :=
  ReviewCutoff.cutoff_of_published_weak

#print axioms Young.Explicit3.pairCountPos_of_main
#print axioms ReviewCutoff.pairCount
#print axioms ReviewCutoff.moments
#print axioms Young.Explicit.Adaptive.Plan.run
#print axioms Young.Explicit.Adaptive.initial
#print axioms Young.Explicit.Adaptive.base1391
#print axioms Young.Explicit.Adaptive.small
#print axioms Young.Explicit.Adaptive.base3900
#print axioms Young.Published.middle
#print axioms Young.Published.initialGood
#print axioms Young.Published.few
#print axioms Young.Published.weak
#print axioms Young.Published.short
#print axioms Young.Published.packets

open Lean in
-- Only the BV package can refer to its HelfgottMain declaration.
run_cmd do
  let env ← getEnv
  let mut todo := [`Young.Published.sharp_weak, `ReviewCutoff.uniform_of_published_weak,
    `ReviewCutoff.cutoff_of_published_weak]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if n == `Young.Explicit3.HelfgottMain || n == `Young.Explicit3.helfgottWeak_of_main then
      throwError "Unexpected dependency on {n}"
    let some i := env.getModuleIdxFor? n | continue
    if !(`WithBV).isPrefixOf env.header.moduleNames[i.toNat]! then continue
    let some ci := env.find? n | throwError "Unknown constant {n}"
    for d in ci.getUsedConstantsAsSet do todo := d :: todo
  unless seen.contains `Young.Explicit3.pairCountPos do
    throwError "Missing prime-pair proof in the dependency check"
  logInfo "All three weak bounds are independent of HelfgottMain."
