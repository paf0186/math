import Signed.MatchSum
import Signed.MatchOrbit

/-! Young 2612.10047, Section 2. Taking sums and differences of
equivariantly matched rows preserves the signed action. -/
noncomputable section
namespace Young.Eight.Rows.Signed
open Matrix Finset OddPart
open scoped Classical

variable {I J X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]

omit [DecidableEq I] in
private theorem label_zero {V : Matrix I I Real} {lab : I -> X}
    {i j : I} (h : (univ.sum fun k => if lab k = lab j then V i k ^ 2 else 0) = 0) :
    V i j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by split <;> positivity)] at h
  simpa using h j (Finset.mem_univ j)

private theorem incidence_card [Fintype X] {n : Nat} {tau : Equiv.Perm X}
    {f : I -> X -> Prop} (A : SignedPattern n tau f) (i : I) :
    Fintype.card {x // f i x} = n := by
  have h := dot_of_gram A.gram i i
  simp only [<- pow_two] at h
  have byLabel : (univ.sum fun j => A.W i j ^ 2) =
      univ.sum (fun x => univ.sum fun j => if A.lab j = x then A.W i j ^ 2 else 0) := by
    rw [Finset.sum_comm]
    simp
  rw [byLabel] at h
  simp_rw [A.hits] at h
  rw [<- Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [Fintype.card_subtype]
  exact_mod_cast h

private theorem rotates_pattern {n : Nat} {tau : Equiv.Perm X}
    {f : I -> X -> Prop} (A : SignedPattern n tau f) (free : Free tau) (i : I) :
    f (A.row.perm i) = (fun x => f i (tau x)) := by
  funext x
  let g := fun j : I => if A.lab j = x then A.W (A.row.perm i) j ^ 2 else 0
  have h := (Equiv.sum_comp A.col.perm g).trans (A.hits (A.row.perm i) x)
  dsimp only [g] at h
  have colSign (j : I) := sign_sq (A.col.unit j)
  simp only [A.labels, A.rotate, mul_pow, sign_sq (A.row.unit i), colSign, one_mul] at h
  have lab (j : I) : tau (A.lab j) = x <-> A.lab j = tau x := by
    constructor
    . intro h
      exact tau.injective (h.trans (free.1 x).symm)
    . intro h
      exact (congrArg tau h).trans (free.1 x)
  simp_rw [lab] at h
  rw [A.hits] at h
  exact propext (by by_cases hf : f i (tau x) <;> by_cases hg : f (A.row.perm i) x <;> simp_all)

omit [DecidableEq I] [DecidableEq X] in
private theorem balanced_equiv [Fintype X] {f : I -> X -> Prop} (bal : Balanced f) :
    Exists fun e : Equiv.Perm I => forall i, f (e i) = (fun x => Not (f i x)) := by
  let g := fun i x => Not (f i x)
  let fibers (s : X -> Prop) : Equiv {i // f i = s} {i // g i = s} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using bal s)
  let e := Equiv.ofFiberEquiv (f := f) (g := g) fibers
  refine Exists.intro e fun i => ?_
  have h := Equiv.ofFiberEquiv_map (f := f) (g := g) fibers i
  funext x
  exact propext (not_iff_comm.mp (Iff.of_eq (congrFun h x))).symm

private theorem chooseMatching [Fintype X] {n : Nat} {tau : Equiv.Perm X}
    {f : I -> X -> Prop} (A : SignedPattern n tau f) (free : Free tau)
    (odd : Odd n) (labels : Fintype.card X = 2*n) (bal : Balanced f) :
    Exists fun m : Equiv.Perm I => Function.Involutive m /\
      (forall i, f (m i) = (fun x => Not (f i x))) /\
      (forall i, m (A.row.perm i) = A.row.perm (m i)) := by
  let c := fun (s : X -> Prop) x => Not (s x)
  let t := fun (s : X -> Prop) x => s (tau x)
  have hc : Function.Involutive c := by intro p; funext x; exact propext not_not
  have ht : Function.Involutive t := by intro p; funext x; simp [t, free.1]
  have hl : Nonempty X := Fintype.card_pos_iff.mp (by rw [labels]; have := odd.pos; omega)
  have hcn (i : I) : c (f i) <> f i := by
    intro h
    let x := Classical.choice hl
    have q := Iff.of_eq (congrFun h x)
    by_cases hx : f i x
    . exact (q.mpr hx) hx
    . exact hx (q.mp hx)
  have htn (i : I) : t (f i) <> f i :=
    odd_pattern_moved tau free (f i) (by simpa only [incidence_card A i] using odd)
  choose e he using balanced_equiv bal
  exact equivariant_matching f c t hc ht (fun _ => rfl) hcn htn
    A.row.perm e A.row.inv (rotates_pattern A free) he

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
private theorem no_fixed_match {f : I -> X -> Prop} [Nonempty X] {m : Equiv.Perm I}
    (hm : forall i, f (m i) = (fun x => Not (f i x))) (i : I) : m i <> i := by
  intro h
  let x := Classical.choice (inferInstance : Nonempty X)
  have q := Iff.of_eq (congrFun (hm i) x)
  rw [h] at q
  by_cases hx : f i x
  . exact (q.mp hx) hx
  . exact hx (q.mpr hx)

private def matchSign (m : Equiv.Perm I) (i : I) : Real :=
  if Fintype.equivFin I i < Fintype.equivFin I (m i) then 1 else -1

omit [DecidableEq I] in
private theorem matchSign_unit (m : Equiv.Perm I) (i : I) : Membership.mem (unitary Real) (matchSign m i) := by
  unfold matchSign
  split
  . exact one_mem _
  . exact sign_neg (one_mem _)

omit [DecidableEq I] in
private theorem matchSign_neg {m : Equiv.Perm I} (mi : Function.Involutive m)
    (mn : forall i, m i <> i) (i : I) : matchSign m (m i) = -matchSign m i := by
  unfold matchSign
  rw [mi i]
  rcases lt_or_gt_of_ne ((Fintype.equivFin I).injective.ne (Ne.symm (mn i))) with h|h
  . simp [h, h.not_gt]
  . simp [h, h.not_gt]

private def combined (V : Matrix I I Real) (m : Equiv.Perm I) : Matrix I I Real :=
  Matrix.of fun i j => V i j + matchSign m i * V (m i) j

private theorem combined_gram {n : Nat} {V : Matrix I I Real}
    (gram : V * V^T = (n : Real) .* (1 : Matrix I I Real))
    {m : Equiv.Perm I} (mi : Function.Involutive m) (mn : forall i, m i <> i) :
    combined V m * (combined V m)^T = (2*n : Real) .* (1 : Matrix I I Real) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [transpose_apply, combined, of_apply]
  simp_rw [show forall k, (V i k + matchSign m i * V (m i) k) *
      (V j k + matchSign m j * V (m j) k) =
      V i k * V j k + matchSign m i * (V (m i) k * V j k) +
      matchSign m j * (V i k * V (m j) k) +
      (matchSign m i * matchSign m j) * (V (m i) k * V (m j) k) from fun k => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [<- Finset.mul_sum, dot_of_gram gram]
  by_cases h : i = j
  . subst j
    simp [mn i, Ne.symm (mn i)]
    nlinarith only [sign_sq (matchSign_unit m i)]
  . have hi : m i <> m j := m.injective.ne h
    by_cases hj : m i = j
    . subst j
      simp [mi i, mn i, Ne.symm (mn i), matchSign_neg mi mn i]
    . have hj' : i <> m j := by intro eq; exact hj ((congrArg m eq).trans (mi j))
      simp [h, hi, hj, hj']

/-- A signed symmetry of the columns determines the square of a
compatible signed row permutation on any positive-weight Gram. -/
private def rowRotation {w : Nat} {V : Matrix I I Real}
    (gram : V * V^T = (w : Real) .* (1 : Matrix I I Real)) (hw : 0 < w)
    (col : Rotation I) (s : I -> I) (a : I -> Real)
    (unit : forall i, Membership.mem (unitary Real) (a i))
    (act : forall i j, V (s i) (col.perm j) = a i * col.sign j * V i j) :
    Rotation I := by
  have twice (i j : I) : V (s (s i)) j = -(a (s i) * a i) * V i j := by
    have h := act (s i) (col.perm j)
    rw [col.inv, col.neg, act] at h
    calc
      _ = _ := h
      _ = _ := by linear_combination -(a (s i) * a i * V i j) * sign_sq (col.unit j)
  have diag (i : I) : (if s (s i) = i then (w : Real) else 0) =
      -(a (s i) * a i) * (w : Real) := by
    calc
      _ = (univ.sum fun j => V (s (s i)) j * V i j) := (dot_of_gram gram (s (s i)) i).symm
      _ = _ := by
        have d := dot_of_gram gram i i
        rw [ite_eq_left rfl] at d
        rw [<- d, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [twice, mul_assoc])
  have hw' : (w : Real) <> 0 := by exact_mod_cast hw.ne'
  have inv (i : I) : s (s i) = i := by
    by_contra h
    have h' := diag i
    rw [ite_eq_right h] at h'
    exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (sign_ne_zero (unit _))
      (sign_ne_zero (unit _)))) hw') h'.symm
  have neg (i : I) : a (s i) = -a i := by
    have h := diag i
    rw [ite_eq_left (inv i)] at h
    have h' := (mul_left_inj' hw').mp (show 1 * (w : Real) =
      -(a (s i) * a i) * (w : Real) by simpa using h)
    linear_combination a i * h' - a (s i) * sign_sq (unit i)
  exact Rotation.mk (Function.Involutive.toPerm s inv) a unit inv neg

private def combineRows {n : Nat} {tau : Equiv.Perm X}
    {f : I -> X -> Prop} (A : SignedPattern n tau f) (hn : 0 < n)
    {m : Equiv.Perm I} (mi : Function.Involutive m) (mn : forall i, m i <> i)
    (mp : forall i, f (m i) = (fun x => Not (f i x)))
    (mc : forall i, m (A.row.perm i) = A.row.perm (m i)) :
    SignedPattern (2*n) tau (fun _ : I => fun _ => True) := by
  let r := A.row.perm
  let a := A.row.sign
  let b := matchSign m
  let V := combined A.W m
  -- An unequal coefficient uses the other row of the matched pair.
  let p := fun i => b (r i) * a (m i) = b i * a i
  let r' := fun i => if p i then r i else m (r i)
  let a' := fun i => if p i then a i else b (m (r i)) * a i
  have unit (i : I) : Membership.mem (unitary Real) (a' i) := by
    unfold a'
    split
    . exact A.row.unit i
    . exact mul_mem (matchSign_unit m _) (A.row.unit i)
  have act (i j : I) : V (r' i) (A.col.perm j) = a' i * A.col.sign j * V i j := by
    by_cases h : p i
    . simp only [r', a', ite_eq_left h, V, combined, of_apply, r, a, b, mc, A.rotate]
      have h' : matchSign m (A.row.perm i) * A.row.sign (m i) =
          matchSign m i * A.row.sign i := h
      linear_combination (A.col.sign j * A.W (m i) j) * h'
    . have h' : b (r i) * a (m i) = -(b i * a i) := by
        have hs := sign_sq (mul_mem (matchSign_unit m (r i)) (A.row.unit (m i)))
        have hs' := sign_sq (mul_mem (matchSign_unit m i) (A.row.unit i))
        have fact : (b (r i) * a (m i) - b i * a i) *
            (b (r i) * a (m i) + b i * a i) = 0 := by
          change (matchSign m (r i) * A.row.sign (m i) - matchSign m i * A.row.sign i) *
            (matchSign m (r i) * A.row.sign (m i) + matchSign m i * A.row.sign i) = 0
          linear_combination hs - hs'
        have hd : b (r i) * a (m i) - b i * a i <> 0 := fun hzero => h (sub_eq_zero.mp hzero)
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp fact).resolve_left hd)
      have first : A.W (m (A.row.perm i)) (A.col.perm j) =
          A.row.sign (m i) * A.col.sign j * A.W (m i) j := by
        rw [mc i, A.rotate]
      simp only [r', a', ite_eq_right h, V, combined, of_apply, r, a, b,
        mi (A.row.perm i), first, A.rotate, matchSign_neg mi mn (A.row.perm i)]
      have bs := sign_sq (matchSign_unit m (A.row.perm i))
      have k := congrArg (fun x => x * matchSign m (A.row.perm i)) h'
      change (matchSign m (A.row.perm i) * A.row.sign (m i)) *
        matchSign m (A.row.perm i) =
        -(matchSign m i * A.row.sign i) * matchSign m (A.row.perm i) at k
      have ka : A.row.sign (m i) =
          -(matchSign m i * A.row.sign i) * matchSign m (A.row.perm i) := by
        linear_combination k - A.row.sign (m i) * bs
      rw [ka]
      ring
  have gram := combined_gram A.gram mi mn
  have gram' : V * V^T = ((2*n : Nat) : Real) .* (1 : Matrix I I Real) := by
    simpa using gram
  have zero (i j : I) : A.W i j = 0 \/ A.W (m i) j = 0 := by
    by_cases h : f i (A.lab j)
    . right
      apply label_zero (V := A.W) (lab := A.lab)
      rw [A.hits, mp i, ite_eq_right (not_not.mpr h)]
    . left
      apply label_zero (V := A.W) (lab := A.lab)
      rw [A.hits, ite_eq_right h]
  have square (i j : I) : V i j ^ 2 = A.W i j ^ 2 + A.W (m i) j ^ 2 := by
    change (A.W i j + b i * A.W (m i) j)^2 = _
    rcases zero i j with h|h
    . rw [h, zero_add, zero_pow (by decide), zero_add, mul_pow, sign_sq (matchSign_unit m i), one_mul]
    . simp [h]
  let row' := rowRotation gram' (by omega) A.col r' a' unit act
  refine {
    W := V
    lab := A.lab
    gram := gram'
    row := row'
    col := A.col
    labels := A.labels
    rotate := act
    entry := ?entries
    hits := ?hits
  }
  case entries =>
    intro i j
    simp only [V, combined, of_apply]
    rcases zero i j with h|h
    . rw [h, zero_add]
      rcases A.entry (m i) j with h'|h'
      . exact Or.inl (by rw [h', mul_zero])
      . exact Or.inr (mul_mem (matchSign_unit m i) h')
    . rw [h, mul_zero, add_zero]
      exact A.entry i j
  case hits =>
    intro i x
    simp only [square, ite_true]
    rw [show (univ.sum fun j => if A.lab j = x then A.W i j ^ 2 + A.W (m i) j ^ 2 else 0) =
      (univ.sum fun j => if A.lab j = x then A.W i j ^ 2 else 0) +
      (univ.sum fun j => if A.lab j = x then A.W (m i) j ^ 2 else 0) by
        rw [<- Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by split <;> simp)]
    rw [A.hits, A.hits, mp]
    by_cases h : f i x <;> simp [h]

theorem matchRows : MatchGoal := by
  intro X fintype dec tau n b free odd labels h
  choose I iFin iDec f hf using h
  cases hf.2.2 with
  | intro A =>
    have hn := odd.pos
    have : Nonempty X := Fintype.card_pos_iff.mp (by rw [labels]; omega)
    choose m hm using chooseMatching A free odd labels (defect_zero.mp hf.2.1)
    exact Exists.intro I (Exists.intro iFin (Exists.intro iDec (And.intro hf.1
      (Nonempty.intro (combineRows A hn hm.1 (no_fixed_match hm.2.1) hm.2.1 hm.2.2)))))

end Young.Eight.Rows.Signed
