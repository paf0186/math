import Masks.Basic
import NearMiss.Family
import Switch.RealBlocks
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Matched blocks in a minimum trade, using Farrell 2612.11583, Section 3. -/

namespace Masks

open Finset Matrix

noncomputable section

private def zeroIndex (a : Nat) : Fin (2 ^ a) := Fin.mk 0 (by positivity)

private def walshTwo : Switch.Mat 2 := !![1, 1; 1, -1]

private theorem walshTwo_hadamard : walshTwo.IsHadamard := by
  apply Switch.had_of_dot
  . intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Switch.Sign, walshTwo]
  . intro i j h
    fin_cases i <;> fin_cases j <;>
      norm_num [Switch.dot, walshTwo, Fin.sum_univ_two] at *

/-- Sylvester doubling preserves a positive first row and first column. -/
private theorem normalized_walsh (a : Nat) :
    exists W : Switch.Mat (2 ^ a), W.IsHadamard /\
      (forall i, W i (zeroIndex a) = 1) /\ (forall j, W (zeroIndex a) j = 1) := by
  induction a with
  | zero =>
    let _ : Subsingleton (Fin (2 ^ 0)) := (inferInstance : Subsingleton (Fin 1))
    have h (i j : Fin (2 ^ 0)) : (1 : Switch.Mat (2 ^ 0)) i j = 1 := by
      rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    refine Exists.intro 1 (And.intro (Switch.had_of_dot (fun i j => Or.inl (h i j)) ?_)
      (And.intro (fun i => h i _) (fun j => h _ j)))
    exact fun i j hij => (hij (Subsingleton.elim i j)).elim
  | succ a ih =>
    cases ih with
    | intro W hW =>
      let e : Equiv (Prod (Fin (2 ^ a)) (Fin 2)) (Fin (2 ^ (a + 1))) :=
        finProdFinEquiv.trans (finCongr (pow_succ (2 : Nat) a).symm)
      have hfirst : e (zeroIndex a, 0) = zeroIndex (a + 1) := by
        apply Fin.ext
        rfl
      have hzero : e.symm (zeroIndex (a + 1)) = (zeroIndex a, 0) := by
        rw [<- hfirst, Equiv.symm_apply_apply]
      refine Exists.intro (Matrix.reindex e e (kronecker W walshTwo))
        (And.intro ((hW.1.kronecker walshTwo_hadamard).reindex e e) (And.intro ?_ ?_))
      . intro i
        change W (e.symm i).1 (e.symm (zeroIndex (a + 1))).1 *
          walshTwo (e.symm i).2 (e.symm (zeroIndex (a + 1))).2 = 1
        rw [hzero, hW.2.1, one_mul]
        generalize (e.symm i).2 = k
        fin_cases k <;> norm_num [walshTwo]
      . intro j
        change W (e.symm (zeroIndex (a + 1))).1 (e.symm j).1 *
          walshTwo (e.symm (zeroIndex (a + 1))).2 (e.symm j).2 = 1
        rw [hzero, hW.2.2, one_mul]
        generalize (e.symm j).2 = k
        fin_cases k <;> norm_num [walshTwo]

private theorem skew_hadamard {l : Nat} {K : Switch.Mat l} (hK : NearMiss.IsSkewHadamard K) :
    K.IsHadamard := by
  apply Switch.had_of_dot hK.1.1
  intro i j hij
  have h := congrArg (fun M : Switch.Mat l => M i j) hK.1.2
  simpa [Switch.dot, Matrix.mul_apply, Matrix.one_apply, hij] using h

/-- Extend the prescribed labels on the selected slice to an equivalence. -/
private theorem extend_labels {I J : Type} [Fintype J] {n : Nat}
    (s : I -> J) (hs : Function.Injective s) (f : I -> Fin n) (hf : Function.Injective f)
    (hn : 0 < n) (hcard : Fintype.card J = n) :
    exists e : Equiv J (Fin n), forall p, e (s p) = f p := by
  classical
  let labels := Function.extend s f (fun _ => (Fin.mk 0 hn : Fin n))
  have onSlice (p : I) : labels (s p) = f p := hs.extend_apply _ _ p
  have hinj : Set.InjOn labels (Set.range s) := by
    intro x hx y hy h
    cases hx with
    | intro u hu =>
      cases hy with
      | intro v hv =>
        subst x
        subst y
        rw [onSlice, onSlice] at h
        exact congrArg s (hf h)
  have hmaps : Set.MapsTo labels (Set.range s) (univ : Finset (Fin n)) :=
    fun _ _ => mem_univ _
  have extension := hmaps.exists_equiv_extend_of_card_eq (by simpa using hcard) hinj
  let eu : Equiv (univ : Finset (Fin n)) (Fin n) :=
    Equiv.mk Subtype.val (fun i => Subtype.mk i (mem_univ _))
      (fun _ => Subtype.ext rfl) (fun _ => rfl)
  exact Exists.intro (extension.choose.trans eu) fun p =>
    (extension.choose_spec (s p) (Exists.intro p rfl)).trans (onSlice p)

private def groups {n l a : Nat} (f : Prod (Fin l) (Fin a) -> Fin n)
    (hf : Function.Injective f) (ha : 0 < a) : Switch.Weighing.Groups n l where
  sets i := univ.image (fun x => f (i, x))
  size := a
  pos := ha
  card i := by
    rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd (hf e))]
    simp
  uniq := by
    intro i j _ hx hy
    have x := mem_image.mp hx
    have y := mem_image.mp hy
    exact congrArg Prod.fst (hf (x.choose_spec.2.trans y.choose_spec.2.symm))

private theorem mem_groups {n l a : Nat} {f : Prod (Fin l) (Fin a) -> Fin n}
    {hf : Function.Injective f} {ha : 0 < a} {i : Fin l} {r : Fin n} :
    Membership.mem ((groups f hf ha).sets i) r <-> exists x, f (i, x) = r := by
  simp [groups]

private def realMatrix {n : Nat} (H : Switch.Mat n) : Mat n :=
  Matrix.of fun i j => (H i j : Real)

private theorem realMatrix_hadamard {n : Nat} (hn : 0 < n) {H : Switch.Mat n}
    (hH : H.IsHadamard) : (realMatrix H).IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j => ?_) ?_ ?_
  . rcases Switch.signs hH i j with h | h <;>
      simp [realMatrix, h, Unitary.mem_iff]
  . ext i j
    have h := Switch.dot_univ hH i j
    simp only [Switch.dot] at h
    simp only [realMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_trivial, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, smul_eq_mul]
    by_cases hij : i = j
    . simp only [hij, ite_true] at h
      simp only [hij, ite_true, mul_one]
      exact_mod_cast h
    . simp only [hij, ite_false] at h
      simp only [hij, ite_false, mul_zero]
      exact_mod_cast h
  . apply IsRegular.of_ne_zero
    simpa only [Fintype.card_fin, Nat.cast_ne_zero] using hn.ne'

private theorem mem_cells_delta {n : Nat} (H Y : Mat n) (r c : Fin n) :
    Membership.mem (cells (delta H Y)) (r, c) <-> Ne (H r c) (Y r c) := by
  simp [cells, delta, div_eq_zero_iff, sub_eq_zero]

/-- Any Hadamard matrix of order `a` with a specified all-positive column
gives a trade on the prescribed `2 ^ L` disjoint blocks of size `a` by `2 ^ B`. -/
theorem block_trade_of_hadamard {n : Nat} (L a B : Nat) (ha : 0 < a)
    (hn : n = 2 ^ L * a * 2 ^ B) (U : Switch.Mat a) (hU : U.IsHadamard)
    (j0 : Fin a) (hcol : forall x, U x j0 = 1)
    (f : Prod (Fin (2 ^ L)) (Fin a) -> Fin n)
    (g : Prod (Fin (2 ^ L)) (Fin (2 ^ B)) -> Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    exists H Y : Mat n, H.IsHadamard /\ Y.IsHadamard /\ (cells (delta H Y)).card = n /\
      forall r c, Membership.mem (cells (delta H Y)) (r, c) <->
        exists i x y, f (i, x) = r /\ g (i, y) = c := by
  classical
  have hpos : 0 < n := by rw [hn]; positivity
  let K := (NearMiss.exists_skew_pow L).choose
  have hK := (NearMiss.exists_skew_pow L).choose_spec
  let V := (normalized_walsh B).choose
  have hV := (normalized_walsh B).choose_spec
  let rowSlice (p : Prod (Fin (2 ^ L)) (Fin a)) := (p, zeroIndex B)
  let colSlice (p : Prod (Fin (2 ^ L)) (Fin (2 ^ B))) := ((p.1, j0), p.2)
  have hr : Function.Injective rowSlice := fun _ _ h => congrArg Prod.fst h
  have hc : Function.Injective colSlice := by
    intro p q h
    have hfst := congrArg (fun r => r.1.1) h
    have hsnd := congrArg Prod.snd h
    exact Prod.ext hfst hsnd
  have hcard : Fintype.card (Prod (Prod (Fin (2 ^ L)) (Fin a)) (Fin (2 ^ B))) = n := by
    simpa using hn.symm
  have rowLabels := extend_labels rowSlice hr f hf hpos hcard
  have colLabels := extend_labels colSlice hc g hg hpos hcard
  let er := rowLabels.choose
  let ec := colLabels.choose
  let H : Switch.Mat n := Matrix.reindex er ec (kronecker (kronecker K U) V)
  have hK' := skew_hadamard hK
  have hH : H.IsHadamard := ((hK'.kronecker hU).kronecker hV.1).reindex er ec
  let R := groups f hf ha
  let C := groups g hg (by positivity)
  have compressed : Switch.RealBlocks.Compression H R C (fun _ => 1) (fun _ => 1) K := by
    refine Switch.RealBlocks.Compression.mk
      (Switch.RealBlocks.Factors.mk (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) ?_)
      hn hK' ?_
    . intro i j r c hir hjc
      cases mem_groups.mp hir
      rename_i x hx
      cases mem_groups.mp hjc
      rename_i y hy
      rw [<- hx, <- hy]
      have hf' : er.symm (f (i, x)) = rowSlice (i, x) := by
        rw [<- rowLabels.choose_spec (i, x), Equiv.symm_apply_apply]
      have hg' : ec.symm (g (j, y)) = colSlice (j, y) := by
        rw [<- colLabels.choose_spec (j, y), Equiv.symm_apply_apply]
      change K (er.symm (f (i, x))).1.1 (ec.symm (g (j, y))).1.1 *
        U (er.symm (f (i, x))).1.2 (ec.symm (g (j, y))).1.2 *
        V (er.symm (f (i, x))).2 (ec.symm (g (j, y))).2 = 1 * 1 * K i j
      rw [hf', hg']
      change K i j * U x j0 * V (zeroIndex B) y = 1 * 1 * K i j
      have hv : V (zeroIndex B) y = 1 := hV.2.2 y
      simp only [hcol x, hv, mul_one, one_mul]
    . simpa [two_smul] using hK.2
  let Y := Switch.RealBlocks.negate H R C
  have hY : Y.IsHadamard := (compressed.converse hpos hH).1
  have support (r c : Fin n) :
      Membership.mem (cells (delta (realMatrix H) (realMatrix Y))) (r, c) <->
        exists i x y, f (i, x) = r /\ g (i, y) = c := by
    rw [mem_cells_delta]
    change Ne (H r c : Real) (Y r c : Real) <-> _
    have changed : Ne (H r c : Real) (Y r c : Real) <-> Ne (H r c) (Y r c) :=
      not_congr Int.cast_inj
    rw [changed, Switch.RealBlocks.mask_iff (Switch.signs hH) (Y := Y) rfl]
    simp only [Switch.Weighing.At, R, C, mem_groups, exists_and_left, exists_and_right]
  refine Exists.intro (realMatrix H) (Exists.intro (realMatrix Y)
    (And.intro (realMatrix_hadamard hpos hH) (And.intro (realMatrix_hadamard hpos hY)
      (And.intro ?_ support))))
  let label (p : Prod (Fin (2 ^ L)) (Prod (Fin a) (Fin (2 ^ B)))) : Cell n :=
    (f (p.1, p.2.1), g (p.1, p.2.2))
  have hinj : Function.Injective label := by
    intro u v h
    have hrow := hf (congrArg Prod.fst h)
    have hcol := hg (congrArg Prod.snd h)
    have hi := congrArg Prod.fst hrow
    have hx := congrArg Prod.snd hrow
    have hy := congrArg Prod.snd hcol
    exact Prod.ext hi (Prod.ext hx hy)
  have hmask : cells (delta (realMatrix H) (realMatrix Y)) = univ.image label := by
    apply Finset.ext
    intro p
    change Membership.mem (cells (delta (realMatrix H) (realMatrix Y))) (p.1, p.2) <->
      Membership.mem (univ.image label) p
    rw [support, mem_image]
    constructor
    . intro h
      let x := h.choose_spec
      let y := x.choose_spec
      exact Exists.intro (h.choose, x.choose, y.choose)
        (And.intro (mem_univ _) (Prod.ext y.choose_spec.1 y.choose_spec.2))
    . intro h
      exact Exists.intro h.choose.1 (Exists.intro h.choose.2.1 (Exists.intro h.choose.2.2
        (And.intro (congrArg Prod.fst h.choose_spec.2) (congrArg Prod.snd h.choose_spec.2))))
  rw [hmask, card_image_of_injective _ hinj]
  simpa [Nat.mul_assoc] using hn.symm

/-- For powers of two `l`, `a` and `b` with `l * a * b = n`, any `l`
matched, disjoint `a` by `b` blocks are exactly the changed cells of two
labelled Hadamard matrices. Exponent zero is allowed in every factor. -/
theorem block_trade {n : Nat} (L A B : Nat) (hn : n = 2 ^ L * 2 ^ A * 2 ^ B)
    (f : Prod (Fin (2 ^ L)) (Fin (2 ^ A)) -> Fin n)
    (g : Prod (Fin (2 ^ L)) (Fin (2 ^ B)) -> Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    exists H Y : Mat n, H.IsHadamard /\ Y.IsHadamard /\ (cells (delta H Y)).card = n /\
      forall r c, Membership.mem (cells (delta H Y)) (r, c) <->
        exists i x y, f (i, x) = r /\ g (i, y) = c := by
  cases normalized_walsh A with
  | intro U hU =>
    exact block_trade_of_hadamard L (2 ^ A) B (by positivity) hn U hU.1
      (zeroIndex A) hU.2.1 f g hf hg

/-- A mask containing a prescribed block packing admits a trade of size `n`. -/
theorem packed_not_minSafe {n : Nat} {M : Mask n} (h : Packed M) : Not (MinSafe M) := by
  intro safe
  unfold Packed at h
  cases h
  rename_i l h
  cases h
  rename_i a h
  cases h
  rename_i b pack
  cases pack.1
  rename_i L hl
  cases pack.2.1
  rename_i A ha
  cases pack.2.2.1
  rename_i B hb
  have hn := pack.2.2.2.1
  have cert := pack.2.2.2.2
  rw [hl, ha, hb] at hn cert
  let f := cert.choose
  let g := cert.choose_spec.choose
  have props := cert.choose_spec.choose_spec
  have trade := block_trade L A B hn.symm f g props.1 props.2.1
  let H := trade.choose
  let Y := trade.choose_spec.choose
  have witness := trade.choose_spec.choose_spec
  have incl : cells (delta H Y) <= M := by
    intro p hp
    have matched := (witness.2.2.2 p.1 p.2).mp hp
    cases matched
    rename_i i matched
    cases matched
    rename_i x matched
    cases matched
    rename_i y matched
    have hp' : (f (i, x), g (i, y)) = p := Prod.ext matched.1 matched.2
    rw [<- hp']
    exact props.2.2 i x y
  have eq : H = Y := safe H Y witness.1 witness.2.1 witness.2.2.1 incl
  have hpos : 0 < n := by rw [<- hn]; positivity
  have hcard : (cells (delta H Y)).card = n := witness.2.2.1
  rw [eq] at hcard
  have hzero : n = 0 := by simpa [delta, cells] using hcard.symm
  exact hpos.ne' hzero

end
end Masks
