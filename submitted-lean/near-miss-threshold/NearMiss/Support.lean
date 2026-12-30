module

public import NearMiss.Singleton
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! Integer proof of Henriksson v1, Lemma 3.1, and the equality case
needed to rule out a descent step from a homogeneous defect. -/
@[expose] public section
namespace NearMiss.Cutoff

open Finset
variable {n : Nat} {X : Mat n}

def neighbors (X : Mat n) (i : Fin n) := univ.filter fun j => Ne (defect X i j) 0
def active (X : Mat n) := univ.filter fun i => (neighbors X i).Nonempty
def cost (X : Mat n) (i : Fin n) := univ.sum fun j => defect X i j ^ 2

theorem active_of_ne {i j : Fin n} (h : Ne (defect X i j) 0) :
    Membership.mem (active X) i :=
  mem_filter.mpr (And.intro (mem_univ i) (Exists.intro j
    (mem_filter.mpr (And.intro (mem_univ j) h))))

private abbrev J (X : Mat n) := {j : Fin n // Membership.mem (compl (active X.transpose)) j}

private def cols (X : Mat n) : Matrix (Fin n) (J X) Int :=
  Matrix.of fun i j => X i j.val

private theorem inactive (j : J X) (k : Fin n) : defect X.transpose j.val k = 0 := by
  by_contra h
  exact (mem_compl.mp j.property) (active_of_ne h)

private theorem orth_cols (X : Mat n) : (cols X).transpose * cols X =
    HSMul.hSMul (n:Int) (1 : Matrix (J X) (J X) Int) := by
  ext i j
  have h := inactive i j.val
  rw [defect_eq,sub_eq_zero] at h
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  change rowDot X.transpose i.val j.val = _
  rw [h]
  by_cases hh : i = j
  case pos => simp [hh]
  case neg =>
    have hn : Ne i.val j.val := fun h => hh (Subtype.ext h)
    simp [hh,hn]

private theorem defect_cols (X : Mat n) : defect X * cols X = 0 := by
  ext i j
  change (defect X * X) i j.val = 0
  rw [intertwine,Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  rw [defect_comm X.transpose k j.val,inactive j,mul_zero]

private def W (X : Mat n) := HSMul.hSMul (n:Int) (1 : Mat n) - cols X * (cols X).transpose

private theorem diag_W (hx : IsSign X) (i : Fin n) :
    W X i i = ((active X.transpose).card : Int) := by
  have h (j : J X) : cols X i j * cols X i j = 1 := by
    rcases hx i j.val with he|he <;> simp [cols,he]
  have hc : Fintype.card (J X) + (active X.transpose).card = n := by
    change Fintype.card (compl (active X.transpose) : Finset (Fin n)) + _ = _
    rw [Fintype.card_coe,add_comm,card_add_card_compl,Fintype.card_fin]
  simp only [W,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
    Matrix.mul_apply,Matrix.transpose_apply,h,sum_const,nsmul_eq_mul,card_univ,mul_one]
  omega

private theorem sq_W (X : Mat n) :
    W X * (W X).transpose = HSMul.hSMul (n:Int) (W X) := by
  have h : cols X * (cols X).transpose * (cols X * (cols X).transpose) =
      HSMul.hSMul (n:Int) (cols X * (cols X).transpose) := by
    rw [<- Matrix.mul_assoc,Matrix.mul_assoc (cols X) (cols X).transpose,orth_cols,
      Matrix.mul_smul, Matrix.mul_one,Matrix.smul_mul]
  unfold W
  rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_smul, Matrix.mul_one,h,sub_self,sub_zero]

private theorem abs_W (hx : IsSign X) (i j : Fin n) :
    |W X i j| <= ((active X.transpose).card : Int) := by
  have h (a b : Fin n) : (univ.sum fun k => W X a k * W X b k) = (n:Int)*W X a b := by
    change (W X * (W X).transpose) a b = _
    rw [sq_W,Matrix.smul_apply,smul_eq_mul]
  have g : 2 * (n:Int) * |W X i j| <=
      (n:Int)*W X i i + (n:Int)*W X j j := by
    rw [mul_assoc,show (n:Int)*|W X i j| = |(n:Int)*W X i j| by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg n)], <- h, <- h, <- h]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
      (by decide : (0:Int) <= 2)).trans
    rw [mul_sum,<- sum_add_distrib]
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    nlinarith [sq_nonneg (|W X i k| - |W X j k|),sq_abs (W X i k),sq_abs (W X j k)]
  rw [diag_W hx,diag_W hx] at g
  have hn : 0 < (n:Int) := by have := i.isLt; omega
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:Int) from by omega)
  linarith

private theorem abs_entry (hx : IsSign X) (i j : Fin n) :
    (n:Int)*|defect X i j| <=
    ((active X.transpose).card : Int) * univ.sum (fun k => |defect X i k|) := by
  have h : defect X * W X = HSMul.hSMul (n:Int) (defect X) := by
    unfold W
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,<- Matrix.mul_assoc,
      defect_cols,Matrix.zero_mul,sub_zero]
  have e : (n:Int)*defect X i j = (univ.sum fun k => defect X i k * W X k j) := by
    rw [<- smul_eq_mul]
    change (HSMul.hSMul (n:Int) (defect X)) i j = (defect X * W X) i j
    rw [h]
  rw [<- abs_of_nonneg (Int.natCast_nonneg n), <- abs_mul,e,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_W hx k j) (abs_nonneg _)

theorem degree_bound (hx : IsSign X) {i : Fin n} (hi : Membership.mem (active X) i) :
    (n:Int) <= ((neighbors X i).card : Int) * ((active X.transpose).card : Int) := by
  let f (j : Fin n) := |defect X i j|
  have hsum : (neighbors X i).sum f = univ.sum f :=
    sum_subset (subset_univ _) fun j hj h => by
      have hz : defect X i j = 0 := by
        by_contra he
        exact h (mem_filter.mpr (And.intro hj he))
      simp [hz]
  have hp : 0 < univ.sum f := by
    cases (mem_filter.mp hi).2 with
    | intro j hj =>
      exact lt_of_lt_of_le (abs_pos.mpr (mem_filter.mp hj).2)
        (single_le_sum (f := f) (fun _ _ => abs_nonneg _) (mem_univ j))
  have b : ((neighbors X i).sum fun j => (n:Int)*f j) <=
      (neighbors X i).sum (fun _ => ((active X.transpose).card : Int) * univ.sum f) :=
    sum_le_sum fun j _ => abs_entry hx i j
  rw [<- mul_sum,hsum,sum_const,nsmul_eq_mul,<- mul_assoc] at b
  exact le_of_mul_le_mul_right b hp

private theorem total_active (hx : IsSign X) : (active X).sum (cost X) = E X := by
  rw [E_defect hx]
  apply sum_subset (subset_univ _)
  intro i _ h
  apply sum_eq_zero
  intro j _
  have he : defect X i j = 0 := by
    by_contra hn
    exact h (active_of_ne hn)
  simp [he]

private theorem price (hx : IsSign X) (hr : homogeneous X) {i : Fin n}
    (hi : Membership.mem (active X) i) :
    16*(n:Int) <= ((active X.transpose).card:Int) * cost X i := by
  have h : ((neighbors X i).sum fun _ => (16:Int)) <=
      (neighbors X i).sum fun j => defect X i j ^ 2 := by
    apply sum_le_sum
    intro j hj
    have hn := (mem_filter.mp hj).2
    have hd := hr i j
    have h4 : 4 <= |defect X i j| := by
      have := abs_le.mp (le_refl |defect X i j|)
      omega
    linarith [four_abs hd]
  have h' : ((neighbors X i).sum fun j => defect X i j ^ 2) <= cost X i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _
  rw [sum_const,nsmul_eq_mul] at h
  have b := mul_le_mul_of_nonneg_left (h.trans h')
    (Int.natCast_nonneg (active X.transpose).card)
  linarith [degree_bound hx hi]

private theorem total_bound (hx : IsSign X) (hr : homogeneous X) :
    ((active X).card:Int) * (16*(n:Int)) <= ((active X.transpose).card:Int) * E X := by
  have h := sum_le_sum (s := active X) (fun i hi => price hx hr hi)
  rw [sum_const,nsmul_eq_mul,<- mul_sum,total_active hx] at h
  exact h

private theorem balanced (hx : IsSign X) (hr : homogeneous X) (hc : homogeneous X.transpose)
    (hn : 0 < (n:Int)) (he : E X <= 16*(n:Int)) :
    And ((active X).card = (active X.transpose).card)
      (((active X).card:Int) * (16*(n:Int)) = ((active X.transpose).card:Int) * E X) := by
  have h := total_bound hx hr
  have t := total_bound hx.transpose hc
  rw [Matrix.transpose_transpose,E_transpose hx] at t
  have eq : (active X).card = (active X.transpose).card := by
    have hp : 0 < 16*(n:Int) := by omega
    have u := le_of_mul_le_mul_right (h.trans
      (mul_le_mul_of_nonneg_left he (Int.natCast_nonneg _))) hp
    have v := le_of_mul_le_mul_right (t.trans
      (mul_le_mul_of_nonneg_left he (Int.natCast_nonneg _))) hp
    omega
  exact And.intro eq (le_antisymm h (by
    rw [eq]
    exact mul_le_mul_of_nonneg_left he (Int.natCast_nonneg _)))

theorem homogeneous_gap : HomogeneousGap := by
  intro m Y _ hy hr hc hp
  by_contra h
  have he : E Y <= 16*(m:Int) := le_of_not_ge h
  have ht := (balanced hy hr hc (by omega) he).2
  have hb := (balanced hy hr hc (by omega) he).1
  rw [<- hb] at ht
  have ha : 0 < (active Y).card := by
    by_contra h0
    have hh := total_active hy
    rw [card_eq_zero.mp (show (active Y).card = 0 by omega),sum_empty] at hh
    omega
  have h' := le_of_mul_le_mul_left (le_of_eq ht) (show 0 < ((active Y).card:Int) by omega)
  exact h h'

/-- If the nonzero entries of row `i` of the defect are three entries equal
to 4 or -4, then every entry in row `i` of `defect X * X` is a sum of three
terms equal to 4 or -4, so it is not zero. This matrix equals
`X * defect X.transpose`, so every column of the column defect is nonzero. -/
private theorem odd_row_active (hx : IsSign X) {i : Fin n}
    (h3 : (neighbors X i).card = 3)
    (h4 : forall k, Membership.mem (neighbors X i) k ->
      Or (defect X i k = 4) (defect X i k = -4)) :
    active X.transpose = univ := by
  apply eq_univ_of_forall
  intro c
  by_contra hc
  have hz : (defect X * X) i c = 0 := by
    rw [intertwine, Matrix.mul_apply]
    apply sum_eq_zero
    intro l _
    have hl : defect X.transpose l c = 0 := by
      rw [defect_comm]
      by_contra hne
      exact hc (active_of_ne hne)
    rw [hl, mul_zero]
  have hs : (defect X * X) i c = (neighbors X i).sum fun k => defect X i k * X k c := by
    rw [Matrix.mul_apply]
    symm
    apply sum_subset (subset_univ _)
    intro k _ hk
    have hk0 : defect X i k = 0 := by
      by_contra hne
      exact hk (mem_filter.mpr (And.intro (mem_univ k) hne))
    rw [hk0, zero_mul]
  have h0 : ((neighbors X i).sum fun k => defect X i k * X k c) = 0 := hs.symm.trans hz
  have hd : Dvd.dvd (8:Int) ((neighbors X i).sum fun k => defect X i k * X k c - 4) := by
    apply dvd_sum
    intro k hk
    rcases h4 k hk with h | h <;> rcases hx k c with g | g <;> rw [h, g] <;> omega
  rw [sum_sub_distrib, h0, sum_const, h3, nsmul_eq_mul] at hd
  norm_num at hd

/-- A homogeneous defect with error at most 16n admits no strict single flip
when n is at least 12. For n at least 16 the degree bound alone gives this.
At n = 12 the equality case forces four active rows of degree three, and the
odd degree makes every column active, which is impossible. -/
theorem homogeneous_stall (hx : IsSign X) (hr : homogeneous X) (hc : homogeneous X.transpose)
    (hn : 12 <= n) (he : E X <= 16*(n:Int)) (i j : Fin n) : E X <= E (flip X i j) := by
  rw [mark_flip X hx]
  by_contra h
  have large : 4*(n:Int) <= cost X i := by
    have hh := score_bound_row hx hr i j
    change 4 * score X i j <= cost X i at hh
    omega
  have hi : Membership.mem (active X) i := by
    by_contra h0
    have hz : cost X i = 0 := by
      apply sum_eq_zero
      intro k _
      have he' : defect X i k = 0 := by
        by_contra hne
        exact h0 (active_of_ne hne)
      simp [he']
    omega
  have bal := balanced hx hr hc (by omega) he
  have ht : ((active X).sum fun k => ((active X.transpose).card:Int) * cost X k -
      16*(n:Int)) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul, <- mul_sum,total_active hx,bal.2,sub_self]
  have hcst := (sum_eq_zero_iff_of_nonneg
    (fun k hk => sub_nonneg.mpr (price hx hr hk))).mp ht i hi
  have ha : ((active X.transpose).card:Int) <= 4 := by
    have b := mul_le_mul_of_nonneg_left large (Int.natCast_nonneg (active X.transpose).card)
    apply le_of_mul_le_mul_right _ (show 0 < 4*(n:Int) from by omega)
    linarith
  have hs : neighbors X i <= (active X).erase i := by
    intro k hk
    have hk' := (mem_filter.mp hk).2
    apply mem_erase.mpr
    constructor
    . intro heq
      exact hk' (by rw [heq,defect_self hx])
    . apply active_of_ne (j := i)
      rwa [defect_comm]
  have hd := card_le_card hs
  rw [card_erase_of_mem hi,bal.1] at hd
  have deg := degree_bound hx hi
  -- The degree bound gives n <= 3 * 4, so n = 12, four active columns and degree three.
  have hb : (active X.transpose).card = 4 := by
    have hb4 : (active X.transpose).card <= 4 := by exact_mod_cast ha
    rcases (show Or ((active X.transpose).card <= 3) ((active X.transpose).card = 4) by omega)
      with h3 | h3
    . exfalso
      have hN : ((neighbors X i).card : Int) <= 2 := by omega
      have hB : ((active X.transpose).card : Int) <= 3 := by exact_mod_cast h3
      nlinarith [Int.natCast_nonneg (neighbors X i).card,
        Int.natCast_nonneg (active X.transpose).card]
    . exact h3
  have hN : (neighbors X i).card = 3 := by
    rw [hb] at hd deg
    push_cast at deg
    omega
  have h12 : (n:Int) = 12 := by
    rw [hb, hN] at deg
    push_cast at deg
    omega
  -- Each of the three nonzero entries in row i has square 16.
  have hcost : cost X i = 48 := by
    rw [hb] at hcst
    push_cast at hcst
    omega
  have hsub : cost X i = (neighbors X i).sum fun k => defect X i k ^ 2 := by
    symm
    apply sum_subset (subset_univ _)
    intro k _ hk
    have hk0 : defect X i k = 0 := by
      by_contra hne
      exact hk (mem_filter.mpr (And.intro (mem_univ k) hne))
    rw [hk0]
    decide
  have sq16 (k : Fin n) (hk : Membership.mem (neighbors X i) k) : 16 <= defect X i k ^ 2 := by
    have hne := (mem_filter.mp hk).2
    have hdv := hr i k
    have h4 : 4 <= |defect X i k| := by
      have := abs_le.mp (le_refl |defect X i k|)
      omega
    linarith [four_abs hdv]
  have hzero : ((neighbors X i).sum fun k => defect X i k ^ 2 - 16) = 0 := by
    rw [sum_sub_distrib, <- hsub, sum_const, hN, hcost]
    norm_num
  have heach := (sum_eq_zero_iff_of_nonneg
    (fun k hk => sub_nonneg.mpr (sq16 k hk))).mp hzero
  have hpm (k : Fin n) (hk : Membership.mem (neighbors X i) k) :
      Or (defect X i k = 4) (defect X i k = -4) := by
    have hk16 := heach k hk
    have hprod : (defect X i k - 4) * (defect X i k + 4) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with e | e
    . exact Or.inl (by linarith)
    . exact Or.inr (by linarith)
  have hall := odd_row_active hx hN hpm
  have hcard : (active X.transpose).card = n := by
    rw [hall, card_univ, Fintype.card_fin]
  omega

theorem singleton_recovery (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    {i j : Fin n} (hr : singletonSide X i) (hc : singletonSide X.transpose j)
    (he : E X < 16*(n:Int)) :
    And (E X = 8*((n:Int)-1)) (IsHadamard (flip X i j)) := by
  let Y := flip X i j
  have hy : IsSign Y := flip_sign hx i j
  have hY : flip Y i j = X := flip_flip X i j
  have a : homogeneous Y := singleton_flip hx h4 hr j
  have b : homogeneous Y.transpose := by
    rw [show Y = flip X i j from rfl,flip_transpose]
    exact singleton_flip hx.transpose h4 hc i
  have ht := mark_flip Y hy i j
  rw [hY] at ht
  have hb := homogeneous_score_bound hy a b i j
  have hd := homogeneous_dvd hy a
  have le : E Y <= 16*(n:Int) := by omega
  have hle := homogeneous_stall hy a b hn le i j
  rw [hY] at hle
  have hz : E Y = 0 := by
    have gap := homogeneous_gap Y h4 hy a b
    have := E_nonneg hy
    omega
  exact And.intro (by rw [<- hY]; exact flip_from_zero hy hz i j) ((zero_iff hy).mp hz)

end NearMiss.Cutoff
