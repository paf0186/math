import TeravainenBridge.Products

/-! Remove empty factors and the convolution identity at 1 from (6.27)
of arXiv:2610.03707v2. -/

open Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity

def source (Z : Nat) : Atom -> AF
  | .one => ArithmeticFunction.zeta
  | .mu => mu Z
  | .log => ArithmeticFunction.log

def lo (t : Nat) : Real := 2 ^ (t - 1)
def hi (Z : Nat) (a : Atom) (t : Nat) : Real :=
  if a = Atom.mu then min (2 * lo t) (Z : Real) else 2 * lo t

theorem block_eq (Z : Nat) (a : Atom) (t : Nat) (ht : 0 < t) :
    asArith (dyad (source Z a) t) = block a (lo t) (hi Z a t) := by
  cases t with
  | zero => omega
  | succ t =>
    funext n
    have hx : 2^t < n <-> (2:Real)^t < n := by norm_cast
    have hy : n <= 2^(t+1) <-> (n:Real) <= 2 * 2^t := by
      rw [pow_succ, mul_comm]
      norm_cast
    have hz : n <= Z <-> (n:Real) <= Z := by norm_cast
    unfold asArith
    simp only [dyad_succ, hx, hy]
    by_cases hn : n = 0
    next =>
      subst n
      have hp : 0 <= (2:Real)^t := by positivity
      simp [block, lo, not_lt.mpr hp]
    cases a with
    | one =>
      simp [block, hi, lo, source, ArithmeticFunction.zeta_apply_ne hn, apply_ite]
    | log =>
      by_cases h : (2:Real)^t < n /\ (n:Real) <= 2 * 2^t <;>
        simp [block, hi, lo, source, h]
    | mu =>
      by_cases h : (2:Real)^t < n <;> by_cases h' : (n:Real) <= 2 * 2^t <;>
        by_cases h'' : n <= Z <;> simp [block, hi, lo, source, mu, le_min_iff, <- hz, h, h', h'']

theorem drop_single {Z : Nat} (a : Atom) (hz : 1 <= Z)
    (hf : Ne (dyad (source Z a) 0) 0) : dyad (source Z a) 0 = 1 := by
  cases a with
  | log =>
    exfalso
    apply hf
    ext n
    by_cases h : n = 1 <;> simp [dyad_zero, source, h]
  | one =>
    ext n
    rw [dyad_zero, ArithmeticFunction.one_apply]
    by_cases h : n = 1 <;> simp [source, h]
  | mu =>
    ext n
    rw [dyad_zero, ArithmeticFunction.one_apply]
    by_cases h : n = 1
    next => simp [h, source, mu, hz]
    next => simp [h]

theorem hi_gt {Z t : Nat} (a : Atom) (ht : 0 < t)
    (hf : Ne (dyad (source Z a) t) 0) : lo t < hi Z a t := by
  by_contra! h
  apply hf
  ext n
  have he := congrFun (block_eq Z a t ht) n
  have hn : Not (lo t < (n:Real) /\ (n:Real) <= hi Z a t) :=
    fun hn => hn.1.not_ge (hn.2.trans h)
  simpa [asArith, block, hn] using he

variable {X : Real}

theorem raw_blocks {D : Type} [DecidableEq D] [Fintype D] (a : D -> Atom) (t : D -> Nat)
    (hd : Fintype.card D <= 20) (hl : forall i j, a i = Atom.log -> a j = Atom.log -> i = j)
    (hx : 1 < X) (hf : Ne (univ.prod fun i => dyad (source (root X) (a i)) (t i)) 0) :
    exists m, exists b : Blocks X m,
      univ.prod b.f = univ.prod fun i => dyad (source (root X) (a i)) (t i) := by
  let f := fun i => dyad (source (root X) (a i)) (t i)
  have hn (i : D) : Ne (f i) 0 :=
    fun h => hf (Finset.prod_eq_zero (mem_univ i) h)
  have hp : 0 < 3*X := by linarith
  have hz : 1 <= root X := Nat.le_floor (by
    push_cast
    exact Real.one_le_rpow (by linarith) (by norm_num))
  let S := univ.filter fun i => 0 < t i
  let e := S.equivFin.symm
  let w := fun j => (e j).val
  have ht (j : Fin S.card) : 0 < t (w j) := (mem_filter.mp (e j).property).2
  have len (j : Fin S.card) :
      1 <= lo (t (w j)) /\ lo (t (w j)) < hi (root X) (a (w j)) (t (w j)) /\
      hi (root X) (a (w j)) (t (w j)) <= 2 * lo (t (w j)) := by
    refine And.intro ?_ (And.intro (hi_gt _ (ht j) (hn _)) ?_)
    next =>
      unfold lo
      exact_mod_cast (show (1:Nat) <= 2 ^ (t (w j) - 1) from Nat.one_le_pow _ _ (by decide))
    unfold hi
    split
    next => exact min_le_left _ _
    next => exact le_rfl
  have hmu (j : Fin S.card) (ha : a (w j) = Atom.mu) :
      lo (t (w j)) <= (3*X) ^ (1/10 : Real) := by
    have hh := (len j).2.1
    simp only [hi, ha, ite_true] at hh
    exact (hh.le.trans (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hg : (univ.filter fun j => a (w j) = Atom.log).card <= 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    exact e.injective (Subtype.ext (hl _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2))
  let b : Blocks X S.card := {
    count := (card_le_univ S).trans hd
    a := fun j => a (w j)
    L := fun j => lo (t (w j))
    U := fun j => hi (root X) (a (w j)) (t (w j))
    f := fun j => f (w j)
    lengths := len
    mu := hmu
    log := hg
    value := fun j => block_eq _ _ _ (ht j)
  }
  refine Exists.intro S.card (Exists.intro b ?_)
  calc
    univ.prod b.f = univ.prod (fun i : S => f i.val) := Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = S.prod f := Finset.prod_coe_sort S f
    _ = univ.prod f := by
      refine prod_subset (subset_univ S) ?_
      intro i _ hi
      have ht' : t i = 0 := by
        by_contra! hc
        exact hi (mem_filter.mpr (And.intro (mem_univ _) (Nat.pos_of_ne_zero hc)))
      have he := hn i
      unfold f at he
      rw [ht'] at he
      rw [ht']
      exact drop_single _ hz he

end Teravainen.Identity
