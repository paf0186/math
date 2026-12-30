import Teravainen.Cubes
import WithBV.FM.Model6

/-! Residue counts in the integer region of arXiv:2610.03707v2, Lemma 6.2. -/

open Finset Review.Lemma1
noncomputable section
namespace Teravainen.Sieve

abbrev Res (k d : Nat) := Fin (k + 1) -> ZMod d
abbrev region (k : Nat) (x : Int) (N : Nat) := cubes k (Ioc x (x + N))

variable {k d : Nat} {x : Int} {N : Nat}

def red (d : Nat) (y : Cube k) : Res k d :=
  Fin.cons (y.1 : ZMod d) (fun i => (y.2 i : ZMod d))

def top (y : Cube k) : Int :=
  vtx y.1 y.2 (fun i => decide (0 <= y.2 i))

lemma le_top (y : Cube k) (v : Vertex k) : vtx y.1 y.2 v <= top y := by
  unfold top vtx
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

lemma top_le {y : Cube k} (hy : y IN region k x N) : top y <= x + N :=
  (mem_Ioc.mp (mem_cubes.mp hy _)).2

lemma step_mem {y : Cube k} (hy : y IN region k x N) (i : Fin k) :
    y.2 i IN Ioc (-(N : Int)) (N : Int) := by
  have a := mem_Ioc.mp (mem_cubes.mp hy (fun _ => false))
  have b := mem_Ioc.mp (mem_cubes.mp hy (Pi.single i true))
  rw [vtx_zero] at a
  rw [vtx_single] at b
  rw [mem_Ioc]
  omega

/-- Given the steps, the largest vertex determines the base point. -/
lemma boundary (k : Nat) (x : Int) (N D : Nat) :
    ((region k x N).filter fun y => x + N - D < top y).card <= D * (2*N)^k := by
  let box := SProd.sprod (Ioc (x + N - D) (x + N))
    (Fintype.piFinset (fun _ : Fin k => Ioc (-(N : Int)) (N : Int)))
  have eq : box.card = D * (2*N)^k := by
    unfold box
    rw [card_product, Fintype.card_piFinset, prod_const,
      card_univ, Fintype.card_fin, Int.card_Ioc, Int.card_Ioc]
    congr 1
    next => omega
    next => congr 1; omega
  rw [<- eq]
  refine card_le_card_of_injOn (fun y => (top y, y.2)) ?_ ?_
  next =>
    intro y hy
    have h := mem_filter.mp hy
    exact mem_product.mpr (And.intro (mem_Ioc.mpr (And.intro h.2 (top_le h.1)))
      (Fintype.mem_piFinset.mpr (step_mem (y := y) h.1)))
  next =>
    intro y _ z _ he
    have h := Prod.mk.inj he
    refine Prod.ext ?_ h.2
    have ht := h.1
    unfold top vtx at ht
    rw [h.2] at ht
    exact add_right_cancel ht

def liftRes (a : Res k d) : Cube k :=
  ((a 0).val, fun i => (a i.succ).val)

lemma red_shift [NeZero d] (y : Cube k) (a : Res k d) :
    red d (y + liftRes a) = red d y + a := by
  funext i
  cases i using Fin.cases <;> simp [red, liftRes]

lemma shift_mem [NeZero d] {y : Cube k} (hy : y IN region k x N)
    (ht : top y <= x + N - ((k + 1) * d : Nat)) (a : Res k d) :
    y + liftRes a IN region k x N := by
  apply mem_cubes.mpr
  intro v
  have h := mem_Ioc.mp (mem_cubes.mp hy v)
  have bound : 0 <= vtx (liftRes a).1 (liftRes a).2 v /\
      vtx (liftRes a).1 (liftRes a).2 v <= ((k + 1) * d : Nat) := by
    unfold liftRes vtx
    dsimp only
    constructor
    next => apply add_nonneg (by positivity); exact sum_nonneg fun i _ => by split <;> positivity
    next =>
      have hs := sum_le_sum (s := (univ : Finset (Fin k)))
        (f := fun i => if v i then ((a i.succ).val : Int) else 0)
        (g := fun _ => (d : Int)) fun i _ => by
          have := (a i.succ).val_lt
          split <;> omega
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have := (a 0).val_lt
      push_cast
      rw [add_mul, one_mul]
      omega
  have e : vtx (y + liftRes a).1 (y + liftRes a).2 v =
      vtx y.1 y.2 v + vtx (liftRes a).1 (liftRes a).2 v := by
    simp only [vtx, Prod.fst_add, Prod.snd_add, Pi.add_apply, ite_add_zero, sum_add_distrib]
    abel
  rw [mem_Ioc, e]
  have := le_top y v
  omega

def fiber (x : Int) (N : Nat) (a : Res k d) :=
  (region k x N).filter fun y => red d y = a

lemma compare [NeZero d] (x : Int) (N : Nat) (a b : Res k d) :
    (fiber x N a).card <= (fiber x N b).card + (k + 1) * d * (2*N)^k := by
  let ok := fun y : Cube k => top y <= x + N - ((k + 1) * d : Nat)
  rw [<- card_filter_add_card_filter_not (s := fiber x N a) ok]
  refine Nat.add_le_add (card_le_card_of_injOn (fun y => y + liftRes (b - a)) ?_ ?_) ?_
  next =>
    intro y hy
    have h := mem_filter.mp hy
    have h' := mem_filter.mp h.1
    exact mem_filter.mpr (And.intro (shift_mem h'.1 h.2 _) (by rw [red_shift, h'.2]; abel))
  next => exact fun _ _ _ _ he => add_right_cancel he
  next =>
    refine (card_le_card ?_).trans (boundary k x N ((k + 1) * d))
    intro y hy
    have h := mem_filter.mp hy
    exact mem_filter.mpr (And.intro (mem_filter.mp h.1).1 (lt_of_not_ge h.2))

lemma res_card [NeZero d] :
    ((univ : Finset (Res k d)).card : Real) = (d : Real) ^ (k + 1) := by
  simp [Res, ZMod.card]

lemma sum_fiber (x : Int) (N : Nat) (A : Finset (Res k d)) :
    (A.sum fun a => ((fiber x N a).card : Real)) =
    ((region k x N).filter fun y => red d y IN A).card := by
  have eq := card_eq_sum_card_fiberwise (f := red d)
    (s := (region k x N).filter fun y => red d y IN A) (t := A)
    (fun _ hy => (mem_filter.mp hy).2)
  rw [eq, Nat.cast_sum]
  refine sum_congr rfl fun a ha => ?_
  congr 2
  ext y
  simp only [fiber, mem_filter]
  exact Iff.intro (fun h => And.intro (And.intro h.1 (by rw [h.2]; exact ha)) h.2)
    (fun h => And.intro h.1.1 h.2)

def edge (k N : Nat) : Real := ((k : Real) + 1) * (2 * N : Real) ^ k

lemma edge_nonneg (k N : Nat) : 0 <= edge k N := by unfold edge; positivity

lemma fiber_est [NeZero d] (x : Int) (N : Nat) (a : Res k d) :
    |((fiber x N a).card : Real) - (region k x N).card / (d : Real)^(k+1)| <=
      d * edge k N := by
  have hd : 0 < (d : Real) := by exact_mod_cast NeZero.pos d
  let f := fun b : Res k d => ((fiber x N b).card : Real)
  have aux (b c : Res k d) : f b <= f c + d * edge k N := by
    have h : ((fiber x N b).card : Real) <= ((fiber x N c).card + (k+1)*d*(2*N)^k : Nat) :=
      Nat.cast_le.mpr (compare x N b c)
    push_cast at h
    unfold f edge
    linarith
  have h (b : Res k d) : |f a - f b| <= d * edge k N := by
    rw [abs_le]
    constructor <;> linarith [aux a b, aux b a]
  have hsum := (abs_sum_le_sum_abs (fun b => f a - f b) univ).trans
    (sum_le_sum fun b _ => h b)
  have eq : univ.sum f = ((region k x N).card : Real) := by
    simpa only [mem_univ, filter_true] using sum_fiber x N (univ : Finset (Res k d))
  rw [sum_sub_distrib, eq, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    res_card] at hsum
  apply le_of_mul_le_mul_left _ (show 0 < (d : Real)^(k+1) by positivity)
  rw [<- abs_of_pos (show 0 < (d : Real)^(k+1) by positivity), <- abs_mul,
    abs_of_pos (show 0 < (d : Real)^(k+1) by positivity), mul_sub,
    show (d : Real)^(k+1) * ((region k x N).card / (d : Real)^(k+1)) =
      (region k x N).card by field_simp]
  exact hsum

theorem region_est [NeZero d] (x : Int) (N : Nat) (A : Finset (Res k d)) :
    |(((region k x N).filter fun y => red d y IN A).card : Real) -
      (region k x N).card * (A.card / (d : Real)^(k+1))| <=
        (d : Real)^(k+2) * edge k N := by
  rw [<- sum_fiber, show ((region k x N).card : Real) * (A.card / (d : Real)^(k+1)) =
    A.sum (fun _ => (region k x N).card / (d : Real)^(k+1)) by
      rw [sum_const, nsmul_eq_mul]; ring, <- sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => fiber_est x N a).trans ?_)
  rw [sum_const, nsmul_eq_mul, pow_succ (d : Real) (k+1), mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (edge_nonneg _ _))
  rw [<- res_card]
  exact Nat.cast_le.mpr (card_le_univ A)

end Teravainen.Sieve
