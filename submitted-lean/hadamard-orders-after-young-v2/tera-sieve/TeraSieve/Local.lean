import TeraSieve.Brun

/-! The normalized factors in arXiv:2610.03707v2, (6.9), including p = 2. -/

open Finset Young.FM Review.Lemma1 Real
noncomputable section
namespace Teravainen.Sieve

variable {k p : Nat}

abbrev size (k : Nat) := Fintype.card (Vertex k)

def coeff (p : Nat) (v : Vertex k) : Res k p :=
  Fin.cons 1 (fun i => if v i then 1 else 0)

section
variable [Fact p.Prime]

lemma dot_axis (v : Vertex k) (i : Fin (k+1)) (c : ZMod p) :
    dot (coeff p v) (Pi.single i c) = coeff p v i * c := by
  unfold dot
  rw [sum_eq_single i]
  next => simp
  next => intro j _ hj; simp [Pi.single_eq_of_ne hj]
  next => simp

def family (k p : Nat) [Fact p.Prime] : Family p (k+1) (Vertex k) where
  A := coeff p
  B := fun _ => 0
  one := by
    intro v
    exact Exists.intro (Pi.single 0 1) (by rw [dot_axis]; simp [coeff])
  two := by
    intro v w h
    have ne : exists i, Not (v i = w i) := by
      by_contra! he
      exact h (funext he)
    cases ne with | intro i hi =>
    let u : Res k p := Pi.single i.succ 1
    let t : Res k p := Pi.single 0 1 + Pi.single i.succ (-1)
    have a (r : Vertex k) : dot (coeff p r) u = if r i then 1 else 0 := by
      unfold u; rw [dot_axis]; simp [coeff]
    have b (r : Vertex k) : dot (coeff p r) t = if r i then 0 else 1 := by
      rw [show t = Pi.single 0 1 + Pi.single i.succ (-1) from rfl, dot_add, dot_axis, dot_axis]
      cases hr : r i <;> simp [coeff, hr]
    cases hv : v i <;> cases hw : w i <;> simp [hv, hw] at hi
    next => exact Exists.intro t (Exists.intro u (by simp [a, b, hv, hw]))
    next => exact Exists.intro u (Exists.intro t (by simp [a, b, hv, hw]))

lemma zero_iff (v : Vertex k) (y : Cube k) :
    (family k p).zero v (red p y) <-> ((vtx y.1 y.2 v : Int) : ZMod p) = 0 := by
  change dot (coeff p v) (red p y) + 0 = 0 <-> _
  simp only [dot, Fin.sum_univ_succ, coeff, red, Fin.cons_zero, Fin.cons_succ,
    one_mul, add_zero, vtx, Int.cast_add, Int.cast_sum, apply_ite, Int.cast_zero,
    ite_mul, zero_mul]

end

def forbidden (T : Finset (Vertex k)) (p : Nat) : Finset (Res k p) :=
  if h : p.Prime then
    let _ : Fact p.Prime := Fact.mk h
    univ.filter (fun y => exists v, v IN T /\ (family k p).zero v y)
  else {}

def scale (p : Nat) : Real := Inv.inv (1 - 1 / (p : Real))

def beta (T : Finset (Vertex k)) (p : Nat) : Real :=
  scale p ^ T.card * (1 - density (forbidden T) p)

lemma mem_forbidden (hp : p.Prime) (T : Finset (Vertex k)) (y : Cube k) :
    red p y IN forbidden T p <->
      exists v, v IN T /\ ((vtx y.1 y.2 v : Int) : ZMod p) = 0 := by
  let _ : Fact p.Prime := Fact.mk hp
  simp only [forbidden, dite_eq_left hp, mem_filter, mem_univ, true_and, zero_iff]

lemma beta_eq [h : Fact p.Prime] (T : Finset (Vertex k)) :
    beta T p = (family k p).ep T := by
  have hp : (1 : Real) < p := by exact_mod_cast h.out.one_lt
  have hp' : (0 : Real) < p := by linarith
  have he : (p : Real) / (p - 1) = scale p := by
    unfold scale
    have : Not ((p : Real) - 1 = 0) := by linarith
    field_simp
  let f := family k p
  let Q := fun y => exists v, v IN T /\ f.zero v y
  have he' (y : Res k p) : (T.prod fun v => if f.zero v y then 0 else scale p) =
      if Q y then 0 else scale p ^ T.card := by
    split
    next hy =>
      cases hy with | intro i hi =>
      exact prod_eq_zero hi.1 (ite_eq_left hi.2)
    next hy =>
      have hn (v : Vertex k) (hv : v IN T) : Not (f.zero v y) :=
        fun hv' => hy (Exists.intro v (And.intro hv hv'))
      rw [prod_congr rfl (fun v hv => ite_eq_right (hn v hv)), prod_const]
  have cnt := card_filter_add_card_filter_not (s := (univ : Finset (Res k p))) Q
  have eq : (((univ : Finset (Res k p)).filter fun y => Not (Q y)).card : Real) =
      (p : Real)^(k+1) - (forbidden T p).card := by
    rw [<- res_card, <- cnt, Nat.cast_add, forbidden, dite_eq_left h.out]
    change _ = ((((univ : Finset (Res k p)).filter Q).card : Real) + _) - _
    exact (add_sub_cancel_left _ _).symm
  change _ = f.ep T
  unfold Family.ep
  simp only [he, he']
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, eq]
  unfold beta density
  field_simp

theorem beta_bound (hp : p.Prime) (T : Finset (Vertex k)) :
    |beta T p - 1| <= 5 ^ size k / (p : Real)^2 := by
  let _ : Fact p.Prime := Fact.mk hp
  rw [beta_eq]
  apply ((family k p).ep_bound T).trans
  have hs : T.card <= size k := card_le_univ T
  gcongr
  norm_num

theorem density_le (hp : p.Prime) (T : Finset (Vertex k)) :
    density (forbidden T) p <= (size k : Real) / p := by
  let _ : Fact p.Prime := Fact.mk hp
  have hpos : (0 : Real) < p := by exact_mod_cast hp.pos
  let E := fun v => (univ : Finset (Res k p)).filter fun y => (family k p).zero v y
  have one (v : Vertex k) : ((E v).card : Real) * p <= (p : Real) ^ (k+1) := by
    have h := (family k p).count_K {v}
    simpa [E] using h
  have sub : forall y, y IN forbidden T p -> y IN T.biUnion E := by
    simp only [forbidden, dite_eq_left hp, E, mem_filter, mem_univ, true_and, mem_biUnion]
    exact fun _ a => a
  have hm : ((forbidden T p).card : Real) <= T.sum (fun v => ((E v).card : Real)) := by
    rw [<- Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
  have b : ((forbidden T p).card : Real) * p <= (size k : Real) * (p : Real)^(k+1) := by
    refine (mul_le_mul_of_nonneg_right hm hpos.le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (fun v _ => one v)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ T)) (by positivity)
  unfold density
  have hd : 0 < (p : Real)^(k+1) := by positivity
  apply le_of_mul_le_mul_right _ hpos
  apply le_of_mul_le_mul_right _ hd
  convert b using 1 <;> field_simp

end Teravainen.Sieve
