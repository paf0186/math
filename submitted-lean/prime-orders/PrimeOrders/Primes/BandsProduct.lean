import PrimeOrders.Primes.BandsLocal

/- Combining the bands in (11) of the primes paper.
   U contains the subsets within every cutoff. E contains the
   subsets that exceed just one cutoff, by one prime. The signed
   sum over U gives the upper bound, and that over U union E
   gives the lower bound. -/
open Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes.Bands

def modulusOf (S : Finset Nat) : Nat := S.prod fun p => p

def weight (p : Nat) : Real := 1 / ((p : Real) - 1)

def fits (X : Nat) (P : Finset Nat) (a : Real) (U : Family) : Prop :=
  forall S, Membership.mem U S -> S <= P /\ (modulusOf S : Real) <= (X : Real)^a

structure Bounds (X : Nat) (P : Finset Nat) (a d : Real) (U E : Family) : Prop where
  upper : fits X P a U
  extra : fits X P (a + 1/10) E
  separate : Disjoint U E
  model : unitWeights P weight
  approx : forall x, unitWeights P x ->
    poly U x + poly E x <= survive P x /\ survive P x <= poly U x
  loss : -poly E weight <= d * poly U weight

variable {X : Nat} {P Q : Finset Nat} {U E V F : Family} {a b d e : Real}

def combine (U V : Family) : Family :=
  (U.product V).image fun s => Max.max s.1 s.2

private theorem recover {S T : Finset Nat} (pq : Disjoint P Q) (s : S <= P) (t : T <= Q) :
    Min.min (Max.max S T) P = S := by
  ext p
  rw [mem_inter, mem_union]
  constructor
  . intro h
    exact h.1.resolve_right (fun ht => disjoint_left.mp pq h.2 (t ht))
  . intro hp
    exact And.intro (Or.inl hp) (s hp)

private theorem unique_pair (pq : Disjoint P Q) {s t : Finset Nat} {u v : Finset Nat}
    (hs : s <= P) (ht : t <= Q) (hu : u <= P) (hv : v <= Q)
    (eq : Max.max s t = Max.max u v) : s = u /\ t = v := by
  constructor
  . rw [<- recover pq hs ht, eq, recover pq hu hv]
  . rw [<- recover pq.symm ht hs, union_comm t, eq, union_comm u, recover pq.symm hv hu]

theorem fits.combine (hU : fits X P a U) (hV : fits X Q b V) (pq : Disjoint P Q) :
    fits X (Max.max P Q) (a+b) (Bands.combine U V) := by
  intro S hS
  refine (mem_image.mp hS).elim fun s h => ?_
  have u := hU _ (mem_product.mp h.1).1
  have v := hV _ (mem_product.mp h.1).2
  rw [<- h.2]
  refine And.intro (union_subset_union u.1 v.1) ?_
  rw [modulusOf, prod_union (pq.mono u.1 v.1), Nat.cast_mul]
  exact (mul_le_mul u.2 v.2 (by positivity) (by positivity)).trans
    (Real.le_rpow_add (by positivity) _ _)

theorem fits.poly_combine (hU : fits X P a U) (hV : fits X Q b V) (pq : Disjoint P Q)
    (x : Nat -> Real) : poly (Bands.combine U V) x = poly U x * poly V x := by
  unfold poly Bands.combine
  rw [product_eq_sprod, sum_image, sum_product, sum_mul_sum]
  . apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro t ht
    exact prod_union (pq.mono (hU _ hs).1 (hV _ ht).1)
  . intro s hs t ht eq
    have su := mem_product.mp hs
    have tu := mem_product.mp ht
    have h := unique_pair pq (hU _ su.1).1 (hV _ su.2).1
      (hU _ tu.1).1 (hV _ tu.2).1 eq
    exact Prod.ext h.1 h.2

private theorem separate_combine {a' b' : Real}
    (pq : Disjoint P Q) (hU : fits X P a U) (hV : fits X Q b V)
    (hE : fits X P a' E) (hF : fits X Q b' F) (sep : Disjoint U E \/ Disjoint V F) :
    Disjoint (combine U V) (combine E F) := by
  apply disjoint_left.mpr
  intro s hs ht
  refine (mem_image.mp hs).elim fun i hi => (mem_image.mp ht).elim fun j hj => ?_
  have ii := mem_product.mp hi.1
  have jj := mem_product.mp hj.1
  have eq := unique_pair pq (hU _ ii.1).1 (hV _ ii.2).1 (hE _ jj.1).1 (hF _ jj.2).1
    (hi.2.trans hj.2.symm)
  cases sep with
  | inl h => exact disjoint_left.mp h ii.1 (by rw [eq.1]; exact jj.1)
  | inr h => exact disjoint_left.mp h ii.2 (by rw [eq.2]; exact jj.2)

theorem poly_union (h : Disjoint U E) (x : Nat -> Real) :
    poly (Max.max U E) x = poly U x + poly E x := sum_union h

private theorem product_bound {u v f g y z : Real}
    (yp : 0 <= y) (zp : 0 <= z)
    (hy : u + f <= y /\ y <= u) (hz : v + g <= z /\ z <= v) :
    u*v + (f*v + u*g) <= y*z /\ y*z <= u*v := by
  refine And.intro ?_ (mul_le_mul hy.2 hz.2 zp (yp.trans hy.2))
  have h1 := mul_le_mul_of_nonneg_right hy.1 (zp.trans hz.2)
  have h2 := mul_le_mul_of_nonneg_left hz.1 (yp.trans hy.2)
  have h3 := mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hz.2)
  linarith only [h1, h2, h3]

theorem Bounds.merge (h : Bounds X P a d U E) (k : Bounds X Q b e V F)
    (pq : Disjoint P Q) :
    Bounds X (Max.max P Q) (a+b) (d+e) (combine U V)
      (Max.max (combine E V) (combine U F)) := by
  have sep := separate_combine pq h.extra k.upper h.upper k.extra (Or.inl h.separate.symm)
  refine {
    upper := h.upper.combine k.upper pq
    extra := ?_
    separate := ?_
    model := ?_
    approx := ?_
    loss := ?_
  }
  . intro S hS
    rcases mem_union.mp hS with hS | hS
    . rw [show a+b+1/10 = a+1/10+b by ring]
      exact h.extra.combine k.upper pq S hS
    . rw [add_assoc]
      exact h.upper.combine k.extra pq S hS
  . exact disjoint_union_right.mpr (And.intro
      (separate_combine pq h.upper k.upper h.extra k.upper (Or.inl h.separate))
      (separate_combine pq h.upper k.upper h.upper k.extra (Or.inr k.separate)))
  . intro p hp
    exact (mem_union.mp hp).elim (h.model p) (k.model p)
  . intro x hx
    have xp : unitWeights P x := fun p hp => hx p (mem_union_left _ hp)
    have xq : unitWeights Q x := fun p hp => hx p (mem_union_right _ hp)
    have eq : survive (Max.max P Q) x = survive P x * survive Q x := prod_union pq
    rw [poly_union sep, h.extra.poly_combine k.upper pq, h.upper.poly_combine k.extra pq,
      h.upper.poly_combine k.upper pq, eq]
    exact product_bound (survive_nonneg xp) (survive_nonneg xq) (h.approx x xp) (k.approx x xq)
  . rw [poly_union sep, h.extra.poly_combine k.upper pq, h.upper.poly_combine k.extra pq,
      h.upper.poly_combine k.upper pq]
    have up := (survive_nonneg h.model).trans (h.approx _ h.model).2
    have vp := (survive_nonneg k.model).trans (k.approx _ k.model).2
    linarith only [mul_le_mul_of_nonneg_right h.loss vp, mul_le_mul_of_nonneg_left k.loss up]

theorem empty_bounds : Bounds X {} 0 0 {{}} {} := by
  constructor
  . simp [fits, modulusOf]
  . simp [fits]
  . simp
  . simp [unitWeights]
  . simp [poly, survive]
  . simp [poly]

end Young.PrimeOrders.Primes.Bands
