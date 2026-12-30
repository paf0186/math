import PrimeOrders.Primes.Nonempty

/- A block with too little prime weight gives many starts
   of empty intervals. We work with the right-closed window (b,b+H]
   in theta, so a prime p excludes exactly the starts in [p-h,p). -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes
namespace EmptyBlock

def primes (q a b H : Nat) : Finset Nat :=
  (Ioc b (b+H)).filter fun p => And p.Prime (Nat.ModEq q p a)

def covered (P : Finset Nat) (h : Real) : Set Real :=
  Set.iUnion fun p => Set.iUnion fun _ : Membership.mem P p =>
    Set.Ico ((p : Real)-h) (p : Real)

def kept (q a b H : Nat) (h : Real) : Set Real :=
  SDiff.sdiff (Set.Ico (b : Real) ((b : Real)+H-h)) (covered (primes q a b H) h)

theorem measurable_kept (q a b H : Nat) (h : Real) :
    MeasurableSet (kept q a b H h) :=
  measurableSet_Ico.diff ((primes q a b H).measurableSet_biUnion
    (f := fun p : Nat => Set.Ico ((p : Real)-h) (p : Real)) fun _ _ => measurableSet_Ico)

theorem covered_le (P : Finset Nat) {h : Real} (hp : 0 <= h) :
    volume.real (covered P h) <= P.card * h := by
  calc
    _ <= P.sum (fun p => volume.real (Set.Ico ((p : Real)-h) (p : Real))) :=
      measureReal_biUnion_finset_le P _
    _ = _ := by simp [Real.volume_real_Ico, hp]

theorem thetaR_eq_zero {q a b H : Nat} {h x : Real}
    (hx : Membership.mem (kept q a b H h) x) : thetaR q a x h = 0 := by
  have lo : (b : Real) <= x := hx.1.1
  have hi : x < (b : Real)+H-h := hx.1.2
  have low := Nat.le_floor lo
  unfold thetaR theta
  apply sum_eq_zero
  intro p hp
  have m := mem_filter.mp hp
  have r := mem_Ioc.mp m.1
  have xp : x < p := Nat.lt_of_floor_lt r.1
  have endp : p <= Nat.floor (x+h) := by omega
  have ph : (p : Real) <= x+h :=
    (Nat.le_floor_iff' m.2.1.ne_zero).mp endp
  have upper : p <= b+H := by
    exact_mod_cast (show (p : Real) <= (b : Real)+H by linarith)
  have pm : Membership.mem (primes q a b H) p :=
    mem_filter.mpr (And.intro (mem_Ioc.mpr (And.intro (low.trans_lt r.1) upper)) m.2)
  exact False.elim (hx.2 (Set.mem_iUnion.mpr (Exists.intro p
    (Set.mem_iUnion.mpr (Exists.intro pm (And.intro (by linarith) xp))))))

theorem count_weight (q a b H : Nat) :
    ((primes q a b H).card : Real) * (1/2) <= theta q a b H := by
  rw [<- nsmul_eq_mul, <- sum_const]
  apply sum_le_sum
  intro p hp
  have two : (2 : Real) <= p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
  exact le_trans (by linarith [Real.log_two_gt_d9])
    (Real.log_le_log (by norm_num : (0 : Real) < 2) two)

theorem kept_volume {q a b H : Nat} {h : Real} (hp : 0 < h) (hs : h <= (H : Real)/4)
    (small : theta q a b H < (H : Real)/(8*h)) :
    (H : Real)/2 <= volume.real (kept q a b H h) := by
  have few := (count_weight q a b H).trans_lt small
  field_simp at few
  have cost := covered_le (primes q a b H) hp.le
  have fin : Ne (volume (covered (primes q a b H) h)) Top.top :=
    measure_biUnion_ne_top (f := fun p : Nat => Set.Ico ((p : Real)-h) (p : Real))
      (primes q a b H).finite_toSet (fun _ _ => measure_Ico_lt_top.ne)
  unfold kept
  apply le_trans _ (le_measureReal_sdiff fin)
  rw [Real.volume_real_Ico_of_le (by linarith)]
  linarith only [hs, few, cost]

/- For a fixed class and block the residue of 2*(n%H) is determined.
   Its quotient on division by q therefore distinguishes the integers. -/
theorem class_count {q H a : Nat} {A : Finset Nat} (hp : 0 < H) (qh : q <= H)
    (ha : forall n, Membership.mem A n -> 1 <= n /\ cls q n = a) :
    A.card * q.totient <= (A.image (fun n => n/H)).card * (3*H) := by
  let K := 2*H/q + 1
  let f := fun n : Nat => (n/H, 2*(n%H)/q)
  let B := A.image (fun n => n/H)
  have emb : A.card <= (SProd.sprod B (range K)).card := by
    apply card_le_card_of_injOn f
    . intro n hn
      exact mem_product.mpr (And.intro (mem_image_of_mem _ hn)
        (mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (Nat.mul_le_mul_left 2 (Nat.mod_lt n hp).le)))))
    intro n hn m hm eq
    have same : n/H = m/H := congrArg Prod.fst eq
    have quot : 2*(n%H)/q = 2*(m%H)/q := congrArg Prod.snd eq
    have cn := ha n hn
    have cm := ha m hm
    have modq : Nat.ModEq q (2*n-1) (2*m-1) := cn.2.trans cm.2.symm
    have twice := modq.add_right 1
    have nd := Nat.div_add_mod n H
    have md := Nat.div_add_mod m H
    rw [same] at nd
    have rem : 2*(n%H)%q = 2*(m%H)%q := by
      apply Nat.ModEq.add_left_cancel' (2*(H*(m/H)))
      rw [show 2*(H*(m/H))+2*(n%H) = 2*n-1+1 by omega,
          show 2*(H*(m/H))+2*(m%H) = 2*m-1+1 by omega]
      exact twice
    have d := Nat.div_add_mod (2*(n%H)) q
    rw [quot, rem, Nat.div_add_mod] at d
    omega
  rw [card_product, card_range] at emb
  have cost : K*q.totient <= 3*H := by
    apply le_trans (Nat.mul_le_mul_left K (Nat.totient_le q))
    rw [mul_comm, show K = 2*H/q+1 from rfl, Nat.mul_succ]
    have := Nat.mul_div_le (2*H) q
    omega
  exact (Nat.mul_le_mul_right _ emb).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ cost)

def origin (H t : Nat) := H*t - (4*H+1)

theorem location {N H n : Nat} (hp : 0 < H) (size : 100*H <= N)
    (hn : Membership.mem (Icc N (2*N)) n) :
    let b := origin H (n/H)
    b + (4*H+1) = H*(n/H) /\ N <= 3*b /\ b+H <= 3*N := by
  have eq := (geometry hp size hn hp).2.2
  have r := Nat.mod_lt n hp
  have d := Nat.div_add_mod n H
  have bounds := mem_Icc.mp hn
  change base H n + (4*H+1) = H*(n/H) /\ N <= 3*base H n /\ base H n+H <= 3*N
  omega

theorem volume_by_class {N q a H : Nat} {h : Real} {A : Finset Nat}
    (hp : 0 < H) (size : 100*H <= N) (pos : 0 < h) (hs : h <= (H : Real)/4)
    (ha : forall n, Membership.mem A n ->
      Membership.mem (Icc N (2*N)) n /\ theta q a (base H n) H < (H : Real)/(8*h)) :
    ((A.image (fun n => n/H)).card : Real) * ((H : Real)/2) <=
      volume.real {x : Real | (N : Real)/3 <= x /\ x <= 3*(N : Real) /\ thetaR q a x h = 0} := by
  let B := A.image (fun n => n/H)
  let U := fun t => kept q a (origin H t) H h
  let E := {x : Real | (N : Real)/3 <= x /\ x <= 3*(N : Real) /\ thetaR q a x h = 0}
  have loc (t : Nat) (ht : Membership.mem B t) :
      origin H t + (4*H+1) = H*t /\ N <= 3*origin H t /\ origin H t+H <= 3*N := by
    refine (mem_image.mp ht).elim fun n hn => ?_
    rw [<- hn.2]
    exact location hp size (ha n hn.1).1
  have sep (t u : Nat) (ht : Membership.mem B t) (hu : Membership.mem B u) (lt : t < u) :
      (origin H t : Real)+H <= origin H u := by
    have t1 := (loc t ht).1
    have u1 := (loc u hu).1
    have le := Nat.mul_le_mul_left H lt
    rw [Nat.mul_succ] at le
    exact_mod_cast (show origin H t + H <= origin H u by omega)
  have dis : Set.PairwiseDisjoint (B : Set Nat) U := by
    intro t ht u hu ne
    apply Set.disjoint_left.mpr
    intro x xt xu
    have it : Membership.mem (Set.Ico (origin H t : Real) ((origin H t : Real)+H-h)) x := xt.1
    have iu : Membership.mem (Set.Ico (origin H u : Real) ((origin H u : Real)+H-h)) x := xu.1
    rcases lt_or_gt_of_ne ne with lt | gt
    . linarith only [it.2, iu.1, sep t u ht hu lt, pos]
    . linarith only [iu.2, it.1, sep u t hu ht gt, pos]
  have sub : LE.le (Set.iUnion fun t => Set.iUnion fun _ : Membership.mem B t => U t) E := by
    intro x hx
    refine (Set.mem_iUnion.mp hx).elim fun t ht => ?_
    refine (Set.mem_iUnion.mp ht).elim fun ht xt => ?_
    have it : Membership.mem (Set.Ico (origin H t : Real) ((origin H t : Real)+H-h)) x := xt.1
    have lo : (N : Real) <= 3*(origin H t : Real) := by exact_mod_cast (loc t ht).2.1
    have hi : (origin H t : Real)+H <= 3*(N : Real) := by exact_mod_cast (loc t ht).2.2
    exact And.intro (by linarith only [lo, it.1])
      (And.intro (by linarith only [hi, it.2, pos]) (thetaR_eq_zero xt))
  have finiteE : Ne (volume E) Top.top :=
    measure_ne_top_of_subset (s := Set.Icc ((N : Real)/3) (3*(N : Real)))
      (fun _ hx => And.intro hx.1 hx.2.1) measure_Icc_lt_top.ne
  calc
    _ = B.sum (fun _ => (H : Real)/2) := by rw [sum_const, nsmul_eq_mul]
    _ <= B.sum (fun t => volume.real (U t)) := by
      apply sum_le_sum
      intro t ht
      refine (mem_image.mp ht).elim fun n hn => ?_
      rw [<- hn.2]
      exact kept_volume pos hs (ha n hn.1).2
    _ <= volume.real E := by
      rw [<- measureReal_biUnion_finset dis (fun _ _ => measurable_kept _ _ _ _ _)
        (fun _ _ => measure_ne_top_of_subset Set.sdiff_subset measure_Ico_lt_top.ne)]
      exact measureReal_mono sub finiteE

end EmptyBlock

theorem empty_blocks : EmptyBlocks := by
  refine Exists.intro 6 (And.intro (by norm_num) ?_)
  intro N s sz _ long q2 h h1 hs
  have hp := sz.hp
  have size : 100*s.h <= N := by have := sz.short; nlinarith
  have qh : s.q <= s.h := by exact_mod_cast (sz.small.trans long)
  have tp := Nat.totient_pos.mpr (show 0 < s.q by omega)
  have pos : 0 < h := by linarith
  have nz (n : Nat) (hn : Membership.mem (thin N s h) n) : 1 <= n := by
    have := (mem_Icc.mp (mem_filter.mp hn).1).1
    omega
  have maps : Set.MapsTo (cls s.q) (thin N s h : Finset Nat) (reduced s.q) :=
    fun n hn => inReduced sz.dy (nz n hn)
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum, emptyMass, mul_sum]
  apply sum_le_sum
  intro a _
  let A := (thin N s h).filter fun n => cls s.q n = a
  have count := EmptyBlock.class_count (a := a) (A := A) hp qh
    (fun n hn => And.intro (nz n (mem_filter.mp hn).1) (mem_filter.mp hn).2)
  have mass := EmptyBlock.volume_by_class (q := s.q) (a := a) (A := A) hp size pos hs
    (fun n hn => by
      have m := mem_filter.mp hn
      rw [<- m.2]
      exact mem_filter.mp m.1)
  apply le_of_mul_le_mul_right _ (by positivity : (0 : Real) < s.q.totient)
  rw [mul_right_comm (6 / (s.q.totient : Real)),
    show 6 / (s.q.totient : Real) * s.q.totient = 6 by field_simp]
  have bound : (A.card : Real) * s.q.totient <=
      ((A.image (fun n => n/s.h)).card : Real) * (3*(s.h : Real)) := by exact_mod_cast count
  exact bound.trans (by
    rw [show (3 : Real)*s.h = 6*((s.h : Real)/2) by ring, mul_left_comm]
    exact mul_le_mul_of_nonneg_left mass (by norm_num))

end Young.PrimeOrders.Primes
