import PrimeOrders.Primes.Grids
import Eight.PrimeCofactors
import Eight.Young91

/- The cofactor test in the primes paper, (4) to (6). We count on
   [X,2X] for X = N/2 and X = N, using the same grid at scale N. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes
namespace Cofactor

/-- The argument of weak_energy with a separate scale for the starts.
    Even on the lower half, every shift used in the count lies in core N. -/
theorem weak_energy_on {X N q h L : Nat} {B : Real}
    (lo : N <= 2*X) (hi : X <= N) (dy : Dyadic q)
    (hp : 0 < h) (size : 100*h <= X) (lh : L <= h)
    (room : L*Real.log (4*N : Nat) <= (h : Real) / q.totient / 4)
    (bp : 0 <= B) (grid : GridSI N q h B) :
    ((weak X q h).card : Real) * L * ((h : Real) / q.totient / 4)^2
      <= (q : Real) * (h * (B * N * h)) := by
  let mu := (h : Real) / q.totient
  let S := SProd.sprod (weak X q h) (range L)
  let T := SProd.sprod (reduced q) (SProd.sprod (range h) (core N))
  let cost := fun z : Prod Nat (Prod Nat Nat) => (theta q z.1 z.2.2 h - mu)^2
  have step : S.sum (fun _ => (mu/4)^2) <= T.sum cost := by
    apply sum_le_sum_of_injOn (address q h) (address_inj hp size lh)
    . intro z hz
      refine (mem_image.mp hz).elim fun p hpz => ?_
      rw [<- hpz.2]
      have m := mem_product.mp hpz.1
      have b := mem_Icc.mp (mem_filter.mp m.1).1
      have pv := (mem_range.mp m.2).trans_le lh
      refine mem_product.mpr (And.intro (inReduced dy (by omega))
        (mem_product.mpr (And.intro (mem_range.mpr (Nat.mod_lt p.1 hp)) ?_)))
      have eq := Nat.div_add_mod p.1 h
      have rem := Nat.mod_lt p.1 hp
      change Membership.mem (core N) (base h p.1 + p.2)
      unfold core base
      rw [mem_Icc]
      omega
    . intro p pm
      have m := mem_product.mp pm
      have b := mem_filter.mp m.1
      have pv := mem_range.mp m.2
      have last := (geometry hp size b.1 (pv.trans_le lh)).2.1
      have lg : 0 <= Real.log (4*N : Nat) :=
        Real.log_nonneg (by exact_mod_cast (show 1 <= 4*N by omega))
      have shift := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr pv.le) lg).trans room
      have small := (spill (a := cls q p.1) (q := q)
        (last.trans (Nat.mul_le_mul_left 4 hi))).trans (add_le_add b.2.le shift)
      change (mu/4)^2 <= (theta q (cls q p.1) (base h p.1 + p.2) h - mu)^2
      rw [sq_le_sq, abs_of_nonneg (by unfold mu; positivity : 0 <= mu/4)]
      apply le_trans _ (neg_le_abs _)
      unfold mu
      linarith only [small]
    . intros
      exact sq_nonneg _
  have total : T.sum cost <= (q : Real) * (h * (B*N*h)) := by
    unfold T
    rw [sum_product]
    calc
      _ <= (reduced q).card * ((h : Real) * (B*N*h)) := by
        rw [<- nsmul_eq_mul]
        apply sum_le_card_nsmul
        intro a ha
        have am := mem_filter.mp ha
        rw [sum_product]
        calc
          _ <= (range h).sum (fun _ => B*N*h) :=
            sum_le_sum fun _ _ => grid a (mem_range.mp am.1) am.2
          _ = _ := by simp
      _ <= _ := by
        have card : (reduced q).card <= q :=
          (card_le_card (filter_subset _ _)).trans (card_range q).le
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (by positivity)
  simp only [S, sum_const, card_product, card_range, nsmul_eq_mul, Nat.cast_mul] at step
  exact step.trans total

/-- Taking at least log(N)^(C+7) shifts absorbs the factor q*phi(q)^2
    and leaves four powers of log N in the denominator. -/
theorem weak_count_on {X N C : Nat} {s : Stage}
    (lo : N <= 2*X) (hi : X <= N) (sz : Sized X s)
    (big : 16 <= Real.log N) (long : Real.log N^(C+14) <= s.h)
    (grid : GridSI N s.q s.h (Real.log N^C)) :
    ((weak X s.q s.h).card : Real) <= 16*N/Real.log N^4 := by
  let z := Real.log N
  let L := Nat.ceil (z^(C+7))
  change 16 <= z at big
  have z1 : 1 <= z := by linarith
  have zp : 0 < z := by linarith
  have hp := sz.hp
  have size : 100*s.h <= X := by have := sz.short; nlinarith
  have xp : 0 < X := by omega
  have np : 0 < N := by omega
  have qp : 0 < s.q := sz.dy.elim fun j eq => by rw [eq]; positivity
  have tp := Nat.totient_pos.mpr qp
  have q : (s.q : Real) <= z :=
    sz.small.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hi))
  have t : (s.q.totient : Real) <= z := (Nat.cast_le.mpr (Nat.totient_le _)).trans q
  have lower : z^(C+7) <= L := Nat.le_ceil _
  have lp : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have cap : (L : Real) <= 2*z^(C+7) := by
    have le : (L : Real) < z^(C+7)+1 := Nat.ceil_lt_add_one (by positivity)
    have one : 1 <= z^(C+7) := by simpa using (show z^0 <= z^(C+7) by gcongr; omega)
    linarith only [le, one]
  have pow : 16*z^(C+9) <= (s.h : Real) := by
    calc
      _ <= z * z^(C+9) := mul_le_mul_of_nonneg_right big (by positivity)
      _ = z^(C+10) := by ring
      _ <= z^(C+14) := by gcongr; omega
      _ <= _ := long
  have lh : L <= s.h := by
    have le : z^(C+7) <= z^(C+9) := by gcongr; omega
    exact Nat.cast_le.mp (by linarith only [cap, le, pow, show 0 <= z^(C+7) by positivity] :
      (L : Real) <= s.h)
  have lg : Real.log (4*N : Nat) <= 2*z := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    change Real.log 4 + z <= 2*z
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 4)]
  have room : L*Real.log (4*N : Nat) <= (s.h : Real)/s.q.totient/4 := by
    have lg0 : 0 <= Real.log (4*N : Nat) :=
      Real.log_nonneg (by exact_mod_cast (show 1 <= 4*N by omega))
    field_simp
    calc
      _ <= (2*z^(C+7)) * (2*z) * z * 4 := by gcongr
      _ = 16*z^(C+9) := by ring
      _ <= _ := pow
  have saving : 16*(s.q : Real)*(s.q.totient : Real)^2*z^C <= 16/z^4*L := by
    calc
      _ <= 16*z*z^2*z^C := by gcongr
      _ = 16/z^4*z^(C+7) := by rw [pow_add]; field_simp
      _ <= _ := mul_le_mul_of_nonneg_left lower (by positivity)
  let d := ((s.h : Real) / s.q.totient / 4)^2
  apply le_of_mul_le_mul_right _ (by unfold d; positivity : (0 : Real) < L*d)
  rw [<- mul_assoc]
  apply (weak_energy_on lo hi sz.dy hp size lh room (by change 0 <= z^C; positivity) grid).trans
  calc
    _ = (16*(s.q : Real)*(s.q.totient : Real)^2*z^C) * (N*d) := by
      change (s.q : Real) * (s.h * (z^C * N * s.h)) = _
      unfold d
      field_simp
      ring
    _ <= (16/z^4*L) * (N*d) := mul_le_mul_of_nonneg_right saving (by unfold d; positivity)
    _ = (16*N/z^4) * (L*d) := by ring

/-- On one half, use Young 2612.10047, Lemma 9.1, for failures outside
    the weak set. We express both costs using the original scale N. -/
theorem misses_on {X N C : Nat} {s : Stage}
    (lo : N <= 2*X) (hi : X <= N) (sz : Sized X s)
    (big : 16 <= Real.log N) (long : Real.log N^(C+14) <= s.h)
    (grid : GridSI N s.q s.h (Real.log N^C))
    (len : Real.log N^31 <= s.h)
    (rep : forall u : Stage, Sized X u -> Real.log X^31 <= u.h ->
      (Icc X (2*X)).sum (fun n => (test u n - first u n)^2) <= X/Real.log X^4) :
    ((Eight.Primes.misses X s).card : Real) <= 80*N/Real.log N^4 := by
  have xp : 0 < X := by have := sz.hp; have := sz.short; nlinarith
  have x0 := Real.log_nonneg (by exact_mod_cast (show 1 <= X by omega) : (1 : Real) <= X)
  have np : 0 < N := by omega
  have l : Real.log X <= Real.log N := Real.log_le_log (by positivity) (Nat.cast_le.mpr hi)
  have u : Real.log N <= 2 * Real.log X := by
    have h := Real.log_le_log (by positivity : (0 : Real) < N) (Nat.cast_le.mpr lo)
    push_cast at h
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)]
  have err := rep s sz (le_trans (by gcongr) len)
  have saving : (X : Real)/Real.log X^4 <= 16*N/Real.log N^4 := by
    have pos : 0 < Real.log N := by linarith
    calc
      _ <= (N : Real)/(Real.log N/2)^4 := by gcongr; linarith
      _ = _ := by ring
  apply (Eight.Primes.misses_le sz).trans
  calc
    _ <= 16*N/Real.log N^4 + 4*(16*N/Real.log N^4) :=
      add_le_add (weak_count_on lo hi sz big long grid)
        (mul_le_mul_of_nonneg_left (err.trans saving) (by norm_num))
    _ = _ := by ring

end Cofactor

theorem few_cofactors : CofactorBound := by
  intro C
  have half : Tendsto (fun N : Nat => N / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop (by decide)
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [Removal.replacement_pow 4, half.eventually (Removal.replacement_pow 4),
    logs.eventually (eventually_ge_atTop 16)] with N rep repHalf big
  intro s even sz szHalf len long grid
  change 16 <= Real.log N at big
  have split : 2*(N/2) = N := by have := Nat.even_iff.mp even; omega
  have left := Cofactor.misses_on split.ge (by omega) szHalf big long grid len repHalf
  have right := Cofactor.misses_on (by omega) le_rfl sz big long grid len rep
  have cover : (failed (N/2) (2*N) s).card <=
      (Eight.Primes.misses (N/2) s).card + (Eight.Primes.misses N s).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro n hn
    have m := mem_filter.mp hn
    have b := mem_Icc.mp m.1
    by_cases h : n <= N
    . exact mem_union_left _ (mem_filter.mpr (And.intro (mem_Icc.mpr (by omega)) m.2))
    . exact mem_union_right _ (mem_filter.mpr (And.intro (mem_Icc.mpr (by omega)) m.2))
  apply le_trans (Nat.cast_le.mpr cover)
  rw [Nat.cast_add]
  apply (add_le_add left right).trans
  calc
    _ = 160*N/Real.log N^4 := by ring
    _ <= _ := by gcongr; norm_num

end Young.PrimeOrders.Primes
