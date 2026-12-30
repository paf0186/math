import TeraPrimes.Intervals
import WithBV.FM.Model5
import WithBV.Review.Lemma1.Slots

open Finset Review.Lemma1 Teravainen Young.FM
noncomputable section
namespace TeraPrimes

scoped infix:50 " SUB " => LE.le

abbrev interval (y z : Nat) := Ioc (y : Int) (z : Int)

def slice (y z r a : Nat) : Finset Int :=
  (interval y z).filter fun n => n.toNat % r = a % r

/-- The progression has an interval of definition contained in I. -/
def Progression (I P : Finset Int) (r : Nat) : Prop :=
  0 < r /\ P.Nonempty /\ exists y z a : Nat,
    (forall n, n IN interval y z -> n IN I) /\ P = slice y z r a

theorem Progression.subset {I P : Finset Int} {r : Nat} (hp : Progression I P r) :
    forall n, n IN P -> n IN I := by
  cases hp with | intro _ rest =>
  cases rest with | intro _ rest =>
  cases rest with | intro y rest =>
  cases rest with | intro z rest =>
  cases rest with | intro a rest =>
  cases rest with | intro h eqn =>
  subst_vars
  exact fun n hn => h _ (mem_filter.mp hn).1

theorem interval_convex (y z : Nat) : Count1.OrdConvex (interval y z) := by
  intro m hm n hn b hb hb'
  simp only [interval, mem_Ioc] at hm hn
  rw [interval, mem_Ioc]
  omega

theorem slice_count (y z r a : Nat) (hr : 0 < r) :
    |((slice y z r a).card : Real) - ((interval y z).card : Real) / r| <= 1 := by
  have eq : slice y z r a = (interval y z).filter (fun n : Int => (n : ZMod r) = (a : ZMod r)) := by
    unfold slice
    apply filter_congr
    intro n hn
    have h : 0 <= n := by simp [interval] at hn; omega
    change Nat.ModEq r n.toNat a <-> _
    rw [<- ZMod.natCast_eq_natCast_iff, <- Int.cast_natCast, Int.toNat_of_nonneg h]
  rw [eq]
  exact Count1.convex_count (interval_convex y z) r hr a

theorem Progression.card_le {I P : Finset Int} {r : Nat} (hp : Progression I P r) :
    (P.card : Real) <= (I.card : Real) / r + 1 := by
  cases hp with | intro hr rest =>
  cases rest with | intro _ rest =>
  cases rest with | intro y rest =>
  cases rest with | intro z rest =>
  cases rest with | intro a rest =>
  cases rest with | intro h eqn =>
  subst_vars
  have hc : ((interval y z).card : Real) <= I.card := by
    exact_mod_cast card_le_card (show interval y z SUB I from fun {n} hn => h n hn)
  have ht := (abs_le.mp (slice_count y z r a hr)).2
  linarith [div_le_div_of_nonneg_right hc (show (0 : Real) <= r by positivity)]

theorem full_progression {X H : Real} (hX : 0 <= X) (hI : (seg X H).Nonempty) :
    Progression (seg X H) (seg X H) 1 := by
  have hy := Int.floor_nonneg.mpr hX
  have hz : 0 <= Int.floor (X + H) := by
    cases hI with | intro n hn =>
    simp only [seg, mem_Ioc] at hn
    omega
  refine And.intro (by decide) (And.intro hI ?_)
  use (Int.floor X).toNat, (Int.floor (X + H)).toNat, 0
  simp [Nat.mod_one, slice, interval, seg, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz]

def primes (w : Real) := (range (Nat.floor w + 1)).filter Nat.Prime
def coefficient (w : Real) := (Pw w : Real) / (Nat.totient (Pw w) : Real)
def dprod (B : Finset Nat) := B.prod id
def bad (p : Nat) (n : Int) := Dvd.dvd p n.toNat
instance (p : Nat) (n : Int) : Decidable (bad p n) := by unfold bad; infer_instance

theorem prime_mem {w : Real} {p : Nat} (hp : p IN primes w) : p.Prime :=
  (mem_filter.mp hp).2

theorem factor_primes (w : Real) : (Pw w).primeFactors = primes w :=
  Nat.primeFactors_prod (s := primes w) fun _ hp => prime_mem hp

theorem prime_subset {r : Nat} {w : Real} (hr : (r : Real) <= w) :
    r.primeFactors SUB primes w := by
  intro p hp
  cases Nat.mem_primeFactors.mp hp with | intro h1 rest =>
  cases rest with | intro h2 h3 =>
  exact mem_filter.mpr (And.intro (mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2).trans (Nat.le_floor hr)))) h1)

theorem model_eq (w : Real) (n : Int) :
    model w n = coefficient w *
      (if forall p, p IN primes w -> Not (bad p n) then 1 else 0) := by
  have iff : n.toNat.Coprime (Pw w) <-> forall p, p IN primes w -> Not (bad p n) := by
    change n.toNat.Coprime ((primes w).prod id) <-> _
    rw [Nat.coprime_prod_right_iff]
    exact forall_congr' fun p => forall_congr' fun hp =>
      Nat.coprime_comm.trans (prime_mem hp).coprime_iff_not_dvd
  simp only [model, cramer, iff, coefficient, mul_ite, mul_zero, mul_one]

theorem coeff_nonneg (w : Real) : 0 <= coefficient w := by
  unfold coefficient
  positivity

theorem coeff_le {w : Real} (hw : 3 <= w) :
    coefficient w <= Real.exp 1 * (1 + Real.log (Nat.floor w)) ^ 3 := by
  simpa [cramer, coefficient] using cramer_le w hw 1

theorem dprod_factors {B : Finset Nat} (hb : forall p, p IN B -> p.Prime) :
    (dprod B).primeFactors = B := Nat.primeFactors_prod hb

theorem dprod_pos {B : Finset Nat} (hb : forall p, p IN B -> p.Prime) :
    0 < dprod B := prod_pos fun p hp => (hb p hp).pos

theorem all_bad {B : Finset Nat} (hb : forall p, p IN B -> p.Prime) (n : Int) :
    (forall p, p IN B -> bad p n) <-> Dvd.dvd (dprod B) n.toNat := by
  constructor
  next =>
    intro h
    by_cases hn : n.toNat = 0
    next => rw [hn]; exact dvd_zero _
    have hs : B SUB n.toNat.primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr (And.intro (hb p hp) (And.intro (h p hp) hn))
    exact (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)
  next =>
    intro h p hp
    exact (dvd_prod_of_mem id hp).trans h

def sift (w : Real) (r : Nat) := SDiff.sdiff (primes w) r.primeFactors

theorem sift_mem {w : Real} {r p : Nat} (hp : p IN sift w r) : p IN primes w :=
  (mem_sdiff.mp hp).1

theorem sift_coprime {w : Real} {r : Nat} (hr : 0 < r) {B : Finset Nat}
    (hb : B SUB sift w r) : r.Coprime (dprod B) := by
  apply Nat.Coprime.prod_right
  intro p hp
  have ha := prime_mem (sift_mem (hb hp))
  exact Nat.coprime_comm.mpr (ha.coprime_iff_not_dvd.mpr fun hd =>
    (mem_sdiff.mp (hb hp)).2 (Nat.mem_primeFactors.mpr (And.intro ha (And.intro hd hr.ne'))))

def density (p : Nat) := Inv.inv (p : Real)

theorem totient_product (n : Nat) : (n.totient : Real) =
    (n : Real) * n.primeFactors.prod fun p => 1 - density p := by
  have h := congrArg (fun x : Rat => (x : Real)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

theorem sift_main {w : Real} {r : Nat} (hr : 0 < r) (hrw : (r : Real) <= w) (N : Real) :
    coefficient w * (N / r * (sift w r).prod (fun p => 1 - density p)) =
      N / r.totient := by
  have hP : 0 < (Pw w : Real) := by exact_mod_cast primorial_pos _
  have hR : 0 < (r.totient : Real) := by exact_mod_cast Nat.totient_pos.mpr hr
  have hT : 0 < ((Pw w).totient : Real) := by exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
  have hq : 0 < (r : Real) := by exact_mod_cast hr
  unfold coefficient
  field_simp
  rw [totient_product (Pw w), factor_primes, <- prod_sdiff (prime_subset hrw), totient_product r]
  unfold sift
  ring

end TeraPrimes
