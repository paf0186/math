import Young.Almost
import Young.Half
import Young.HalfRows
import Young.PrimeFill
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Finset
namespace Young.Results
open scoped Classical

noncomputable def oddOrders16 (x : ℕ) := (Icc 1 x).filter fun m => Odd m ∧ H (16*m)

def FourTuple (n d : ℕ) : Prop :=
  ∃ u v q : ℕ, Odd u ∧ Odd v ∧ 2*u ≤ v ∧ u ≡ v [MOD 4] ∧
    q ≡ 3 [MOD 4] ∧ q.Prime ∧ (2*u-1).Prime ∧ (2*v-1).Prime ∧
    (u+v-1).Prime ∧ ((q+1)*(u+v)-2*u-1).Prime ∧
    n = q*(u+v)+v ∧ d = u.lcm v

/-- Paired supports for the four-doubling construction. -/
def FourConstruction : Prop :=
  ∀ n d, FourTuple n d →
    ∃ (A : Rows (Fin (2*(4*n)*(2*d))) (2*(4*n)) (2*d))
      (e : Fin (2*(4*n)) ≃ Fin (4*n) × Bool),
      ∀ i k, A.pos i (e.symm (k,true)) = A.pos i (e.symm (k,false))

def Auxiliary (x k p : ℕ) : Prop := p.Prime ∧ Odd p ∧ p ≤ x ∧ 2*2^k ∣ p-1

def FourCounts : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, ∃ (k : ℕ) (P : Finset ℕ),
    WidthsThrough (2*x) k ∧ 1 ≤ recip P ∧ ∀ p ∈ P, Auxiliary x k p ∧
      ∃ V : Finset ℕ, c*x*(1/(p:ℝ)) ≤ V.card ∧
        ∀ n ∈ V, Odd n ∧ p*n ≤ x ∧ ∃ d, FourTuple n d ∧ d*2^k ≤ p

theorem four_doublings (matrix : FourConstruction) (counts : FourCounts) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (oddOrders16 x).card := by
  obtain ⟨c,hc,e⟩ := counts
  refine ⟨c^2/2,by positivity,?_⟩
  filter_upwards [e,eventually_ge_atTop 1] with x h hx
  obtain ⟨k,P,w,large,ok⟩ := h
  apply count (filter_subset _ _) (fun p hp => (ok p hp).1.1) large hc hx
  intro p hp
  obtain ⟨⟨pr,odd,px,res⟩,V,lo,good⟩ := ok p hp
  have pp := pr.two_le
  have hh := auxiliaryPrime pr odd (w.hadamard (v := p-1) (by omega) (by omega) res)
  have sub : V.image (p * ·) ⊆ (oddOrders16 x).filter (p ∣ ·) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨on,lim,d,tup,fit⟩ := good n hn
    have om := odd.mul on
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨om.pos,lim⟩,om,?_⟩,dvd_mul_right _ _⟩
    obtain ⟨A,e,matchPos⟩ := matrix n d tup
    have rb := R.half A e matchPos
    rw [show 2*(2*d) = 4*d by ring] at rb
    have np := on.pos
    have nx := Nat.le_mul_of_pos_left n pr.pos
    obtain ⟨j,hj,rd⟩ := w (2*n) (by omega) (by omega)
    rw [show 2*(2*n) = 4*n by ring] at rd
    have od : Odd d := by
      obtain ⟨u,v,q,ou,ov,_,_,_,_,_,_,_,_,_,rfl⟩ := tup
      exact (ou.mul ov).of_dvd_nat (Nat.lcm_dvd_mul _ _)
    have gcd : (4*d).gcd (2^j) ∣ 4 := by
      have cop := (Nat.coprime_two_left.mpr od).pow_left j
      exact (cop.coprime_dvd_left (Nat.gcd_dvd_right (4*d) (2^j))).dvd_of_dvd_mul_right
        (Nat.gcd_dvd_left _ _)
    apply order16 rb rd gcd _ hh
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_left d
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans fit)
  have cnt := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pr.pos h)] at cnt
  exact lo.trans (Nat.cast_le.mpr cnt)

def AlmostCounts := ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, Almost.Estimates ε x

theorem six_doublings (counts : AlmostCounts) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card:ℝ) ≤ ε*x := by
  intro ε ep
  obtain ⟨C,_,bound⟩ := oddMissing64_bound (Almost.almost_all counts)
    (by positivity : 0 < ε/2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C/(ε/2)))]
    with x hx
  linarith [bound x,(div_le_iff₀ (by positivity : 0 < ε/2)).mp hx]

def primes (x : ℕ) := (Icc 1 x).filter Nat.Prime
def progression (x : ℕ) := (primes x).filter fun p => 64 ∣ p-1

def Shift (p r : ℕ) : Prop :=
  ∃ j n : ℕ, Odd n ∧ p-1 = 2^(j+1)*(r*n)

def Usable (p r k : ℕ) : Prop :=
  ∃ j n : ℕ, Odd n ∧ p-1 = 2^(j+1)*(r*n) ∧
    ∃ b, R (8*n) b ∧ ¬16 ∣ b ∧ b*2^k ≤ 8*r

noncomputable def divisors (P : Finset ℕ) (p : ℕ) := P.filter (Shift p)
noncomputable def bad (P : Finset ℕ) (k p : ℕ) :=
  (divisors P p).filter fun r => ¬Usable p r k

def LowCount (x : ℕ) (P : Finset ℕ) (S ε : ℝ) : Prop :=
  (((primes x).filter fun p => ((divisors P p).card:ℝ) < S).card : ℝ) ≤
    ε/2*(x/Real.log x)

def BadCount (x k : ℕ) (P : Finset ℕ) (S ε : ℝ) : Prop :=
  ∑ p ∈ primes x, ((bad P k p).card:ℝ) ≤ S*(ε/2*(x/Real.log x))

def ShiftedCounts : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    ∃ (k : ℕ) (P : Finset ℕ) (S : ℝ), 0 < S ∧ WidthsThrough (4*x) k ∧
      (∀ r ∈ P, Auxiliary x k r) ∧ LowCount x P S ε ∧ BadCount x k P S ε

theorem lift {x p r k : ℕ} (w : WidthsThrough (4*x) k)
    (prime : p.Prime) (px : p ≤ x) (aux : Auxiliary x k r) (use : Usable p r k) :
    H (4096*p) ∧ (64 ∣ p-1 → H (4*p)) := by
  obtain ⟨j,n,on,eq,b,rb,val,fit⟩ := use
  obtain ⟨pr,odd,rx,res⟩ := aux
  have rp := pr.two_le
  have pp := prime.two_le
  have np := on.pos
  have mul := Nat.le_mul_of_pos_left n pr.pos
  have le := Nat.le_mul_of_pos_left (r*n) (by positivity : 0 < 2^(j+1))
  obtain ⟨i,ik,rd⟩ := w (4*n) (by omega) (by omega)
  rw [show 2*(4*n) = 8*n by ring] at rd
  have hh := eightPrime pr odd (w.hadamard (v := r-1) (by omega) (by omega) res)
  have hm := order64 rb rd (gcd_width val) ((Nat.mul_le_mul_left b
    (Nat.pow_le_pow_right (by decide : 0 < 2) ik)).trans fit) hh
  have po : Odd p := prime.odd_of_ne_two (by have := Nat.le_mul_of_pos_right r np; omega)
  refine ⟨prime4096_of_odd_part prime po eq hm,?_⟩
  intro div
  rw [eq] at div
  have cop : Nat.Coprime 64 (r*n) := (Nat.coprime_two_left.mpr (odd.mul on)).pow_left 6
  have high : 6 ≤ j+1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_dvd (by positivity) (cop.dvd_of_dvd_mul_right div))
  apply auxiliaryPrime prime po
  rw [eq,show j+1 = j+1-6+6 by omega,pow_add,mul_assoc]
  exact (sylvester _).mul hm

noncomputable def misses (x : ℕ) := (primes x).filter fun p =>
  ¬(H (4096*p) ∧ (64 ∣ p-1 → H (4*p)))

theorem shifted_transfer (est : ShiftedCounts) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      ((misses x).card:ℝ) ≤ ε*(x/Real.log x) := by
  intro ε ep
  filter_upwards [est ε ep] with x h
  obtain ⟨k,P,S,sp,w,aux,low,high⟩ := h
  let D := (primes x).filter fun p => ((divisors P p).card:ℝ) < S
  let T := misses x \ D
  have sub : T ⊆ primes x := (sdiff_subset).trans (filter_subset _ _)
  have main : (T.card:ℝ)*S ≤ S*(ε/2*(x/Real.log x)) := by
    calc
      _ = ∑ _ ∈ T, S := by simp
      _ ≤ ∑ p ∈ T, ((bad P k p).card:ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨ht,nd⟩ := mem_sdiff.mp hp
        obtain ⟨mem,no⟩ := mem_filter.mp ht
        obtain ⟨int,prime⟩ := mem_filter.mp mem
        have eq : bad P k p = divisors P p := by
          apply filter_true_of_mem
          intro r hr yes
          exact no (lift w prime (mem_Icc.mp int).2 (aux r (mem_filter.mp hr).1) yes)
        rw [eq]
        exact le_of_not_gt fun lt => nd (mem_filter.mpr ⟨mem,lt⟩)
      _ ≤ ∑ p ∈ primes x, ((bad P k p).card:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ _ := high
  have bound : (T.card:ℝ) ≤ ε/2*(x/Real.log x) :=
    le_of_mul_le_mul_right (by rwa [mul_comm S] at main) sp
  have size : ((misses x).card:ℝ) ≤ T.card + (D.card:ℝ) := by
    exact_mod_cast (show (misses x).card ≤ T.card + D.card from
      (card_le_card (show misses x ⊆ T ∪ D from fun p hp => by
        by_cases h : p ∈ D
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩))).trans (card_union_le _ _))
  change (D.card:ℝ) ≤ _ at low
  linarith only [size,low,bound]

theorem prime_targets (est : ShiftedCounts) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) := by
  intro ε ep
  filter_upwards [shifted_transfer est ε ep] with x h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨mem,no⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem,fun y => no y.1⟩

def ProgressionCount : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c*(x/Real.log x) ≤ (progression x).card

theorem primes_one_mod_64 (est : ShiftedCounts) (pnt : ProgressionCount) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card := by
  obtain ⟨c,cp,pc⟩ := pnt
  intro ε ep
  filter_upwards [shifted_transfer est (ε*c) (by positivity),pc] with x h hpc
  rw [mul_assoc] at h
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_left hpc ep.le))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨mem,no⟩ := mem_filter.mp hp
  obtain ⟨mp,dvd⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨mp,fun y => no (y.2 dvd)⟩

end Young.Results
