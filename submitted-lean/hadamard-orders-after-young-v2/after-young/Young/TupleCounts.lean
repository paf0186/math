import Young.Results
import Young.Construction
import Young.Smooth

open Filter Finset
open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
namespace Young.Tuples
open Young.Results
open scoped Classical

noncomputable def scale (C x : ℕ) : ℕ := C*3^logStar ((8*x:ℕ):ℝ)

def TupleAt (n r k : ℕ) : Prop :=
  ∃ t : Triple, t.value = n ∧ t.Valid (2^k) ∧ t.width*2^k ≤ 8*r

theorem width_of_valid {x k : ℕ} {t : Triple} (w : WidthsThrough x k)
    (nx : t.value ≤ x) (valid : t.Valid (2^k)) : R (8*t.value) t.width := by
  have se := valid.sideEq
  have up := valid.ou.pos
  have vp := valid.ov.pos
  have uv : t.u < t.value := by
    have : t.u + 2*t.v ≤ t.q*(t.u + 2*t.v) := Nat.le_mul_of_pos_left _ valid.pq.pos
    change t.u < t.q*(t.u + 2*t.v) + 2*t.v
    omega
  have pos : 0 < t.side := by omega
  have hh := w.hadamard (v := t.side) pos (by omega) valid.residue
  exact pairConstruction t _ valid hh

theorem TupleAt.width {x n r k : ℕ} (w : WidthsThrough x k) (nx : n ≤ x)
    (h : TupleAt n r k) : ∃ b, R (8*n) b ∧ ¬16 ∣ b ∧ b*2^k ≤ 8*r := by
  obtain ⟨t,rfl,valid,fit⟩ := h
  exact ⟨t.width,width_of_valid w nx valid,valid.widthVal,fit⟩

theorem widths_mono {x y k : ℕ} (w : WidthsThrough y k) (le : x ≤ y) :
    WidthsThrough x k :=
  fun m hm mx => w m hm (mx.trans le)

theorem widths_scale {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) :
    ∃ C : ℕ, ∀ x : ℕ, WidthsThrough (8*x) (scale C x) := by
  obtain ⟨C,w⟩ := widths_of_smooth smooth
  exact ⟨C,fun x => w (8*x)⟩

noncomputable def exceptions (x k p : ℕ) :=
  (Icc 1 (2*x)).filter fun n => Odd n ∧ x ≤ p*n ∧ p*n ≤ 2*x ∧ ¬TupleAt n p k

def AlmostTuples : Prop :=
  ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ, 8 ≤ ε*recip P ∧
    ∀ p ∈ P, p.Prime ∧ Odd p ∧ p ≤ x ∧ 2*2^(scale C x) ∣ p-1 ∧
      ((exceptions x (scale C x) p).card : ℝ) ≤ ε/4*x*(1/(p:ℝ))

theorem exceptions_sub {x k p : ℕ} (w : WidthsThrough (8*x) k) :
    Almost.exceptions x k p ⊆ exceptions x k p := by
  intro n hn
  obtain ⟨int,on,lo,hi,no⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨int,on,lo,hi,fun t => no ?_⟩
  exact t.width w (by have := (mem_Icc.mp int).2; omega)

theorem almostCounts {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) (h : AlmostTuples) :
    AlmostCounts := by
  obtain ⟨C,w⟩ := widths_scale smooth
  intro ε ep
  filter_upwards [h C ε ep] with x hx
  obtain ⟨P,large,ok⟩ := hx
  refine ⟨scale C x,P,w x,large,fun p hp => ?_⟩
  obtain ⟨pr,odd,px,res,bound⟩ := ok p hp
  exact ⟨pr,odd,px,res,le_trans (by exact_mod_cast card_le_card (exceptions_sub (w x))) bound⟩

def Usable (p r k : ℕ) : Prop :=
  ∃ j n : ℕ, Odd n ∧ p-1 = 2^(j+1)*(r*n) ∧ TupleAt n r k

noncomputable def bad (P : Finset ℕ) (k p : ℕ) :=
  (divisors P p).filter fun r => ¬Usable p r k

def BadCount (x k : ℕ) (P : Finset ℕ) (S ε : ℝ) : Prop :=
  ∑ p ∈ primes x, ((bad P k p).card:ℝ) ≤ S*(ε/2*(x/Real.log x))

def ShiftedTuples : Prop :=
  ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    ∃ (P : Finset ℕ) (S : ℝ), 0 < S ∧ (∀ r ∈ P, Auxiliary x (scale C x) r) ∧
      LowCount x P S ε ∧ BadCount x (scale C x) P S ε

theorem bad_sub {x k p : ℕ} {P : Finset ℕ} (w : WidthsThrough (8*x) k)
    (px : p ≤ x) (aux : ∀ r ∈ P, Auxiliary x k r) :
    Results.bad P k p ⊆ bad P k p := by
  intro r hr
  obtain ⟨hd,no⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨hd,fun ⟨j,n,on,eq,t⟩ => no ⟨j,n,on,eq,?_⟩⟩
  have rp := (aux r (mem_filter.mp hd).1).1.pos
  have np := on.pos
  have le := Nat.le_mul_of_pos_left n rp
  have le2 := Nat.le_mul_of_pos_left (r*n) (by positivity : 0 < 2^(j+1))
  exact t.width w (by omega)

theorem shiftedCounts {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) (h : ShiftedTuples) :
    ShiftedCounts := by
  obtain ⟨C,w⟩ := widths_scale smooth
  intro ε ep
  filter_upwards [h C ε ep] with x hx
  obtain ⟨P,S,sp,aux,low,high⟩ := hx
  refine ⟨scale C x,P,S,sp,widths_mono (w x) (by omega),aux,low,le_trans ?_ high⟩
  apply sum_le_sum
  intro p hp
  exact_mod_cast card_le_card
    (bad_sub (w x) (mem_Icc.mp (mem_filter.mp hp).1).2 aux)

def FourTuples : Prop :=
  ∀ C : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ,
    1 ≤ recip P ∧ ∀ p ∈ P, Auxiliary x (scale C x) p ∧
      ∃ V : Finset ℕ, c*x*(1/(p:ℝ)) ≤ V.card ∧
        ∀ n ∈ V, Odd n ∧ p*n ≤ x ∧ ∃ d, FourTuple n d ∧ d*2^(scale C x) ≤ p

theorem fourCounts {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) (h : FourTuples) :
    FourCounts := by
  obtain ⟨C,w⟩ := widths_scale smooth
  obtain ⟨c,hc,e⟩ := h C
  refine ⟨c,hc,?_⟩
  filter_upwards [e] with x hx
  obtain ⟨P,large,ok⟩ := hx
  exact ⟨scale C x,P,widths_mono (w x) (by omega),large,ok⟩

end Young.Tuples
