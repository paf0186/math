import Young.DivisorSum

open Finset Filter
namespace Young.Sieve

def modulus (s h : ℕ) := 2*h*2^(Nat.log 2 s)

def members (s h r : ℕ) := (small (2^s)).filter fun x =>
  h ∣ slope x ∧ x.1 % modulus s h = r

noncomputable def mass (s h : ℕ) (C : ℝ) (k : ℕ) :=
  C*((2:ℝ)^s)^2 * G h^k / ((h:ℝ)^2*(s:ℝ)^4)

def distance (x y : ℕ × ℕ) := x.2-y.2 + (y.2-x.2)

def ClassBound (s h r : ℕ) (m : ℝ) : Prop :=
  let T := members s h r
  (∑ x ∈ T, G (slope x)^3) ≤ m ∧
    ∀ y ∈ T, (∑ x ∈ T, G (distance x y)^3) ≤ m

theorem class_energy {s h r : ℕ} {m : ℝ} (bound : ClassBound s h r m) :
    ∑ z ∈ members s h r ×ˢ members s h r,
      (h:ℝ)*G (slope z.1 * slope z.2 * distance z.1 z.2) ≤ h*m^2 := by
  let T := members s h r
  obtain ⟨first,second⟩ := bound
  have cnt : (T.card:ℝ) ≤ m := by
    apply le_trans _ first
    simpa using (sum_le_sum (s := T) (f := fun _ => (1:ℝ)) (g := fun x => G (slope x)^3)
      (fun x _ => one_le_pow₀ (one_le_G _)))
  have mp := (Nat.cast_nonneg T.card (α := ℝ)).trans cnt
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_product, sum_comm]
  calc
    _ ≤ ∑ y ∈ T, (m + T.card*G (slope y)^3 + m)/3 := by
      apply sum_le_sum
      intro y hy
      apply le_trans (sum_le_sum (fun x _ => G_mul_mul_le (slope x) (slope y) (distance x y)))
      rw [← sum_div,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
      exact div_le_div_of_nonneg_right (add_le_add (add_le_add_left first _) (second y hy)) (by norm_num)
    _ ≤ m^2 := by
      rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      have ft : ∑ y ∈ T, G (slope y)^3 ≤ m := first
      nlinarith [mul_le_mul_of_nonneg_left ft (Nat.cast_nonneg T.card),
        mul_le_mul_of_nonneg_right cnt mp]

theorem group_bound {s h : ℕ} {m : ℝ} (hp : 0 < h)
    (hb : ∀ r < modulus s h, ClassBound s h r m) :
    ∑ z ∈ groupAt s h, weight z ≤ (modulus s h:ℝ)*(h*m^2) := by
  let color (z : Pair) := z.1.1 % modulus s h
  have maps (z) (_ : z ∈ groupAt s h) : color z ∈ range (modulus s h) :=
    mem_range.mpr (Nat.mod_lt _ (by unfold modulus; positivity))
  rw [← sum_fiberwise_of_maps_to maps]
  have le (r) (hr : r ∈ range (modulus s h)) :
      ∑ z ∈ groupAt s h with color z = r, weight z ≤ (h:ℝ)*m^2 := by
    apply le_trans _ (class_energy (hb r (mem_range.mp hr)))
    have sub : ((groupAt s h).filter fun z => color z = r) ⊆ members s h r ×ˢ members s h r := by
      intro z hz
      obtain ⟨h1,col⟩ := mem_filter.mp hz
      obtain ⟨hz',eq⟩ := mem_filter.mp h1
      obtain ⟨hz'',_,congr⟩ := mem_filter.mp hz'
      obtain ⟨x,y⟩ := mem_product.mp hz''
      rw [eq] at congr
      have l : h ∣ slope z.1 := eq ▸ Nat.gcd_dvd_left (slope z.1) (slope z.2)
      have u : h ∣ slope z.2 := eq ▸ Nat.gcd_dvd_right (slope z.1) (slope z.2)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨x,l,col⟩,mem_filter.mpr ⟨y,u,Eq.trans (Eq.symm congr) col⟩⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
      (fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (G_nonneg _)))
    apply sum_le_sum
    intro z hz
    unfold weight
    rw [(mem_filter.mp (mem_filter.mp hz).1).2]
    exact le_rfl
  simpa using sum_le_sum le

def ClassEstimates : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ h : ℕ, 0 < h → h^10 < 2^s →
    ∀ r < modulus s h, ClassBound s h r (mass s h C k)

theorem small_of_classes (est : ClassEstimates) : SmallDivisors := by
  obtain ⟨C,k,hc,e⟩ := est
  refine ⟨2*C^2,k*2,by positivity,?_⟩
  filter_upwards [e,eventually_ge_atTop 1] with s u sp
  intro h hp sm
  have pos : 0 < (s:ℝ) := by exact_mod_cast sp
  have ph : 0 < (h:ℝ) := by exact_mod_cast hp
  have modle : (modulus s h:ℝ) ≤ 2*h*s := by
    exact_mod_cast Nat.mul_le_mul_left (2*h) (Nat.pow_log_le_self 2 (show s ≠ 0 by omega))
  apply (group_bound hp (u h hp sm)).trans
  calc
    _ ≤ 2*h*s*(h*(mass s h C k)^2) := mul_le_mul_of_nonneg_right modle (by positivity)
    _ = _ := by
      rw [mass,volume,pow_mul]
      field_simp

def outer (s h r : ℕ) := (Icc (2^s) (2*2^s)).filter fun u =>
  Odd u ∧ (2*u-1).Prime ∧ u % modulus s h = r

def inner (s h u : ℕ) := (Icc (2*2^s) (3*2^s)).filter fun v =>
  Odd v ∧ (2*v-1).Prime ∧ (2*(u+2*v)-1).Prime ∧ h ∣ u+2*v

def arg (b : Option ℕ) (u v : ℕ) :=
  match b with
  | none => u+2*v
  | some w => v-w + (w-v)

noncomputable def factor (s h : ℕ) (C : ℝ) (k : ℕ) :=
  C*(2:ℝ)^s * G h^k / ((h:ℝ)*(s:ℝ)^2)

def WeightedSieves : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ h : ℕ, 0 < h → h^10 < 2^s →
    ∀ r < modulus s h, (outer s h r).Nonempty → Odd h →
      (∑ u ∈ outer s h r, G (2*u+1)) ≤ factor s h C k ∧
      ∀ u ∈ outer s h r, ∀ b : Option ℕ, (∀ w, b = some w → w ≤ 3*2^s) →
        (∑ v ∈ inner s h u, G (arg b u v)^3) ≤ factor s h C k * G (2*u+1)

theorem sum_members (s h r : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ x ∈ members s h r, f x.1 x.2 =
      ∑ u ∈ outer s h r, ∑ v ∈ inner s h u, f u v := by
  unfold members small outer inner
  rw [sum_filter, sum_filter, sum_product, sum_filter]
  simp only [slope,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : Odd u ∧ (2*u-1).Prime ∧ u % modulus s h = r
  · simp [hu.1,hu.2.1,hu.2.2]
    apply sum_congr rfl
    intro v _
    split_ifs <;> tauto
  · rw [if_neg hu]
    apply sum_eq_zero
    intro v _
    split
    · rename_i cond
      exact if_neg (fun dv => hu ⟨cond.1,cond.2.2.1,dv.2⟩)
    · rfl

theorem classes_of_weighted (est : WeightedSieves) : ClassEstimates := by
  obtain ⟨C,k,hc,e⟩ := est
  refine ⟨C^2,k*2,by positivity,?_⟩
  filter_upwards [e] with s hs
  intro h hp sm r hr
  have gp := G_nonneg h
  have mp : 0 ≤ mass s h (C^2) (k*2) := by unfold mass; positivity
  rcases (members s h r).eq_empty_or_nonempty with empty|⟨z,hz⟩
  · simp [ClassBound,empty,mp]
  obtain ⟨pair,dv,res⟩ := mem_filter.mp hz
  obtain ⟨bounds,ou,_,pu,_⟩ := mem_filter.mp pair
  have outh : z.1 ∈ outer s h r :=
    mem_filter.mpr ⟨(mem_product.mp bounds).1,ou,pu,res⟩
  have oh := (ou.add_even (even_two_mul z.2)).of_dvd_nat dv
  obtain ⟨a,b⟩ := hs h hp sm r hr ⟨_,outh⟩ oh
  have key (w : Option ℕ) (hw : ∀ v, w = some v → v ≤ 3*2^s) :
      ∑ x ∈ members s h r, G (arg w x.1 x.2)^3 ≤ mass s h (C^2) (k*2) := by
    rw [sum_members s h r (fun u v => G (arg w u v)^3)]
    calc
      _ ≤ ∑ u ∈ outer s h r, factor s h C k * G (2*u+1) :=
        sum_le_sum fun u hu => b u hu w hw
      _ ≤ factor s h C k * factor s h C k := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left a (by unfold factor; positivity)
      _ = _ := by rw [mass,factor,pow_mul]; ring
  refine ⟨key none (by simp),?_⟩
  intro y hy
  apply key (some y.2)
  rintro v e
  obtain rfl := Option.some.inj e
  exact (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1).2).2

end Young.Sieve
