module

public import TwoPair.StrictRotation
public import TwoPair.SparseProfiles

/-!
# Products over the common-cut coordinate

Start with a normalized common cut of odd length. Away from the origin
the product of the extended signs over that coordinate is the decoded
split word multiplied by one of two constants. They are selected by the
active pair of the sparse input.
-/

@[expose] public section

namespace TwoPair.Sparse

open Local Finset

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {f : Fin 4 → G → ℤ} {g : Fin 4 → H → ℤ}

def first (g : Fin 4 → H → ℤ) (y : H) := words g 0 y * words g 1 y = -1

instance (g : Fin 4 → H → ℤ) (y : H) : Decidable (first g y) := by
  unfold first
  infer_instance

private theorem scaled_turn {a b : ℤ} (ha : IsSign a) (hb : IsSign b) :
    ∀ p : Letter, p ≠ none → ∀ sw i,
      (if side (vec p) 0 = -1 then a else b) * decode (turn a b sw (vec p)) i =
        decode (turn 1 1 sw (vec p)) i := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide +kernel

omit [AddCommGroup G] in
private theorem raw_at (hf : Signs f) (hc : CommonCut f) (x : G) (y : H) :
    (fun i => raw f g i (x,y)) =
      if f 0 x = f 1 x then turn (f 0 x) (f 2 x) false (fun j => g j y)
      else turn (f 0 x) (f 2 x) true (fun j => g j (-y)) := by
  have eq := eq_iff_prod (hf 0 x) (hf 1 x) (hf 2 x) (hf 3 x) (hc x)
  by_cases h : f 0 x = f 1 x
  · simp [raw,rotate,keep,drop,box,turn,h,eq.mp h]
    funext i; rw [Subsingleton.elim i 0]; rfl
  · simp [raw,rotate,keep,drop,box,reflected,turn,h,mt eq.mpr h]
    funext i; rw [Subsingleton.elim i 0]; rfl

variable [Fintype H] [DecidableEq H]
omit [AddCommGroup G] in
theorem extend_scale (hf : Signs f) (hc : CommonCut f) (hg : Split g)
    (x : G) {y : H} (hy : y ≠ 0) (i : Fin 4) :
    (if first g y then f 0 x else f 2 x) * extend f g i (x,y) =
      if f 0 x = f 1 x then words g i y
      else decode (turn 1 1 true (fun j => g j (-y))) i := by
  have e : first g y ↔ side (fun j => g j y) 0 = -1 := Iff.rfl
  rw [extend,words,raw_at hf hc,if_congr e rfl rfl]
  by_cases h : f 0 x = f 1 x
  · obtain ⟨p,hp,ep⟩ := hg.enc y
    rw [ite_eq_left h,ite_eq_left h,words,ep,scaled_turn (hf 0 x) (hf 2 x) p (mt hp.mp hy)]
    have u : ∀ q, turn 1 1 false (vec q) = vec q := by decide +kernel
    rw [u]
  · obtain ⟨p,hp,ep⟩ := hg.enc (-y)
    rw [ite_eq_right h,ite_eq_right h,← side_neg hg 0 (.inl rfl),ep]
    exact scaled_turn (hf 0 x) (hf 2 x) p (mt hp.mp (neg_ne_zero.mpr hy)) true i

variable [Fintype G]

def value (f : Fin 4 → G → ℤ) (i : Fin 4) := ∏ x, f i x

omit [AddCommGroup G] in
theorem value_sign (hf : Signs f) (i : Fin 4) : IsSign (value f i) :=
  prod_sign (hf i)

theorem extend_fibre (ho : Odd (Fintype.card G)) (hf : Hyp 0 f) (hc : CommonCut f)
    (hz : ∀ i, f i 0 = 1) (hg : Split g) {y : H} (hy : y ≠ 0) (i : Fin 4) :
    fibre (extend f g i) y = (if first g y then value f 0 else value f 2) * words g i y := by
  let t (x : G) := if first g y then f 0 x else f 2 x
  let u (x : G) := t x * extend f g i (x,y)
  have hv : IsSign (∏ x, t x) :=
    prod_sign (by intro x; unfold t; split <;> exact hf.sign _ _)
  have hs (x) : IsSign (u x) := by
    apply IsSign.mul _ ((extend_paired hf hc hg).sign _ _)
    unfold t
    split <;> exact hf.sign _ _
  have he (x) : u (-x) = u x := by
    have h := (hf.cut_eq 0 1 (by decide) x).symm
    rw [zero_sub] at h
    simp only [u,t,extend_scale hf.sign hc hg _ hy,h]
  have e := prod_symm ho hs he
  simp only [u,prod_mul_distrib] at e
  have ht : (∏ x, t x) = if first g y then value f 0 else value f 2 := by
    unfold t
    split <;> simp_all only [value]
  have h₀ : t 0 * extend f g i (0,y) = words g i y := by
    unfold t
    simpa only [hz,↓reduceIte] using extend_scale hf.sign hc hg 0 hy i
  rw [h₀] at e
  rw [← ht,← e,← mul_assoc,hv.sq,one_mul]
  rfl



private theorem mate : ∀ p : Letter, p ≠ none →
    let w := decode (vec p)
    let t : ℤ := if w 0 * w 1 = -1 then 1 else -1
    t * w 0 = -w 1 ∧ t * w 1 = -w 0 ∧ t * w 2 = w 3 ∧ t * w 3 = w 2 := by
  decide +kernel

omit [Fintype H] [DecidableEq H] in
private theorem opposite_scale (hg : Encoded g) (a : ℤ) {y : H} (hy : y ≠ 0) :
    let t := if first g y then a else -a
    let w := words g
    t*w 0 y = -a*w 1 y ∧ t*w 1 y = -a*w 0 y ∧
      t*w 2 y = a*w 3 y ∧ t*w 3 y = a*w 2 y := by
  have h : (if first g y then a else -a) =
      a * (if first g y then (1:ℤ) else -1) := by split <;> simp
  have hm :
      let t : ℤ := if first g y then 1 else -1
      let w := words g
      t*w 0 y = -w 1 y ∧ t*w 1 y = -w 0 y ∧ t*w 2 y = w 3 y ∧ t*w 3 y = w 2 y := by
    obtain ⟨p,hp,e⟩ := hg y
    simp only [first,words,e]
    exact mate p (mt hp.mp hy)
  simp only [h,mul_assoc,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,mul_neg,neg_mul,and_self]

omit [Fintype H] in
theorem separated_of_fibre {v : Fin 4 → H → ℤ} (hg : Encoded g) (hr : Robust g)
    {a b : ℤ} (ha : IsSign a) (hb : IsSign b) (hs : IsSign (v 0 0))
    (he : v 0 0 * v 1 0 = 1) (hq : v 2 0 * v 3 0 = 1)
    (ht : v 0 0 * v 2 0 = a*b)
    (hu : ∀ y, y ≠ 0 → ∀ i, v i y = (if first g y then a else b) * words g i y) :
    Separated v := by
  have h₁ := (hs.mul_iff.mp he).symm
  have e : v 2 0 = v 0 0 * (a*b) := by rw [← ht,← mul_assoc,hs.sq,one_mul]
  have h₃ := ((IsSign.mul hs (ha.mul hb) : IsSign (v 0 0 * (a*b))).mul_iff.mp
    (by rw [← e,hq] : v 0 0 * (a*b) * v 3 0 = 1)).symm
  by_cases eq : b = a
  · subst b
    have h (i) : v i = fun y => a*tweak (a*v 0 0) (words g) i y := by
      funext y
      by_cases hy : y=0
      · rw [hy,tweak,ite_eq_left rfl,← mul_assoc,ha.sq,one_mul]
        have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
        rcases hi with rfl|rfl|rfl|rfl <;> simp [h₁,e,h₃,ha.sq]
      · rw [hu y hy,tweak,ite_eq_right hy,ite_self]
    have hz := hr _ (ha.mul hs)
    constructor
    · rw [h 0,h 3]
      exact fun k => hz.1 (agrees.signs ha ha k)
    · rw [h 1,h 2]
      exact fun k => hz.2 (agrees.signs ha ha k)
  have en : b = -a := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> omega
  subst b
  let w := tweak (-a*v 0 0) (words g)
  have h (i : Fin 4) : v i = fun y =>
      ![-a*w 1 y,-a*w 0 y,a*w 3 y,a*w 2 y] i := by
    funext y
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    by_cases hy : y=0
    · subst y
      rcases hi with rfl|rfl|rfl|rfl <;>
        simp [w,tweak,← mul_assoc,h₁,e,h₃,ha.sq]
    have ⟨p,q,r,s⟩ := opposite_scale hg a hy
    rw [hu y hy]
    rcases hi with rfl|rfl|rfl|rfl <;> simp [w,tweak,hy,p,q,r,s]
  have hz : Separated w := hr _ (ha.neg.mul hs)
  constructor
  · rw [h 0,h 3]
    exact fun k => hz.2 (agrees.signs ha.neg ha k)
  · rw [h 1,h 2]
    exact fun k => hz.1 (agrees.signs ha.neg ha k)

theorem extend_separated (ho : Odd (Fintype.card G)) (hf : Hyp 0 f) (hc : CommonCut f)
    (hz : ∀ i, f i 0 = 1) (hg : Split g) (hr : Robust g) : Separated (extend f g) := by
  let v (i) := fibre (extend f g i)
  have hs := (extend_paired hf hc hg).sign
  have e (i : Fin 4) : v 0 0 * v i 0 = value f 0 * value f i := by
    simp only [v,fibre,value,← prod_mul_distrib,extend_axis hf.sign hc hg.enc]
  have hp : v 0 0 * v 1 0 = 1 := by
    rw [e,value,value,← prod_mul_distrib]
    have w (x : G) : f 0 (-x) * f 1 (-x) = f 0 x * f 1 x := by
      rw [← zero_sub x]
      exact ((masks_iff (hf.sign 0 _) (hf.sign 1 _) (hf.sign 0 _) (hf.sign 1 _)).mp
        (hf.masks 0 1 (by decide) x)).symm
    rw [prod_symm ho (fun x => IsSign.mul (hf.sign 0 x) (hf.sign 1 x)) w,hz,hz,one_mul]
  have hq : v 2 0 * v 3 0 = 1 := by
    have w (x : G) : extend f g 2 (x,0) * extend f g 3 (x,0) =
        extend f g 0 (x,0) * extend f g 1 (x,0) :=
      ((IsSign.mul (hs _ _) (hs _ _)).mul_iff.mp
        ((extend_four hf.sign hc hg x 0).mpr rfl)).symm
    simpa only [v,fibre,← prod_mul_distrib,w] using hp
  have hv := separated_of_fibre (v:=v) hg.enc hr (value_sign hf.sign 0) (value_sign hf.sign 2)
    (prod_sign (fun x => hs 0 (x,0))) hp hq (e 2)
    (fun _ hy i => extend_fibre ho hf hc hz hg hy i)
  exact ⟨fun k => hv.1 k.fibre,fun k => hv.2 k.fibre⟩

end TwoPair.Sparse
