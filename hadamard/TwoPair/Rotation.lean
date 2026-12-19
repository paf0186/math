module

public import TwoPair.Sparse

/-!
# Two independent rotations

A sparse split factor can multiply a complementary sign quadruple with
a common cut. The result still qualifies as a two-pair input.
-/

@[expose] public section

namespace TwoPair.Sparse

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def rotate (a b : G → ℤ) (u v : H → ℤ) (i : Bool) : G × H → ℤ :=
  if i then box a v + box b (reflected 0 u) else box a u - box b (reflected 0 v)

def raw (f : Fin 4 → G → ℤ) (g : Fin 4 → H → ℤ) : Fin 4 → G × H → ℤ :=
  let r := rotate (keep (f 0) (f 1)) (drop (f 0) (f 1)) (g 0) (g 1)
  let s := rotate (keep (f 2) (f 3)) (drop (f 2) (f 3)) (g 2) (g 3)
  ![r false, r true, s false, s true]

def extend (f : Fin 4 → G → ℤ) (g : Fin 4 → H → ℤ) : Fin 4 → G × H → ℤ :=
  words (raw f g)

variable [Fintype G] [Fintype H]
  {f : Fin 4 → G → ℤ} {g : Fin 4 → H → ℤ}

theorem norm_rotate (a b : G → ℤ) (u v : H → ℤ) (x : G) (y : H) :
    let r := rotate a b u v
    corr (r false) (r false) (x,y) + corr (r true) (r true) (x,y) =
      (corr a a x + corr b b x) * (corr u u y + corr v v y) := by
  simp only [rotate, Bool.false_eq_true, ↓reduceIte, corr_add_left, corr_add_right,
    corr_sub_left, corr_sub_right, corr_box, corr_reflected]
  simp only [corr_reflected_left, corr_reflected_right]
  ring

variable [DecidableEq H]

theorem raw_total (hf : Signs f) (hg : Split g) (x : G) (y : H) :
    total (raw f g) (x,y) = total f x * energy y := by
  simp only [raw,total_four]
  rw [add_assoc (_+_) _ _, norm_rotate, norm_rotate, hg.left,hg.right]
  rw [total,Fin.sum_univ_four,add_assoc (_+_) _ _,← cut_corr _ _ (hf 0) (hf 1),
    ← cut_corr _ _ (hf 2) (hf 3)]
  ring

namespace Local

def turn (a b : ℤ) (sw : Bool) (w : Fin 4 → ℤ) : Fin 4 → ℤ :=
  if sw then ![-(a*w 1),a*w 0,-(b*w 3),b*w 2] else ![a*w 0,a*w 1,b*w 2,b*w 3]

def side (w : Fin 4 → ℤ) (i : Fin 4) := decode w i * decode w (i+1)

def OK (p : Letter) (sw : Bool) (q : Fin 4 → ℤ) : Prop :=
  2 ∣ q 0 + q 1 + q 2 + q 3 ∧ (∀ i, IsSign (decode q i)) ∧
    side q 0 = (if p = none then (if sw then -1 else 1) else side (vec p) 0) ∧
    side q 2 = (if p = none then (if sw then -1 else 1) else side (vec p) 2)

theorem ok (p : Letter) (sw : Bool) {a b : ℤ} (ha : IsSign a) (hb : IsSign b) :
    OK p sw (turn a b sw (vec p)) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> revert p sw <;>
    unfold OK IsSign <;> decide +kernel

theorem dot (a b : Fin 4 → ℤ) (ha : 2 ∣ a 0 + a 1 + a 2 + a 3)
    (hb : 2 ∣ b 0 + b 1 + b 2 + b 3) :
    (∑ i, decode a i * decode b i) = ∑ i, a i * b i := by
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  have e : a 3 = 2*((a 0 + a 1 + a 2 + a 3)/2) - a 0 - a 1 - a 2 := by omega
  have k : b 3 = 2*((b 0 + b 1 + b 2 + b 3)/2) - b 0 - b 1 - b 2 := by omega
  unfold decode
  generalize (a 0 + a 1 + a 2 + a 3)/2 = s at *
  generalize (b 0 + b 1 + b 2 + b 3)/2 = t at *
  rw [e,k]
  ring

end Local

open Local

omit [Fintype G] [Fintype H] [DecidableEq H] [AddCommGroup G] in
theorem local_shape (hf : Signs f) (hc : CommonCut f) (hg : Encoded g) (x : G) (y : H) :
    ∃ (p : Letter) (sw : Bool) (t : H), (p = none ↔ y = 0) ∧
      (sw = true ↔ f 0 x ≠ f 1 x) ∧ (t = y ∨ t = -y) ∧ (fun i => g i t) = vec p ∧
      OK p sw (fun i => raw f g i (x,y)) := by
  have eq := eq_iff_prod (hf 0 x) (hf 1 x) (hf 2 x) (hf 3 x) (hc x)
  by_cases h : f 0 x = f 1 x
  · obtain ⟨p,hp,e⟩ := hg y
    refine ⟨p,false,y,hp,by simp [h],.inl rfl,e,?_⟩
    have u := ok p false (hf 0 x) (hf 2 x)
    rw [← e] at u
    have w : (fun i => raw f g i (x,y)) =
        turn (f 0 x) (f 2 x) false (fun i => g i y) := by
      simp [raw,rotate,keep,drop,box,turn,h,eq.mp h]
      funext i; rw [Subsingleton.elim i 0]; rfl
    exact w.symm ▸ u
  · obtain ⟨p,hp,e⟩ := hg (-y)
    refine ⟨p,true,-y,by simp [hp],by simp [h],.inr rfl,e,?_⟩
    have u := ok p true (hf 0 x) (hf 2 x)
    rw [← e] at u
    have w : (fun i => raw f g i (x,y)) =
        turn (f 0 x) (f 2 x) true (fun i => g i (-y)) := by
      simp [raw,rotate,keep,drop,box,reflected,turn,h,mt eq.mpr h]
      funext i; rw [Subsingleton.elim i 0]; rfl
    exact w.symm ▸ u

variable {h : G}

omit [Fintype G] [Fintype H] [DecidableEq H] [AddCommGroup G] in
theorem extend_sign (hf : Signs f) (hc : CommonCut f) (hg : Encoded g) :
    Signs (extend f g) := by
  rintro i ⟨x,y⟩
  obtain ⟨_,_,_,_,_,_,_,u⟩ := local_shape hf hc hg x y
  exact u.2.1 i

private theorem parity_total (w : Fin 4 → G → ℤ)
    (he : ∀ x, 2 ∣ w 0 x + w 1 x + w 2 x + w 3 x) (d : G) :
    total (words w) d = total w d := by
  unfold total corr
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))
    (t := (Finset.univ : Finset G))]
  apply Fintype.sum_congr
  intro x
  exact dot (fun i => w i x) (fun i => w i (x+d)) (he _) (he _)

theorem extend_total (hf : Signs f) (hc : CommonCut f) (hg : Split g) (x : G) (y : H) :
    total (extend f g) (x,y) = total f x * energy y := by
  rw [← raw_total hf hg]
  apply parity_total
  rintro ⟨u,v⟩
  obtain ⟨_,_,_,_,_,_,_,p⟩ := local_shape hf hc hg.enc u v
  exact p.1

omit [Fintype G] [AddCommGroup G] in
theorem side_neg (hg : Split g) (i : Fin 4) (hi : i=0 ∨ i=2) (y : H) :
    side (fun j => g j (-y)) i = side (fun j => g j y) i := by
  have hv := hg.paired
  have hu : i.val / 2 = (i+1).val / 2 := by rcases hi with rfl|rfl <;> decide
  have e := (masks_iff (hv.sign i y) (hv.sign (i+1) y) (hv.sign i (0-y))
    (hv.sign (i+1) (0-y))).mp (hv.masks _ _ hu y)
  rw [zero_sub] at e
  exact e.symm

omit [Fintype G] [AddCommGroup G] in
/-- The cut on the central slice is inherited from the first input. Every
other slice has the two cuts supplied by the second input. -/
theorem extend_cut (hf : Signs f) (hc : CommonCut f) (hg : Split g)
    (i : Fin 4) (hi : i=0 ∨ i=2) (x : G) (y : H) :
    extend f g i (x,y) * extend f g (i+1) (x,y) =
      if y=0 then (if f 0 x = f 1 x then 1 else -1) else side (fun j => g j y) i := by
  obtain ⟨p,sw,t,hp,hs,ht,e,u⟩ := local_shape hf hc hg.enc x y
  have eq : side (fun j => raw f g j (x,y)) i =
      if p = none then (if sw then -1 else 1) else side (vec p) i := by
    rcases hi with rfl|rfl
    · exact u.2.2.1
    · exact u.2.2.2
  change side (fun j => raw f g j (x,y)) i = _
  rw [eq, ← e]
  by_cases hy : y=0
  · rw [ite_eq_left (hp.mpr hy),ite_eq_left hy]
    simp [hs]
  rw [ite_eq_right (mt hp.mp hy),ite_eq_right hy]
  rcases ht with rfl|rfl
  · rfl
  · exact side_neg hg i hi _

/-- A multiplication where the output can still be used as a paired input. -/
theorem extend_paired (hf : Hyp h f) (hc : CommonCut f) (hg : Split g) :
    Hyp (h,0) (extend f g) := by
  have hs := extend_sign hf.sign hc hg.enc
  refine ⟨hs,?_,?_⟩
  · rintro ⟨x,y⟩ he
    change total (extend f g) (x,y) = 0
    rw [extend_total hf.sign hc hg]
    by_cases hx : x=0
    · have hy : y ≠ 0 := fun hy => he (Prod.ext hx hy)
      rw [energy,ite_eq_right hy,mul_zero]
    rw [hf.complementary.zero _ hx,zero_mul]
  rintro i j hij ⟨x,y⟩
  have hpair (k : Fin 4) (hk : k = 0 ∨ k = 2) :
      extend f g k (x,y) * extend f g k ((h,0)-(x,y)) =
      extend f g (k+1) (x,y) * extend f g (k+1) ((h,0)-(x,y)) := by
    apply (masks_iff (hs _ _) (hs _ _) (hs _ _) (hs _ _)).mpr
    change _ = extend f g k (h-x,0-y) * extend f g (k+1) (h-x,0-y)
    rw [extend_cut hf.sign hc hg _ hk,zero_sub,extend_cut hf.sign hc hg _ hk,side_neg hg k hk]
    simp only [neg_eq_zero, hf.cut_eq 0 1 (by decide) x]
  have he : i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) := by omega
  have a := hpair 0 (.inl rfl)
  have b := hpair 2 (.inr rfl)
  rcases he with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | rfl | exact a | exact a.symm | exact b | exact b.symm

end TwoPair.Sparse
