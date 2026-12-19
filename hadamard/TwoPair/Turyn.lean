module

public import TwoPair.Sparse

/-!
# A split variant of Turyn multiplication

Compare R. J. Turyn, *A special class of Williamson matrices and difference
sets*, J. Combin. Theory A 36 (1984). Here only the left factor has individual
delta correlations. The output satisfies the two equations required of the
right factor, allowing successive applications.
-/

@[expose] public section

namespace TwoPair.Sparse

def numerator (u v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![u 0 * (v 0 + v 2) + u 1 * (v 0 - v 2),
    u 0 * (v 1 - v 3) + u 1 * (v 1 + v 3),
    u 2 * (v 2 + v 0) + u 3 * (v 2 - v 0),
    u 2 * (v 3 - v 1) + u 3 * (v 3 + v 1)]

def combine (u v : Fin 4 → ℤ) (i : Fin 4) := numerator u v i / 2

private theorem table : ∀ p q : Letter, ∃ r : Letter, (r = none ↔ p = none ∧ q = none) ∧
    ∀ i, combine (vec p) (vec q) i = vec r i := by decide +kernel

private theorem double : ∀ p q i, combine (vec p) (vec q) i + combine (vec p) (vec q) i =
    numerator (vec p) (vec q) i := by decide +kernel

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {f : Fin 4 → G → ℤ} {g : Fin 4 → H → ℤ}

def join (f : Fin 4 → G → ℤ) (g : Fin 4 → H → ℤ) (i : Fin 4) (p : G × H) :=
  combine (fun j => f j p.1) (fun j => g j p.2) i

theorem Encoded.mul (hf : Encoded f) (hg : Encoded g) : Encoded (join f g) := by
  rintro ⟨x,y⟩
  obtain ⟨p,hp,e⟩ := hf x
  obtain ⟨q,hq,k⟩ := hg y
  obtain ⟨r,hr,h⟩ := table p q
  refine ⟨r,by rw [hr,hp,hq]; simp [Prod.mk_eq_zero],?_⟩
  change combine (fun j => f j x) (fun j => g j y) = vec r
  rw [e,k]
  exact funext h

theorem Encoded.twice (hf : Encoded f) (hg : Encoded g) (i : Fin 4) :
    join f g i + join f g i =
      fun p => numerator (fun j => f j p.1) (fun j => g j p.2) i := by
  funext w
  obtain ⟨x,y⟩ := w
  obtain ⟨p,_,e⟩ := hf x
  obtain ⟨q,_,k⟩ := hg y
  simp only [Pi.add_apply, join, e, k, double]

variable [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

theorem energy_prod (x : G) (y : H) : energy (x,y) = energy x * energy y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [energy,hx,hy,Fintype.card_prod,Prod.mk_eq_zero]

/-- One block row. The mixed correlations cancel using amicability on the left
and equal *sums* of correlations on the right. -/
theorem row (u v : G → ℤ) (a b c d : H → ℤ) (w z : G × H → ℤ) (x : G) (y : H)
    (hw : w+w = box u (a+c) + box v (a-c))
    (hz : z+z = box u (b-d) + box v (b+d))
    (hu : corr u u x = energy x) (hv : corr v v x = energy x)
    (ha : corr u v x = corr v u x)
    (h₁ : corr a a y + corr b b y = 2 * energy y)
    (h₂ : corr c c y + corr d d y = 2 * energy y) :
    corr w w (x,y) + corr z z (x,y) = 2 * energy (x,y) := by
  have e : corr (w+w) (w+w) (x,y) + corr (z+z) (z+z) (x,y) =
      8 * (energy x * energy y) := by
    rw [hw,hz]
    simp only [corr_add_left,corr_add_right,corr_box,corr_sub_left,corr_sub_right,hu,hv,ha]
    rw [show corr a a y = 2 * energy y - corr b b y by omega,
      show corr c c y = 2 * energy y - corr d d y by omega]
    ring
  simp only [corr_add_left,corr_add_right] at e
  rw [energy_prod]
  omega

theorem Flat.mul (hf : Flat f) (hg : Split g) : Split (join f g) := by
  refine ⟨hf.enc.mul hg.enc, ?_, ?_⟩
  · rintro ⟨x,y⟩
    exact row (f 0) (f 1) (g 0) (g 1) (g 2) (g 3) _ _ x y (hf.enc.twice hg.enc 0)
      (hf.enc.twice hg.enc 1) (hf.perfect 0 x) (hf.perfect 1 x) (hf.left x) (hg.left y) (hg.right y)
  · rintro ⟨x,y⟩
    exact row (f 2) (f 3) (g 2) (g 3) (g 0) (g 1) _ _ x y (hf.enc.twice hg.enc 2)
      (hf.enc.twice hg.enc 3) (hf.perfect 2 x) (hf.perfect 3 x) (hf.right x) (hg.right y) (hg.left y)

theorem Flat.paired (hf : Flat f) (hg : Split g) : Hyp 0 (words (join f g)) :=
  (hf.mul hg).paired

end TwoPair.Sparse
