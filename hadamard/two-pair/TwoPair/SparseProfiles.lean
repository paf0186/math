module

public import TwoPair.Profiles

/-!
# Propagating the translation obstruction through split products
-/

@[expose] public section

namespace TwoPair.Sparse

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  [DecidableEq G] [DecidableEq H] {f : Fin 4 → G → ℤ} {g : Fin 4 → H → ℤ}

def tweak (d : ℤ) (w : Fin 4 → G → ℤ) (i : Fin 4) (x : G) :=
  if x = 0 then d else w i x

/-- The test with either central sign is useful for the subsequent rotations. -/
def Robust (f : Fin 4 → G → ℤ) := ∀ d : ℤ, IsSign d → Separated (tweak d (words f))

theorem Robust.separated (hr : Robust f) (hf : Encoded f) : Separated (words f) := by
  have h : tweak 1 (words f) = words f := by
    funext i x
    by_cases hx : x = 0
    · have he : (fun j => f j 0) = vec none := funext hf.centre
      rw [tweak,ite_eq_left hx,hx,words,he]
      rfl
    · rw [tweak,ite_eq_right hx]
  exact h ▸ hr 1 (.inl rfl)

private theorem proportional : ∀ p q : Letter, (p = none ↔ q = none) →
    (∀ i, 4 ∣ 0 - vec p i - vec q i) →
    ∃ b : Bool, ∀ i, vec q i = (if b then (-1:ℤ) else 1) * vec p i := by decide +kernel

private theorem local_scale : ∀ p q r : Letter, ∀ b : Bool,
    (∀ i, vec q i = (if b then (-1:ℤ) else 1) * vec p i) →
    ∀ i, decode (combine (vec q) (vec r)) i =
      (if b then (-1:ℤ) else 1) * decode (combine (vec p) (vec r)) i := by decide +kernel

variable [Fintype G]

/-- The sign may reverse at x. The active sparse coordinate may not. -/
theorem Flat.scale (hf : Flat f) (x : G) :
    ∃ b : Bool, ∀ i, f i (-x) = (if b then (-1:ℤ) else 1) * f i x := by
  by_cases hx : x=0
  · exact ⟨false,by simp [hx]⟩
  obtain ⟨p,hp,e⟩ := hf.enc x
  obtain ⟨q,hq,u⟩ := hf.enc (-x)
  have h (i) := hf.enc.residue i hx
  simp only [hf.perfect,energy,ite_eq_right hx] at h
  have ep (i) : f i x = vec p i := congrFun e i
  have eq (i) : f i (-x) = vec q i := congrFun u i
  simp only [ep,eq] at h ⊢
  exact proportional p q (by simp [hp,hq]) h

omit [DecidableEq H] in
theorem Flat.scale_join (hf : Flat f) (hg : Encoded g) (x : G) :
    ∃ b : ℤ, IsSign b ∧ ∀ i y, words (join f g) i (-x,y) = b * words (join f g) i (x,y) := by
  obtain ⟨b,hb⟩ := hf.scale x
  refine ⟨if b then -1 else 1,by unfold IsSign; cases b <;> decide,?_⟩
  intro i y
  obtain ⟨p,_,e⟩ := hf.enc x
  obtain ⟨q,_,u⟩ := hf.enc (-x)
  obtain ⟨r,_,v⟩ := hg y
  have he : ∀ j, vec q j = (if b then (-1:ℤ) else 1) * vec p j := by
    intro j
    rw [← u,← e]
    exact hb j
  simp only [words,join,e,u,v,local_scale p q r b he]

theorem Flat.agreement (ho : Odd (Fintype.card G)) (hf : Flat f) (hg : Encoded g)
    {d : ℤ} (hd : IsSign d) (i j : Fin 4)
    (he : agrees (tweak d (words (join f g)) i) (tweak d (words (join f g)) j)) :
    agrees (tweak d (words g) i) (tweak d (words g) j) := by
  let v := tweak d (words (join f g))
  have sign (k p) : IsSign (v k p) := by
    dsimp only [v,tweak]
    split
    · exact hd
    · exact (hf.enc.mul hg).sign _ _
  have eq (k : Fin 4) (x : G) (y z : H) :
      v k (-x,y) * v k (-x,z) = v k (x,y) * v k (x,z) := by
    by_cases hx : x=0
    · rw [hx,neg_zero]
    obtain ⟨b,hb,e⟩ := hf.scale_join hg x
    simp only [v,tweak,Prod.mk_eq_zero,neg_eq_zero,hx,false_and,↓reduceIte,e]
    rw [mul_mul_mul_comm,hb.sq,one_mul]
  have h := agrees.axis ho (sign i) (sign j) (eq i) (eq j) he
  simp only [v,tweak,Prod.mk_eq_zero,true_and,words,hf.enc.axis_right hg] at h
  exact h

theorem Robust.mul (hr : Robust g) (ho : Odd (Fintype.card G)) (hf : Flat f) (hg : Encoded g) :
    Robust (join f g) := by
  intro d hd
  exact ⟨fun e => (hr d hd).1 (hf.agreement ho hg hd _ _ e),
    fun e => (hr d hd).2 (hf.agreement ho hg hd _ _ e)⟩

end TwoPair.Sparse
