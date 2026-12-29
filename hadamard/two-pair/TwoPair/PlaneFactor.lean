module

public import TwoPair.DirectionSigns

/-!
# From conference eigenvectors to four sparse perfect functions
-/

@[expose] public section

namespace TwoPair.Directions

open Sparse

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def fourPlanes (d e u v : Line F → ℤ) : Fin 4 → F × F → ℤ :=
  ![plane d u,plane d (-u),plane e v,plane e (-v)]

variable {d e u v : Line F → ℤ}

private theorem local_vec {a b s t r : ℤ} (hr : IsSign r)
    (h : (IsSign a ∧ IsSign s ∧ b = 0 ∧ t = 0) ∨ (a = 0 ∧ s = 0 ∧ IsSign b ∧ IsSign t)) :
    ∃ p : Letter, p ≠ none ∧
      ∀ i, ![a+s*r, a+ -s*r, b+t*r, b+ -t*r] i = vec p i := by
  rcases h with ⟨ha,hs,rfl,rfl⟩ | ⟨rfl,rfl,hb,ht⟩
  · rcases ha with rfl|rfl <;> rcases hs with rfl|rfl <;> rcases hr with rfl|rfl <;> decide
  · rcases hb with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases hr with rfl|rfl <;> decide

theorem plane_encoded (h : Apart u v) (hd : constantOn u d) (he : constantOn v e) :
    Encoded (fourPlanes d e u v) := by
  intro x
  by_cases hx : x=0
  · refine ⟨none,by simp [hx],?_⟩
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl|rfl|rfl|rfl <;> simp [fourPlanes,hx,plane_zero,vec]
  obtain ⟨j,a,rfl⟩ := represent x
  have ha : a ≠ 0 := by intro e; rw [e,ray_zero] at hx; contradiction
  obtain ⟨p,hp,hv⟩ := local_vec (a:=d j) (b:=e j) (s:=u j) (t:=v j)
      (quadraticChar_dichotomy ha) (by
    rcases h j with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨(hd j).2 a,a,(he j).1 b,b⟩
    · exact .inr ⟨(hd j).1 a,a,(he j).2 b,b⟩)
  refine ⟨p,iff_of_false hp hx,?_⟩
  funext i
  specialize hv i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl <;> simpa [fourPlanes,plane_ray _ _ _ ha] using hv

private theorem plane_good {p : ℕ} (hF : ringChar F ≠ 2) (hc : Fintype.card F = p^2)
    (h : Apart u v) (hm : ∀ i, mix u i = (p:ℤ)*v i) (hd : constantOn u d) (hs : ∑ i, d i = 1)
    (w : Line F → ℤ) (hw : w = u ∨ w = -u) (x : F × F) :
    corr (plane d w) (plane d w) x = energy x := by
  apply perfect_plane hF _ _ hs
  intro i
  rcases h i with ⟨a,b⟩ | ⟨a,b⟩
  · refine .inl ⟨(hd i).2 a,?_⟩
    rcases hw with rfl|rfl <;> simp only [mix_neg,hm,b,mul_zero,neg_zero]
  · refine .inr ⟨(hd i).1 a,?_⟩
    rcases hw with rfl|rfl <;>
      simp only [mix_neg,hm,neg_sq,mul_pow,hc,Nat.cast_pow,show v i^2 = 1 by rw [pow_two,b.sq],mul_one]

/-- Independent signs summing to one on each half of the directions are allowed. -/
theorem plane_flat {p : ℕ} (hF : ringChar F ≠ 2) (hc : Fintype.card F = p^2)
    (hn : quadraticChar F (-1) = 1) (h : Exchange p u v)
    (hd : constantOn u d) (he : constantOn v e) (sd : ∑ i, d i = 1) (se : ∑ i, e i = 1) :
    Flat (fourPlanes d e u v) := by
  have hr (f g : Line F → ℤ) : reflected 0 (plane f g) = plane f g := by
    ext x
    rw [reflected,zero_sub,plane_sym hn]
  have ha (a b c d : Line F → ℤ) (x : F × F) :
      corr (plane a b) (plane c d) x = corr (plane c d) (plane a b) x := by
    simpa only [hr] using corr_reflected (plane a b) (plane c d) 0 x
  refine ⟨plane_encoded h.apart hd he,?_,ha d u d (-u),ha e v e (-v)⟩
  intro i x
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · exact plane_good hF hc h.apart h.first hd sd u (.inl rfl) x
  · exact plane_good hF hc h.apart h.first hd sd (-u) (.inr rfl) x
  · exact plane_good hF hc h.apart.swap h.second he se v (.inl rfl) x
  · exact plane_good hF hc h.apart.swap h.second he se (-v) (.inr rfl) x

theorem flat_of_eigen {p : ℕ} (hp : Odd p) (hF : ringChar F ≠ 2) (hc : Fintype.card F = p^2)
    (hn : quadraticChar F (-1) = 1) {a b : Line F → ℤ}
    (ha : ∀ i, IsSign (a i)) (hb : ∀ i, IsSign (b i))
    (ea : ∀ i, mix a i = (p:ℤ)*a i) (eb : ∀ i, mix b i = -(p:ℤ)*b i) :
    ∃ f : Fin 4 → F × F → ℤ, Flat f := by
  obtain ⟨u,v,h⟩ := exchange_of_eigen ha hb ea eb
  have hw : ∃ k, Fintype.card (Line F) = 4*k+2 := by
    obtain ⟨j,hj⟩ := hp
    refine ⟨j*j+j,?_⟩
    rw [show Fintype.card (Line F) = Fintype.card F + 1 from Fintype.card_option,hc,hj]
    ring
  have hq : 0 < p := by obtain ⟨_,rfl⟩ := hp; omega
  obtain ⟨d,sd,hd⟩ := constants h.apart (h.equal hq hn) hw
  obtain ⟨e,se,he⟩ := constants h.apart.swap (h.equal hq hn).symm hw
  exact ⟨_,plane_flat hF hc hn h hd he sd se⟩

end TwoPair.Directions
