module

public import Switch.Frame

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j k p q : Fin n}

variable {S : Mask n} {s : ℤ}

def ExactlyFour (H : Mat n) (S : Mask n) :=
  ∃ f : Bool × Bool → Mat n, Function.Injective f ∧ ∀ Y, Fits H S Y ↔ ∃ u, f u = Y

def Three (H : Mat n) (S : Mask n) :=
  ∃ Y Z, Fits H S Y ∧ Fits H S Z ∧ H ≠ Y ∧ H ≠ Z ∧ Y ≠ Z

def flip (H : Mat n) (i : Fin n) : Mat n := Matrix.of fun k u =>
  if k = i then -H k u else H k u

theorem flip_ok (h : H.IsHadamard) (i) : (flip H i).IsHadamard := by
  apply (rectangle_ok h _ _).1
  · intro k u
    by_cases e : k = i
    · simpa [flip,e] using (signs h i u).neg
    · simpa [flip,e] using signs h k u
  · refine ⟨{i},univ,by simp,?_,?_⟩
    · simp only [mem_singleton,forall_eq]
      intro p _ q _
      rw [(signs h i p).sq,(signs h i q).sq]
    · intro k u
      by_cases e : k = i
      · subst k
        rcases signs h i u with a|a <;> simp [flip,a]
      · simp [flip,e]

theorem flip_fits (a : Fits H S Y) (full : S i = univ) : Fits H S (flip Y i) := by
  refine ⟨flip_ok a.had i,fun k => ?_⟩
  by_cases e : k = i
  · simp [e,full]
  · simpa [dif,flip,e] using a.sub k

def trade (H : Mat n) (i j : Fin n) (s : ℤ) : Mat n := Matrix.of fun k u =>
  if k = i then -s * H j u else if k = j then -s * H i u else H k u

theorem trade_fits (h : H.IsHadamard) (ij : i ≠ j) (hs : Sign s) :
    Fits H (pattern H i j s) (trade H i j s) := by
  constructor
  · apply (exchange_ok h _ _).1
    · intro k u
      simp only [trade,of_apply]
      split
      · exact hs.neg.mul (signs h j u)
      · split
        · exact hs.neg.mul (signs h i u)
        · exact signs h k u
    · exact ⟨i,j,ij,⟨-s,hs.neg,by simp [trade]⟩,
        ⟨-s,hs.neg,by simp [trade,Ne.symm ij]⟩,fun k a b => by simp [trade,a,b]⟩
  · intro k u hu
    rw [mem_dif] at hu
    by_cases ki : k = i
    · simp [pattern,ki]
    by_cases kj : k = j
    · subst k
      simp [trade,ki] at hu
      simp [pattern,ki]
      rcases signs h j u with a|a <;> rcases signs h i u with b|b <;>
        rcases hs with c|c <;> simp [a,b,c] at hu ⊢
    · simp [trade,ki,kj] at hu

theorem frame_onto (h : H.IsHadamard) (ij : i ≠ j) (hs : Sign s)
    (hq : H j q * H i q = s) (p : Fin n) (u : Bool × Bool) :
    ∃ Y, Fits H (pattern H i j s) Y ∧ frame H i j p q Y = u := by
  have aux (b : Bool) : ∃ Y, Fits H (pattern H i j s) Y ∧ decide (Y j q = H j q) = b := by
    cases b
    · refine ⟨_,trade_fits h ij hs,decide_eq_false ?_⟩
      simp [trade,Ne.symm ij]
      rcases signs h j q with a|a <;> rcases signs h i q with c|c <;>
        rcases hs with d|d <;> simp [a,c,d] at hq ⊢
    · exact ⟨H,Fits.self h _,by simp⟩
  obtain ⟨a,b⟩ := u
  obtain ⟨Y,hy,e⟩ := aux b
  by_cases w : decide (Y i p = H i p) = a
  · exact ⟨Y,hy,Prod.ext w e⟩
  refine ⟨flip Y i,flip_fits hy (by simp [pattern]),Prod.ext ?_ ?_⟩
  · change decide (flip Y i i p = H i p) = a
    cases a <;> rcases signs hy.had i p with x|x <;> rcases signs h i p with y|y <;>
      simp [flip,x,y] at w ⊢
  · simpa [frame,flip,Ne.symm ij] using e

theorem row_four (h : H.IsHadamard) (r : RowPattern H S) : ExactlyFour H S := by
  obtain ⟨i,j,s,ij,hs,rfl⟩ := r
  obtain ⟨p,hp⟩ := side_point h (Ne.symm ij) hs.neg
  obtain ⟨q,hq⟩ := side_point h (Ne.symm ij) hs
  have ne : H j p * H i p ≠ H j q * H i q := by unfold Sign at hs; omega
  have fixed : p ∉ pattern H i j s j := by simp [pattern,Ne.symm ij,← hq,ne]
  choose f hf ef using frame_onto h ij hs hq p
  refine ⟨f,Function.LeftInverse.injective (g := frame H i j p q) ef,fun Y => ⟨?_,?_⟩⟩
  · intro a
    let u := frame H i j p q Y
    exact ⟨u,frame_inj h (hf u).had a.had ij ne (hf u).pair a.pair
      ((hf u).fixed fixed) (a.fixed fixed) (ef u)⟩
  · rintro ⟨u,rfl⟩
    exact hf u

theorem ExactlyFour.transpose (a : ExactlyFour Hᵀ (tr S)) : ExactlyFour H S := by
  obtain ⟨f,inj,eq⟩ := a
  refine ⟨fun u => (f u)ᵀ,fun x y he => inj (by simpa using congrArg Matrix.transpose he),
    fun Y => ⟨fun b => ?_,?_⟩⟩
  · obtain ⟨u,e⟩ := (eq Yᵀ).mp b.transpose
    exact ⟨u,by simp [e]⟩
  · rintro ⟨u,rfl⟩
    simpa using ((eq (f u)).mpr ⟨u,rfl⟩).transpose

theorem pattern_four (h : H.IsHadamard) (r : Pattern H S) : ExactlyFour H S :=
  r.elim (row_four h) (fun a => (row_four h.transpose a).transpose)

theorem ExactlyFour.three (h : H.IsHadamard) (a : ExactlyFour H S) : Three H S := by
  obtain ⟨f,inj,e⟩ := a
  obtain ⟨⟨x,y⟩,rfl⟩ := (e H).mp (Fits.self h S)
  exact ⟨_,_,(e _).mpr ⟨(!x,y),rfl⟩,(e _).mpr ⟨(x,!y),rfl⟩,inj.ne (by simp),
    inj.ne (by simp),inj.ne (by simp)⟩

theorem erasures (h : H.IsHadamard) (hn : n % 8 = 4) (big : 8 ≤ n) :
    (Three H S ∧ 2 * holes S = 3 * n) ↔ Pattern H S := by
  constructor
  · rintro ⟨⟨Y,Z,a,b,xy,xz,yz⟩,eq⟩
    obtain ⟨t,rfl⟩ := tight h a b xy xz yz hn big eq
    exact triangle_pattern t
  · intro r
    refine ⟨(pattern_four h r).three h,?_⟩
    rcases r with ⟨i,j,s,ij,hs,e⟩ | ⟨i,j,s,ij,hs,e⟩
    · rw [e,pattern_size h ij hs]
    · rw [← holes_tr S,e,pattern_size h.transpose ij hs]

end Switch
