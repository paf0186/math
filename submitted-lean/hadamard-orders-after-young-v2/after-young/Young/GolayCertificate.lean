import Young.GolayCover

open ButsonTowers.ShortIntervalBound
namespace Young.Explicit.Golay

structure Move where
  i : ℕ
  a : ℕ
  b : ℕ
  j : ℕ

noncomputable def Move.left (u : Move) := ratio u.i (10^u.a*26^u.b)
noncomputable def Move.right (u : Move) := u.left + (1+u.left)*radius u.j

def Row (L m : ℕ) (c : ℕ → ℕ) : ℝ → List Move → Prop
  | z, [] => radius m ≤ z
  | z, u :: us => m < u.j ∧ u.j ≤ 4*L ∧ u.i+1+c u.j ≤ c m ∧
      u.left ≤ z ∧ Row L m c (max z u.right) us

theorem row_sound {L m : ℕ} {c : ℕ → ℕ} {z y : ℝ} {us : List Move}
    (row : Row L m c z us) (lo : z ≤ y) (hi : y < radius m) :
    ∃ u : Move, m < u.j ∧ u.j ≤ 4*L ∧ u.i+1+c u.j ≤ c m ∧ u.left ≤ y ∧ y < u.right := by
  induction us generalizing z with
  | nil =>
    rw [Row] at row
    exact (not_lt_of_ge (row.trans lo) hi).elim
  | cons u us ih =>
    rw [Row] at row
    obtain ⟨mj,jl,cost,left,rest⟩ := row
    rcases lt_or_ge y u.right with h|h
    · exact ⟨u,mj,jl,cost,left.trans lo,h⟩
    · exact ih rest (max_le lo h)

def Certificate (B L : ℕ) :=
  ∃ c : ℕ → ℕ, c 0 ≤ B+L-1 ∧ c (4*L) = 0 ∧
    ∀ m < 4*L, c (m+1) ≤ c m ∧ ∃ us, Row L m c (radius (m+1)) us

theorem cover_of_certificate {B L : ℕ} (cert : Certificate B L) : Cover B L := by
  obtain ⟨c,first,last,rows⟩ := cert
  refine ⟨c,first,last,fun m hm => ?_⟩
  obtain ⟨dec,us,row⟩ := rows m hm
  refine ⟨dec,fun y _ hy => ?_⟩
  rcases lt_or_ge y (radius (m+1)) with h|h
  · exact Or.inl h
  obtain ⟨u,mj,jl,cost,lo,hi⟩ := row_sound row h hy
  exact Or.inr ⟨u.i,u.a,u.b,u.j,mj,jl,cost,lo,hi⟩

def Certificates : ℕ → List ℕ → Prop
  | _, [] => True
  | B, L :: ls => Certificate B L ∧ Certificates (B+L) ls

theorem iterate {B w : ℕ} {ls : List ℕ} (lengths : Lengths) (bl : 2 ≤ B)
    (prev : Packets B w) (cert : Certificates B ls) :
    Packets (B+ls.sum) (w+4*ls.length) := by
  induction ls generalizing B w with
  | nil => simpa using prev
  | cons L ls ih =>
    rw [Certificates] at cert
    have next := cover_range lengths (cover_of_certificate cert.1) bl prev
    have pkt := ih (by omega) next cert.2
    rw [List.sum_cons,List.length_cons,← add_assoc,show w+4*(ls.length+1) = w+4+4*ls.length by omega]
    exact pkt

def initial : List ℕ := [1,2,3,5,6,8,10,12,14,16,18,21,23,26,28,31,34,37,
  41,44,48,51,55,59,63,67,71,75,79,84,88,92,97,101]
def BaseCertificates := Certificates 3 initial ∧ Certificates 1413 [106,111]

theorem base1413 (lengths : Lengths) (cert : BaseCertificates) : Packets 1413 141 := by
  have h := iterate (B := 3) (w := 5) lengths (by decide) (Greedy.bseq_iter 0).2 cert.1
  rw [show 3 + initial.sum = 1413 by decide, show 5+4*initial.length = 141 by decide] at h
  exact h

theorem base1630 (lengths : Lengths) (cert : BaseCertificates) : Packets 1630 149 := by
  have h := iterate lengths (by decide : 2 ≤ 1413) (base1413 lengths cert) cert.2
  rw [show 1413 + [106,111].sum = 1630 by decide,
    show 141+4*[106,111].length = 149 by decide] at h
  exact h

def bits : ℕ → ℕ
  | 0 => 1630
  | i+1 => Greedy.nextB (bits i)

theorem extend (lengths : Lengths) (cert : BaseCertificates) (i : ℕ) :
    1 ≤ bits i ∧ Packets (bits i) (149+4*i) := by
  induction i with
  | zero => exact ⟨by decide,base1630 lengths cert⟩
  | succ i ih =>
    refine ⟨by unfold bits Greedy.nextB; omega,?_⟩
    have p := Greedy.greedy_range ih.2 (Greedy.findL (bits i) 100) (Greedy.findL_spec ih.1 100)
    rw [show 149+4*(i+1) = 149+4*i+4 by omega]
    exact p

set_option maxRecDepth 100000 in
theorem bits32 : bits 32 = 3918 := by decide +kernel

theorem base3918 (lengths : Lengths) (cert : BaseCertificates) : Packets 3918 277 := by
  rw [← bits32]
  exact (extend lengths cert 32).2

end Young.Explicit.Golay
