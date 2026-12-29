module

public import Switch.Converse
public import Switch.Gap

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j p : Fin n}

theorem dist_symm (H Y : Mat n) : dist Y H = dist H Y := by simp [dist]

theorem same_of_two {x y z : ℤ} (a : Sign x) (b : Sign y) (c : Sign z)
    (ab : x ≠ y) (ac : x ≠ z) : y = z := by
  unfold Sign at *
  omega

theorem dif_triangle (a : Signs H) (b : Signs Y) (c : Signs Z) (i p) :
    p ∈ dif Y Z i ↔ (p ∈ dif H Y i ∧ p ∉ dif H Z i) ∨
                     (p ∉ dif H Y i ∧ p ∈ dif H Z i) := by
  simp only [mem_dif,ne_eq]
  have hv := same_of_two (a i p) (b i p) (c i p)
  grind

structure Triangle (H Y Z : Mat n) : Prop where
  h : H.IsHadamard
  g : Y.IsHadamard
  f : Z.IsHadamard
  xy : dist H Y = n
  xz : dist H Z = n
  yz : dist Y Z = n
  hn : n % 8 = 4
  big : 8 ≤ n

theorem Triangle.rotate (t : Triangle H Y Z) : Triangle Y Z H :=
  ⟨t.g,t.f,t.h,t.yz,(dist_symm H Y).trans t.xy,(dist_symm H Z).trans t.xz,t.hn,t.big⟩

theorem Triangle.swap (t : Triangle H Y Z) : Triangle Y H Z :=
  ⟨t.g,t.h,t.f,(dist_symm H Y).trans t.xy,t.yz,t.xz,t.hn,t.big⟩

theorem Triangle.tr (t : Triangle H Y Z) : Triangle Hᵀ Yᵀ Zᵀ :=
  ⟨t.h.transpose,t.g.transpose,t.f.transpose,(dist_transpose _ _).trans t.xy,
    (dist_transpose _ _).trans t.xz,(dist_transpose _ _).trans t.yz,t.hn,t.big⟩

def OnTwo (H Y Z : Mat n) : Prop :=
  ∃ i j, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → ∀ p, H k p = Y k p ∧ H k p = Z k p

def Confined (H Y Z : Mat n) := OnTwo H Y Z ∨ OnTwo Hᵀ Yᵀ Zᵀ

theorem OnTwo.rotate (a : OnTwo H Y Z) : OnTwo Y Z H := by
  obtain ⟨i,j,ne,h⟩ := a
  exact ⟨i,j,ne,fun k b c p => ⟨(h k b c p).1.symm.trans (h k b c p).2,(h k b c p).1.symm⟩⟩

theorem OnTwo.swap (a : OnTwo H Y Z) : OnTwo Y H Z := by
  obtain ⟨i,j,ne,h⟩ := a
  exact ⟨i,j,ne,fun k b c p => ⟨(h k b c p).1.symm,(h k b c p).1.symm.trans (h k b c p).2⟩⟩

theorem Confined.rotate (a : Confined H Y Z) : Confined Y Z H := a.imp OnTwo.rotate OnTwo.rotate

theorem full_one (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 0 < n)
    (he : dist H Y = n) (hr : rows H Y = univ) (i) : (dif H Y i).card = 1 := by
  have a := exact_row h g he (i := i) (by simp [hr])
  rw [hr, card_univ, Fintype.card_fin] at a
  exact Nat.eq_of_mul_eq_mul_left hn (a.trans (Nat.mul_one _).symm)

theorem other_full (t : Triangle H Y Z) (hr : rows H Y = univ) (hs : rows H Z ≠ univ) :
    rows Y Z = univ := by
  by_contra bad
  obtain ⟨i,hi⟩ : ∃ i, i ∉ rows H Z := by
    by_contra! ha
    exact hs (eq_univ_of_forall ha)
  have a : dif Y Z i = dif H Y i := by
    ext k
    simp [outside hi, ne_comm]
  have b := even_dif t.g t.f bad i
  rw [a,full_one t.h t.g (by have := t.big; omega) t.xy hr i] at b
  omega

theorem flat_three (h : H.IsHadamard) {s : Finset (Fin n)} {k}
    (ne : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : Flat H i j s) (b : Flat H i k s) : 4 * s.card ≤ n := by
  by_cases hs : s = ∅
  · simp [hs]
  obtain ⟨p,hp⟩ := ne_empty_iff_nonempty.mp hs
  have eq := quarter h ne ik jk ((signs h i p).mul (signs h j p))
    ((signs h i p).mul (signs h k p))
  exact le_trans (Nat.mul_le_mul_left 4 (card_le_card (fun q hq =>
    mem_filter.mpr ⟨mem_univ _,a q hq p hp,b q hq p hp⟩))) eq.le

theorem flat_swap (a : Flat H i j (dif H Y i)) : Flat H j i (dif H Y i) := by
  intro p hp q hq
  rw [mul_comm,mul_comm (H j q)]
  exact a p hp q hq

theorem col_flip (H Y : Mat n) (p i) : i ∈ dif Hᵀ Yᵀ p ↔ p ∈ dif H Y i := by simp

theorem two_in_column (t : Triangle H Y Z) (a : rows Hᵀ Yᵀ = univ)
    (b : rows Hᵀ Zᵀ = univ) (hp : p ∈ rows Yᵀ Zᵀ) :
    (dif Yᵀ Zᵀ p).card = 2 := by
  have hn := t.big
  obtain ⟨u,hu⟩ := card_eq_one.mp (full_one t.tr.h t.tr.g (by omega) t.tr.xy a p)
  obtain ⟨v,hv⟩ := card_eq_one.mp (full_one t.tr.h t.tr.f (by omega) t.tr.xz b p)
  have e (k) := dif_triangle (signs t.tr.h) (signs t.tr.g) (signs t.tr.f) p k
  simp only [hu,hv,mem_singleton] at e
  obtain ⟨k,hk⟩ := mem_rows.mp hp
  have uv : u ≠ v := by specialize e k; grind
  have eq : dif Yᵀ Zᵀ p = {u,v} := by
    ext x
    rw [e,mem_insert,mem_singleton]
    grind
  simp [eq,uv]

theorem nonempty_of_dist (he : dist H Y = n) (hn : 0 < n) : (rows H Y).Nonempty := by
  rw [← ne_empty_iff_nonempty]
  intro eq
  have := sum_rows H Y
  simp [eq,he] at this
  omega

theorem half_rows (h : H.IsHadamard) (g : Y.IsHadamard)
    (hn : n % 8 = 4) (big : 8 ≤ n) (he : dist H Y = n)
    (hc : (rows H Y).card * 2 = n) :
    rows H Y ≠ univ ∧ rows Hᵀ Yᵀ ≠ univ := by
  have hr : rows H Y ≠ univ := by
    intro e
    rw [e,card_univ,Fintype.card_fin] at hc
    omega
  refine ⟨hr, fun e => ?_⟩
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ :=
    two_lt_card_iff.mp (show 2 < (rows H Y).card by omega)
  exact (at_most_two h g hn he hr e hi hj ij hk).elim (Ne.symm ik) (Ne.symm jk)

end Switch
