module

public import TwoPair.Turyn
public import TwoPair.Normalize

/-!
# Iteration with strict inputs

Both input restrictions survive exactly. In particular the two pairs can
keep different masks through arbitrarily many multiplications.
-/

@[expose] public section

namespace TwoPair.Sparse

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {f : Fin 4 → G → ℤ} {g : Fin 4 → H → ℤ}

private theorem table_left : ∀ p i, combine (vec p) (vec none) i = vec p i := by decide +kernel
private theorem table_right : ∀ p i, combine (vec none) (vec p) i = vec p i := by decide +kernel

theorem Encoded.axis_left (hf : Encoded f) (hg : Encoded g) (i : Fin 4) (x : G) :
    join f g i (x,0) = f i x := by
  obtain ⟨p,_,e⟩ := hf x
  have he : (fun j => g j 0) = vec none := funext hg.centre
  change combine (fun j => f j x) (fun j => g j 0) i = f i x
  rw [e,he,table_left]
  exact (congrFun e i).symm

theorem Encoded.axis_right (hf : Encoded f) (hg : Encoded g) (i : Fin 4) (y : H) :
    join f g i (0,y) = g i y := by
  obtain ⟨p,_,e⟩ := hg y
  have he : (fun j => f j 0) = vec none := funext hf.centre
  change combine (fun j => f j 0) (fun j => g j y) i = g i y
  rw [he,e,table_right]
  exact (congrFun e i).symm

def Strict (f : Fin 4 → G → ℤ) : Prop :=
  ∃ x, mask 0 (words f 0) x ≠ mask 0 (words f 2) x

theorem keep_strict (hf : Encoded f) (hg : Encoded g) (hs : Strict g) : Strict (join f g) := by
  obtain ⟨x,hx⟩ := hs
  refine ⟨(0,x), ?_⟩
  simpa only [mask,zero_sub,Prod.neg_mk,neg_zero,words,hf.axis_right hg] using hx

private theorem vec_four : ∀ p, (decode (vec p) 0 * decode (vec p) 1 *
    (decode (vec p) 2 * decode (vec p) 3) = 1 ↔ p = none) := by decide +kernel

theorem Encoded.four (hf : Encoded f) (x : G) : TwoPair.four (words f) x = 1 ↔ x = 0 := by
  obtain ⟨p,hp,e⟩ := hf x
  simp only [TwoPair.four, words_eq p x e, vec_four, hp]

/-- The centre is forced even if the pairing is changed. A common mask
would make the fourfold product invariant under the same reflection. -/
theorem no_common (hf : Encoded f) (hs : Strict f) (h : G) :
    ¬ ∀ i x, mask h (words f i) x = mask h (words f 0) x := by
  intro he
  have e (i) : words f i h = words f 0 h := by
    have a := he i 0
    have hn (j) : words f j 0 = 1 := by
      have h0 : (fun k => f k 0) = vec none := funext hf.centre
      rw [words,h0]
      rfl
    simpa only [mask,sub_zero,hn,one_mul] using a
  have hh : h = 0 := by
    apply (hf.four h).mp
    rw [TwoPair.four,e 1,e 2,e 3,IsSign.sq (hf.sign 0 h),one_mul]
  obtain ⟨x,hx⟩ := hs
  exact hx (hh ▸ (he 2 x).symm)

variable [Fintype G] [DecidableEq G]

def Supply (n : ℕ) : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (_ : DecidableEq K)
    (u : Fin 4 → K → ℤ), Split u ∧ Strict u ∧ Fintype.card K = n

theorem Supply.step {n : ℕ} (h : Supply n) (hf : Flat f) :
    Supply (Fintype.card G * n) := by
  obtain ⟨K,_,_,_,u,hu,hs,rfl⟩ := h
  exact ⟨G × K, inferInstance, inferInstance, inferInstance, join f u, hf.mul hu,
    keep_strict hf.enc hu.enc hs, Fintype.card_prod G K⟩

theorem Supply.iterate {n : ℕ} (h : Supply n) (hf : Flat f) (k : ℕ) :
    Supply ((Fintype.card G)^k * n) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact ih.step hf

omit [DecidableEq G] in
theorem Supply.use_with {n : ℕ} (h : Supply n) {a : G} (hf : Hyp a f) (hc : CommonCut f) :
    HasHadamard (4 * (n * Fintype.card G)) := by
  obtain ⟨K,_,_,_,u,hu,_,rfl⟩ := h
  exact product_order hu.paired hf hc

end TwoPair.Sparse
