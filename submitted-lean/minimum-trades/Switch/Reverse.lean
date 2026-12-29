module

public import Switch.RealBlocks

/-! A minimum trade pattern cannot take a non-Hadamard matrix to a Hadamard one. -/
@[expose] public section
open Matrix Finset
namespace Switch.RealBlocks
open Weighing

variable {n l : Nat} {H Y : Mat n} {R C : Groups n l}
variable {r c : Fin n -> Int} {B : Mat l}

theorem Compression.back (b : Compression H R C r c B) :
    Compression (negate H R C) R C (fun i => -r i) c B.transpose where
  order := b.order
  had := b.had.transpose
  skew := by rw [transpose_transpose,add_comm,b.skew]
  row := by
    intro i
    rcases b.row i with e | e <;> simp [Sign,e]
  col := b.col
  value := by
    intro t u i p hi hp
    have q := (b.entries (Y := negate H R C) rfl hi hp).2
    rw [show B - (1 + 1) = -B.transpose by rw [<- b.skew,sub_add_eq_sub_sub,sub_self,zero_sub]] at q
    change _ = -(B.transpose t u) at q
    rw [neg_mul, neg_mul, <- mul_neg, <- q, <- mul_assoc,
      ((b.row i).mul (b.col p)).sq,one_mul]

theorem compressed_symm (m : Compressed H Y) : Compressed Y H := by
  refine m.elim fun k d => d.2.elim fun S e => e.elim fun T f => ?_
  refine f.elim fun a g => g.elim fun v u => u.elim fun M h => ?_
  rw [h.2]
  unfold Compressed
  use k,d.1,S,T,(fun i => -a i),v,M.transpose
  refine And.intro h.1.back ?_
  ext i p
  by_cases z : At S T i p <;> simp [negate,z]

theorem no_repair (hn : 0 < n) (m : Compressed H Y) :
    Y.IsHadamard <-> H.IsHadamard := by
  have go {A D : Mat n} (b : Compressed A D) (h : A.IsHadamard) : D.IsHadamard := by
    refine b.elim fun _ d => d.2.elim fun _ e => e.elim fun _ f => ?_
    refine f.elim fun _ g => g.elim fun _ u => u.elim fun _ t => ?_
    rw [t.2]
    exact (t.1.converse hn h).1
  exact Iff.intro (go (compressed_symm m)) (go m)

end Switch.RealBlocks
