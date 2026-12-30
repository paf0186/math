module
public import OddPart.Correlation

/-! A single column of a two-colour packet suffices. -/
@[expose] public section
namespace OddPart
open Matrix
variable {q n b d : Nat} [NeZero q] [NeZero n] {I : Type}

theorem embed_hit (f : ZMod q -> I -> Int) (off : I -> Nat)
    (i : I) (bound : off i + q <= n) (u v : Fin n) (x : ZMod q)
    (h : (v-u).val = off i + x.val) : embedSeq n f off i u v = f x i := by
  have eq (t : ZMod q) : v-u = residue n (off i + t.val) <-> x = t := by
    rw [Fin.ext_iff, h, residue, Fin.val_ofNat, Nat.mod_eq_of_lt
      (by have := t.val_lt; omega), Nat.add_left_cancel_iff]
    exact (ZMod.val_injective q).eq_iff
  simp [embedSeq, Matrix.sum_apply, shift, eq]

theorem embed_off (f : ZMod q -> I -> Int) (off : I -> Nat)
    (i : I) (bound : off i + q <= n) (u v : Fin n)
    (h : Not (Inside (off i) q (v-u))) : embedSeq n f off i u v = 0 := by
  have ne (t : ZMod q) : v-u <> residue n (off i + t.val) := by
    intro e
    have := t.val_lt
    unfold Inside at h
    rw [e, residue, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    omega
  simp [embedSeq, Matrix.sum_apply, shift, ne]

abbrev Rows (b : Nat) := Prod (Fin b) (Fin 2)

structure Column (b q : Nat) [NeZero q] where
  f : ZMod q -> Rows b -> Int
  colours : forall x c, Active (fun i => f x (i,c))
  corr : Correlation f

def offset (d q : Nat) (i : Rows b) := d+i.2.val*q

omit [NeZero q] in
theorem offset_range (i : Rows b) :
    d <= offset d q i /\ offset d q i + q <= d+2*q := by
  have h : i.2.val = 0 \/ i.2.val = 1 := by omega
  rcases h with e | e <;> simp [offset, e] <;> omega

def Column.block (p : Column b q) (bound : d+2*q <= n) : Block n d (2*q) (Rows b) where
  b := embedSeq n p.f (offset d q)
  circ := by
    intro i u v
    simp [embedSeq, Matrix.sum_apply, shift]
  norm := p.corr.gram _
  onBlock := by
    intro u v h
    have one (c : Fin 2) (hc : Inside (d+c.val*q) q (v-u)) :
        Active (fun i => embedSeq n p.f (offset d q) i u v) := by
      let x := ((v-u).val-(d+c.val*q) : Nat)
      have lt : x < q := by unfold Inside at hc; unfold x; omega
      have eq : (v-u).val = d+c.val*q + (x : ZMod q).val := by
        rw [ZMod.val_natCast_of_lt lt]
        unfold Inside at hc
        unfold x; omega
      have hit (i : Fin b) : embedSeq n p.f (offset d q) (i,c) u v = p.f (x : ZMod q) (i,c) :=
        embed_hit _ _ _ ((offset_range _).2.trans bound) _ _ _ eq
      cases p.colours (x : ZMod q) c with | intro i hi =>
      refine Exists.intro (i,c) (And.intro ?_ ?_)
      . simp only [hit]; exact hi.1
      intro (j,k) ne
      by_cases e : k = c
      . subst k
        simp only [hit]; exact hi.2 j (by intro e; subst j; exact ne rfl)
      apply embed_off _ _ _ ((offset_range _).2.trans bound)
      unfold Inside offset at *
      fin_cases c <;> fin_cases k <;> simp_all
    unfold Inside at h
    by_cases left : (v-u).val < d+q
    . apply one 0
      simp [Inside]; omega
    . apply one 1
      simp [Inside]; omega
  offBlock := by
    intro u v h i
    have r := offset_range (d:=d) (q:=q) i
    apply embed_off _ _ _ (r.2.trans bound)
    unfold Inside at *
    omega

end OddPart
