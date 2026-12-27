/- Source: codex-young-two, GolayProof, AdaptiveMesh.lean. -/
import WithBV.Sharp.SmallMesh

/-! The digit spacing may vary from one approximation step to the next.
The splitting argument follows Young.Explicit.SmallMesh. -/

open ButsonTowers.ShortIntervalBound
namespace Young.Explicit.Adaptive

def Covers (w gap a b : ℕ) : Prop :=
  ∀ u q : ℕ, a*q ≤ u → u < b*q →
    ∃ z, (z = 0 ∨ PacketAt w z) ∧ z*q ≤ u ∧ u < (z+gap)*q

def Mesh (w d g : ℕ) : Prop := Covers w (2^g) 0 (2^(d+g))

theorem join {w gap a b c : ℕ} (l : Covers w gap a b) (r : Covers w gap b c) :
    Covers w gap a c := by
  intro u q lo hi
  rcases lt_or_ge u (b*q) with h|h
  · exact l u q lo h
  · exact r u q h hi

def gaps (f : ℕ → ℕ) (gap b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (b ≤ a + gap)
  | a, p :: ps => decide (f p ≤ a + gap) && gaps f gap b (f p) ps

theorem certify {w gap a b : ℕ} {f : ℕ → ℕ} (ok : ∀ i, PacketAt w (f i))
    (ps : List ℕ) (hg : gaps f gap b a ps = true) (ha : a = 0 ∨ PacketAt w a) :
    Covers w gap a b := by
  intro u q low high
  induction ps generalizing a with
  | nil =>
    simp only [gaps, decide_eq_true_eq] at hg
    exact ⟨a,ha,low,high.trans_le (Nat.mul_le_mul_right q hg)⟩
  | cons p ps ih =>
    simp only [gaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases le_or_gt (f p*q) u with h|h
    · exact ih hg.2 (Or.inr (ok p)) h
    · exact ⟨a,ha,low,h.trans_le (Nat.mul_le_mul_right q hg.1)⟩

def atom (n : ℕ) := SmallMesh.golay (n%32) (n/32%16) (n/512%8)

theorem atom_packet (n : ℕ) : PacketAt 1 (atom n) :=
  SmallMesh.golay_packet _ _ _

def piece (n : ℕ) :=
  if n < 4096 then atom n else 2 * atom (n%4096) + atom (n/4096-1)

theorem piece_packet (n : ℕ) : PacketAt 3 (piece n) := by
  unfold piece
  split
  · exact packetAt_widen (by decide) (atom_packet _)
  · exact packetAt_insert (atom_packet _) (atom_packet _)

def digit : ℕ → ℕ → ℕ
  | 0, n => piece n
  | k+1, n => if n < 33554432 then piece n else
      2 * piece (n%33554432) * digit k (n/33554432)

theorem digit_packet (k n : ℕ) : PacketAt 3 (digit k n) := by
  induction k generalizing n with
  | zero => exact piece_packet n
  | succ k ih =>
    rw [digit]
    split
    · exact piece_packet n
    · exact packetAt_product (piece_packet _) (ih _)

theorem direct {B v w d g : ℕ} (hv : 1 ≤ v) (prev : Golay.Packets B v)
    (mesh : Mesh w d g) (enough : g+1 ≤ B) : Golay.Packets (d+g+1) (w+v+1) := by
  intro n hn upper
  rw [pow_succ] at upper
  obtain ⟨z,pz,hz,near⟩ := mesh (n-1) 2 (by simp) (by omega)
  rw [Nat.add_mul] at near
  have r : PacketAt v (n-2*z) := by
    have bound : n-2*z ≤ 2^(g+1) := by rw [pow_succ]; omega
    rcases lt_or_eq_of_le bound with lt|eq
    · exact prev _ (by omega) (lt.trans_le (Nat.pow_le_pow_right (by decide) enough))
    · rw [eq]
      exact packetAt_widen hv (Greedy.packetAt_two_pow _)
  rcases pz with rfl|p
  · simp only [Nat.mul_zero, Nat.sub_zero] at r
    exact packetAt_widen (by omega) r
  have t := packetAt_insert p r
  rwa [show 2*z + (n-2*z) = n by omega] at t

theorem shift_packet {w z i : ℕ} (hi : 1 ≤ i) (p : z = 0 ∨ PacketAt w z) :
    PacketAt (w+2) (2^i+z) := by
  rcases p with rfl | p
  · rw [Nat.add_zero]
    exact packetAt_widen (by omega) (Greedy.packetAt_two_pow i)
  rw [show 2^i = 2*2^(i-1) by rw [← pow_succ']; congr 1; omega]
  exact packetAt_widen (by omega) (packetAt_insert (Greedy.packetAt_two_pow _) p)

def Ready (w r p : ℕ) : Prop :=
  (∃ k, p = 2^k ∧ r ≤ k ∧ 1 ≤ k) ∨ (∃ z, p = 2^(r+1)*z ∧ PacketAt (w+2) z)

theorem split {w r i p : ℕ} (ok : Ready w (r+i+1) p) :
    ∃ q, p = 2^i*q ∧ ∀ z, PacketAt (w+2) z → Ready w r (q*z) := by
  rcases ok with ⟨k, rfl, hk, _⟩ | ⟨x, rfl, hx⟩
  · refine ⟨2^(r+1) * 2^(k-(r+i+1)), ?_, fun z hz => Or.inr ?_⟩
    · rw [← pow_add, ← pow_add]; congr 1; omega
    · exact ⟨_, Nat.mul_assoc _ _ _, Greedy.packetAt_pow_mul _ hz⟩
  · refine ⟨2^(r+1)*2*x, ?_, fun z hz => Or.inr ⟨_, ?_, packetAt_product hx hz⟩⟩
    · rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, ← pow_succ]
      congr 2; omega
    · ring

inductive Plan (w : ℕ) : ℕ → ℕ → Prop
  | start : Plan w 0 0
  | step {a c l d g} (prev : Plan w a c) (mesh : Mesh w d g)
      (enough : l ≤ a+d) (pos : 0 < l) : Plan w l (c+l+g+1)

theorem approximate {n b w L C : ℕ} (lo : 2^b ≤ n) (hi : n < 2*2^b) (hb : 1 ≤ b)
    (plan : Plan w L C) (r : ℕ) (budget : r+C ≤ b) :
    ∃ p, p ≤ n ∧ 2^L*(n-p) < p ∧ Ready w r p := by
  induction plan generalizing r with
  | start =>
    exact ⟨2^b, lo, by simp only [pow_zero, one_mul]; omega, Or.inl ⟨b, rfl, by omega, hb⟩⟩
  | @step a c l d g prev mesh enough pos ih =>
    obtain ⟨p,hp,near,ok⟩ := ih (r+(l+g)+1) (by omega)
    obtain ⟨q, hq, step⟩ := split ok
    have ub : n-p < 2^(d+g)*q := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2^a)
      calc
        2^a*(n-p) < p := near
        _ = 2^(l+g)*q := hq
        _ ≤ 2^(a+(d+g))*q :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2^a*(2^(d+g)*q) := by rw [pow_add, Nat.mul_assoc]
    obtain ⟨z, pz, hz, hgap⟩ := mesh _ _ (by simp) ub
    refine ⟨q*(2^(l+g)+z), ?_, ?_, step _ (shift_packet (by omega) pz)⟩
    · rw [Nat.mul_add, Nat.mul_comm q, ← hq, Nat.mul_comm q]; omega
    · rw [Nat.mul_add, Nat.mul_comm q, ← hq, Nat.mul_comm q]
      have h : n-(p+z*q) < 2^g*q := by rw [Nat.add_mul] at hgap; omega
      calc
        _ < 2^l*(2^g*q) := Nat.mul_lt_mul_of_pos_left h (by positivity)
        _ = p := by rw [hq, pow_add, Nat.mul_assoc]
        _ ≤ _ := Nat.le_add_right _ _

theorem extend {B v w L C : ℕ} (hb : 2 ≤ B) (prev : Golay.Packets B v)
    (plan : Plan w L C) (cost : C+1 ≤ B+L) : Golay.Packets (B+L) (v+w+3) := by
  intro n hn limit
  by_cases small : n < 2^B
  · exact packetAt_widen (by omega) (prev n hn small)
  let l := n.log2 + 1 - B
  have low := (Nat.le_log2 hn.ne').mpr (Nat.le_of_not_gt small)
  have high := (Nat.log2_lt hn.ne').mpr limit
  have hl : 0 < l := by unfold l; omega
  have le : l ≤ L := by unfold l; omega
  have sub : ∃ c, Plan w l c ∧ c ≤ n.log2 := by
    cases plan with
    | start => omega
    | step prev mesh enough pos =>
      exact ⟨_,Plan.step prev mesh (by omega) hl,by unfold l; omega⟩
  obtain ⟨c,plan',hc⟩ := sub
  have hi : n < 2*2^n.log2 := by
    rw [← pow_succ']; exact (Nat.log2_lt hn.ne').mp (by omega)
  obtain ⟨p,hp,near,ok⟩ := approximate ((Nat.le_log2 hn.ne').mp (le_refl n.log2))
    hi (by omega) plan' 0 (by simpa using hc)
  obtain ⟨z,hz,pz⟩ : ∃ z, p = 2*z ∧ PacketAt (w+2) z := by
    rcases ok with ⟨k, rfl, _, hk⟩ | ⟨z,rfl,pz⟩
    · refine ⟨2^(k-1), ?_, packetAt_widen (by omega) (Greedy.packetAt_two_pow _)⟩
      rw [← pow_succ']; congr 1; omega
    · exact ⟨z, rfl, pz⟩
  have hd : n-p < 2^B := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^l)
    rw [← pow_add, show l+B = n.log2+1 by unfold l; omega, pow_succ']
    exact near.trans (hp.trans_lt hi)
  rcases Nat.eq_zero_or_pos (n-p) with h | h
  · rw [show n = 2*z by omega]
    exact packetAt_widen (by omega) (Greedy.packetAt_double pz)
  have t := packetAt_insert pz (prev (n-p) h hd)
  rw [show 2*z + (n-p) = n by omega] at t
  exact packetAt_widen (by omega) t

end Young.Explicit.Adaptive
