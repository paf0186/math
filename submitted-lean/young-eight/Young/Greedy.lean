import Young.BasePacket

open ButsonTowers.ShortIntervalBound

namespace Young.Explicit.Greedy

theorem packetAt_pos {w q : ℕ} (p : PacketAt w q) : 1 ≤ w := by
  obtain ⟨v,_,rfl,_⟩ := p
  omega

theorem packetAt_double {w a : ℕ} (p : PacketAt w a) : PacketAt w (2*a) := by
  simpa using packetAt_product p (packetAt_widen (packetAt_pos p) packetAt_unit)

theorem packetAt_pow_mul {w z : ℕ} (j : ℕ) (p : PacketAt w z) : PacketAt w (2^j*z) := by
  induction j with
  | zero => simpa using p
  | succ j ih => rw [pow_succ, mul_comm (2^j) 2, mul_assoc]; exact packetAt_double ih

theorem packetAt_two_pow (j : ℕ) : PacketAt 1 (2^j) := by
  simpa using packetAt_pow_mul j packetAt_unit

theorem packetAt_pow_add_one {i : ℕ} (hi : 1 ≤ i) : PacketAt 3 (2^i+1) := by
  have h : 2^i = 2*2^(i-1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h]
  exact packetAt_insert (packetAt_two_pow (i-1)) packetAt_unit

/-- Triangular numbers. -/
def tri : ℕ → ℕ
  | 0 => 0
  | i+1 => tri i + i + 1

theorem tri_mono {i l : ℕ} (h : i ≤ l) : tri i ≤ tri l := by
  induction l with
  | zero => have : i = 0 := by omega
            subst this; rfl
  | succ l ih =>
    rcases Nat.lt_or_ge i (l+1) with h'|h'
    · have := ih (by omega); simp only [tri]; omega
    · have : i = l+1 := by omega
      subst this; rfl

/-- The greedy invariant with `R` bits of room left. -/
def Good (R P : ℕ) : Prop :=
  (∃ k, P = 2^k ∧ R ≤ k ∧ 1 ≤ k) ∨ (∃ z, P = 2^(R+1)*z ∧ PacketAt 3 z)

theorem greedy_step {n i P R : ℕ} (hP : P ≤ n) (hinv : 2^i*n < (2^i+1)*P)
    (good : Good (R+(i+2)) P) :
    ∃ P', P' ≤ n ∧ 2^(i+1)*n < (2^(i+1)+1)*P' ∧ Good R P' := by
  have y3 := packetAt_pow_add_one (show 1 ≤ i+1 by omega)
  obtain ⟨q,hq⟩ : ∃ q, P = 2^(i+1)*q := by
    rcases good with ⟨k,rfl,hk,_⟩|⟨z,rfl,_⟩
    · exact ⟨2^(k-(i+1)),by rw [← pow_add]; congr 1; omega⟩
    · exact ⟨2^(R+2)*z,by rw [← mul_assoc, ← pow_add]; congr 2; omega⟩
  set x := 2^i with hx
  have x2 : 2^(i+1) = 2*x := by rw [pow_succ]; ring
  rw [x2] at hq y3 ⊢
  by_cases take : q*(2*x+1) ≤ n
  · refine ⟨q*(2*x+1),take,?_,?_⟩
    · rw [hq] at hinv
      nlinarith
    · rcases good with ⟨k,hk,hR,_⟩|⟨z,hz,pz⟩
      · right
        refine ⟨2^(k-i-2-R)*(2*x+1),?_,packetAt_pow_mul _ y3⟩
        have e : P = 2^(R+1)*2^(k-i-2-R)*2*x := by
          rw [hk, hx, ← pow_add, ← pow_succ, ← pow_add]; congr 1; omega
        have hxpos : 0 < x := by positivity
        rw [hq] at e
        have : q = 2^(R+1)*2^(k-i-2-R) := by
          have : 2*x*q = 2*x*(2^(R+1)*2^(k-i-2-R)) := by rw [e]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        rw [this]; ring
      · right
        refine ⟨2*z*(2*x+1),?_,packetAt_product pz y3⟩
        have hxpos : 0 < x := by positivity
        have e : P = 2*x*(2^(R+1)*2*z) := by
          rw [hz, hx, show R+(i+2)+1 = (i+1)+(R+1)+1 by omega, pow_add, pow_succ,
            pow_succ]; ring
        rw [hq] at e
        have : q = 2^(R+1)*2*z := Nat.eq_of_mul_eq_mul_left (by omega) e
        rw [this]; ring
  · refine ⟨P,hP,?_,?_⟩
    · rw [hq]; push Not at take
      nlinarith
    · rcases good with ⟨k,hk,hR,h1⟩|⟨z,hz,pz⟩
      · exact Or.inl ⟨k,hk,by omega,h1⟩
      · right
        refine ⟨2^(i+2)*z,?_,packetAt_pow_mul _ pz⟩
        rw [hz, ← mul_assoc, ← pow_add]; congr 2; omega

theorem greedy_loop {n l P0 : ℕ} (h0 : P0 ≤ n) (h1 : n < 2*P0)
    (good : Good (tri l + l) P0) :
    ∀ i ≤ l, ∃ P, P ≤ n ∧ 2^i*n < (2^i+1)*P ∧ Good (tri l + l - (tri i + i)) P := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨P0,h0,by simpa using h1,by simpa [tri] using good⟩
  | succ i ih =>
    intro hi
    obtain ⟨P,hP,hinv,g⟩ := ih (by omega)
    have m := tri_mono hi
    have e : tri l + l - (tri i + i) = (tri l + l - (tri (i+1) + (i+1))) + (i+2) := by
      simp only [tri] at m ⊢; omega
    rw [e] at g
    exact greedy_step hP hinv g

theorem greedy_level {B c l n : ℕ} (hl : 1 ≤ l) (hg : tri l + 1 ≤ B)
    (prev : ∀ m, 0 < m → m < 2^B → PacketAt c m)
    (lo : 2^(B+l-1) ≤ n) (hi : n < 2^(B+l)) : PacketAt (c+4) n := by
  have e2 : 2^(B+l) = 2*2^(B+l-1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨P,hP,hinv,g⟩ := greedy_loop (l := l) lo (by omega)
    (Or.inl ⟨B+l-1,rfl,by omega,by omega⟩) l le_rfl
  rw [Nat.sub_self] at g
  obtain ⟨z,rfl,pz⟩ : ∃ z, P = 2*z ∧ PacketAt 3 z := by
    rcases g with ⟨k,rfl,_,hk⟩|⟨z,rfl,pz⟩
    · refine ⟨2^(k-1),?_,packetAt_widen (by omega) (packetAt_two_pow _)⟩
      rw [← pow_succ']; congr 1; omega
    · exact ⟨z,by simp,pz⟩
  obtain ⟨d,rfl⟩ : ∃ d, n = 2*z + d := ⟨n-2*z,by omega⟩
  rcases Nat.eq_zero_or_pos d with rfl|dpos
  · exact packetAt_widen (w := 3) (by omega) (by simpa using packetAt_double pz)
  have hd : d < 2^B := by
    have a : 2^l*d < 2*z := by nlinarith
    have b : 2^(B+l) = 2^l*2^B := by rw [pow_add]; ring
    exact Nat.lt_of_mul_lt_mul_left (a.trans (by omega : 2*z < 2^l*2^B))
  exact packetAt_widen (by omega) (packetAt_insert pz (prev d dpos hd))

theorem greedy_range {B c : ℕ} (prev : ∀ m, 0 < m → m < 2^B → PacketAt c m) :
    ∀ L, tri L + 1 ≤ B → ∀ n, 0 < n → n < 2^(B+L) → PacketAt (c+4) n := by
  intro L
  induction L with
  | zero =>
    intro _ n hn hi
    exact packetAt_widen (by omega) (prev n hn (by simpa using hi))
  | succ L ih =>
    intro hg n hn hi
    by_cases lt : n < 2^(B+L)
    · exact ih ((tri_mono (Nat.le_succ L) : tri L ≤ tri (L+1)).trans_lt (by omega)) n hn lt
    · exact greedy_level (by omega) hg prev (by simpa using lt) hi

/-- Largest `L ≤ F` with `tri L + 1 ≤ B`. -/
def findL (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => if tri (L+1) + 1 ≤ B then L+1 else findL B L

theorem findL_spec {B : ℕ} (hB : 1 ≤ B) (F : ℕ) : tri (findL B F) + 1 ≤ B := by
  induction F with
  | zero => simpa [findL, tri] using hB
  | succ F ih =>
    simp only [findL]
    split <;> assumption

def nextB (b : ℕ) : ℕ := b + findL b 100

def bseq : ℕ → ℕ
  | 0 => 3
  | k+1 => nextB (bseq k)

theorem bseq_iter (k : ℕ) :
    1 ≤ bseq k ∧ ∀ n, 0 < n → n < 2^(bseq k) → PacketAt (5+4*k) n := by
  induction k with
  | zero =>
    refine ⟨by decide,fun n hn hi => ?_⟩
    have := ones_le (s := 3) (by simpa [bseq] using hi)
    exact packetAt_widen (by omega) (binaryPacket hn).2
  | succ k ih =>
    obtain ⟨hB,prev⟩ := ih
    refine ⟨by simp only [bseq, nextB]; omega,?_⟩
    have := greedy_range prev (findL (bseq k) 100) (findL_spec hB 100)
    simpa [bseq, nextB, show 5+4*(k+1) = 5+4*k+4 by ring] using this

set_option maxRecDepth 100000 in
theorem bseq_93 : bseq 93 = 3957 := by decide +kernel

end Young.Explicit.Greedy

namespace Young.Explicit
open Greedy

set_option exponentiation.threshold 4000 in
theorem greedyBase {n : ℕ} (hn : 0 < n) (lim : n < 2^3900) : PacketAt 377 n := by
  have le : 3900 ≤ bseq 93 := by rw [bseq_93]; decide
  exact (bseq_iter 93).2 n hn (lim.trans_le (Nat.pow_le_pow_right (by decide) le))

end Young.Explicit
