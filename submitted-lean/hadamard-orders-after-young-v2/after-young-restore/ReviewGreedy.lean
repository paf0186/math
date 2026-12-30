import Young.BalancedBase

/-! Exact lengths in the packet calculus of 2612.09452, Appendix A,
item D, row 8. The constructors and Pk are those of the recovered
ReviewGreedy draft. Use the port's triangular numbers and bit limits. -/

namespace ReviewGreedy

open Young.Explicit.Greedy

inductive Len : Nat -> Nat -> Prop
  | one : Len 1 1
  | widen {w w' a : Nat} : Len w a -> w <= w' -> Len w' a
  | prod {u v a b : Nat} : Len u a -> Len v b -> Len (max u v) (2 * a * b)
  | ins {u v a b : Nat} : Len u a -> Len v b -> Len (u + v + 1) (2 * a + b)

def Pk (w e n : Nat) : Prop := Len w (2 ^ e * n)

variable {w n i R P : Nat}

lemma Len.double (h : Len w n) (hw : 1 <= w) : Len w (2 * n) := by
  simpa [max_eq_left hw] using h.prod Len.one

lemma Len.scale (h : Len w n) (hw : 1 <= w) (j : Nat) : Len w (2^j * n) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ', mul_assoc]; exact ih.double hw

lemma binary (j : Nat) : Len 1 (2^j) := by simpa using Len.one.scale le_rfl j

lemma binomial (j : Nat) : Len 3 (2^(j+1) + 1) := by
  rw [pow_succ']
  exact (binary j).ins Len.one

/-- The first factor needs no product constructor. Each later factor
consumes one more power of two. -/
private inductive Ready (R : Nat) : Nat -> Prop
  | power (k : Nat) (room : R <= k) (pos : 1 <= k) : Ready R (2^k)
  | packet (z : Nat) (h : Len 3 z) : Ready R (2^(R+1) * z)

private lemma choices (h : Ready (R + (i + 2)) P) :
    Exists fun q => And (P = 2^(i+1) * q)
      (And (Ready R P) (Ready R (q * (2^(i+1) + 1)))) := by
  cases h with
  | power k room pos =>
    let j := k - (R + (i + 2))
    refine Exists.intro (2^(R+1) * 2^j) (And.intro ?_
      (And.intro (.power k (by omega) pos) ?_))
    . rw [<- pow_add, <- pow_add]
      congr 1
      omega
    . rw [mul_assoc]
      exact .packet _ ((binomial i).scale (by decide) j)
  | packet z hz =>
    refine Exists.intro (2^(R+1) * (2 * z)) (And.intro ?_ (And.intro ?_ ?_))
    . rw [<- mul_assoc, <- mul_assoc, <- pow_add, <- pow_succ]
      congr 2
      omega
    . rw [show R + (i + 2) + 1 = R + 1 + (i + 2) by omega, pow_add, mul_assoc]
      exact .packet _ (hz.scale (by decide) _)
    . rw [mul_assoc]
      exact .packet _ (hz.prod (binomial i))

private lemma step (hp : P <= n) (ratio : 2^i * n < (2^i + 1) * P)
    (h : Ready (R + (i + 2)) P) :
    Exists fun p => And (p <= n) (And (2^(i+1) * n < (2^(i+1) + 1) * p) (Ready R p)) := by
  cases choices h with
  | intro q hq =>
    have e := hq.1
    rw [e] at ratio
    by_cases take : q * (2^(i+1) + 1) <= n
    . refine Exists.intro _ (And.intro take (And.intro ?_ hq.2.2))
      rw [pow_succ'] at ratio
      rw [pow_succ']
      nlinarith
    . refine Exists.intro _ (And.intro hp (And.intro ?_ hq.2.1))
      rw [e]
      have := Nat.lt_of_not_ge take
      convert Nat.mul_lt_mul_of_pos_left this (by positivity : 0 < 2^(i+1)) using 1
      ring

private lemma loop (l : Nat) (lo : P <= n) (hi : n < 2 * P)
    (h : Ready (tri l + l) P) (i : Nat) (hi' : i <= l) :
    Exists fun p => And (p <= n) (And (2^i * n < (2^i + 1) * p)
      (Ready (tri l + l - (tri i + i)) p)) := by
  induction i with
  | zero => exact Exists.intro P (And.intro lo (And.intro (by simpa) (by simpa [tri])))
  | succ i ih =>
    cases ih (by omega) with
    | intro p hp =>
      have room := hp.2.2
      have ht := tri_mono hi'
      have e : tri l + l - (tri i + i) =
          (tri l + l - (tri (i+1) + (i+1))) + (i+2) := by
        simp only [tri] at ht
        simp only [tri]
        omega
      rw [e] at room
      exact step hp.1 hp.2.1 room

private lemma halve (h : Ready 0 P) : Exists fun z => And (P = 2 * z) (Len 3 z) := by
  cases h with
  | power k _ pos =>
    refine Exists.intro (2^(k-1)) (And.intro ?_ ((binary _).widen (by decide)))
    rw [<- pow_succ', Nat.sub_add_cancel pos]
  | packet z hz => exact Exists.intro z (And.intro (by simp) hz)

private lemma extend {B c : Nat} (prev : forall m, 1 <= m -> m < 2^B -> Len c m)
    (l : Nat) (hl : tri l + 1 <= B) :
    forall m, 1 <= m -> m < 2^(B+l) -> Len (c+4) m := by
  induction l with
  | zero => exact fun m hm hi => (prev m hm hi).widen (by omega)
  | succ l ih =>
    intro m hm hi
    by_cases small : m < 2^(B+l)
    . exact ih (by simp only [tri] at hl; omega) m hm small
    have lo := Nat.le_of_not_gt small
    have h : Ready (tri (l+1) + (l+1)) (2^(B+l)) := .power _ (by omega) (by omega)
    rw [<- Nat.add_assoc, pow_succ'] at hi
    cases loop (l+1) lo hi h (l+1) le_rfl with
    | intro p hp =>
      have room := hp.2.2
      rw [Nat.sub_self] at room
      cases halve room with
      | intro z hz =>
        have ep := hz.1
        by_cases eq : p = m
        . rw [<- eq, ep]
          exact (hz.2.double (by decide)).widen (by omega)
        have ratio := hp.2.1
        have pos := hp.1
        let d := m - p
        have md : m = p + d := by omega
        have bound : d < 2^B := by
          have upper : 2 * 2^(B+l) = 2^(l+1) * 2^B := by rw [pow_succ', pow_add]; ring
          rw [md] at ratio
          apply Nat.lt_of_mul_lt_mul_left (a := 2^(l+1))
          nlinarith
        have hrest := prev d (by omega) bound
        rw [md, ep]
        exact (hz.2.ins hrest).widen (by omega)

private lemma start (m : Nat) (hm : 1 <= m) (hi : m < 2^3) : Len 5 m := by
  have three : Len 3 3 := Len.one.ins Len.one
  have two : Len 1 2 := binary 1
  have four : Len 1 4 := binary 2
  norm_num at hi
  interval_cases m
  . exact Len.one.widen (by decide)
  . exact two.widen (by decide)
  . exact three.widen (by decide)
  . exact four.widen (by decide)
  . exact (two.ins Len.one).widen (by decide)
  . exact (three.double (by decide)).widen (by decide)
  . exact three.ins Len.one

theorem greedy_all (k : Nat) :
    forall m, 1 <= m -> m < 2^(bseq k) -> Pk (5 + 4 * k) 0 m := by
  simp only [Pk, pow_zero, one_mul]
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [show 5 + 4 * (k+1) = 5 + 4 * k + 4 by ring]
    exact extend ih _ (findL_spec (bseq_iter k).1 100)

set_option exponentiation.threshold 4000

theorem greedy_base_3957 : forall n, 1 <= n -> n < 2 ^ 3957 -> Pk 377 0 n := by
  have h := greedy_all 93
  rwa [bseq_93] at h

theorem greedy_base_1391 : forall n, 1 <= n -> n < 2 ^ 1391 -> Pk 229 0 n := by
  have h := greedy_all 56
  rwa [Young.Explicit.Balanced.bseq_56] at h

end ReviewGreedy
