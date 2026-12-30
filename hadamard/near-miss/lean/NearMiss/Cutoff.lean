module

public import NearMiss.Parity
public import NearMiss.Sharp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int

/-! The sharp open interval for repair by strict one-entry descent. -/
@[expose] public section
namespace NearMiss.Cutoff

open Finset
variable {n : Nat} {X : Mat n}

def improves (X : Mat n) : Prop :=
  Exists fun i => Exists fun j => E (flip X i j) < E X

theorem reduce (hx : IsSign X) (hn : 16 <= n) (h4 : Dvd.dvd 4 n)
    (hp : 0 < E X) (he : E X < 16*(n:Int)) :
    Or (And (Exists (singletonSide X)) (Exists (singletonSide X.transpose)))
      (Or (doubleCase X) (doubleCase X.transpose)) := by
  cases partition_exists hx h4 with
  | intro s hs =>
    cases partition_exists hx.transpose h4 with
    | intro t ht =>
      have he' := (E_transpose hx).trans_lt he
      have a := hs.le_two hx hn he
      have b := ht.le_two hx.transpose hn he'
      have p := hs.parity
      have q := ht.parity
      rw [total_transpose] at q
      by_cases h1 : s.card = 1
      case pos => exact Or.inl (And.intro (hs.single h1) (ht.single (by omega)))
      right
      by_cases h2 : s.card = 2
      case pos =>
        left
        refine And.intro (Exists.intro _ (hs.pair hx he h2)) ?_
        by_cases h3 : t.card = 2
        . exact Or.inr (Exists.intro _ (ht.pair hx.transpose he' h3))
        exact Or.inl (ht.empty (by omega))
      have ha := hs.empty (by omega)
      by_cases h3 : t.card = 2
      case pos =>
        exact Or.inr (And.intro (Exists.intro _ (ht.pair hx.transpose he' h3))
          (Or.inl (by rw [Matrix.transpose_transpose]; exact ha)))
      exact False.elim (he.not_ge (homogeneous_gap X h4 hx ha (ht.empty (by omega)) hp))

theorem level_step (hx : IsSign X) (hn : 16 <= n) (h4 : Dvd.dvd 4 n)
    (hp : 0 < E X) (he : E X < 16*(n:Int)) :
    And (Or (E X = 8*((n:Int)-1)) (E X = 16*((n:Int)-2))) (improves X) := by
  rcases reduce hx hn h4 hp he with h|h
  . cases h.1 with
    | intro i hi =>
      cases h.2 with
      | intro j hj =>
        have r := singleton_recovery hx hn h4 hi hj he
        exact And.intro (Or.inl r.1) (Exists.intro i (Exists.intro j
          (((zero_iff (flip_sign hx i j)).mpr r.2).trans_lt hp)))
  rcases h with hd|hd
  . have u := double_improvement hx hd hn mark_flip
    exact And.intro (Or.inr u.1) u.2
  have u := double_improvement hx.transpose hd hn mark_flip
  refine And.intro (Or.inr ((E_transpose hx).symm.trans u.1)) ?_
  cases u.2 with
  | intro j hj =>
    cases hj with
    | intro i hi =>
      refine Exists.intro i (Exists.intro j ?_)
      rw [<- E_transpose (flip_sign hx i j),flip_transpose,<- E_transpose hx]
      exact hi

/-- A maximal strict descent path terminates after one or two flips,
regardless of how improving entries are selected. -/
theorem descent (hx : IsSign X) (hn : 16 <= n) (h4 : Dvd.dvd 4 n)
    (hp : 0 < E X) (he : E X < 16*(n:Int)) :
    And (improves X) (forall i j, E (flip X i j) < E X ->
      let Y := flip X i j
      Or (IsHadamard Y) (And (improves Y)
        (forall k l, E (flip Y k l) < E Y -> IsHadamard (flip Y k l)))) := by
  have a := level_step hx hn h4 hp he
  refine And.intro a.2 ?_
  intro i j hij
  dsimp only
  have hy := flip_sign hx i j
  by_cases h : E (flip X i j) = 0
  case pos => exact Or.inl ((zero_iff hy).mp h)
  have b := level_step hy hn h4 (by have := E_nonneg hy; omega) (hij.trans he)
  refine Or.inr (And.intro b.2 ?_)
  intro k l hkl
  have hz := flip_sign hy k l
  apply (zero_iff hz).mp
  have c := level_step hz hn h4
  have d := E_nonneg hz
  by_contra e
  have lev := (c (by omega) (hkl.trans (hij.trans he))).1
  have la := a.1
  have lb := b.1
  omega

private theorem dist_sum (A B : Mat n) : d A B =
    univ.sum fun i => univ.sum fun j => if A i j = B i j then (0:Int) else 1 := by
  apply sum_congr rfl
  intro i _
  have e (j : Fin n) : (if A i j = B i j then (0:Int) else 1) =
      if Membership.mem (changed A B i) j then 1 else 0 := by
    by_cases h : A i j = B i j <;> simp [changed,h]
  simp_rw [e]
  rw [sum_ite_mem_eq _ (fun _ => (1:Int)),sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem triangle (A B C : Mat n) : d A C <= d A B + d B C := by
  simp only [dist_sum,<- sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split <;> split <;> split <;> first | decide | grind

theorem dist_flip (hx : IsSign X) (i j : Fin n) : d X (flip X i j) = 1 := by
  rw [dist_sum]
  have e (a b : Fin n) : (if X a b = flip X i j a b then (0:Int) else 1) =
      if a = i then (if b = j then 1 else 0) else 0 := by
    by_cases ha : a = i
    case neg => simp [flip,ha]
    subst a
    by_cases hb : b = j
    case neg => simp [flip,hb]
    subst b
    rcases hx i j with h|h <;> simp [flip,h]
  simp_rw [e]
  simp

theorem close (hx : IsSign X) (hn : 16 <= n) (h4 : Dvd.dvd 4 n)
    (hp : 0 < E X) (he : E X < 16*(n:Int)) :
    Exists fun H => And (IsHadamard H) (d X H <= 2) := by
  have h := descent hx hn h4 hp he
  cases h.1 with
  | intro i hi =>
    cases hi with
    | intro j hj =>
      rcases h.2 i j hj with hh|hh
      . exact Exists.intro _ (And.intro hh (by rw [dist_flip hx]; decide))
      cases hh.1 with
      | intro k hk =>
        cases hk with
        | intro l hl =>
          refine Exists.intro _ (And.intro (hh.2 k l hl) ?_)
          apply (triangle _ (flip X i j) _).trans
          rw [dist_flip hx,dist_flip (flip_sign hx i j)]
          decide

theorem separation {H K : Mat n} (hh : IsHadamard H) (hk : IsHadamard K)
    (hne : Ne H K) : (n:Int) <= d H K := by
  have u := (Sharp.bounds hh.1 hk).1
  rw [(zero_iff hh.1).mpr hh] at u
  have hp : 0 < d H K := by
    by_contra he
    have eq : d H K = 0 := by have := d_nonneg H K; omega
    rw [dist_sum] at eq
    have h (i j : Fin n) : 0 <= (if H i j = K i j then (0:Int) else 1) := by
      split <;> decide
    apply hne
    ext i j
    have r := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      sum_nonneg (fun j _ => h i j))).mp eq i (mem_univ i)
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      h i j)).mp r j (mem_univ j)
    split at e
    . assumption
    contradiction
  by_contra hc
  have h := mul_pos (show 0 < 8*d H K from by omega)
    (show 0 < (n:Int)-d H K from by omega)
  exact h.not_ge u

theorem unique_close (X : Mat n) (hn : 16 <= n) {H K : Mat n}
    (hh : IsHadamard H) (hk : IsHadamard K) (dh : d X H <= 2) (dk : d X K <= 2) :
    H = K := by
  by_contra he
  have hs : d H X = d X H := by
    rw [dist_sum,dist_sum]
    simp only [eq_comm]
  have ht := triangle H X K
  have hm := separation hh hk he
  omega

/-- The two nonzero levels determine the exact distance. -/
theorem sharp_cutoff (hx : IsSign X) (hn : 16 <= n) (h4 : Dvd.dvd 4 n)
    (hp : 0 < gramError X) (he : gramError X < 16*(n:Int)) :
    And (Exists fun H => And (IsHadamard H)
      (And (d X H <= 2) (forall K, IsHadamard K -> d X K <= 2 -> H = K)))
      (Or (And (gramError X = 8*((n:Int)-1)) (minDist X = 1))
          (And (gramError X = 16*((n:Int)-2)) (minDist X = 2))) := by
  rw [<- E_eq_gramError hx] at hp he
  cases close hx hn h4 hp he with
  | intro H hh =>
    refine And.intro (Exists.intro H (And.intro hh.1 (And.intro hh.2
      (fun _ hk dk => unique_close X hn hh.1 hk hh.2 dk)))) ?_
    have hm := minDist_spec X (Exists.intro H hh.1)
    have h2 := (hm.2 (Exists.intro H (And.intro hh.1 rfl))).trans hh.2
    cases hm.1 with
    | intro K hk =>
      have b := Sharp.bounds hx hk.1
      have u := d_nonneg X K
      rw [<- hk.2,<- E_eq_gramError hx]
      have lev := (level_step hx hn h4 hp he).1
      have h012 : Or (d X K = 0) (Or (d X K = 1) (d X K = 2)) := by omega
      rcases h012 with h|h
      . rw [h] at b
        exfalso
        linarith [b.2]
      rcases h with h|h
      . rw [h] at b
        exact Or.inl (And.intro (by linarith [b.1,b.2]) h)
      . rw [h] at b
        exact Or.inr (And.intro (by rcases lev with l|l <;> linarith [b.1]) h)

end NearMiss.Cutoff
