module

public import Levels.Adjacent
public import Levels.Mixed
import Mathlib.Algebra.Order.Ring.Abs

/-! The two alternatives at equality and a recognition test above it. -/
@[expose] public section
namespace NearMiss.Levels
open Cutoff

variable {n : Nat} {X H : Mat n}

def mixed (X : Mat n) : Prop :=
  Not (And (homogeneous X) (homogeneous X.transpose))

theorem boundary (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (he : gramError X = 16*(n:Int)) :
    Or (And (mixed X) (And (minDist X = 2)
      (Exists fun H => And (IsHadamard H) (And (d X H = 2)
        (forall K, IsHadamard K -> d X K <= 2 -> K = H)))))
      (And (And (Perfect X) (Perfect X.transpose))
        (And (forall K, IsHadamard K -> (n:Int) <= d X K)
          (forall R C, E X <= E (reverseRect X R C)))) := by
  rw [<- E_eq_gramError hx] at he
  by_cases p : And (homogeneous X) (homogeneous X.transpose)
  . exact Or.inr (homogeneous_obstruction hx hn he p.1 p.2)
  cases _root_.Levels.mixed_boundary hx hn h4 he p with | intro K hK =>
    exact Or.inl (And.intro p (And.intro ((nearest_of_half hK.1 (by omega)).trans hK.2)
      (Exists.intro K (And.intro hK.1 (And.intro hK.2
        (fun _ hh hd => unique_close X hn hh hK.1 hd (by omega)))))))

def repairable (X : Mat n) : Prop :=
  Or (E X < 16*(n:Int)) (And (E X = 16*(n:Int)) (mixed X))

theorem repairable_iff (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n) :
    Iff (repairable X) (Exists fun H => And (IsHadamard H) (d X H <= 2)) := by
  constructor
  . intro h
    rcases h with lt|eq
    . by_cases h0 : E X = 0
      . exact Exists.intro X (And.intro ((zero_iff hx).mp h0) (by simp [d_sum]))
      exact close hx hn h4 (by have := E_nonneg hx; omega) lt
    cases _root_.Levels.mixed_boundary hx hn h4 eq.1 eq.2 with | intro K hk =>
      exact Exists.intro K (And.intro hk.1 (le_of_eq hk.2))
  . rintro h
    cases h with | intro K hk =>
      have he : E X <= 16*(n:Int) := by
        have h := (Sharp.bounds hx hk.1).2
        have := d_nonneg X K
        have hh : Or (d X K = 0) (Or (d X K = 1) (d X K = 2)) := by omega
        rcases hh with h'|h'|h' <;> rw [h'] at h <;> omega
      rcases he.eq_or_lt with eq|lt
      . refine Or.inr (And.intro eq ?_)
        intro p
        have := (homogeneous_obstruction hx hn eq p.1 p.2).2.1 K hk.1
        omega
      exact Or.inl lt

theorem recognize_three (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (he : 16*(n:Int) < E X) :
    Iff (atDistance X 3) (Exists fun i => Exists fun j => repairable (Cutoff.flip X i j)) := by
  constructor
  . intro h
    cases h.1 with | intro K hk =>
      cases edit_towards hx hk.1.1 (by omega : 0 < d X K) with | intro i hi =>
        cases hi with | intro j hj =>
          exact Exists.intro i (Exists.intro j ((repairable_iff (flip_sign hx i j) hn h4).mpr
            (Exists.intro K (And.intro hk.1 (by omega)))))
  . intro h
    cases h with | intro i hi =>
      cases hi with | intro j hj =>
        cases (repairable_iff (flip_sign hx i j) hn h4).mp hj with | intro K hk =>
          have ht := triangle X (Cutoff.flip X i j) K
          rw [dist_flip hx] at ht
          have hd := at_three hx hk.1 hn (by omega) he
          exact And.intro (Exists.intro K (And.intro hk.1 hd.1)) hd.2

theorem no_repair (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (lo : 16*(n:Int) < E X) (hi : E X < 32*((n:Int)-4))
    (h : Not (Exists fun i => Exists fun j => repairable (Cutoff.flip X i j)))
    (hh : IsHadamard H) :
    (if E X % 32 = 0 then (n:Int)-2 else (n:Int)-3) <= d X H := by
  rcases open_interval hx h4 lo hi hh with hc|hf
  . exact False.elim (h ((recognize_three hx hn h4 lo).mp
      (And.intro (Exists.intro H (And.intro hh hc.1))
        ((nearest_of_half hh (by omega)).trans hc.1))))
  have hm := energy_mod hx h4
  have hp := d_parity hx h4 hh
  split at hm <;> split <;> omega

end NearMiss.Levels
