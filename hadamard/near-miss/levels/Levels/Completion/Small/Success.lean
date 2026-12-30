module

public import Levels.Completion.Small.Data
public import Levels.Completion.Small.Counts
public import Levels.Completion.Small.Cover

/-! Connect every leaf of the signing search to a full extension. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small

set_option maxRecDepth 32000
set_option maxHeartbeats 24000000

def hits (s : Support) : Bool :=
  (enumerated 6 s 12).all fun u =>
    (enumerated 6 (other 6 s) 12).all fun v =>
      decide (Membership.mem (trials24.map Prod.fst) (Input.mk u.toArray v.toArray))

theorem hits_three : hits three = true := by decide +kernel
theorem hits_four : hits four = true := by decide +kernel

def Listed (s : Support) := Or (s = one) (Or (s = two) (Or (s = three) (s = four)))

theorem hits_all {s : Support} (h : Listed s) : hits s = true := by
  rcases h with a|a|a|a <;> subst s
  . simp [hits,List.length_eq_zero_iff.mp countsB]
  . simp [hits,List.length_eq_zero_iff.mp countsC]
  . exact hits_three
  exact hits_four

theorem pair_eq {q : Nat} {p r : Pair q} (hu : p.U = r.U) (hv : p.V = r.V) : p = r := by
  cases p
  cases r
  congr

theorem normalized_success (p : Pair 6) {s : Support} (h : Listed s)
    (hu : Normalized s p.U) (hv : Normalized (other 6 s) p.V) : p.Admits := by
  cases covered hu p.low with | intro u a =>
  cases covered hv p.high with | intro v b =>
  have e := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (hits_all h) u a.1) v b.1)
  cases List.mem_map.mp e with | intro w hw =>
  cases w with | mk x t =>
  change And (Membership.mem trials24 (x,t)) (x = Input.mk u.toArray v.toArray) at hw
  cases success24 hw.1 with | intro hx ht =>
    have eq : p = pair x hx := by
      apply pair_eq
      . change p.U = decode 6 x.u
        rw [hw.2]; exact a.2
      change p.V = decode 6 x.v
      rw [hw.2]; exact b.2
    rw [eq]
    exact Exists.intro _ ht

end NearMiss.Levels.Completion.Small
