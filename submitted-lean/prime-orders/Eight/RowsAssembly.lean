import Eight.OrdinaryRows
import Eight.RowEmbedding

/- Young 2612.10047, Section 7, conclusion of Theorem 2.1. -/
namespace Young.Eight.Rows
open Finset
open scoped Classical

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  {x k n q L v B' d b s t u e Q w r C : Nat}

def transport (e : Equiv X Y) (F : Counts X) : Counts Y :=
  fun p => F (fun i => p (e i))

theorem transport_rows {F : Counts X} (h : Realizes n r F) (e : Equiv X Y) :
    Realizes n r (transport e F) := by
  cases h with | intro f hf =>
  refine Exists.intro (fun i j => f i (e.symm j))
    (And.intro (hf.1.embed e.toEmbedding ?_) ?_)
  . intro i j
    constructor
    . intro h
      exact Exists.intro (e.symm j) (And.intro (e.apply_symm_apply j) h)
    . intro h
      cases h with | intro a ha =>
      have eq : e a = j := ha.1
      rw [<- eq, e.symm_apply_apply]
      exact ha.2
  . have eq (p : X -> Prop) (s : Y -> Prop) :
        (fun j => p (e.symm j)) = s <-> p = (fun i => s (e i)) := by
      constructor
      . intro he
        funext i
        simpa using congrFun he (e i)
      . intro he
        simp [he]
    rw [<- hf.2]
    funext s
    unfold defect transport
    apply sum_congr rfl
    intro i _
    rw [eq (f i), eq (fun j => Not (f i j))]

theorem corrections {F G : Counts X} (e : Equiv X (Fin (2*n)))
    (A : Fair n (8*n*d) F) (B : Fair n (16*n*b*s) G)
    (H : Units n (8*n*B') t (-(F+G))) :
    Nonempty (Corrections n B' d b s t (Fin (2*n))) := by
  have real {m : Nat} {K : Counts X} (p : Fair n m K) : Realizes n m K :=
    Exists.intro p.choose (And.intro p.choose_spec.1 p.choose_spec.2.1)
  exact Nonempty.intro (Corrections.mk (transport e F) (transport e G)
    (transport_rows (real A) e) (transport_rows (real B) e) (transport_rows H e))

def rowCost (C : Nat) := copies C + 16*C*(8 + 32*copies C)

theorem cost_bound (hv : v <= L) (hB : 0 < B')
    (period : b <= 2*B'*L^2) {m : Nat}
    (mass : m <= 8*d*L + 16*b*(copies C*d*L^4)*L)
    (cost : t <= 16*(C*v^3*m)) : t <= rowCost C*d*B'*L^10 := by
  have first : 8*d*L <= 8*d*B'*L^7 := by
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hB)
      (Nat.le_self_pow (by decide : Ne 7 0) _)
  have total : m <= (8+32*copies C)*d*B'*L^7 := by
    calc
      _ <= 8*d*L + 16*b*(copies C*d*L^4)*L := mass
      _ <= 8*d*B'*L^7 + 16*(2*B'*L^2)*(copies C*d*L^4)*L := by gcongr
      _ = _ := by ring
  calc
    _ <= 16*(C*v^3*m) := cost
    _ <= 16*(C*L^3*((8+32*copies C)*d*B'*L^7)) := by gcongr
    _ = (16*C*(8+32*copies C))*d*B'*L^10 := by ring
    _ <= _ := by unfold rowCost; gcongr; omega

theorem assemble (dbl : Doubles C) (cycle : Cycle) (hk : 2 <= k) (pack : Packets x k)
    (odd : Odd n) (hn : 7 <= n) (nx : n <= x) (total : q*L+v = n)
    (hq : 0 < q) (hv : 3 <= v) (small : v <= L)
    (hd : Odd d) (dle : d <= L^4) (period : b <= 2*B k*L^2)
    {f : Fin q -> Arrays (Fin L)}
    (init : Supply n (8*n*d) (8*d*L) f v)
    (rest : Supply n (16*n*b*(copies C*d*L^4)) (16*b*(copies C*d*L^4)*L) (-f) v) :
    Nonempty (Assembly n (B k) L (rowCost C)) := by
  cases init with | intro a ha =>
  cases rest with | intro g hg =>
  let F : Counts (Label q L v) := groups f + extra a
  let G : Counts (Label q L v) := groups (-f) + extra g
  have eq : F + G = extra (a+g) := by
    unfold F G
    rw [add_add_add_comm, <- groups_add, add_neg_cancel, groups_zero, zero_add, extra_add]
  have fair := ha.2.2.add hg.2.2
  change Fair _ _ (F + G) at fair
  rw [eq] at fair
  have div : Dvd.dvd 4 (8*n*d + 16*n*b*(copies C*d*L^4)) := by
    exact Exists.intro (2*n*d+4*n*b*(copies C*d*L^4)) (by ring)
  have degrees := special_degrees _ (by omega) div hq (by omega) fair
  have final := last dbl cycle hk pack odd hn nx total hv (a+g) (ha.1.add hg.1)
    degrees.1 degrees.2
  cases final with | intro t ht =>
  let e : Equiv (Label q L v) (Fin (2*n)) :=
    Fintype.equivOfCardEq ((card_label total).trans (Fintype.card_fin _).symm)
  have lastRows : Units n (8*n*B k) t (-(F+G)) := by rw [eq]; exact ht.2
  cases corrections e ha.2.2 hg.2.2 lastRows with | intro mat =>
  refine Nonempty.intro (Assembly.mk d b (copies C*d*L^4) t hd dle period ?_ ?_ mat)
  . exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  . exact cost_bound small (by unfold B; positivity) period
      ((mass_add a g).trans (Nat.add_le_add ha.2.1 hg.2.1)) ht.1

theorem finishAt (init : Initial) (stars : Stars) (gen : Rectangles C /\ Doubles C)
    (cycle : Cycle) : FinishRows 10 (rowCost C) := by
  intro x k n e u Q w hk pack dim first sq width odd A B' conf
  cases init hk pack dim first sq width odd conf with | intro d a =>
  cases a.2.2 with | intro f hf =>
  cases stars hk pack dim first width odd conf with | intro b hb =>
  cases hb.2 with | intro P p =>
  have room := dim.room
  have enough := dim.enough
  have corr := ordinary_rows gen.1 gen.2 (by omega) (by omega) p.1 f hf.1
  have base : 2 <= g k := by
    have pos : 0 < B k := by unfold B; positivity
    exact le_trans (by decide : 2 <= 16^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have many := base.trans (Nat.le_of_dvd dim.positive dim.multiple)
  have total : (Q-1)*(D k*e)+(D k*e-u) = n := by
    rw [Nat.sub_mul, one_mul, dim.order]
    have le := (Nat.le_mul_of_pos_left (D k*e) dim.positive).trans_eq dim.order
    omega
  have prime := dim.prime.two_le
  have no : Odd n := by
    have ou := dim.oddU
    rw [Nat.odd_iff] at ou
    rw [Nat.odd_iff]
    omega
  exact assemble gen.2 cycle hk pack no (by omega) (le_trans (by omega) dim.limit)
    total (by omega) (by omega) (Nat.sub_le _ _) a.1 a.2.1 hb.1 hf.2 (p.2 _ _ corr)

theorem finish (init : Initial) (stars : Stars) (diff : Differences) (cycle : Cycle) :
    Exists fun start => Exists fun C => FinishRows start C := by
  cases diff with | intro C gen =>
  exact Exists.intro 10 (Exists.intro (rowCost C) (finishAt init stars gen cycle))

end Young.Eight.Rows
