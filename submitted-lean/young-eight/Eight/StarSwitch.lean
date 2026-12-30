import Eight.StarGraph

noncomputable section

/- Young 2612.10047, Section 6.3. Choose a remote label for each vertex. -/
namespace Young.Eight.Rows.StarGraph
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

inductive Key where
  | left
  | right
  | middle
  | centre
deriving DecidableEq

abbrev Mask := Key -> Bool
abbrev Names (L : Nat) := Bool -> Equiv.Perm (Fin L)

variable {L k : Nat} {I : Type} (G : StarGraph L k I)

structure Board where
  leg : Key -> Bool
  pt : Key -> I
  hi : Key -> Fin L
  low : forall u, (G.off (pt u)).val < k
  far : forall u, 4*k <= (hi u).val /\ (hi u).val + 4*k < L
  separate : Function.Injective hi
  unique : forall u v, leg u = leg v -> G.off (pt u) = G.off (pt v) -> u = v
  spaced : forall u v, hi u - G.off (pt u) = hi v - G.off (pt v) -> u = v

theorem ends : G.a in' G.N G.p /\ G.b in' G.N G.p :=
  (G.common G.p).mpr (.inl rfl)

theorem alt : G.a in' G.N G.q /\ G.b in' G.N G.q :=
  (G.common G.q).mpr (.inr rfl)

theorem pq : Ne G.p G.q := fun eq => G.diff (congrArg G.off eq)

open Key

def flank (s : Bool) : Key -> Bool
  | .centre => !s
  | _ => s

def channel : Key -> I
  | .left => G.a
  | .right => G.b
  | .middle => G.c
  | .centre => G.p

def remote (k : Nat) : Key -> Nat
  | .left => 4*k
  | .right => 8*k
  | .middle => 12*k
  | .centre => 16*k

theorem channel_low (u : Key) : (G.off (G.channel u)).val < k := by
  cases u
  . exact G.low _ G.ends.1
  . exact G.low _ G.ends.2
  . exact G.low _ G.middle
  . exact G.start

def board (s : Bool) (room : 100*k <= L) : Board G where
  leg := flank s
  pt := G.channel
  hi := fun u => Fin.mk (remote k u) (by have := G.start; cases u <;> simp [remote] <;> omega)
  low := G.channel_low
  far := by
    have := G.start
    intro u
    cases u <;> simp [remote] <;> omega
  separate := by
    have := G.start
    intro u v eq
    have h := congrArg Fin.val eq
    cases u <;> cases v <;> simp [remote] at h <;> first | rfl | omega
  unique := by
    have ab := mt (G.inj G.p G.ends.1 G.ends.2) G.ab
    have ac := mt (G.inj G.p G.ends.1 G.middle) G.ac
    have bc := mt (G.inj G.p G.ends.2 G.middle) G.bc
    intro u v h t
    cases u <;> cases v <;> simp [flank, channel, ab, ac, bc, Ne.symm ab, Ne.symm ac,
      Ne.symm bc] at *
  spaced := by
    intro u v h
    have a := G.channel_low u
    have b := G.channel_low v
    have e := congrArg Fin.val h
    rw [Fin.sub_val_of_le (by change (G.off (G.channel u)).val <= remote k u
                              cases u <;> simp [remote] <;> omega),
      Fin.sub_val_of_le (by change (G.off (G.channel v)).val <= remote k v
                            cases v <;> simp [remote] <;> omega)] at e
    cases u <;> cases v <;> simp only [remote] at * <;> omega

namespace Board
variable {G} (B : Board G)

def lo (u : Key) := G.off (B.pt u)
def pos (u : Key) := B.hi u - B.lo u

theorem lo_hi (u v : Key) : Ne (B.lo u) (B.hi v) := by
  have := B.low u
  have := B.far v
  unfold lo
  omega

theorem vertex_inj (u v : Key) (hs : B.leg u = B.leg v) (he : B.pt u = B.pt v) :
    u = v := B.unique u v hs (congrArg _ he)

def slot (s : Bool) (i : I) (u : Key) := B.leg u = s /\ B.pt u = i

def perm (m : Mask) (s : Bool) (i : I) : Equiv.Perm (Fin L) :=
  if h : Exists (B.slot s i) then
    if m h.choose then Equiv.swap (B.lo h.choose) (B.hi h.choose) else Equiv.refl _
  else Equiv.refl _

def lab (m : Mask) (s : Bool) (i : I) (z : Fin L) := B.perm m s i (G.orig i z)

theorem at_slot {s : Bool} {i : I} {u : Key} (a : B.slot s i u) (m : Mask) (z : Fin L) :
    B.lab m s i z =
      if m u then Equiv.swap (B.lo u) (B.hi u) (G.orig i z) else G.orig i z := by
  have h : Exists (B.slot s i) := Exists.intro u a
  have eq := B.vertex_inj h.choose u (h.choose_spec.1.trans a.1.symm)
    (h.choose_spec.2.trans a.2.symm)
  simp only [lab, perm, dite_eq_left h, eq]
  split <;> rfl

theorem unchanged (m : Mask) (s : Bool) (i : I) (z : Fin L)
    (h : forall u, B.slot s i u -> m u = false) :
    B.lab m s i z = G.orig i z := by
  by_cases a : Exists (B.slot s i)
  . rw [B.at_slot a.choose_spec, h _ a.choose_spec]
    rfl
  . simp [lab, perm, a]

variable [NeZero L]

theorem other {r i : I} {u : Key} {z : Fin L}
    (hp : B.pt u in' G.N r) (hi : i in' G.N r)
    (hne : Ne i (B.pt u)) (hz : z = 0 \/ z = B.pos u) :
    Ne (G.orig i z) (B.lo u) /\ Ne (G.orig i z) (B.hi u) := by
  have neq : Ne (G.off i) (G.off (B.pt u)) := mt (G.inj _ hi hp) hne
  have n := G.near r i _ hi hp
  have n' := G.near r _ i hp hi
  have low := B.low u
  have far := B.far u
  unfold orig
  rcases hz with hz | hz
  . rw [hz, add_zero]
    exact And.intro neq (by omega)
  . rw [hz, pos, lo]
    refine And.intro ?_ ?_
    . intro eq
      have e := congrArg Fin.val eq
      rw [Fin.val_add_eq_ite, Fin.sub_val_of_le (by omega)] at e
      split at e <;> omega
    . intro eq
      apply neq
      apply add_right_cancel (b := B.hi u - G.off (B.pt u))
      rw [eq, add_sub_cancel]

end Board
end Young.Eight.Rows.StarGraph

/- Young 2612.10047, Section 6.3. Every choice of exchanges preserves distinctness. -/
namespace Young.Eight.Rows.StarGraph.Board
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

variable {L k : Nat} {I : Type} {G : StarGraph L k I} (B : Board G)

def turn (u : Key) (m : Mask) : Mask := fun v => if v = u then !m v else m v

@[simp] theorem turn_turn (u : Key) (m : Mask) : turn u (turn u m) = m := by
  funext v
  by_cases h : v = u <;> simp [turn, h]

def empty : Mask := fun _ => false

theorem untouched (m : Mask) {u : Key} {s : Bool} {i : I}
    (h : Not (B.slot s i u)) (z : Fin L) : B.lab (turn u m) s i z = B.lab m s i z := by
  by_cases a : Exists (B.slot s i)
  . have ne : Ne a.choose u := fun eq => h (by rw [<- eq]; exact a.choose_spec)
    rw [B.at_slot a.choose_spec, B.at_slot a.choose_spec m, turn, ite_eq_right ne]
  . simp [lab, perm, a]

theorem touched (m : Mask) {u : Key} {s : Bool} {i : I}
    (h : B.slot s i u) (z : Fin L) :
    B.lab (turn u m) s i z = Equiv.swap (B.lo u) (B.hi u) (B.lab m s i z) := by
  rw [B.at_slot h, B.at_slot h m]
  cases a : m u <;> simp [turn, a]

variable [NeZero L]

theorem changed {m : Mask} {s : Bool} {i : I} {z : Fin L}
    (h : Ne (B.lab m s i z) (G.orig i z)) :
    Exists fun u => B.slot s i u /\ (z = 0 \/ z = B.pos u) /\
      (B.lab m s i z = B.lo u \/ B.lab m s i z = B.hi u) := by
  by_cases a : Exists (B.slot s i)
  case neg =>
    exact (h (B.unchanged _ _ _ _ fun u hu => (a (Exists.intro u hu)).elim)).elim
  cases a with | intro u hu =>
  have hs : B.slot s i u := hu
  refine Exists.intro u (And.intro hs ?_)
  rw [B.at_slot hs] at *
  have e : i = B.pt u := hs.2.symm
  subst i
  simp only [orig, <- show B.lo u = G.off (B.pt u) from rfl] at *
  by_cases bit : m u = true
  case neg => simp [bit] at h
  simp only [bit, ite_true, Equiv.swap_apply_def] at *
  split
  next eq =>
    exact And.intro (.inl (add_eq_left.mp eq)) (.inr rfl)
  split
  next eq =>
    exact And.intro (.inr (by rw [pos, <- eq]; abel)) (.inl rfl)
  next ne => simp_all

theorem avoids (m : Mask) {s : Bool} {r i : I} {u : Key} {z : Fin L}
    (hs : B.leg u = s) (hp : B.pt u in' G.N r) (hi : i in' G.N r)
    (hne : Ne i (B.pt u)) (hz : z = 0 \/ z = B.pos u) :
    Ne (B.lab m s i z) (B.lo u) /\ Ne (B.lab m s i z) (B.hi u) := by
  by_cases h : B.lab m s i z = G.orig i z
  . rw [h]
    exact B.other hp hi hne hz
  cases B.changed h with | intro v h =>
  have hv := h.1
  have labv := h.2.2
  have ne : Ne v u := by
    intro e
    subst v
    exact hne hv.2.symm
  rcases labv with eq | eq
  . rw [eq]
    exact And.intro (mt (B.unique v u (hv.1.trans hs.symm)) ne) (B.lo_hi v u)
  . rw [eq]
    exact And.intro (Ne.symm (B.lo_hi u v)) (fun e => ne (B.separate e))

theorem good (e : Names L) (m : Mask) (s : Bool) :
    G.Good (fun i z => e s (B.lab m s i z)) := by
  refine And.intro (fun i => (e s).bijective.comp ((B.perm m s i).bijective.comp
    (Equiv.addLeft (G.off i)).bijective)) ?_
  intro r z i hi j hj he
  have eq := (e s).injective he
  by_contra ne
  have orig_eq {a b : I} (ha : a in' G.N r) (hb : b in' G.N r) (n : Ne b a)
      (he : B.lab m s a z = B.lab m s b z) : B.lab m s a z = G.orig a z := by
    by_contra h
    cases B.changed h with | intro u h =>
    have hu := h.1
    have hz := h.2.1
    have hv := h.2.2
    have ep : B.pt u = a := hu.2
    subst a
    rw [he] at hv
    exact (B.avoids m hu.1 ha hb n hz).elim fun l r => hv.elim l r
  have back := orig_eq hj hi ne eq.symm
  rw [orig_eq hi hj (Ne.symm ne) eq, back] at eq
  exact ne (G.inj r hi hj (add_right_cancel eq))

end Young.Eight.Rows.StarGraph.Board
