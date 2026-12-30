module

public import Levels.HallCensus.Marks
import Mathlib.Tactic

/-! A verified edge carries a marked choice by a signed automorphism.
Following edges toward decreasing depths gives the orbit cover. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Marked
open _root_.Levels.DistanceExamples

variable {h roots forest : Array Nat} {gs : Array Gen} {v w u : Nat} {H : M}

def Related (H : M) (v w : Nat) : Prop :=
  Exists fun r : P => Exists fun c : P => Exists fun a : I -> Bool =>
  Exists fun b : I -> Bool =>
    And (forall i j, H (r i) (c j) = if a i = b j then H i j else -H i j)
    (And (forall i, atRow v i = atRow w (r i))
      (forall j : I, pivot v = j.val -> pivot w = (c j).val))

theorem Related.refl (H : M) (v : Nat) : Related H v v := by
  exact Exists.intro (Equiv.refl _) (Exists.intro (Equiv.refl _)
    (Exists.intro (fun _ => false) (Exists.intro (fun _ => false)
      (And.intro (fun i j => rfl) (And.intro (fun i => rfl) (fun _ e => e))))))

theorem Related.trans (f : Related H u v) (g : Related H v w) : Related H u w := by
  cases f with | intro r f =>
  cases f with | intro c f =>
  cases f with | intro a f =>
  cases f with | intro b f =>
  cases g with | intro s g =>
  cases g with | intro d g =>
  cases g with | intro l g =>
  cases g with | intro m g =>
    refine Exists.intro (r.trans s) (Exists.intro (c.trans d)
      (Exists.intro (fun i => a i ^^ l (r i)) (Exists.intro (fun j => b j ^^ m (c j))
        (And.intro ?_ (And.intro (fun i => (f.2.1 i).trans (g.2.1 _))
          (fun j e => g.2.2 (c j) (f.2.2 j e)))))))
    intro i j
    simp only [Equiv.trans_apply,g.1 (r i) (c j),f.1 i j]
    rcases Bool.eq_false_or_eq_true (a i) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (b j) with hb|hb <;>
      rcases Bool.eq_false_or_eq_true (l (r i)) with hl|hl <;>
      rcases Bool.eq_false_or_eq_true (m (c j)) with hm|hm <;> simp [ha,hb,hl,hm]

theorem perm {a b : Nat} (e : bij a b = true) :
    Exists fun r : P => forall i, (r i).val = ix a i.val := by
  have k (i : I) : And (ix a i.val < 20) (ix b (ix a i.val) = i.val) := by
    simpa using List.all_eq_true.mp e i.val (List.mem_range.mpr i.isLt)
  let f : I -> I := fun i => Fin.mk _ (k i).1
  have inj : Function.Injective f := by
    intro i j eq
    have z : ix a i.val = ix a j.val := congrArg Fin.val eq
    exact Fin.ext ((k i).2.symm.trans ((congrArg (ix b) z).trans (k j).2))
  exact Exists.intro (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)) (fun _ => rfl)

theorem follows {g : Gen} (e : g.valid h = true) (z : g.sends v w = true) :
    Related (unpack h) v w := by
  simp only [Gen.valid,Gen.sends,Bool.and_eq_true,beq_iff_eq] at e z
  cases perm e.1.1 with | intro r hr =>
  cases perm e.1.2 with | intro c hc =>
    refine Exists.intro r (Exists.intro c (Exists.intro (fun i => g.s.testBit i.val)
      (Exists.intro (fun j => g.t.testBit j.val) (And.intro ?_ (And.intro ?_ ?_)))))
    . intro i j
      have a := List.all_eq_true.mp (List.all_eq_true.mp e.2 _ (List.mem_range.mpr i.isLt))
        _ (List.mem_range.mpr j.isLt)
      simp only [unpack,Matrix.of_apply,hr,hc,<- beq_iff_eq.mp a]
      rcases Bool.eq_false_or_eq_true (g.s.testBit i.val) with hs|hs <;>
        rcases Bool.eq_false_or_eq_true (g.t.testBit j.val) with ht|ht <;>
        rcases Bool.eq_false_or_eq_true ((h[i.val]?.getD 0).testBit j.val) with he|he <;>
        simp [hs,ht,he]
    . intro i
      unfold atRow
      rw [hr]
      exact beq_iff_eq.mp (List.all_eq_true.mp z.2 _ (List.mem_range.mpr i.isLt))
    intro j e
    rw [hc,<- e,z.1.2]

def Hit (H : M) (roots : Array Nat) (w : Nat) : Prop :=
  Exists fun u => And (Membership.mem roots u) (Related H u w)

theorem reaches (aut : gs.toList.all (Gen.valid h) = true)
    (cert : verified gs roots forest = true) (i : Nat) (lt : i < forest.size) :
    Hit (unpack h) roots (vertex (forest[i]?.getD 0)) := by
  have all (n : Nat) : forall j : Nat, j < forest.size ->
      depth (forest[j]?.getD 0) < n -> Hit (unpack h) roots (vertex (forest[j]?.getD 0)) := by
    induction n with
    | zero => intro j _ el; omega
    | succ n ih =>
      intro j hj bound
      have a := List.all_eq_true.mp cert j (List.mem_range.mpr hj)
      let x := forest[j]?.getD 0
      let y := forest[parent x]?.getD 0
      change depth x < n+1 at bound
      change Hit _ _ (vertex x)
      change (if depth x = 0 then roots[parent x]? == some (vertex x) else
        decide (parent x < forest.size) && decide (depth y < depth x) &&
          gs[edge x]?.any (Gen.sends (vertex y) (vertex x))) = true at a
      split at a
      . exact Exists.intro (vertex x) (And.intro (Array.mem_of_getElem? (beq_iff_eq.mp a))
          (Related.refl _ _))
      simp only [Bool.and_eq_true,decide_eq_true_eq] at a
      have e := a.2
      cases g : gs[edge x]? with
      | none => simp [g] at e
      | some gen =>
        have t : gen.sends (vertex y) (vertex x) = true := by simpa [g] using e
        have m : Membership.mem gs gen := Array.mem_of_getElem? g
        have r := follows (List.all_eq_true.mp aut _ (by simpa using m)) t
        have lt' : depth y < n := Nat.lt_of_lt_of_le a.1.2 (Nat.le_of_lt_succ bound)
        cases ih _ a.1.1 lt' with | intro k hk =>
          exact Exists.intro k (And.intro hk.1 (hk.2.trans r))
  exact all _ i lt (Nat.lt_succ_self _)

theorem cover (aut : gs.toList.all (Gen.valid h) = true)
    (cert : verified gs roots forest = true) (exh : marks h = forest.toList.map vertex)
    (hm : Membership.mem (marks h) w) : Hit (unpack h) roots w := by
  rw [exh] at hm
  cases List.mem_map.mp hm with | intro x hx =>
    have m : Membership.mem forest x := by simpa using hx.1
    cases Array.getElem_of_mem m with | intro i g =>
      have eq := hx.2
      have hi := g.1
      rw [<- eq, <- g.2]
      simpa [hi] using reaches aut cert i hi

end NearMiss.Levels.HallCensus.Marked
