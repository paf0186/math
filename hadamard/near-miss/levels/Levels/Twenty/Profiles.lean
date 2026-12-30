module

public import Levels.Twenty.Count

/-! The short part has size four. The long part has size sixteen.
Stage 0 has odd large rows. Stages 1 to 4 have odd small rows
and successively stronger restrictions on singleton and double edits. -/
@[expose] public section
namespace NearMiss.Levels.Twenty

def floorCost (stage : Nat) (small : Bool) : Int :=
  if small then (if stage = 0 then 0 else 1)
  else (if stage = 0 then 1 else if stage <= 2 then 2 else 4)

def old (small : Bool) : Int := if small then 8 else 2

def Allowed (stage : Nat) (small : Bool) (k u v : Int) : Prop :=
  let x := 2-u
  let y := old small-v
  And (floorCost stage small <= k)
  (And (k % 2 = floorCost stage small % 2)
  (And (|x| + |y| <= 2*k)
  (And ((x+y-2*k) % 4 = 0)
  (And (0 <= x*v)
  (And (0 <= y*u)
  (And (Ne u 0 -> Ne v 0 -> |x|+|y| = 2*k)
  (And (2 <= stage -> small = false -> k = 2 -> u = 2)
  (And (2 <= stage -> small = true -> k = 1 -> u = 0)
  (And (stage = 4 -> small = true -> 3 <= k)
       (stage = 4 -> And (|y| <= 4) (And (k <= 6) (Ne v 0 -> 2*k <= |x|+4))))))))))))

instance (stage : Nat) (small : Bool) (k u v : Int) : Decidable (Allowed stage small k u v) := by
  unfold Allowed
  dsimp only
  infer_instance

def pool (stage : Nat) (small : Bool) : List Stat :=
  (List.range 21).flatMap fun (k : Nat) =>
    (List.range 5).flatMap fun (a : Nat) =>
      (List.range 17).flatMap fun (b : Nat) =>
        let u := 2*(a:Int)-4
        let v := 2*(b:Int)-16
        if Allowed stage small k u v then [stat k u v] else []

theorem member {stage : Nat} {small : Bool} {k u v : Int}
    (hk : And (0 <= k) (k <= 20)) (hu : And (-4 <= u) (u <= 4))
    (hv : And (-16 <= v) (v <= 16)) (eu : u % 2 = 0) (ev : v % 2 = 0)
    (h : Allowed stage small k u v) : Membership.mem (pool stage small) (stat k u v) := by
  have ek : Membership.mem (List.range 21) k.toNat := List.mem_range.mpr (by omega)
  have ea : Membership.mem (List.range 5) ((u+4)/2).toNat := List.mem_range.mpr (by omega)
  have eb : Membership.mem (List.range 17) ((v+16)/2).toNat := List.mem_range.mpr (by omega)
  unfold pool
  refine List.mem_flatMap.mpr (Exists.intro k.toNat (And.intro ek ?_))
  refine List.mem_flatMap.mpr (Exists.intro ((u+4)/2).toNat
    (And.intro ea ?_))
  refine List.mem_flatMap.mpr (Exists.intro ((v+16)/2).toNat
    (And.intro eb ?_))
  have a : 2*(((u+4)/2).toNat:Int)-4 = u := by omega
  have b : 2*(((v+16)/2).toNat:Int)-16 = v := by omega
  simp only [a,b,Int.toNat_of_nonneg hk.1,h,ite_true,List.mem_singleton]

def goal (m : Nat) := Stat.mk 20 (80-4*(16-(m:Int))) (320-4*(16-(m:Int))) (-4*(16-(m:Int)))

def zero : Stat := Stat.mk 0 0 0 0

def limit (stage m : Nat) (small : Bool) : Int :=
  20 - 4*floorCost stage true - m*floorCost stage false + floorCost stage small

def options (stage m : Nat) (small : Bool) : List Stat :=
  (pool stage small).filter (fun x => decide (x.cost <= limit stage m small))

def possible (stage m : Nat) : Bool :=
  let a := floorCost stage true
  let b := floorCost stage false
  chooseRows a (m*b) (chooseRows b 0 (fun z => decide (z = zero)) m
    (options stage m false)) 4 (options stage m true) (goal m)

end NearMiss.Levels.Twenty
