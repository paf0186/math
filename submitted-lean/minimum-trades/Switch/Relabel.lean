module

public import Switch.Twenty

@[expose] public section
open Finset Matrix
namespace Switch.Twenty
variable {n : Nat} {H Y : Mat n} {R C : Finset (Fin n)} {i j k : Fin n}

def Equivalent (H Y : Mat n) :=
  exists (p q : Equiv.Perm (Fin n)) (a b : Fin n -> Int),
    (forall i, Sign (a i)) /\ (forall j, Sign (b j)) /\
    forall i j, Y i j = a i * b j * H (p i) (q j)

theorem Equivalent.make (p q : Equiv.Perm (Fin n)) (a b : Fin n -> Int)
    (ha : forall i, Sign (a i)) (hb : forall j, Sign (b j))
    (t : forall i j, Y i j = a i * b j * H (p i) (q j)) : Equivalent H Y := by
  unfold Equivalent
  use p,q,a,b

theorem Equivalent.elim {P : Prop} (e : Equivalent H Y)
    (t : forall (p q : Equiv.Perm (Fin n)) (a b : Fin n -> Int),
      (forall i, Sign (a i)) -> (forall j, Sign (b j)) ->
      (forall i j, Y i j = a i * b j * H (p i) (q j)) -> P) : P := by
  unfold Equivalent at e
  refine e.elim fun p v => v.elim fun q w => w.elim fun a z => z.elim fun b u => ?_
  exact t p q a b u.1 u.2.1 u.2.2

theorem Equivalent.of_transpose (e : Equivalent H.transpose Y.transpose) : Equivalent H Y := by
  refine Equivalent.elim e fun p q a b ha hb t => ?_
  exact Equivalent.make q p b a hb ha (fun i j => by rw [mul_comm (b i)]; exact t j i)

def multiplier (S : Finset (Fin n)) (i : Fin n) : Int := if Membership.mem S i then -1 else 1

theorem unit_mult (S : Finset (Fin n)) (i : Fin n) : Sign (multiplier S i) := by
  simp only [multiplier]
  split <;> simp [Sign]

theorem Masked.entry (m : Masked H Y R C) (h : Signs H) (g : Signs Y) (i p) :
    Y i p = (if Membership.mem R i then multiplier C p else 1) * H i p := by
  by_cases hi : Membership.mem R i /\ Membership.mem C p
  . rw [changed_sign h g (mem_dif.mpr ((m i p).mpr hi))]
    simp [multiplier,hi.1,hi.2]
  . have eq := not_ne_iff.mp (mt (m i p).mp hi)
    by_cases ir : Membership.mem R i
    . simp [ir,multiplier,show Not (Membership.mem C p) from fun f => hi (And.intro ir f),eq]
    . simp [ir,eq]

theorem Masked.lines (m : Masked H Y R C) (h : Signs H) (g : Signs Y) (r : R = univ) :
    Equivalent H Y := by
  refine Equivalent.make 1 1 (fun _ => 1) (multiplier C) (fun _ => .inl rfl) (unit_mult C) (fun i p => ?_)
  simp [m.entry h g i p,r]

theorem swap_quotient (h : Signs H) {s : Int} (hs : Sign s) (k p : Fin n) :
    (if Membership.mem ({i,j} : Finset _) k then multiplier (side H i j s) p else 1) * H k p =
    (if Membership.mem ({i,j} : Finset _) k then -s else 1) * H (Equiv.swap i j k) p := by
  by_cases ki : k = i
  . subst k
    rcases h i p with a|a <;> rcases h j p with b|b <;>
      rcases hs with e|e <;> norm_num [multiplier,a,b,e]
  by_cases kj : k = j
  . subst k
    rcases h i p with a|a <;> rcases h j p with b|b <;>
      rcases hs with e|e <;> norm_num [multiplier,a,b,e]
  simp [ki,kj,Equiv.swap_apply_of_ne_of_ne ki kj]

theorem Masked.exchange (m : Masked H Y R C) (h : Signs H) (g : Signs Y)
    (e : PairCut H R C) : Equivalent H Y := by
  refine e.elim fun i f => f.elim fun j g1 => g1.elim fun s t => ?_
  have hs := t.2.1
  have r := t.2.2.1
  have eq := t.2.2.2
  subst C
  let a (k) := if Membership.mem ({i,j} : Finset _) k then -s else 1
  have ha (k) : Sign (a k) := by
    unfold a
    split
    . rcases hs with d|d <;> simp [d,Sign]
    . exact .inl rfl
  rcases r with r|r
  . refine Equivalent.make (Equiv.swap i j) 1 a (fun _ => 1) ha (fun _ => .inl rfl) (fun k p => ?_)
    rw [m.entry h g,r,mul_one]
    exact swap_quotient (i := i) (j := j) h hs k p
  . refine Equivalent.make (Equiv.swap i j) 1 a (multiplier (side H i j s)) ha (unit_mult _) (fun k p => ?_)
    rw [m.entry h g,mul_comm (a k),mul_assoc]
    change _ = _ * ((if Membership.mem ({i,j} : Finset _) k then -s else 1) * H (Equiv.swap i j k) p)
    rw [<- swap_quotient (i := i) (j := j) h hs,<- r,<- mul_assoc]
    by_cases hk : Membership.mem R k
    . simp [hk]
    . simp [hk,(unit_mult _ _).sq]

theorem equivalent {A B : Mat 20} {S T : Finset (Fin 20)}
    (h : A.IsHadamard) (g : B.IsHadamard) (m : Masked A B S T)
    (rs : S.Nonempty) (ct : T.Nonempty) : Equivalent A B := by
  rcases rectangles h g m rs ct with r|r|r|r
  . exact m.lines (signs h) (signs g) r
  . exact (m.transpose.lines (signs h.transpose) (signs g.transpose) r).of_transpose
  . exact m.exchange (signs h) (signs g) r
  . exact (m.transpose.exchange (signs h.transpose) (signs g.transpose) r).of_transpose

end Switch.Twenty
