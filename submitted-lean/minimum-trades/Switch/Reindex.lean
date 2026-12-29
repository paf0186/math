module

public import Switch.Normalize

/-! A mask determines its paired sets up to a common change of index. -/
@[expose] public section
open Finset
namespace Switch.Weighing

variable {n l m : Nat} {R C : Groups n l} {S T : Groups n m}

theorem matching (same : forall i p, At R C i p <-> At S T i p) (t : Fin l) :
    exists u, R.sets t = S.sets u /\ C.sets t = T.sets u := by
  cases R.nonempty t
  rename_i i hi
  cases C.nonempty t
  rename_i p hp
  refine ((same i p).mp (Exists.intro t (And.intro hi hp))).elim fun u z => ?_
  have si := z.1
  have tp := z.2
  refine Exists.intro u (And.intro ?_ ?_)
  . ext j
    constructor
    . intro hj
      refine ((same j p).mp (Exists.intro t (And.intro hj hp))).elim fun v aux => ?_
      have sj := aux.1
      have tv := aux.2
      rwa [<- T.uniq tv tp]
    . intro sj
      refine ((same j p).mpr (Exists.intro u (And.intro sj tp))).elim fun v aux => ?_
      have hj := aux.1
      have cv := aux.2
      rwa [<- C.uniq cv hp]
  . ext q
    constructor
    . intro hq
      refine ((same i q).mp (Exists.intro t (And.intro hi hq))).elim fun v aux => ?_
      have sv := aux.1
      have tq := aux.2
      rwa [<- S.uniq sv si]
    . intro tq
      refine ((same i q).mpr (Exists.intro u (And.intro si tq))).elim fun v aux => ?_
      have rv := aux.1
      have hq := aux.2
      rwa [<- R.uniq rv hi]

theorem Groups.index {s t : Fin l} (e : R.sets s = R.sets t) : s = t := by
  cases R.nonempty s
  rename_i i hi
  exact R.uniq hi (by rwa [<- e])

theorem reindex (same : forall i p, At R C i p <-> At S T i p) :
    exists e : Equiv (Fin l) (Fin m), forall t, R.sets t = S.sets (e t) /\ C.sets t = T.sets (e t) := by
  choose f hf using matching same
  choose g hg using matching (fun i p => (same i p).symm)
  refine Exists.intro (Equiv.mk f g ?_ ?_) hf
  . exact fun t => Groups.index ((hf t).1.trans (hg (f t)).1).symm
  . exact fun u => Groups.index ((hg u).1.trans (hf (g u)).1).symm

end Switch.Weighing
