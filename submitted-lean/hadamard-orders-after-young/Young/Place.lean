import Young.Layout
import Young.LargePattern
import Young.SmallPattern
import Young.Matchings

namespace Young.Layout
open Finset
variable {a c d q l N : ℕ}
abbrev Table (q l a c : ℕ) := Lists (Fin (q+1)) (Fin a) (Fin c) (Fin c) l c
abbrev Dup (d : ℕ) := Fin d × F4

def into {A C : Type} (s : Bool) : Half A C ↪ Base A C where
  toFun
    | .inl i => if s then .inl (.inr i) else .inl (.inl i)
    | .inr x => .inr x
  inj' := by rintro (i|i) (j|j) <;> cases s <;> simp

def copies (X : Type) : X × Bool ≃ X ⊕ X where
  toFun
    | (x,false) => .inl x
    | (x,true) => .inr x
  invFun := Sum.elim (fun x => (x,false)) (fun x => (x,true))
  left_inv := by rintro ⟨x,(_|_)⟩ <;> rfl
  right_inv := by rintro (x|x) <;> rfl

theorem placeLarge (T : Table q l a c)
    (h : Pattern N (largeSeen (d := d) T.large)) (side : Bool) :
    Pattern N (big (C := Fin c) (D := Dup d) T.small side) := by
  let e := (T.place.symm.prodCongr (Equiv.refl (Dup d × Bool))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (copies _))
  have re : Pattern N (fun (i : RowsBig (Fin a) (Fin c) (Dup d))
      (k : Half (Fin a) (Fin c) × F4) => k.1 ∉ omitted T.small i.1) := by
    have p : Pattern N (fun (i : RowsBig (Fin a) (Fin c) (Dup d))
        (k : (Fin (q+1) × Fin l) × F4) => T.place k.1 ∉ omitted T.small i.1) := by
      refine h.reindex e ?_
      rintro ⟨i,t,b⟩ ⟨⟨g,x⟩,u⟩
      obtain ⟨⟨g',z⟩,rfl⟩ := T.place.surjective i
      cases b <;> simp [e, copies, largeSeen, T.seen, ne_comm]
    refine p.embed (T.place.toEmbedding.prodMap (Function.Embedding.refl _)) ?_
    rintro i ⟨k,u⟩
    obtain ⟨v,rfl⟩ := T.place.surjective k
    simp [Function.Embedding.prodMap]
  refine re.embed ((into side).prodMap (Function.Embedding.refl _)) ?_
  rintro ⟨i,t,b⟩ ⟨k,u⟩
  simp only [Prod.exists, Function.Embedding.prodMap, Prod.map, Function.Embedding.coeFn_mk, Prod.mk.injEq]
  rcases i with (i|i|i) <;> rcases k with ((k|k)|k|k) <;> cases side <;>
    simp [big, Sum.exists, into, omitted]

theorem placeSmall (T : Table q l a c)
    (h : Pattern N (smallSeen (d := d) T.pick)) :
    Pattern N (little (C := Fin c) (D := Dup d) T.small) := by
  let e := ((Equiv.sumProdDistrib (Fin a) (Fin a) (Dup d)).prodCongr
    (Equiv.refl Bool)).trans (copies _)
  have re : Pattern N (fun (i : RowsLittle (Fin a) (Dup d)) k =>
      smallSeen (d := d) T.pick (Equiv.sumProdDistrib _ _ _ i.1) k) := by
    refine (h.directSum h).reindex e ?_
    rintro ⟨i,(_|_)⟩ k <;> rfl
  refine re.embed (Function.Embedding.inl.prodMap (Function.Embedding.refl _)) ?_
  rintro ⟨⟨(i|i),t⟩,b⟩ ⟨((k|k)|k),u⟩ <;>
    simp [little, Function.Embedding.prodMap, smallSeen, (T.pick_selects i).2]

end Young.Layout
