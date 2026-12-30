import Young.Place
import Young.TwinOps
import Young.TwinFinish
import Young.TwinInputs
import Young.TwinLarge
import Young.TwinSmall
import Young.SkewPrime

namespace Young.Single
open Layout
abbrev RowsBig (A C D : Type) := Half A C × D
abbrev RowsLittle (A D : Type) := (A ⊕ A) × D
abbrev AllRows (A C D : Type) := (RowsBig A C D ⊕ RowsBig A C D) ⊕ RowsLittle A D

variable {A C D : Type}

def pair : (Base A C × D) × Bool ≃ AllRows A C D where
  toFun
    | ((.inl (.inl i),d),false) => .inl (.inl (.inl i,d))
    | ((.inl (.inr i),d),false) => .inl (.inr (.inl i,d))
    | ((.inl (x),d),true) => .inr (x.swap,d)
    | ((.inr x,d),false) => .inl (.inl (.inr x,d))
    | ((.inr x,d),true) => .inl (.inr (.inr x.swap,d))
  invFun
    | .inl (.inl (.inl i,d)) => ((.inl (.inl i),d),false)
    | .inl (.inr (.inl i,d)) => ((.inl (.inr i),d),false)
    | .inr (x,d) => ((.inl x.swap,d),true)
    | .inl (.inl (.inr x,d)) => ((.inr x,d),false)
    | .inl (.inr (.inr x,d)) => ((.inr x.swap,d),true)
  left_inv := by rintro ⟨⟨((i|i)|x),d⟩,(_|_)⟩ <;> simp
  right_inv := by
    rintro ( (⟨(i|x),d⟩|⟨(i|x),d⟩) | ⟨(i|i),d⟩ ) <;> simp

def big (S : A → Finset A) (side : Bool) (row : RowsBig A C D) (l : Base A C × F4) : Prop :=
  match row.1, l.1 with
  | .inl i, .inl (.inl j) => side = false ∧ j ∉ S i
  | .inl i, .inl (.inr j) => side = true ∧ j ∉ S i
  | .inl _, .inr _ => True
  | .inr _, .inl (.inl _) => side = false
  | .inr _, .inl (.inr _) => side = true
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inr _), .inr (.inr _) => False
  | .inr _, .inr _ => True

def little (S : A → Finset A) (row : RowsLittle A D) (l : Base A C × F4) : Prop :=
  match row.1, l.1 with
  | .inl _, .inl (.inl _) => True
  | .inr _, .inl (.inr _) => True
  | .inl i, .inl (.inr j) => j ∈ S i
  | .inr i, .inl (.inl j) => j ∈ S i
  | _, .inr _ => False

def allSeen (S : A → Finset A) : AllRows A C D → Base A C × F4 → Prop :=
  Sum.elim (Sum.elim (big S false) (big S true)) (little S)

theorem complement (S : A → Finset A) (i : Base A C × D) (l : Base A C × F4) :
    allSeen S (pair (i,true)) l ↔ ¬ allSeen S (pair (i,false)) l := by
  rcases i with ⟨((i|i)|(i|i)),d⟩
  all_goals rcases l with ⟨((j|j)|(j|j)),k⟩ <;> simp [allSeen,pair,big,little,Sum.swap]

variable [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
set_option synthInstance.maxSize 512 in
theorem assemble {S : A → Finset A} {N b : ℕ} (pos : 0 < N)
    (rows : Fintype.card (Base A C × D) = N*b)
    (labs : Fintype.card (Base A C × F4) = 2*N)
    (large : ∀ side, Twin N (big (C := C) (D := D) S side))
    (small : Twin N (little (C := C) (D := D) S)) :
    ∃ (A : Rows (Fin (2*N*b)) (2*N) b) (e : Fin (2*N) ≃ Fin N × Bool),
      ∀ i k, A.pos i (e.symm (k,true)) = A.pos i (e.symm (k,false)) := by
  have h : Twin N (allSeen (C := C) (D := D) S) :=
    ((large false).directSum (large true)).directSum small
  exact Twin.finish pos rows labs (h.reindex pair (fun _ _ => Iff.rfl)) (complement S)
open Finset
variable {a c d q l N : ℕ}
theorem placeLarge (T : Table q l a c)
    (h : Twin N (fun (i : LargeRow q l d) k => largeSeen T.large (.inl i) k)) (side : Bool) :
    Twin N (big (C := Fin c) (D := Dup d) T.small side) := by
  let e := T.place.symm.prodCongr (Equiv.refl (Dup d))
  have re : Twin N (fun (i : RowsBig (Fin a) (Fin c) (Dup d))
      (k : Half (Fin a) (Fin c) × F4) => k.1 ∉ omitted T.small i.1) := by
    have p : Twin N (fun (i : RowsBig (Fin a) (Fin c) (Dup d))
        (k : (Fin (q+1) × Fin l) × F4) => T.place k.1 ∉ omitted T.small i.1) := by
      refine h.reindex e ?_
      rintro ⟨i,t⟩ ⟨⟨g,x⟩,u⟩
      obtain ⟨⟨g',z⟩,rfl⟩ := T.place.surjective i
      simp [e, largeSeen, T.seen, ne_comm]
    refine p.embed T.place.toEmbedding ?_
    rintro i ⟨k,u⟩
    obtain ⟨v,rfl⟩ := T.place.surjective k
    simp [Function.Embedding.prodMap]
  refine re.embed (into side) ?_
  rintro ⟨i,t⟩ ⟨k,u⟩
  simp only [Prod.exists, Function.Embedding.prodMap, Prod.map, Function.Embedding.coeFn_mk, Prod.mk.injEq]
  rcases i with (i|i|i) <;> rcases k with ((k|k)|k|k) <;> cases side <;>
    simp [big, Sum.exists, into, omitted]

theorem placeSmall (T : Table q l a c)
    (h : Twin N (smallSeen (d := d) T.pick)) :
    Twin N (little (C := Fin c) (D := Dup d) T.small) := by
  have re := h.reindex (Equiv.sumProdDistrib (Fin a) (Fin a) (Dup d))
    (g := fun i k => smallSeen (d := d) T.pick (Equiv.sumProdDistrib _ _ _ i) k)
    (fun _ _ => Iff.rfl)
  refine re.embed Function.Embedding.inl ?_
  rintro ⟨(i|i),t⟩ ⟨((k|k)|k),u⟩ <;>
    simp [little, Function.Embedding.prodMap, smallSeen, (T.pick_selects i).2]

end Young.Single

namespace Young.Results
open Layout

theorem fourConstruction : FourConstruction := by
  rintro n d ⟨u,v,q,ou,ov,le,cong,mq,pq,pu,pv,pl,pa,eq,rfl⟩
  let a := (q+1)*(u+v)-2*u
  have up := ou.pos
  have vp := ov.pos
  have hd := Nat.lcm_pos up vp
  have hp := Nat.le_mul_of_pos_left (u+v) (by omega : 0 < q+1)
  have apos : 0 < a := by unfold a; omega
  have hn : n = a+u := by unfold a; rw [Nat.add_mul,one_mul]; omega
  obtain ⟨T⟩ : Nonempty (Table q (u+v) a u) :=
    exists_lists (by simp) (by simp) (by omega) (by simp [a])
  obtain ⟨HL,HR,HC,HA,bl,br,bc,ba,ac,ls,rs,sym⟩ :=
    twinInputs u v q ou ov le cong mq pq pu pv pl pa
  obtain ⟨C,skew⟩ := skewPrime pq mq
  have big : Twin (4*(q*(u+v)+v)) (fun (i : LargeRow q (u+v) (u.lcm v)) k =>
      largeSeen T.large (.inl i) k) := by
    generalize h : T.large = perms
    have inj : ∀ g i, Function.Injective (fun k => perms g k i) := by
      subst perms
      exact fun g i => (T.large_selects g i).1
    clear h
    revert inj
    revert perms
    rw [show u+v-u = v by omega]
    intro perms inj
    exact twinLarge C skew (by omega : 0 < u+v) vp hd (Nat.dvd_lcm_right u v)
      bl br ls rs sym perms inj
  have little := twinSmall apos up hd (Nat.dvd_lcm_left u v) ba bc ac T.pick
    (fun i => (T.pick_selects i).1)
  rw [← eq,hn] at big
  rw [hn]
  refine Single.assemble (S := T.small) (C := Fin u) (D := Dup (u.lcm v))
    (by omega) ?_ ?_ (Single.placeLarge T big) (Single.placeSmall T little)
  · simp [Base,Dup,F4]; ring
  · simp [Base,F4]; ring

end Young.Results
