import Eight.StarColumns
import Eight.StarCollect

/- Young 2612.10047, Section 6.2. -/
noncomputable section
namespace Young.Eight.Rows.Star
open OddPart Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {q L J v k n b : Nat}
  [NeZero L] [NeZero J] (G : StarGraph L k I) (r : Start.Layout L J v)
  (M : I -> Finset I) (o : I -> Fin J)

set_option synthInstance.maxSize 512 in
theorem combine (total : q*L+v = n) (nc : Fintype.card I = 4*b)
    (f h : Names q L I)
    (A : Row q L L I -> Label q L v -> Prop) (B : Row q L J I -> Label q L v -> Prop)
    (pa : Pattern n A) (pb : Pattern n B)
    (ha : forall x, (univ.filter fun i => A i x).card =
      (univ.filter fun i => name f (ends r.wide G.off) i = x).card*n)
    (hb : forall x, (univ.filter fun i => B i x).card =
      (univ.filter fun i => name h (ends r.thin o) i = x).card*n)
    (pf : forall a s i, Function.Bijective (f a s i))
    (ph : forall a s i, Function.Bijective (h a s i))
    (a : Vec (Fin (2*v))) (aa : Pure v a /\ mass a <= 2*L*Fintype.card I /\
      defect A = groups (fun i => G.counts (f i)) + extra a)
    (c : Vec (Fin (2*v))) (cc : Pure v c /\ mass c <= 2*J*Fintype.card I /\
      defect B = -groups (fun i => G.counts (h i)) + extra c) :
    Supply n (16*n*b) (16*b*L) (fun i => G.counts (f i) - G.counts (h i)) v := by
  refine Exists.intro (a+c) (And.intro (aa.1.add cc.1) (And.intro ?_ ?_))
  . apply (mass_add a c).trans
    apply (Nat.add_le_add aa.2.1 cc.2.1).trans
    rw [nc]
    calc
      _ <= 2*L*(4*b)+2*L*(4*b) := Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ r.small)) _
      _ = _ := by ring
  apply fair (pa.directSum pb)
  . simp only [Row, Place, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nc]
    have eq := r.total
    rw [<- total]
    linear_combination (8*b)*eq
  . rw [defect_add, aa.2.2, cc.2.2, extra_add]
    simp only [groups_eq, groupAt_sub, sum_sub_distrib]
    abel
  . intro x
    have count {Y : Type} [Fintype Y] (p : Y -> Label q L v -> Prop) :
        (univ.filter fun i => p i x).card = univ.sum fun i => if p i x then (1 : Nat) else 0 := by
      rw [<- sum_filter]; simp
    have split : (univ.filter fun i => Sum.elim A B i x).card =
        (univ.filter fun i => A i x).card + (univ.filter fun i => B i x).card := by
      rw [count, count, count, Fintype.sum_sum_type]; rfl
    rw [split, ha, hb, <- add_mul, columns r pf ph, nc]
    ring

set_option synthInstance.maxSize 512 in
include r in
theorem copy (hn : 0 < n) (total : q*L+v = n) (nc : Fintype.card I = 4*b)
    (x : Witness n (layer (wide (q:=q) (L:=L) M) Eq))
    (y : Witness n (layer (dense (q:=q) (L:=L) (R:=J)) (sparse G.N)))
    (inj : forall i, Set.InjOn G.off (M i))
    (omitMark : forall i j, Membership.mem (M i) j -> G.off i <> G.off j)
    (cov : forall i z, Membership.mem ((M i).image G.off) z <->
      Not (Membership.mem ((G.N i).image G.off) z))
    (endInj : forall i, Set.InjOn o (G.N i))
    (d : Fin q -> Arrays (Fin L)) (good : forall a, G.Copy (d a)) :
    Supply n (16*n*b) (16*b*L) d v := by
  let e := fun a => (good a).choose
  let h : Names q L I := fun a => (good a).choose_spec.choose
  let f := original G e
  have gh (a s) : G.Good (h a s) := (good a).choose_spec.choose_spec.1 s
  have eq : d = fun i => G.counts (f i) - G.counts (h i) :=
    funext fun i => (good i).choose_spec.choose_spec.2
  have vf := valid_original r G inj e
  have vh := shiftedValid _ r.thin_inj _ endInj h (fun a s => (gh a s).1)
    (fun a s => (gh a s).2)
  have wideOK := valid_wide vf (by
    intro s t i j z hj same
    exact omitMark i j hj (add_right_cancel (r.aligned same).symm))
  have thinOK := valid_thin vh (by
    intro s t ne i j u w same
    exact ne (r.thin_eq.mp same).1)
  have A := realize x wideOK hn
  have B := realize y thinOK hn
  have ao := wideRow vf (covers_original G cov e) (fun s i x =>
    (shiftedRange r.wide G.off s i x).trans (r.wide_range s x))
  have bo := thinRow vh (fun s i x =>
    (shiftedRange r.thin o s i x).trans (r.thin_range s x))
  cases collect G f total false _ A.2.2 ao (end_wide vf) with | intro a ha =>
  cases collect G h total true _ B.2.2 bo (end_thin vh) with | intro c hc =>
  rw [eq]
  exact combine G r o total nc f h _ _ A.1 B.1 A.2.1 B.2.1 vf.perm vh.perm a ha c hc

end Young.Eight.Rows.Star
