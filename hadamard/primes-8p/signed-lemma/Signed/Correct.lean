import Signed.Interface

/- Paired corrections for Young 2612.10047, Sections 6 and 7. -/
noncomputable section
namespace Young.Eight.Rows.Signed
open Finset OddPart
open scoped Classical

private def swapSides {X : Type} (f : Arrays X) : Arrays X := fun s => f (!s)

private structure Marginal {X : Type} [Fintype X] [DecidableEq X]
    (f : Arrays X) : Prop where
  total : forall s b, univ.sum (f s b) = 0
  points : forall s, ZeroDeg (univ.sum (f s))

section Ordinary

variable {X : Type} [Fintype X] [LinearOrder X]
  {k N C : Nat} {P : Nat -> Arrays X -> Prop}

private def upperHalf (c : X -> X -> Int) (a b : X) : Int :=
  if a < b then c a b else if a = b then c a b / 2 else 0

omit [Fintype X] in
private theorem upperHalf_add_transpose (c : X -> X -> Int)
    (symm : forall a b, c a b = c b a) (diag : forall a, Even (c a a)) (a b : X) :
    upperHalf c a b + upperHalf c b a = c a b := by
  rcases lt_trichotomy a b with lt | rfl | gt
  . simp [upperHalf, lt, lt.ne.symm, lt_asymm lt]
  . have h := Int.even_iff.mp (diag a)
    simp only [upperHalf, lt_irrefl, ite_false, ite_true]
    omega
  . simp [upperHalf, gt, gt.ne.symm, lt_asymm gt, symm b a]

omit [Fintype X] in
private theorem upperHalf_bound (c : X -> X -> Int) (a b : X) :
    (upperHalf c a b).natAbs <= (c a b).natAbs := by
  unfold upperHalf
  split_ifs <;> omega

private theorem sum_basis_one {Y : Type} [Fintype Y] [DecidableEq Y] (S : Finset Y) :
    univ.sum (basis S) = 1 := by
  rw [sum_eq_single_of_mem S (mem_univ _)]
  . simp [basis]
  . intro T _ d
    simp [basis, Ne.symm d]

private theorem mass_basis_one {Y : Type} [Fintype Y] [DecidableEq Y] (S : Finset Y) :
    mass (basis S) = 1 := by
  unfold mass
  rw [sum_eq_single_of_mem S (mem_univ _)]
  . simp [basis]
  . intro T _ d
    simp [basis, Ne.symm d]

private theorem deg_add {Y : Type} [Fintype Y] [DecidableEq Y]
    (f g : Vec Y) (x : Y) : deg (f+g) x = deg f x + deg g x := by
  unfold deg
  rw [<- sum_add_distrib]
  apply sum_congr rfl
  intro S _
  split <;> simp

private theorem joint_total (U : Finset X) (a o b j : X) :
    univ.sum (joint U a o b o j) = 0 := by
  let f := basis (insert a U) - basis (insert o U)
  have eq : univ.sum f = 0 := by
    simp only [f, Pi.sub_apply, sum_sub_distrib, sum_basis_one, sub_self]
  change (univ.sum fun S => mark b f j S - mark o f j S) = 0
  rw [sum_sub_distrib]
  by_cases eb : b = j <;> by_cases eo : o = j <;> simp [mark, eb, eo, eq]

/- Choose one rooted background for each point. Its edge table on the
other side is the first table for the transposed indices. -/
private theorem symmetric_edges (p : Moves k P) (hk : 3 <= k)
    (room : k+3 <= Fintype.card X) (o : X) :
    Exists fun E : X -> X -> Arrays X =>
      (forall a b, Both P 3 (E a b)) /\
      (forall a b, Mixed.RowEntry k o a b (E a b false)) /\
      (forall a b, E a b true = E b a false) /\
      (forall a b s j, univ.sum (E a b s j) = 0) := by
  have choose (a : X) := Exchange.chooseSet (k-1) [a,o] (by simp; omega)
  choose U hU fresh using choose
  have card (a : X) : (U a).card + 1 = k := by rw [hU]; omega
  let E (a b : X) : Arrays X := fun s =>
    if s then joint (U b) b o a o else joint (U a) a o b o
  refine Exists.intro E (And.intro ?_ (And.intro
    (fun a b => Mixed.row_entry o a b _ (card a) (fresh a))
    (And.intro (fun _ _ => rfl) ?_)))
  . intro a b
    by_cases e : a = o \/ b = o
    . have z : E a b = 0 := by
        funext s j
        cases s <;> rcases e with e | e <;> simp [E, joint, mark, e]
      rw [z, Both, neg_zero]
      exact And.intro (p.mono (by decide) p.zero) (p.mono (by decide) p.zero)
    exact p.edge _ _ a o b o (card a) (card b)
      (And.intro (by simp [(not_or.mp e).1]) (fresh a))
      (And.intro (by simp [(not_or.mp e).2]) (fresh b))
  . intro a b s j
    cases s <;> apply joint_total

private theorem paired_ordinary (rec : Rectangles C) (dbl : Doubles C) (hk : 3 <= k)
    (room : k+3 <= Fintype.card X) (p : Moves k P) {f : Arrays X} (good : Good k N f)
    (same : f false = f true) (diag : forall a, Even (deg (f false a) a)) :
    Exists fun g : Arrays X => P ((3+96*C)*k^3*N) g /\
      Marginal g /\ g + swapSides g = -f := by
  let o : X := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  cases symmetric_edges p hk room o with | intro E e =>
  have eMove := e.1
  have eRow := e.2.1
  have eSwap := e.2.2.1
  have eTotal := e.2.2.2
  let c (a b : X) := deg (f false b) a
  let h := upperHalf c
  let H : Arrays X := univ.sum fun a => univ.sum fun b => h a b .* E a b
  have symm (a b : X) : c a b = c b a := by
    simpa only [c, <- same] using good.mixed a b
  have hsymm (a b : X) : h a b + h b a = c a b :=
    upperHalf_add_transpose c symm diag a b
  have Hpair : H false + H true = univ.sum fun a => univ.sum fun b =>
      c a b .* E a b false := by
    simp only [H, Finset.sum_apply, Pi.smul_apply, eSwap]
    rw [sum_comm (f := fun a b => h a b .* E b a false), <- sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [<- sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [<- add_smul, hsymm]
  have Htotal (s : Bool) (j : X) : univ.sum (H s j) = 0 := by
    simp only [H, Finset.sum_apply, Pi.smul_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    rw [<- smul_sum, eTotal, smul_zero]
  have Hpoints (s : Bool) : univ.sum (H s) = 0 := by
    have eZero (a b : X) : univ.sum (E a b s) = 0 := by
      cases s
      . exact (eRow a b).total
      . rw [eSwap]; exact (eRow b a).total
    simp only [H, Finset.sum_apply, Pi.smul_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    rw [<- smul_sum, eZero, smul_zero]
  have Hmove : P (3*(k*N)) (-H) := by
    apply p.mono (Nat.mul_le_mul_left 3
      ((sum_le_sum fun a _ => sum_le_sum fun b _ => upperHalf_bound c a b).trans
        (Mixed.mixed_bound good)))
    unfold H
    rw [mul_sum, <- sum_neg_distrib]
    apply Exchange.combine p.toBudget
    intro a _
    rw [mul_sum, <- sum_neg_distrib]
    apply Exchange.combine p.toBudget
    intro b _
    rw [<- neg_smul]
    simpa only [Int.natAbs_neg] using Exchange.many p.toBudget (eMove a b) (-(h a b))
  let R := f false - (H false + H true)
  have clear : Mixed.Cleared k N R := by
    unfold R
    rw [Hpair]
    exact Mixed.remove o good false (fun a b => E a b false) eRow (Mixed.mixed_bound good)
  have Rtotal (j : X) : univ.sum (R j) = 0 := by
    have z := Mixed.deg_total (R j) (clear.pure j)
    rw [sum_eq_zero (fun x _ => clear.deg0 j x), eq_comm, mul_eq_zero] at z
    exact z.resolve_left (by omega)
  refine Exists.intro (-H + -side false R) (And.intro (p.mono ?_ (p.add Hmove
    (Mixed.cancel_side rec dbl hk room p o false R clear))) (And.intro ?_ ?_))
  . calc
      _ <= 3*(k^3*N) + 96*C*k^3*N := by
        gcongr
        exact Nat.le_self_pow (by decide : 3 <> 0) k
      _ = _ := by ring
  . constructor
    . intro s j
      cases s <;> simp [side, Pi.add_apply, Pi.neg_apply, sum_add_distrib, Htotal, Rtotal]
    . intro s x
      cases s
      . change deg (univ.sum fun j => -H false j + -R j) x = 0
        rw [sum_add_distrib, sum_neg_distrib, sum_neg_distrib, Hpoints, neg_zero, zero_add]
        simpa [clear.points x] using Mixed.deg_mul (-1) (univ.sum R) x
      . change deg (univ.sum fun j => -H true j + 0) x = 0
        simp only [add_zero, sum_neg_distrib, Hpoints, neg_zero]
        simp [deg]
  . funext s
    cases s <;> simp only [Pi.add_apply, Pi.neg_apply, swapSides, Bool.not_false, Bool.not_true,
      side, Bool.false_eq_true, ite_false, ite_true, neg_zero, add_zero, <- same, R] <;> abel

end Ordinary

section Exceptional

variable {v : Nat}

private def flipPoint (a : Frame v) : Equiv.Perm (Fin (2*v)) where
  toFun x := a (!(a.symm x).1, (a.symm x).2)
  invFun x := a (!(a.symm x).1, (a.symm x).2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] private theorem flip_frame (a : Frame v) (s : Bool) (i : Fin v) :
    flipPoint a (a (s,i)) = a (!s,i) := by simp [flipPoint]

@[simp] private theorem flip_flip (a : Frame v) (x : Fin (2*v)) :
    flipPoint a (flipPoint a x) = x :=
  (flipPoint a).left_inv x

/- Complement after exchanging both members of each exceptional pair. -/
private def rhoSet (a : Frame v) : Equiv.Perm (Finset (Fin (2*v))) where
  toFun S := univ.filter fun x => Not (Membership.mem S (flipPoint a x))
  invFun S := univ.filter fun x => Not (Membership.mem S (flipPoint a x))
  left_inv S := by
    ext x
    simp
  right_inv S := by
    ext x
    simp

@[simp] private theorem mem_rho (a : Frame v) (S : Finset (Fin (2*v))) (x : Fin (2*v)) :
    Membership.mem (rhoSet a S) x <-> Not (Membership.mem S (flipPoint a x)) := by
  simp [rhoSet]

@[simp] private theorem rhoSet_rhoSet (a : Frame v) (S : Finset (Fin (2*v))) :
    rhoSet a (rhoSet a S) = S :=
  (rhoSet a).left_inv S

private theorem rho_card (a : Frame v) (S : Finset (Fin (2*v))) :
    (rhoSet a S).card = 2*v - S.card := by
  have eq : rhoSet a S = (SDiff.sdiff univ S).map (flipPoint a).toEmbedding := by
    ext x
    simp only [mem_rho, mem_map, Equiv.toEmbedding_apply, mem_sdiff, mem_univ, true_and]
    constructor
    . exact fun h => Exists.intro _ (And.intro h (flip_flip a x))
    . intro h
      cases h with | intro y hy =>
      rw [<- hy.2]
      simpa using hy.1
  rw [eq, card_map, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

private def rho (a : Frame v) (g : Vec (Fin (2*v))) : Vec (Fin (2*v)) :=
  fun S => g (rhoSet a S)

@[simp] private theorem rho_rho (a : Frame v) (g : Vec (Fin (2*v))) :
    rho a (rho a g) = g := by
  funext S
  simp [rho]

private theorem rho_pure {a : Frame v} {g : Vec (Fin (2*v))} (h : Pure v g) :
    Pure v (rho a g) := by
  intro S ne
  have eq := h _ ne
  have b : S.card <= 2*v := by simpa using S.card_le_univ
  rw [rho_card] at eq
  omega

private theorem rho_mass (a : Frame v) (g : Vec (Fin (2*v))) :
    mass (rho a g) = mass g :=
  Equiv.sum_comp (rhoSet a) (fun S => (g S).natAbs)

private theorem rho_deg (a : Frame v) (g : Vec (Fin (2*v))) (x : Fin (2*v)) :
    deg (rho a g) x = univ.sum g - deg g (flipPoint a x) := by
  unfold deg
  rw [<- Equiv.sum_comp (rhoSet a) (fun S => if Membership.mem S x then rho a g S else 0),
    <- sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  by_cases e : Membership.mem S (flipPoint a x) <;> simp [rho, e]

private theorem rho_codeg (a : Frame v) (g : Vec (Fin (2*v))) (x y : Fin (2*v)) :
    codeg (rho a g) x y = univ.sum g - deg g (flipPoint a x) -
      deg g (flipPoint a y) + codeg g (flipPoint a x) (flipPoint a y) := by
  unfold codeg deg
  rw [<- Equiv.sum_comp (rhoSet a)
    (fun S => if Membership.mem S x /\ Membership.mem S y then rho a g S else 0),
    <- sum_sub_distrib, <- sum_sub_distrib, <- sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases ex : Membership.mem S (flipPoint a x) <;>
    by_cases ey : Membership.mem S (flipPoint a y) <;> simp [rho, ex, ey]

private theorem codeg_add {X : Type} [Fintype X] [DecidableEq X]
    (g h : Vec X) (x y : X) : codeg (g+h) x y = codeg g x y + codeg h x y := by
  unfold codeg
  rw [<- sum_add_distrib]
  apply sum_congr rfl
  intro S _
  split <;> simp

private theorem codeg_mul {X : Type} [Fintype X] [DecidableEq X]
    (c : Int) (g : Vec X) (x y : X) : codeg (c .* g) x y = c * codeg g x y := by
  unfold codeg
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  split <;> simp

private theorem codeg_sum {X I : Type} [Fintype I] [Fintype X] [DecidableEq X]
    (g : I -> Vec X) (x y : X) :
    codeg (univ.sum g) x y = univ.sum (fun i => codeg (g i) x y) := by
  unfold codeg
  simp only [Finset.sum_apply, ite_sum_zero]
  rw [sum_comm]

private theorem codeg_comm {X : Type} [Fintype X] [DecidableEq X]
    (g : Vec X) (x y : X) : codeg g x y = codeg g y x := by
  simp only [codeg, and_comm (a := Membership.mem _ x)]

private def transversal (a : Frame v) (choose : Fin v -> Bool) : Finset (Fin (2*v)) :=
  univ.map {
    toFun := fun i => a (choose i, i)
    inj' := fun _ _ h => congrArg Prod.snd (a.injective h) }

@[simp] private theorem mem_transversal (a : Frame v) (c : Fin v -> Bool) (s : Bool) (i : Fin v) :
    Membership.mem (transversal a c) (a (s,i)) <-> c i = s := by
  simp only [transversal, mem_map, mem_univ, true_and]
  change (Exists fun j => a (c j,j) = a (s,i)) <-> c i = s
  simp

private theorem transversal_card (a : Frame v) (c : Fin v -> Bool) :
    (transversal a c).card = v := by
  simp [transversal]

private theorem transversal_fixed (a : Frame v) (c : Fin v -> Bool) :
    rhoSet a (transversal a c) = transversal a c := by
  ext x
  cases a.surjective x with | intro p hp =>
  cases p with | mk s i =>
  subst x
  simp only [mem_rho, flip_frame, mem_transversal]
  cases s <;> cases c i <;> decide

private theorem count_below (l m : Nat) (lm : l <= m) :
    (univ.filter fun i : Fin m => i.val < l).card = l := by
  let e : Fin l -> Fin m := fun i => Fin.castLE lm i
  symm
  calc
    l = (univ : Finset (Fin l)).card := by simp
    _ = _ := by
      apply card_bij (fun i _ => e i)
      . intro i _
        exact mem_filter.mpr (And.intro (mem_univ _) i.isLt)
      . intro i _ j _ h
        exact Fin.ext (congrArg (fun z : Fin m => z.val) h)
      . intro j hj
        exact Exists.intro (Fin.mk j.val (mem_filter.mp hj).2) (Exists.intro (mem_univ _) rfl)

/- The first l(i) slots use the first member of pair i. The other
slots use its mate. Every resulting set is fixed by rho. -/
private theorem choose_transversals {a : Frame v} {g : Vec (Fin (2*v))}
    (h : OneSide a g) :
    Exists fun t : Vec (Fin (2*v)) => Pure v t /\ rho a t = t /\
      (forall x, deg g x = 2 * deg t x) /\ 2*mass t <= mass g := by
  have total : univ.sum g = (mass g : Int) := by
    unfold mass
    push_cast
    exact sum_congr rfl (fun S _ => (abs_of_nonneg (h.pos S)).symm)
  let m : Nat := mass g / 2
  have m2 : 2*(m : Int) = univ.sum g := by
    have e := Int.even_iff.mp h.total
    rw [total] at e
    rw [total]
    unfold m
    omega
  have nonneg (x : Fin (2*v)) : 0 <= deg g x := by
    unfold deg
    exact sum_nonneg (fun S _ => by split <;> simp [h.pos S])
  let l (i : Fin v) : Nat := (deg g (a (false,i)) / 2).toNat
  have l2 (i : Fin v) : 2*(l i : Int) = deg g (a (false,i)) := by
    have e := Int.even_iff.mp (h.points (a (false,i)))
    have n := nonneg (a (false,i))
    unfold l
    omega
  have lm (i : Fin v) : l i <= m := by
    have := h.halves i
    have := nonneg (a (true,i))
    have := l2 i
    omega
  let T (j : Fin m) := transversal a (fun i => if j.val < l i then false else true)
  let t : Vec (Fin (2*v)) := Start.freq T
  refine Exists.intro t (And.intro (Start.freq_pure (fun j => transversal_card a _))
    (And.intro ?_ (And.intro ?_ ?_)))
  . funext S
    simp only [rho, t, Start.freq, Finset.sum_apply, basis]
    refine sum_congr rfl fun j _ => ?_
    have eq : T j = rhoSet a S <-> T j = S := by
      constructor
      . intro e
        have z := congrArg (rhoSet a) e
        simpa only [T, transversal_fixed, rhoSet_rhoSet] using z
      . intro e
        exact (transversal_fixed a _).symm.trans (congrArg (rhoSet a) e)
    simp only [eq]
  . have falseDeg (i : Fin v) : deg t (a (false,i)) = l i := by
      rw [Start.freq_deg]
      have hit (j : Fin m) : Membership.mem (T j) (a (false,i)) <-> j.val < l i := by
        by_cases e : j.val < l i <;> simp [T, e]
      simp_rw [hit]
      rw [<- sum_filter, sum_const, nsmul_eq_mul, mul_one, count_below _ _ (lm i)]
    have trueDeg (i : Fin v) : deg t (a (true,i)) = (m : Int) - l i := by
      have sum : deg t (a (false,i)) + deg t (a (true,i)) = m := by
        rw [Start.freq_deg, Start.freq_deg, <- sum_add_distrib]
        have one (j : Fin m) : (if Membership.mem (T j) (a (false,i)) then (1 : Int) else 0) +
            (if Membership.mem (T j) (a (true,i)) then 1 else 0) = 1 := by
          by_cases e : j.val < l i <;> simp [T,e]
        simp [one]
      rw [falseDeg] at sum
      omega
    intro x
    cases a.surjective x with | intro p hp =>
    cases p with | mk s i =>
    subst x
    cases s
    . rw [falseDeg, l2]
    . rw [trueDeg]
      have e := h.halves i
      have z := l2 i
      omega
  . have ht := Mixed.mass_sum (univ : Finset (Fin m)) (fun j => basis (T j))
    have ht' : mass t <= m := by
      simpa [t, Start.freq, mass_basis_one] using ht
    unfold m at ht'
    omega

private theorem codeg_basis {X : Type} [Fintype X] [DecidableEq X]
    (S : Finset X) (x y : X) : codeg (basis S) x y =
      ind (Membership.mem S x) * ind (Membership.mem S y) := by
  unfold codeg
  rw [sum_eq_single_of_mem S (mem_univ _)]
  . by_cases hx : Membership.mem S x <;> by_cases hy : Membership.mem S y <;>
      simp [basis, ind, hx, hy]
  . intro T _ ne
    simp [basis, Ne.symm ne]

private theorem insert_ind {X : Type} [DecidableEq X] {U : Finset X} {a : X}
    (ha : Not (Membership.mem U a)) (x : X) :
    ind (Membership.mem (insert a U) x) = ind (Membership.mem U x) + ind (a = x) := by
  by_cases h : a = x
  . subst x
    simp [ind, ha]
  . simp [ind, h, Ne.symm h]

private theorem ind_eq (p : Prop) [Decidable p] : ind p = (if p then 1 else 0) := by
  by_cases h : p <;> simp [ind, h]

private theorem rect_moments {X : Type} [Fintype X] [LinearOrder X]
    {U : Finset X} {a o b p : X} (fresh : Fresh U [a,o,b,p]) :
    univ.sum (rect U a o b p) = 0 /\ ZeroDeg (rect U a o b p) /\
      forall x y, codeg (rect U a o b p) x y =
        Mixed.diff a o x * Mixed.diff b p y + Mixed.diff b p x * Mixed.diff a o y := by
  have avoid (x : X) (hx : Membership.mem [a,o,b,p] x) := fresh.2 x hx
  simp only [Fresh, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, and_true, List.nodup_nil] at fresh
  have four (x : X) :
      ind (Membership.mem (insert a (insert b U)) x) =
        ind (Membership.mem U x) + ind (b = x) + ind (a = x) /\
      ind (Membership.mem (insert o (insert b U)) x) =
        ind (Membership.mem U x) + ind (b = x) + ind (o = x) /\
      ind (Membership.mem (insert a (insert p U)) x) =
        ind (Membership.mem U x) + ind (p = x) + ind (a = x) /\
      ind (Membership.mem (insert o (insert p U)) x) =
        ind (Membership.mem U x) + ind (p = x) + ind (o = x) := by
    have ha := avoid a (by simp)
    have ho := avoid o (by simp)
    have hb := avoid b (by simp)
    have hp := avoid p (by simp)
    exact And.intro (by rw [insert_ind (by simp [ha, fresh]) x, insert_ind hb])
      (And.intro (by rw [insert_ind (by simp [ho, fresh]) x, insert_ind hb])
      (And.intro (by rw [insert_ind (by simp [ha, fresh]) x, insert_ind hp])
        (by rw [insert_ind (by simp [ho, fresh]) x, insert_ind hp])))
  refine And.intro (by simp [rect, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib,
    sum_basis_one]) (And.intro ?_ ?_)
  . intro x
    have h := four x
    simp only [rect, deg_add, Mixed.deg_sub, Mixed.deg_basis]
    simp only [<- ind_eq, h.1, h.2.1, h.2.2.1, h.2.2.2]
    ring
  . intro x y
    have hx := four x
    have hy := four y
    simp only [rect, codeg_add, Start.codeg_diff, codeg_basis,
      hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
    simp only [Mixed.diff, <- ind_eq]
    ring

private theorem rect_mass {X : Type} [Fintype X] [DecidableEq X]
    (U : Finset X) (a o b p : X) : mass (rect U a o b p) <= 4 :=
  calc
    _ <= mass ((basis (insert a (insert b U)) - basis (insert o (insert b U))) -
          basis (insert a (insert p U))) + mass (basis (insert o (insert p U))) :=
      mass_add _ _
    _ <= (mass (basis (insert a (insert b U)) - basis (insert o (insert b U))) +
          mass (basis (insert a (insert p U)))) + mass (basis (insert o (insert p U))) :=
      Nat.add_le_add_right (Mixed.mass_sub _ _) _
    _ <= ((mass (basis (insert a (insert b U))) + mass (basis (insert o (insert b U)))) +
          mass (basis (insert a (insert p U)))) + mass (basis (insert o (insert p U))) :=
      Nat.add_le_add_right (Nat.add_le_add_right (Mixed.mass_sub _ _) _) _
    _ = 4 := by simp

private theorem rect_pure {X : Type} [Fintype X] [DecidableEq X] {U : Finset X}
    {a o b p : X} {k : Nat} (card : U.card + 2 = k) (h : Fresh U [a,o,b,p]) :
    Pure k (rect U a o b p) := by
  have avoid (x : X) (hx : Membership.mem [a,o,b,p] x) := h.2 x hx
  have size (i j : X) (ni : Not (Membership.mem U i)) (nj : Not (Membership.mem U j))
      (ne : i <> j) : (insert i (insert j U)).card = k := by
    rw [card_insert_of_notMem (by simp [ni, ne]), card_insert_of_notMem nj]
    omega
  have ha := avoid a (by simp)
  have ho := avoid o (by simp)
  have hb := avoid b (by simp)
  have hp := avoid p (by simp)
  have nd := h.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, and_true, List.nodup_nil] at nd
  have ab : a <> b := by tauto
  have ob : o <> b := by tauto
  have ap : a <> p := by tauto
  have op : o <> p := by tauto
  apply Pure.add
  . apply Mixed.pure_sub
    . exact Mixed.pure_sub (Mixed.pure_basis _ (size a b ha hb ab))
        (Mixed.pure_basis _ (size o b ho hb ob))
    . exact Mixed.pure_basis _ (size a p ha hp ap)
  . exact Mixed.pure_basis _ (size o p ho hp op)

private theorem even_sum_of {X : Type} (s : Finset X) (f : X -> Int)
    (h : forall x, Membership.mem s x -> Even (f x)) : Even (s.sum f) := by
  classical
  rw [even_iff_two_dvd]
  exact dvd_sum (fun x hx => even_iff_two_dvd.mp (h x hx))

private theorem even_from_root {X : Type} [Fintype X] [DecidableEq X] (o : X)
    (c : X -> X -> Int) (sym : forall i j, Even (c i j - c j i))
    (row : forall i, Even (univ.sum (c i)))
    (off : forall i j, i <> o -> j <> o -> Even (c i j)) :
    forall i j, Even (c i j) := by
  classical
  have root (i : X) (h : forall j, j <> o -> Even (c i j)) : Even (c i o) := by
    have ev := even_sum_of (univ.erase o) (c i) (fun j hj => h j (mem_erase.mp hj).1)
    have er := sum_erase_add (univ : Finset X) (c i) (mem_univ o)
    have e := (row i).sub ev
    rwa [<- er, add_sub_cancel_left] at e
  have nonroot (i : X) (hi : i <> o) (j : X) : Even (c i j) := by
    by_cases hj : j = o
    . subst j
      exact root i (fun j => off i j hi)
    . exact off i j hi hj
  have rootrow (j : X) (hj : j <> o) : Even (c o j) := by
    simpa using (sym o j).add (nonroot j hj o)
  intro i j
  by_cases hi : i = o
  . subst i
    by_cases hj : j = o
    . subst j
      exact root o rootrow
    . exact rootrow j hj
  . exact nonroot i hi j

/- The transversal and rectangle subtractions only change the formal
representative. Each subtracted vector is fixed by rho. -/
private theorem repair (hv : 3 <= v) {a : Frame v} {g : Vec (Fin (2*v))}
    (h : OneSide a g) :
    Exists fun g0 : Vec (Fin (2*v)) => Pure v g0 /\ ZeroDeg g0 /\ EvenPairs g0 /\
      mass g0 <= 2*mass g + 8*v^2 /\ g0 - rho a g0 = g - rho a g := by
  cases choose_transversals h with | intro t hT =>
  have tp := hT.1
  have tf := hT.2.1
  have td := hT.2.2.1
  have tm := hT.2.2.2
  let g1 := g - (2 : Int) .* t
  have g1p : Pure v g1 := Mixed.pure_sub h.pure (Mixed.pure_mul _ tp)
  have g1d : ZeroDeg g1 := by
    intro x
    simp only [g1, Mixed.deg_sub, Mixed.deg_mul, td, sub_self]
  let o : Fin v := Fin.mk 0 (by omega)
  let c (i j : Fin v) : Int :=
    if i <> o /\ j <> o /\ i < j then cross a g i j % 2 else 0
  let points (i j : Fin v) := [a (false,i), a (false,o), a (true,j), a (true,o)]
  have room (i j : Fin v) : (v-2) + (points i j).length <= Fintype.card (Fin (2*v)) := by
    simp only [points, List.length_cons, List.length_nil, Fintype.card_fin]
    omega
  choose U uc ua using (fun i j => Exchange.chooseSet (v-2) (points i j) (room i j))
  have uf (i j : Fin v) (hi : i <> o) (hj : j <> o) : Fresh (U i j) (points i j) := by
    refine And.intro ?_ (ua i j)
    simp [points, hi, hj]
  let D (i j : Fin v) := rect (U i j) (a (false,i)) (a (false,o)) (a (true,j)) (a (true,o))
  let R : Vec (Fin (2*v)) := univ.sum fun i => univ.sum fun j => c i j .* D i j
  have Rmass : mass R <= 4*v^2 := by
    apply (Mixed.mass_sum _ _).trans
    calc
      _ <= univ.sum (fun _ : Fin v => univ.sum fun _ : Fin v => 4) := by
        apply sum_le_sum
        intro i _
        apply (Mixed.mass_sum _ _).trans
        apply sum_le_sum
        intro j _
        rw [Mixed.mass_mul]
        have hcoef : (c i j).natAbs <= 1 := by
          unfold c
          split <;> omega
        exact (Nat.mul_le_mul hcoef (rect_mass _ _ _ _ _)).trans_eq (by decide)
      _ = _ := by simp; ring
  have Rp : Pure v R := by
    apply Mixed.pure_sum
    intro i
    apply Mixed.pure_sum
    intro j
    by_cases e : i <> o /\ j <> o /\ i < j
    . exact Mixed.pure_mul _ (rect_pure (by have := uc i j; omega) (uf i j e.1 e.2.1))
    . simpa [c,e] using (Pure.zero : Pure v (0 : Vec (Fin (2*v))))
  have Rtotal : univ.sum R = 0 := by
    simp only [R, Finset.sum_apply, Pi.smul_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [<- smul_sum]
    by_cases e : i <> o /\ j <> o /\ i < j
    . rw [(rect_moments (uf i j e.1 e.2.1)).1, smul_zero]
    . simp [c, e]
  have Rd : ZeroDeg R := by
    intro x
    simp only [R, Mixed.deg_sum, Mixed.deg_mul]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases e : i <> o /\ j <> o /\ i < j
    . rw [(rect_moments (uf i j e.1 e.2.1)).2.1 x, mul_zero]
    . simp [c,e]
  have crossR (x y : Fin v) :
      cross a R x y = univ.sum fun i => univ.sum fun j =>
        c i j * (Mixed.diff i o x * Mixed.diff j o y) := by
    simp only [cross, R, codeg_sum, codeg_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases e : i <> o /\ j <> o /\ i < j
    . rw [(rect_moments (uf i j e.1 e.2.1)).2.2]
      simp [Mixed.diff]
    . simp [c,e]
  have sameR (s : Bool) (x y : Fin v) : codeg R (a (s,x)) (a (s,y)) = 0 := by
    simp only [R, codeg_sum, codeg_mul]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases e : i <> o /\ j <> o /\ i < j
    . rw [(rect_moments (uf i j e.1 e.2.1)).2.2]
      cases s <;> simp [Mixed.diff]
    . simp [c,e]
  have offR (i j : Fin v) (hi : i <> o) (hj : j <> o) : cross a R i j = c i j := by
    rw [crossR]
    simp [Mixed.diff, hi.symm, hj.symm, mul_ite]
  have rowR (i : Fin v) : univ.sum (cross a R i) = 0 := by
    simp_rw [crossR]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [sum_comm]
    apply sum_eq_zero
    intro y _
    rw [<- mul_sum]
    simp [Mixed.diff, <- mul_sum, sum_sub_distrib]
  have colR (j : Fin v) : (univ.sum fun i => cross a R i j) = 0 := by
    simp_rw [crossR]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [sum_comm]
    apply sum_eq_zero
    intro y _
    rw [<- mul_sum]
    simp [Mixed.diff, <- sum_mul, sum_sub_distrib]
  have rhoR (x y : Fin (2*v)) :
      codeg (rho a R) x y = codeg R (flipPoint a x) (flipPoint a y) := by
    simp [rho_codeg, Rtotal, Rd (flipPoint a x), Rd (flipPoint a y)]
  let g0 := g1 - (R + rho a R)
  have formula (x y : Fin (2*v)) :
      codeg g0 x y = codeg g x y - 2 * codeg t x y -
        (codeg R x y + codeg R (flipPoint a x) (flipPoint a y)) := by
    simp only [g0, g1, Start.codeg_diff, codeg_mul, codeg_add, rhoR]
  have crossFormula (i j : Fin v) :
      cross a g0 i j = cross a g i j - 2 * cross a t i j -
        (cross a R i j + cross a R j i) := by
    simp only [cross, formula, flip_frame, Bool.not_false, Bool.not_true]
    rw [codeg_comm R (a (true,i))]
  refine Exists.intro g0 (And.intro (Mixed.pure_sub g1p (Rp.add (rho_pure Rp)))
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . intro x
    have qr := rho_deg a R x
    have z := Rd (flipPoint a x)
    rw [Rtotal, z, sub_zero] at qr
    simp only [g0, Mixed.deg_sub, g1d x, deg_add, Rd x, qr, add_zero, sub_zero]
  . have crossEven : forall i j, Even (cross a g0 i j) := by
      apply even_from_root o
      . intro i j
        simp only [crossFormula]
        have e := Int.even_iff.mp (h.symm i j)
        rw [Int.even_iff]
        omega
      . intro i
        simp_rw [crossFormula]
        rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, rowR, colR, <- mul_sum]
        simpa using (h.margins i).sub (even_two_mul (univ.sum (cross a t i)))
      . intro i j hi hj
        rw [crossFormula, offR i j hi hj, offR j i hj hi, Int.even_iff]
        rcases lt_trichotomy i j with lt | rfl | gt
        . simp [c, hi, hj, lt, lt_asymm lt]
        . have e := Int.even_iff.mp (h.diag i)
          simp [c]
          omega
        . have e := Int.even_iff.mp (h.symm i j)
          simp [c, hi, hj, gt, lt_asymm gt]
          omega
    intro x y _
    cases a.surjective x with | intro p hp =>
    cases p with | mk s i =>
    subst x
    cases a.surjective y with | intro p hy =>
    cases p with | mk s' j =>
    subst y
    have sameEven (s : Bool) : Even (codeg g0 (a (s,i)) (a (s,j))) := by
      rw [formula, flip_frame, flip_frame, sameR, sameR, Int.even_iff]
      have e := Int.even_iff.mp (h.same s i j)
      omega
    cases s <;> cases s'
    . exact sameEven false
    . exact crossEven i j
    . rw [codeg_comm]; exact crossEven j i
    . exact sameEven true
  . apply (Mixed.mass_sub _ _).trans
    have hg1 : mass g1 <= 2*mass g := (Mixed.mass_sub _ _).trans (by
      rw [Mixed.mass_mul]; simpa [two_mul] using Nat.add_le_add_left tm (mass g))
    have hR : mass (R + rho a R) <= 8*v^2 :=
      (mass_add R (rho a R)).trans (by rw [rho_mass]; omega)
    exact Nat.add_le_add hg1 hR
  . have hh : rho a g1 = rho a g - (2 : Int) .* t := by
      funext S
      exact congrArg (fun z : Int => g (rhoSet a S) - 2*z) (congrFun tf S)
    have rr : rho a g0 = rho a g1 - (rho a R + R) := by
      funext S
      simp [g0, rho]
    rw [rr, hh]
    unfold g0 g1
    abel

end Exceptional

section Defect

variable {q L v n r : Nat}

private def relabelAdd {X : Type} (e : Equiv.Perm X) : AddMonoidHom (Counts X) (Counts X) where
  toFun := relabel e
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private theorem atom_relabel {X : Type} [Fintype X] (e : Equiv.Perm X) (inv : forall x, e (e x) = x)
    (p : X -> Prop) : relabelAdd e (atom p) = atom (fun x => p (e x)) := by
  funext s
  have iff (p : X -> Prop) :
      p = (fun x => s (e x)) <-> (fun x => p (e x)) = s := by
    constructor
    . intro h
      funext x
      rw [h]
      exact congrArg s (inv x)
    . intro h
      funext x
      rw [<- h]
      exact (congrArg p (inv x)).symm
  unfold relabelAdd
  change relabel e (atom p) s = _
  simp only [relabel, atom, iff]

private theorem groups_relabel (a : Labels q L v) (f : Fin q -> Arrays (Fin L)) :
    relabel a.tau (groups f : Counts (Label q L v)) = groups (fun i => swapSides (f i)) := by
  change relabelAdd a.tau (groups f) = _
  simp only [groups, scale_eq, map_sum, map_zsmul, atom_relabel _ a.free.1, a.swap]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, swapSides, Bool.not_false, Bool.not_true]
  abel

private theorem groups_neg (f : Fin q -> Arrays (Fin L)) :
    (groups (-f) : Counts (Label q L v)) = -groups f := by
  rw [<- add_eq_zero_iff_eq_neg, <- groups_add, neg_add_cancel, groups_zero]

private theorem extra_relabel (a : Labels q L v) (g : Vec (Fin (2*v))) :
    relabel a.tau (extra g : Counts (Label q L v)) = -extra (rho a.frame g) := by
  have sp (S : Finset (Fin (2*v))) :
      (fun x => special S (a.tau x)) = (fun x => Not (special (rhoSet a.frame S) x)) := by
    funext x
    apply propext
    cases x with
    | inl p =>
      cases p with | mk s p =>
      cases p with | mk i b =>
      cases s <;> simp [a.ord, special]
    | inr x =>
      cases a.frame.surjective x with | intro p hp =>
      cases p with | mk s i =>
      subst x
      simp [a.exc, special]
  change relabelAdd a.tau (extra g) = _
  simp only [extra, scale_eq, map_sum, map_zsmul, atom_relabel _ a.free.1, sp,
    atom_neg, <- neg_smul, <- sum_neg_distrib]
  rw [<- Equiv.sum_comp (rhoSet a.frame)
    (fun S => -rho a.frame g S .* (atom (special S) : Counts (Label q L v)))]
  simp only [rho, rhoSet_rhoSet, neg_smul, smul_neg]

private theorem extra_repair (a : Labels q L v) {g g0 : Vec (Fin (2*v))}
    (eq : g0 - rho a.frame g0 = g - rho a.frame g) :
    (extra g0 : Counts (Label q L v)) + relabel a.tau (extra g0) =
      extra g + relabel a.tau (extra g) := by
  rw [extra_relabel, extra_relabel, <- sub_eq_add_neg, <- sub_eq_add_neg, <- extra_sub,
    <- extra_sub, eq]

private def testAdd {X : Type} [Fintype X] (p : (X -> Prop) -> Prop) : AddMonoidHom (Counts X) Int where
  toFun F := test F p
  map_zero' := by simp [test]
  map_add' := by simp [test, sum_add_distrib]

private theorem test_atom' {X : Type} [Fintype X] (f : X -> Prop)
    (P : (X -> Prop) -> Prop) :
    testAdd P (atom f) = ind (P f) - ind (P fun x => Not (f x)) := by
  change test (atom f) P = _
  unfold test atom
  simp [ind, sum_sub_distrib]

@[simp] private theorem ind_false : ind False = 0 := by simp [ind]

private theorem ind_not (p : Prop) : ind (Not p) = 1 - ind p := by
  by_cases h : p <;> simp [ind,h]

/- At fixed side the exceptional memberships are constant. Only the
ordinary label can depend on the marker or omitted set. -/
private theorem groups_test (f : Fin q -> Arrays (Fin L))
    (marg : forall i, Marginal (f i)) (t : Bool) (j : Fin q) (x : Fin L)
    (P : (Fin (2*v) -> Prop) -> Prop) :
    test (groups f : Counts (Label q L v))
      (fun p => p (.inl (t,j,x)) /\ P (fun z => p (.inr z))) = 0 := by
  let z : Label q L v := .inl (t,j,x)
  have marker (i : Fin q) (s : Bool) (b : Fin L) := (marg i).total s b
  have one (i : Fin q) (s : Bool) :
      (univ.sum fun b => univ.sum fun S => f i s b S * ind (ordinary i s b S z)) = 0 := by
    have point : (univ.sum fun b => univ.sum fun S =>
        f i s b S * ind (Membership.mem S x)) = 0 := by
      have h := (marg i).points s x
      rw [Start.deg_all] at h
      simpa [deg, ind, mul_ite] using h
    by_cases hst : s = t
    . subst t
      by_cases hij : j = i
      . subst j
        simp only [z, ordinary, ite_true, true_implies, ind_not, mul_sub, mul_one, sum_sub_distrib,
          marker, zero_sub, sum_neg_distrib, point, neg_zero]
      . simp [z, ordinary, hij, ind, marker]
    . apply sum_eq_zero
      intro b _
      by_cases hij : j = i
      . subst j
        simp only [z, ordinary, Ne.symm hst, ite_false, true_and]
        by_cases e : x = b <;> simp [e, ind, marker]
      . simp [z, ordinary, Ne.symm hst, hij, ind]
  have zero (i : Fin q) (s : Bool) :
      (univ.sum fun b => univ.sum fun S => f i s b S * ind (Not (ordinary i s b S z))) = 0 := by
    simp only [ind_not, mul_sub, mul_one, sum_sub_distrib, marker, zero_sub, sum_neg_distrib,
      one, neg_zero]
  change testAdd _ (groups f : Counts (Label q L v)) = 0
  simp only [groups, scale_eq, map_sum, map_zsmul, test_atom']
  simp_rw [zsmul_eq_mul]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro s _
  let seen : Fin (2*v) -> Prop := fun z => if s then 2*v-L <= z.val else z.val < L
  change (univ.sum fun b => univ.sum fun S => f i s b S *
    (ind (ordinary i s b S z /\ P seen) -
      ind (Not (ordinary i s b S z) /\ P (fun x => Not (seen x))))) = 0
  by_cases e : P seen <;> by_cases e' : P (fun x => Not (seen x)) <;>
    simp [e, e', one, zero, mul_sub, sum_sub_distrib, sum_neg_distrib]

private theorem extra_test (h : Vec (Fin (2*v))) (j : Fin q) (x : Fin L)
    (P : (Fin (2*v) -> Prop) -> Prop) :
    test (extra h : Counts (Label q L v))
      (fun p => p (.inl (false,j,x)) /\ P (fun z => p (.inr z))) =
        univ.sum (fun S => h S * ind (P (fun z => Membership.mem S z))) := by
  change testAdd _ (extra h : Counts (Label q L v)) = _
  simp only [extra, scale_eq, map_sum, map_zsmul, test_atom']
  simp [special]

private theorem star_degrees {f : Fin q -> Arrays (Fin L)}
    (marg : forall i, Marginal (f i)) (h : Vec (Fin (2*v))) (hn : 0 < n)
    (hr : Dvd.dvd 4 r) (hq : 0 < q) (hL : 0 < L)
    (fair : Fair n r (groups f + extra h : Counts (Label q L v))) :
    ZeroDeg h /\ EvenPairs h := by
  let j : Fin q := Fin.mk 0 hq
  let b : Fin L := Fin.mk 0 hL
  let z : Label q L v := .inl (false,j,b)
  have rule (P : (Fin (2*v) -> Prop) -> Prop) :
      test (groups f + extra h : Counts (Label q L v))
        (fun p => p z /\ P (fun x => p (.inr x))) =
          univ.sum (fun S => h S * ind (P (fun x => Membership.mem S x))) := by
    change testAdd _ _ = _
    rw [map_add]
    change test (groups f : Counts (Label q L v)) _ + test (extra h) _ = _
    rw [groups_test f marg, zero_add, extra_test]
  constructor
  . intro x
    have e := fair.two (.inr x) z
    rw [rule (fun p => p x)] at e
    simpa [deg, ind, mul_ite] using e
  . intro x y ne
    have e := fair.three hn hr (x := .inr x) (y := .inr y) (z := z)
      (by simp [z]) (by simp [z]) (by simpa using ne)
    rw [rule (fun p => p x /\ p y)] at e
    simpa [codeg, ind, mul_ite] using e

end Defect

private def finalConstant (C : Nat) : Nat := 16*C*(24+32*copies C)

private theorem final_cost {L v d B' b C t m : Nat}
    (hL : 1 <= L) (hv : v <= L) (hd : 1 <= d) (hB : 1 <= B')
    (hb : b <= 2*B'*L^2)
    (mass : m <= 2*(8*d*L) + 8*v^2 + 16*b*(copies C*d*L^4)*L)
    (ht : t <= 16*(C*v^3*m)) : t <= finalConstant C*d*B'*L^10 := by
  have hpow (i : Nat) (hi : i <= 7) : L^i <= L^7 :=
    Nat.pow_le_pow_right hL hi
  have h16 : 2*(8*d*L) <= 16*d*B'*L^7 := by
    have hL' : L <= L^7 := by simpa using hpow 1 (by decide)
    calc
      _ = 16*d*L := by ring
      _ <= 16*d*B'*L^7 := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hB) hL'
  have h8 : 8*v^2 <= 8*d*B'*L^7 := by
    refine Nat.mul_le_mul ?_ ((Nat.pow_le_pow_left hv 2).trans (hpow 2 (by decide)))
    exact (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ hB)
  have mm : m <= (24+32*copies C)*d*B'*L^7 := by
    calc
      _ <= _ := mass
      _ <= 16*d*B'*L^7 + 8*d*B'*L^7 + 16*(2*B'*L^2)*(copies C*d*L^4)*L := by
        gcongr
      _ = _ := by ring
  calc
    _ <= 16*(C*v^3*m) := ht
    _ <= 16*(C*L^3*((24+32*copies C)*d*B'*L^7)) := by gcongr
    _ = _ := by unfold finalConstant; ring

private theorem ordinary_cost {q L u d C : Nat} {P : Nat -> Arrays (Fin L) -> Prop}
    (gen : Rectangles C /\ Doubles C) (hu : 3 <= u+1) (room : u+1+3 <= L)
    (p : Moves (u+1) P) (f : Fin q -> Arrays (Fin L))
    (good : forall i, Good (u+1) (8*d*L) (f i)) (eq : forall i, f i false = f i true)
    (diag : forall i b, Even (deg (f i false b) b)) :
    Exists fun g : Fin q -> Arrays (Fin L) =>
      (forall i, P (copies C*d*L^4) (g i)) /\ (forall i, Marginal (g i)) /\
      (g + fun i => swapSides (g i)) = -f := by
  have per (i : Fin q) := paired_ordinary gen.1 gen.2 hu (by simpa using room)
    p (good i) (eq i) (diag i)
  choose g pg mg gg using per
  refine Exists.intro g (And.intro ?_ (And.intro mg (funext gg)))
  intro i
  apply p.mono _ (pg i)
  calc
    _ <= (3+192*C)*L^3*(8*d*L) := by gcongr <;> omega
    _ = _ := by unfold copies; ring

/-- The correction pair has width 8*m and cancels the defect of the seed.
The ordinary units come from Young 2612.10047, Section 6.4. The cycle
units come from Section 7.2 and realize the repaired representative. -/
theorem correct : CorrectGoal := by
  refine Exists.intro (1+5*(copies 34 + finalConstant 34)) ?_
  intro x k n e u Q d hk pack dim hd dle a
  let L := D k*e
  let v := L-u
  let q := Q-1
  have room := dim.room
  have enough := dim.enough
  have prime := dim.prime.two_le
  have kroom : u+1+3 <= L := by unfold L; omega
  have Lpos : 1 <= L := by unfold L; omega
  have bpos : 1 <= B k := Nat.one_le_two_pow
  have gp : 0 < g k := by unfold g; positivity
  have Gp : 0 < G k := by unfold G; positivity
  have gl : 2 <= g k := by
    exact (by decide : 2 <= 16^1).trans (Nat.pow_le_pow_right (by decide) (show 1 <= 6*B k by omega))
  have qpos : 0 < q := by
    have := gl.trans (Nat.le_of_dvd dim.positive dim.multiple)
    unfold q
    omega
  have total : q*L+v = n := by
    have order : Q*L = n+u := dim.order
    have big := (Nat.le_mul_of_pos_left L dim.positive).trans_eq order
    unfold q v
    rw [Nat.sub_mul, one_mul, order]
    omega
  have vl : v <= L := Nat.sub_le _ _
  have hv : 3 <= v := by
    have big := dim.large
    have pos : 0 < g k*(G k)^2 := by positivity
    have c : 1 <= g k*(G k)^2 := by omega
    have base : 8 <= 8*g k*(G k)^2 := by rw [mul_assoc]; omega
    exact (by decide : 3 <= 8).trans (base.trans big)
  cases dim.first pack with | intro first =>
  cases dim.paley with | intro w paley =>
  have hw := paley.1
  have ow := paley.2.1
  cases paley.2.2 with | intro A conf =>
  cases conf with | intro B' conf =>
  have odd : Odd n := by
    have := dim.oddU
    rw [Nat.odd_iff] at this
    rw [Nat.odd_iff]
    omega
  cases stars hk pack dim first hw ow conf with | intro b star =>
  have hb := star.1
  cases star.2 with | intro P star =>
  have moves := star.1
  have supply := star.2
  cases ordinary_cost differencesAt (by omega) kroom moves a.f a.good a.equal a.diag with
  | intro f ordinary =>
  have corr := ordinary.1
  have marg := ordinary.2.1
  have cancel := ordinary.2.2
  let s := copies 34*d*L^4
  cases supply s f corr with | intro h hS =>
  have hp := hS.1
  have hs := hS.2.1
  have fair := hS.2.2
  have r4 : Dvd.dvd 4 (16*n*b*s) := Exists.intro (4*n*b*s) (by ring)
  have hm := star_degrees marg h (by omega) r4 qpos Lpos fair
  cases repair hv a.side with | intro g0 repaired =>
  have gpure := repaired.1
  have gdeg := repaired.2.1
  have geven := repaired.2.2.1
  have gmass := repaired.2.2.2.1
  have geq := repaired.2.2.2.2
  have fLast := last differencesAt.2 cycle hk pack odd (by omega)
    (dim.limit |> fun le => Nat.le_trans (Nat.le_add_right n u) le) total hv
    (g0+h) (gpure.add hp)
    (by intro j; rw [deg_add, gdeg j, hm.1 j, add_zero])
    (fun i j ne => by rw [codeg_add]; exact (geven i j ne).add (hm.2 i j ne))
  cases fLast with | intro t final =>
  have ht := final.1
  have real := final.2
  let m := 2*b*s + B k*t
  have tb : t <= finalConstant 34*d*B k*L^10 :=
    final_cost Lpos vl (by cases hd with | intro d' eq => omega) bpos hb
      ((mass_add _ _).trans (by
        have gm := gmass.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 a.small) _)
        exact Nat.add_le_add gm hs)) ht
  let C := copies 34 + finalConstant 34
  have mb : m <= (1+5*C)*(B k)^2*L^14 :=
    (show m <= d + 2*b*s + B k*t by unfold m; omega).trans
      (correction_cost bpos Lpos dle hb
      (show s <= C*d*L^4 from by unfold s C; gcongr; omega)
      (tb.trans (by unfold C; gcongr; omega)))
  let K : Counts (Label q L v) := groups f + extra h
  let E : Counts (Label q L v) := extra (g0+h)
  let F := K + -E
  have rK : Realizes n (16*n*b*s) K :=
    Exists.intro fair.choose (And.intro fair.choose_spec.1 fair.choose_spec.2.1)
  have rF : Realizes n (8*n*m) F := by
    rw [show 8*n*m = 16*n*b*s + 8*n*B k*t by unfold m; ring]
    exact rK.add real
  have rg : (groups f : Counts (Label q L v)) + relabel a.labels.tau (groups f) =
      -groups a.f := by
    rw [groups_relabel, <- groups_add, cancel, groups_neg]
  have re := extra_repair a.labels geq
  refine Exists.intro m (And.intro mb (Exists.intro F (And.intro rF ?_)))
  have rr : relabel a.labels.tau F =
      relabel a.labels.tau (groups f) + relabel a.labels.tau (extra h) +
      -(relabel a.labels.tau (extra g0) + relabel a.labels.tau (extra h)) := by
    unfold F K E
    rw [extra_add]
    rfl
  rw [rr]
  unfold initialDefect F K E
  rw [extra_add]
  calc
    _ = ((groups f + relabel a.labels.tau (groups f)) + groups a.f) +
        ((extra a.g + relabel a.labels.tau (extra a.g)) -
          (extra g0 + relabel a.labels.tau (extra g0))) := by abel
    _ = 0 := by rw [rg, re, neg_add_cancel, sub_self, add_zero]

end Young.Eight.Rows.Signed
