import Eight.ExchangePath

/- Young 2612.10047, Lemma 5.1(i). Anchor the linear part at o. -/
namespace Young.Eight.Rows.Exchange
open OddPart Finset
open scoped Classical

variable {X : Type} [DecidableEq X] {P : Nat -> Vec X -> Prop} {k : Nat}

def edge (a b : X) (U : Finset X) : Vec X := basis (insert a U) - basis (insert b U)

def Edges (P : Nat -> Vec X -> Prop) (k : Nat) : Prop :=
  forall (U : Finset X) a x b y, U.card + 2 = k -> Fresh U [a,x,b,y] ->
    Both P 1 (rect U a x b y)

theorem transport (p : Budget P) (gen : Edges P k) {U V : Finset X}
    (a b : X) (hu : U.card = k-1) (hv : V.card = k-1)
    (u : Avoid U [a,b]) (v : Avoid V [a,b]) (hk : 3 <= k) :
    Near P k (edge a b U) (edge a b V) := by
  by_cases e : a = b
  . subst b
    simp only [edge, sub_self]
    exact Near.refl p _ _
  refine Near.raise p (show 1*(k-1) <= k by omega)
    (walk p (edge a b) [a,b] (k-1) 1 ?_ hu hv u v)
  intro W x y hw ne wx wy hx hy
  have q := gen W a b x y (by omega) (by
    simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, or_imp,
      forall_and, forall_eq, mem_insert, not_or] at hx hy
    simp [Fresh, e, ne, hx, hy, wx, wy, or_imp, forall_and])
  unfold Near edge
  rw [show basis (insert a (insert x W)) - basis (insert b (insert x W)) -
      (basis (insert a (insert y W)) - basis (insert b (insert y W))) =
      rect W a b x y by unfold rect; abel]
  exact q

variable [Fintype X]

theorem linear (p : Budget P) (gen : Edges P k)
    (hk : 3 <= k) (room : k+3 <= Fintype.card X) (o : X) :
    Exists fun F : X -> Vec X => forall (U : Finset X) a b, U.card+1 = k ->
      Not (Membership.mem U a) -> Not (Membership.mem U b) ->
      Near P (3*k) (edge a b U) (F a - F b) := by
  have sets (a : X) := chooseSet (k-1) [a,o] (by simp; omega)
  let T (a : X) := (sets a).choose
  refine Exists.intro (fun a => edge a o (T a)) ?_
  intro U a b sz ua ub
  cases chooseSet (k-1) [a,b,o] (by simp; omega) with | intro V h =>
  have h1 := transport p gen a b (U := U) (V := V) (by omega) h.1
    (by simp [Avoid, or_imp, forall_and, ua, ub]) (by
      intro x hx
      exact h.2 x (by simp at hx; simp; tauto)) hk
  have anchored (x : X) (hx : x = a \/ x = b) :
      Near P k (edge x o V) (edge x o (T x)) := by
    refine transport p gen x o h.1 (sets x).choose_spec.1 ?_ (sets x).choose_spec.2 hk
    intro y hy
    exact h.2 y (by simp at hy; simp; grind)
  have h2 := Near.diff p (anchored a (.inl rfl)) (anchored b (.inr rfl))
  have eq : edge a o V - edge b o V = edge a b V := by unfold edge; abel
  rw [eq] at h2
  exact Near.raise p (by omega) (Near.chain p h1 h2)

theorem total_zero {f : Vec X} (pure : Pure k f) (deg0 : ZeroDeg f) (hk : 3 <= k) :
    univ.sum f = 0 := by
  have h : univ.sum (deg f) = (k : Int)*univ.sum f := by
    unfold deg
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro s _
    rw [sum_ite_mem univ s (fun _ => f s), univ_inter, sum_const, nsmul_eq_mul]
    by_cases e : f s = 0
    . simp [e]
    . rw [pure s e]
  rw [sum_eq_zero (fun x _ => deg0 x), eq_comm] at h
  exact (mul_eq_zero.mp h).resolve_left (by omega)

theorem linear_sum (f : Vec X) (F : X -> Vec X) (h : ZeroDeg f) :
    (univ.sum fun s => f s .* s.sum F) = 0 := by
  have eq (s : Finset X) : f s .* s.sum F =
      univ.sum fun x => (if Membership.mem s x then f s else 0) .* F x := by
    simp [ite_smul, sum_ite_mem, smul_sum]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [<- sum_smul]
  exact (congrArg (fun z : Int => z .* F x) (h x)).trans (zero_smul _ _)

omit [DecidableEq X] in
theorem collect (p : Budget P) (f : Vec X) (pure : Pure k f) (n : Nat)
    (F : Finset X -> Vec X)
    (each : forall s : Finset X, s.card = k -> Both P n (F s)) :
    P (n * mass f) (univ.sum fun s => f s .* F s) := by
  rw [mass, mul_sum]
  apply combine p
  intro s _
  by_cases e : f s = 0
  . simpa [e] using p.zero
  exact many p (each s (pure s e)) (f s)

theorem sum_basis (f : Vec X) : (univ.sum fun s => f s .* basis s) = f := by
  funext t
  rw [Finset.sum_apply t univ (fun s => f s .* basis s), sum_eq_single_of_mem t (mem_univ t)]
  . simp [basis]
  . intro s _ ne
    simp [basis, ne]

theorem rectangles : Rectangles 3 := by
  intro X _ _ k hk room P p gen f pure h
  cases chooseSet (X := X) k [] (by simp; omega) with | intro T ht =>
  have nonempty : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  cases linear p gen hk room (Classical.choice nonempty) with | intro F hf =>
  let G (S : Finset X) := basis S - S.sum F
  have step (U : Finset X) (a b : X) (sz : U.card+1 = k) (_ : a <> b)
      (ua : Not (Membership.mem U a)) (ub : Not (Membership.mem U b))
      (_ : Avoid (insert a U) []) (_ : Avoid (insert b U) []) :
      Near P (3*k) (G (insert a U)) (G (insert b U)) := by
    apply (hf U a b sz ua ub).congr
    simp only [G, edge, sum_insert ua, sum_insert ub]
    abel
  have q := collect p f pure (3*k*k) (fun S => G S - G T) (fun S hs =>
    walk p G [] k (3*k) step hs ht.1 (by simp [Avoid]) ht.2)
  simp only [G, smul_sub, sum_sub_distrib, <- sum_smul, total_zero pure h hk,
    zero_smul, sub_zero, linear_sum f F h, sum_basis] at q
  rw [pow_two, <- mul_assoc]
  exact q

end Young.Eight.Rows.Exchange
