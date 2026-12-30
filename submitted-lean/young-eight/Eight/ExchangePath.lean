import Eight.RowSets

/- Young 2612.10047, Lemma 5.1. Compare sums on two sets by swapping
one element at a time, without introducing a forbidden point. -/
namespace Young.Eight.Rows.Exchange
open OddPart Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] {P : Nat -> V -> Prop}
  {i j : Nat} {v w v' w' : V}

def Near (P : Nat -> V -> Prop) (i : Nat) (v w : V) : Prop :=
  Both P i (v - w)

theorem Near.flip (a : Near P i v w) : Near P i w v := by
  unfold Near Both at *
  rw [<- neg_sub v w, neg_neg]
  exact a.symm

theorem Near.raise (p : Budget P) (h : i <= j) (a : Near P i v w) :
    Near P j v w := And.intro (p.mono h a.1) (p.mono h a.2)

theorem Near.refl (p : Budget P) (i : Nat) (v : V) : Near P i v v := by
  unfold Near Both
  rw [sub_self, neg_zero]
  exact And.intro (p.mono (Nat.zero_le _) p.zero) (p.mono (Nat.zero_le _) p.zero)

theorem Near.congr (a : Near P i v w) (h : v' - w' = v - w) : Near P i v' w' := by
  unfold Near
  rw [h]
  exact a

theorem Near.join (p : Budget P) (a : Near P i v w) (b : Near P j v' w') :
    Near P (i+j) (v+v') (w+w') := by
  unfold Near Both
  rw [show v+v'-(w+w') = v-w+(v'-w') by abel, neg_add]
  exact And.intro (p.add a.1 b.1) (p.add a.2 b.2)

theorem Near.diff (p : Budget P) (a : Near P i v w) (b : Near P j v' w') :
    Near P (i+j) (v-v') (w-w') :=
  (Near.join p a b.flip).congr (by abel)

theorem Near.chain (p : Budget P) (a : Near P i v w) (b : Near P j w w') :
    Near P (i+j) v w' :=
  (Near.join p a b).congr (by abel)

theorem many (p : Budget P) (a : Both P i v) (z : Int) : P (i*z.natAbs) (z .* v) := by
  have pos {x : V} (hx : P i x) (n : Nat) : P (i*n) (n .* x) := by
    induction n with
    | zero => simpa using p.zero
    | succ n ih =>
      rw [Nat.mul_succ, succ_nsmul]
      exact p.add ih hx
  cases z with
  | ofNat n => simpa using pos a.1 n
  | negSucc n =>
    rw [Int.negSucc_eq, <- Nat.cast_succ, neg_smul, <- smul_neg]
    rw [Int.natAbs_neg, Int.natAbs_natCast, natCast_zsmul]
    exact pos a.2 (n+1)

theorem combine {I : Type} (p : Budget P) (s : Finset I) (n : I -> Nat)
    (f : I -> V) (h : forall x, Membership.mem s x -> P (n x) (f x)) :
    P (s.sum n) (s.sum f) := by
  induction s using Finset.induction_on with
  | empty => simpa using p.zero
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact p.add (h x (mem_insert_self _ _)) (ih fun y hy => h y (mem_insert_of_mem hy))

variable {X : Type} [DecidableEq X]

def Avoid (U : Finset X) (l : List X) : Prop :=
  forall a, Membership.mem l a -> Not (Membership.mem U a)

theorem chooseSet [Fintype X] (m : Nat) (l : List X)
    (room : m + l.length <= Fintype.card X) :
    Exists fun U : Finset X => U.card = m /\ Avoid U l := by
  have h : m <= (SDiff.sdiff univ l.toFinset).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := l.toFinset_card_le
    omega
  cases exists_subset_card_eq h with | intro U spec =>
  have sub := spec.1
  have sz := spec.2
  refine Exists.intro U (And.intro sz ?_)
  intro a ha hu
  exact (mem_sdiff.mp (sub hu)).2 (List.mem_toFinset.mpr ha)

theorem walk (p : Budget P) (F : Finset X -> V) (l : List X) (m c : Nat)
    (step : forall (U : Finset X) a b, U.card + 1 = m -> a <> b ->
      Not (Membership.mem U a) -> Not (Membership.mem U b) ->
      Avoid (insert a U) l -> Avoid (insert b U) l ->
      Near P c (F (insert a U)) (F (insert b U)))
    {S T : Finset X} (hs : S.card = m) (ht : T.card = m) (as' : Avoid S l)
    (at' : Avoid T l) : Near P (c*m) (F S) (F T) := by
  suffices forall r : Nat, (SDiff.sdiff S T).card <= r -> Near P (c*r) (F S) (F T) by
    exact this m (le_trans (card_le_card sdiff_subset) hs.le)
  intro r
  induction r generalizing S with
  | zero =>
    intro d
    have sub : S <= T := by
      intro a ha
      by_contra h
      have := card_pos.mpr (show (SDiff.sdiff S T).Nonempty from
        Exists.intro a (mem_sdiff.mpr (And.intro ha h)))
      omega
    rw [eq_of_subset_of_card_le sub (ht.trans hs.symm).le]
    exact Near.refl p _ _
  | succ r ih =>
    intro d
    by_cases eq : S = T
    . subst S
      exact Near.refl p _ _
    have na := sdiff_nonempty.mpr (show Not (S <= T) from
      fun h => eq (eq_of_subset_of_card_le h (ht.trans hs.symm).le))
    have nb := sdiff_nonempty.mpr (show Not (T <= S) from
      fun h => eq (eq_of_subset_of_card_le h (hs.trans ht.symm).le).symm)
    cases na with | intro a ha =>
    cases nb with | intro b hb =>
    cases mem_sdiff.mp ha with | intro sa ta =>
    cases mem_sdiff.mp hb with | intro tb sb =>
    let U := S.erase a
    have ua : Not (Membership.mem U a) := notMem_erase _ _
    have ub : Not (Membership.mem U b) := fun h => sb (mem_of_mem_erase h)
    have ca : U.card + 1 = m := (card_erase_add_one sa).trans hs
    have av : Avoid (insert b U) l := by
      intro x hx hx'
      rcases mem_insert.mp hx' with e | h
      . exact at' b (by rw [<- e]; exact hx) tb
      . exact as' x hx (mem_of_mem_erase h)
    have diff : SDiff.sdiff U T = (SDiff.sdiff S T).erase a := by
      ext x
      simp [U, and_assoc]
    have d' : (SDiff.sdiff (insert b U) T).card <= r := by
      rw [insert_sdiff_of_mem _ tb, diff, card_erase_of_mem ha]
      omega
    have nxt := ih ((card_insert_of_notMem ub).trans ca) av d'
    have orig : insert a U = S := insert_erase sa
    have first := step U a b ca (fun e => ta (by rw [e]; exact tb)) ua ub
      (by rw [orig]; exact as') av
    rw [orig] at first
    rw [Nat.mul_succ, add_comm]
    exact Near.chain p first nxt

end Young.Eight.Rows.Exchange
