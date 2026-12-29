module

public import Switch.Kernel

/-! Rectangular trades of arbitrary size at order twenty. -/
@[expose] public section
open Finset Matrix
namespace Switch.Twenty
variable {n : Nat} {H Y : Mat n} {R C : Finset (Fin n)} {i j k : Fin n}

def Cut (H : Mat n) (R C : Finset (Fin n)) :=
  forall i, Membership.mem R i -> forall j, Not (Membership.mem R j) -> dot H i j C = 0

def Masked (H Y : Mat n) (R C : Finset (Fin n)) :=
  forall i p, Ne (H i p) (Y i p) <-> Membership.mem R i /\ Membership.mem C p

theorem Masked.transpose (m : Masked H Y R C) : Masked H.transpose Y.transpose C R :=
  fun i p => (m p i).trans and_comm

theorem Masked.cut (m : Masked H Y R C) (h : H.IsHadamard) (g : Y.IsHadamard) :
    Cut H R C := by
  intro i hi j hj
  have d : dif H Y i = C := by ext p; simp [m i p,hi]
  have out : Not (Membership.mem (rows H Y) j) := by simp [dif,rows,m j,hj]
  rw [<- d]
  exact restricted h g out

theorem Cut.rows (b : Cut H R C) : Cut H (compl R) C := by
  intro i hi j hj
  rw [dot_swap]
  exact b j (by simpa using hj) i (mem_compl.mp hi)

theorem Cut.cols (b : Cut H R C) (h : H.IsHadamard) : Cut H R (compl C) := by
  intro i hi j hj
  have ij : Ne i j := fun e => hj (e.subst hi)
  have a : dot H i j C + dot H i j (compl C) = dot H i j univ :=
    sum_add_sum_compl C (fun k => H i k * H j k)
  rwa [b i hi j hj,zero_add,dot_univ h,ite_eq_right ij] at a

theorem Cut.energy (b : Cut H R C) (h : H.IsHadamard) (hi : Membership.mem R i) :
    R.sum (fun j => dot H i j C ^ 2) = (n : Int) * C.card := by
  rw [<- parseval h]
  exact sum_subset (subset_univ _) fun j _ hj => by rw [b i hi j hj]; simp

theorem Cut.bound (b : Cut H R C) (h : H.IsHadamard) (hr : R.Nonempty) (hc : C.Nonempty) :
    n <= R.card * C.card := by
  cases hr
  rename_i i hi
  have pos : 0 < (C.card : Int) := by exact_mod_cast card_pos.mpr hc
  have ub := sum_le_sum (s := R) fun j _ => dot_le h i j C
  rw [b.energy h hi,sum_const,nsmul_eq_mul] at ub
  have z : (n : Int) <= R.card * (C.card : Int) := le_of_mul_le_mul_right (by nlinarith) pos
  exact_mod_cast z

theorem Cut.mod_four (b : Cut H R C) (h : H.IsHadamard)
    (out : (compl R).Nonempty) (hi : Membership.mem R i) (hj : Membership.mem R j) :
    Dvd.dvd 4 ((C.card : Int) + dot H i j C) := by
  cases out
  rename_i k hk
  have zero := b i hi k (mem_compl.mp hk)
  have zero' := b j hj k (mem_compl.mp hk)
  have d : Dvd.dvd (4 : Int) (C.sum fun p => 1 + H i p * H j p + H i p * H k p + H j p * H k p) := by
    apply dvd_sum
    intro p _
    rcases signs h i p with u|u <;> rcases signs h j p with v|v <;>
      rcases signs h k p with w|w <;> norm_num [u,v,w]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at d
  unfold dot at zero zero'
  unfold dot
  rwa [zero,zero',add_zero,add_zero] at d

open Binary in
theorem cut_width (h : H.IsHadamard) (hn : n % 8 = 4) (b : Cut H R C)
    (hr : R.Nonempty) (orow : (compl R).Nonempty) (hc : C.Nonempty) (ocol : (compl C).Nonempty) :
    C.card % 4 = 2 := by
  cases hr
  rename_i i hi
  cases orow
  rename_i k hk
  have even := dot_even h (b i hi k (mem_compl.mp hk))
  by_contra bad
  have four : Dvd.dvd 4 (C.card : Int) := by omega
  let v : Vec n := fun p => if Membership.mem C p then 1 else 0
  have ev : univ.sum v = 0 := by
    simp only [v,sum_boole,filter_mem_eq_inter,univ_inter]
    rw [ZMod.natCast_eq_zero_iff]
    exact even
  have zero (j) : dotProduct v (D (enc H) j i) = 0 := by
    have d : Dvd.dvd (4 : Int) (dot H i j C) := by
      by_cases hj : Membership.mem R j
      . have := b.mod_four h (Exists.intro k hk) hi hj
        omega
      . rw [b i hi j hj]
        exact dvd_zero _
    rw [dot_count h] at d
    simp only [dotProduct,v,ite_mul,one_mul,zero_mul,<- sum_filter,filter_mem_eq_inter,
      univ_inter,D_entry h,sum_const,nsmul_eq_mul,mul_one]
    rw [ZMod.natCast_eq_zero_iff]
    omega
  cases hc
  rename_i p hp
  cases ocol
  rename_i q hq
  have eq := const_of_zero h hn ev zero p q
  simp [hp,mem_compl.mp hq] at eq


section Twenty
variable {A : Mat 20} {S T : Finset (Fin 20)} {u v w : Fin 20}

theorem two_dots (h : A.IsHadamard) (uv : Ne u v) (uw : Ne u w) (vw : Ne v w)
    (T : Finset (Fin 20)) : |dot A u v T| + |dot A u w T| <= 10 := by
  have choose (x : Int) : exists s, Sign s /\ |x| = s*x := by
    rcases le_total 0 x with a|a
    . exact Exists.intro 1 (And.intro (.inl rfl) (by simp [abs_of_nonneg a]))
    . exact Exists.intro (-1) (And.intro (.inr rfl) (by simp [abs_of_nonpos a]))
  refine (choose (dot A u v T)).elim fun s aux => ?_
  have hs := aux.1
  have es := aux.2
  refine (choose (dot A u w T)).elim fun t aux => ?_
  have ht := aux.1
  have et := aux.2
  let P (p : Fin 20) := A u p * A v p = s /\ A u p * A w p = t
  have bound (p) (_ : Membership.mem T p) : s*(A u p * A v p) + t*(A u p * A w p) <=
      2 * (if P p then (1:Int) else 0) := by
    unfold P
    rcases (signs h u p).mul (signs h v p) with x|x <;>
      rcases (signs h u p).mul (signs h w p) with y|y <;>
      rcases hs with a|a <;> rcases ht with b|b <;> norm_num [x,y,a,b]
  rw [es,et,dot,dot,mul_sum,mul_sum,<- sum_add_distrib]
  have le := sum_le_sum bound
  rw [<- mul_sum,sum_boole] at le
  have cnt : 4 * (univ.filter P).card = 20 := quarter h uv uw vw hs ht
  have sub : (T.filter P).card <= (univ.filter P).card :=
    card_le_card (filter_subset_filter P (subset_univ _))
  exact le.trans (show 2 * ((T.filter P).card : Int) <= 10 by omega)

theorem Cut.short (b : Cut A S T) (h : A.IsHadamard)
    (rs : 2 < S.card) (small : S.card <= 10)
    (ct : T.card = 6 \/ T.card = 10) : False := by
  have out : (compl S).Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin]; omega)
  cases card_pos.mp (show 0 < S.card by omega)
  rename_i i hi
  have res (j) (hj : Membership.mem S j) := b.mod_four h out hi hj
  let U := S.erase i
  have cu : U.card = S.card - 1 := card_erase_of_mem hi
  have energy : U.sum (fun j => dot A i j T ^ 2) = 20 * (T.card : Int) - (T.card : Int)^2 := by
    have eq := sum_erase_add S (fun j => dot A i j T ^ 2) hi
    rw [b.energy h hi, self_dot h] at eq
    unfold U
    push_cast at eq
    omega
  have high : 84 <= U.sum (fun j => dot A i j T ^ 2) := by
    rw [energy]
    rcases ct with e|e <;> norm_num [e]
  have ex : exists j, Membership.mem U j /\ 2 < |dot A i j T| := by
    by_contra! low
    have lb := sum_le_sum (s := U) (g := fun _ => (4:Int)) fun j hj =>
      show dot A i j T ^ 2 <= 4 by
        have e := abs_le.mp (low j hj)
        nlinarith [e.1,e.2]
    rw [sum_const,nsmul_eq_mul] at lb
    omega
  refine ex.elim fun j hbig => ?_
  have hj := hbig.1
  have big := hbig.2
  cases mem_erase.mp hj
  rename_i ji js
  have resj := res j js
  have large : 6 <= |dot A i j T| := by
    rw [abs_eq_max_neg] at big
    rw [abs_eq_max_neg]
    omega
  have cj : (U.erase j).card = U.card - 1 := card_erase_of_mem hj
  have rest (k) (hk : Membership.mem (U.erase j) k) : |dot A i j T| + |dot A i k T| <= 10 /\
      2 <= |dot A i k T| /\ |dot A i k T| <= 2 := by
    cases mem_erase.mp hk
    rename_i kj ku
    cases mem_erase.mp ku
    rename_i ki ks
    have t := two_dots h (Ne.symm ji) (Ne.symm ki) (Ne.symm kj) T
    have r := res k ks
    rw [abs_eq_max_neg,abs_eq_max_neg] at t
    rw [abs_eq_max_neg,abs_eq_max_neg]
    rw [abs_eq_max_neg] at large
    omega
  cases card_pos.mp (show 0 < (U.erase j).card by omega)
  rename_i k hk
  have z := rest k hk
  have boundj : dot A i j T ^ 2 <= 36 := by
    have up : |dot A i j T| <= 6 := by
      rw [abs_eq_max_neg] at z
      rw [abs_eq_max_neg]
      omega
    have e := abs_le.mp up
    nlinarith [e.1,e.2]
  have ub := sum_le_sum (s := U.erase j) (g := fun _ => (4:Int)) fun l hl =>
    show dot A i l T ^ 2 <= 4 by
      have e := abs_le.mp (rest l hl).2.2
      nlinarith [e.1,e.2]
  rw [sum_const,nsmul_eq_mul] at ub
  have tot := sum_erase_add U (fun j => dot A i j T ^ 2) hj
  omega


theorem Cut.small (b : Cut A S T) (h : A.IsHadamard)
    (rs : S.Nonempty) (ct : T.Nonempty) (sm : S.card <= 10) (tm : T.card <= 10) :
    S.card = 2 \/ T.card = 2 := by
  have r : (compl S).Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin]; omega)
  have c : (compl T).Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin]; omega)
  have parity := cut_width h (by decide) b rs r ct c
  have area := b.bound h rs ct
  have sl : 2 <= S.card := by nlinarith
  by_cases eq : S.card = 2 \/ T.card = 2
  . exact eq
  exact (b.short h (by omega) sm (by omega)).elim

theorem shorter (S : Finset (Fin 20)) (a : S.Nonempty) (b : Ne S univ) :
    exists U, (U = S \/ U = (compl S)) /\ U.Nonempty /\ U.card <= 10 := by
  by_cases e : S.card <= 10
  . exact Exists.intro S (And.intro (.inl rfl) (And.intro a e))
  refine Exists.intro (compl S) (And.intro (.inr rfl) (And.intro ?_ (by rw [card_compl,Fintype.card_fin]; omega)))
  by_contra! bad
  exact b (eq_univ_of_forall fun i => by
    by_contra hi
    have mem : Membership.mem (compl S) i := mem_compl.mpr hi
    simp [bad] at mem)

theorem lengths (b : Cut A S T) (h : A.IsHadamard)
    (rs : S.Nonempty) (ct : T.Nonempty) (sr : Ne S univ) (tc : Ne T univ) :
    (S.card = 2 \/ (compl S).card = 2) \/ (T.card = 2 \/ (compl T).card = 2) := by
  refine (shorter S rs sr).elim fun U aux => ?_
  have eu := aux.1
  have nu := aux.2.1
  have lu := aux.2.2
  refine (shorter T ct tc).elim fun V aux => ?_
  have ev := aux.1
  have nv := aux.2.1
  have lv := aux.2.2
  have c : Cut A U V := by
    rcases eu with rfl|rfl <;> rcases ev with rfl|rfl
    . exact b
    . exact b.cols h
    . exact b.rows
    . exact (b.cols h).rows
  rcases c.small h nu nv lu lv with a|a
  . left; rcases eu with rfl|rfl
    . exact .inl a
    . exact .inr a
  . right; rcases ev with rfl|rfl
    . exact .inl a
    . exact .inr a

end Twenty

def PairCut (H : Mat n) (R C : Finset (Fin n)) :=
  exists i j s, Ne i j /\ Sign s /\ (R = {i,j} \/ (compl R) = {i,j}) /\ C = side H i j s

theorem Cut.pair (b : Cut H R C) (h : H.IsHadamard)
    (hc : C.Nonempty) (tc : Ne C univ) (r : R.card = 2) :
    exists i j s, Ne i j /\ Sign s /\ R = {i,j} /\ C = side H i j s := by
  have oc : (compl C).Nonempty := by
    by_contra! bad
    exact tc (eq_univ_of_forall fun i => by
      by_contra hi
      have mem : Membership.mem (compl C) i := mem_compl.mpr hi
      simp [bad] at mem)
  have hr : R.Nonempty := card_pos.mp (by omega)
  have lower := b.bound h hr hc
  have upper := (b.cols h).bound h hr oc
  rw [r,card_compl,Fintype.card_fin] at upper
  rw [r] at lower
  have cmax : C.card <= n := by simpa using card_le_univ C
  have size : 2*C.card = n := by omega
  refine (card_eq_two.mp r).elim fun i f => f.elim fun j v => ?_
  have ij := v.1
  have rij := v.2
  have en := b.energy h (show Membership.mem R i by simp [rij])
  have sn : (n : Int) = 2 * (C.card : Int) := by exact_mod_cast size.symm
  rw [rij,sum_pair ij,self_dot h,sn] at en
  have flat : Flat H i j C := flat_of_eq h (by nlinarith)
  cases hc
  rename_i p hp
  have hs := (signs h i p).mul (signs h j p)
  use i,j,H i p * H j p
  refine And.intro ij (And.intro hs (And.intro rij ?_))
  refine eq_of_subset_of_card_le (fun q hq => mem_side.mpr (flat q hq p hp)) ?_
  unfold side
  have := half h ij hs
  omega

theorem Cut.to_pair (b : Cut H R C) (h : H.IsHadamard)
    (hc : C.Nonempty) (tc : Ne C univ) (r : R.card = 2 \/ (compl R).card = 2) :
    PairCut H R C := by
  rcases r with r|r
  . refine (b.pair h hc tc r).elim fun i f => f.elim fun j g => g.elim fun s v => ?_
    have ne := v.1
    have hs := v.2.1
    have eq := v.2.2.1
    have side := v.2.2.2
    exact Exists.intro i (Exists.intro j (Exists.intro s
      (And.intro ne (And.intro hs (And.intro (.inl eq) side)))))
  . refine (b.rows.pair h hc tc r).elim fun i f => f.elim fun j g => g.elim fun s v => ?_
    have ne := v.1
    have hs := v.2.1
    have eq := v.2.2.1
    have side := v.2.2.2
    exact Exists.intro i (Exists.intro j (Exists.intro s
      (And.intro ne (And.intro hs (And.intro (.inr eq) side)))))

theorem rectangles {A B : Mat 20} {S T : Finset (Fin 20)}
    (h : A.IsHadamard) (g : B.IsHadamard) (m : Masked A B S T)
    (rs : S.Nonempty) (ct : T.Nonempty) :
    S = univ \/ T = univ \/ PairCut A S T \/ PairCut A.transpose T S := by
  by_cases es : S = univ
  . exact .inl es
  by_cases et : T = univ
  . exact .inr (.inl et)
  right; right
  rcases lengths (m.cut h g) h rs ct es et with r|r
  . exact .inl ((m.cut h g).to_pair h ct et r)
  . exact .inr ((m.transpose.cut h.transpose g.transpose).to_pair h.transpose rs es r)

end Switch.Twenty
