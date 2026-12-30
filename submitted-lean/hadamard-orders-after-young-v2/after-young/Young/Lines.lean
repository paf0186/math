import Young.Paley

namespace Young.Lines

theorem split {ι : Type} [Fintype ι] {w : ℕ} (card : Fintype.card ι = 2*w)
    (τ : ι → ι) (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i) :
    ∃ e : Fin w ⊕ Fin w ≃ ι, ∀ i, e (.inr i) = τ (e (.inl i)) := by
  classical
  let rank := Fintype.equivFin ι
  let S := {i : ι // rank i < rank (τ i)}
  let f : S ⊕ S → ι := Sum.elim Subtype.val (fun i => τ i.val)
  have bad (i j : S) (he : i.val = τ j.val) : False := by
    have h := i.property
    rw [he,inv j.val] at h
    exact (not_lt_of_ge j.property.le) h
  have bij : Function.Bijective f := by
    constructor
    · rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · exact (bad i j he).elim
      · exact (bad j i he.symm).elim
      · exact congrArg Sum.inr (Subtype.ext (inv.injective he))
    · intro i
      rcases lt_or_gt_of_ne (rank.injective.ne (free i)) with lt|gt
      · exact ⟨.inr ⟨τ i, by rwa [inv i]⟩, inv i⟩
      · exact ⟨.inl ⟨i,gt⟩,rfl⟩
  let e := Equiv.ofBijective f bij
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum] at hc
  let g := (Fintype.equivFinOfCardEq (show Fintype.card S = w by omega)).symm
  exact ⟨(Equiv.sumCongr g g).trans e, fun i => rfl⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def rep : Option F → F × F
  | none => (1,0)
  | some x => (x,1)

def turn (d : F) (x : F × F) : F × F := (d*x.2,x.1)

def tau (d : F) : Option F → Option F
  | none => some 0
  | some x => if x = 0 then none else some (d/x)

def scale (d : F) : Option F → F
  | none => 1
  | some x => if x = 0 then d else x

omit [Fintype F] in
theorem tau_inv {d : F} (hd : d ≠ 0) : Function.Involutive (tau d) := by
  rintro (_|x)
  · simp [tau]
  by_cases hx : x = 0
  · simp [hx,tau]
  simp [tau,hx,div_ne_zero hd hx,hd]

omit [Fintype F] in
theorem tau_free {d : F} (hn : ¬IsSquare d) (i : Option F) : tau d i ≠ i := by
  cases i with
  | none => simp [tau]
  | some x =>
    by_cases hx : x = 0
    · simp [hx,tau]
    simp only [tau, if_neg hx]
    exact fun he => hn ⟨x,(div_eq_iff hx).mp (Option.some.inj he)⟩

omit [Fintype F] in
theorem turn_rep {d : F} (hd : d ≠ 0) (i : Option F) :
    scale d i ≠ 0 ∧ turn d (rep i) = scale d i • rep (tau d i) := by
  cases i with
  | none => simp [scale,turn,rep,tau]
  | some x =>
    by_cases hx : x = 0
    · simp [hx,scale,turn,rep,tau,hd]
    simp [hx,scale,turn,rep,tau, mul_div_cancel₀ _ hx]

noncomputable def det (x y : F × F) := x.1*y.2-x.2*y.1
noncomputable def character (x y : F × F) : ℝ := quadraticChar F (det x y)

theorem char_rep (h : ringChar F ≠ 2) (hm : quadraticChar F (-1) = 1) (i j : Option F) :
    character (rep i) (rep j) = (paley h).mat i j := by
  cases i <;> cases j <;> simp [character, det, rep, paley, hm, quadraticChar_zero, -quadraticChar_apply]

theorem char_scale (a b : F) (x y : F × F) :
    character (a • x) (b • y) = (quadraticChar F a : ℝ) * quadraticChar F b * character x y := by
  have he : det (a • x) (b • y) = a*b*det x y := by simp [det]; ring
  unfold character
  rw [he,map_mul,map_mul,Int.cast_mul,Int.cast_mul]

theorem char_symm (hm : quadraticChar F (-1) = 1) (x y : F × F) :
    character x y = character y x := by
  unfold character
  rw [show det x y = -1*det y x by unfold det; ring, map_mul, hm, one_mul]

theorem char_turn (hm : quadraticChar F (-1) = 1) {d : F} (hd : quadraticChar F d = -1)
    (x y : F × F) : character (turn d x) (turn d y) = -character x y := by
  unfold character
  rw [show det (turn d x) (turn d y) = -1*d*det x y by simp [turn,det]; ring,
    map_mul, map_mul, hm, hd]
  simp

theorem char_cross (d : F) (x y : F × F) : character x (turn d y) = character y (turn d x) := by
  unfold character
  rw [show det x (turn d y) = det y (turn d x) by simp [turn,det]; ring]

end Young.Lines
