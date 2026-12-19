module

public import TwoPair.Jacobian
public import TwoPair.Units

/-!
# Direct repair modulo sixteen

Two useful specializations of the linear test have a unique solution along
an entire block of moves. The same identities also give rank statements.
-/

@[expose] public section

namespace TwoPair

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem autocorr_neg (f : G → ℤ) (d : G) : corr f f (-d) = corr f f d := by
  apply Fintype.sum_equiv (Equiv.subRight d)
  intro x
  simp [sub_eq_add_neg, mul_comm]

theorem total_neg (f : Fin 4 → G → ℤ) (d : G) : total f (-d) = total f d :=
  Fintype.sum_congr _ _ fun i => autocorr_neg (f i) d

namespace Bin

/-- At most one label pair besides (0,0) occurs. -/
def Simple (a s : G → Bit) : Prop := a=0 ∨ s=0 ∨ a=s

def occupied (a s : G → Bit) := a+s+a*s

omit [Fintype G] in
theorem occupied_label {a s : G → Bit} (ha : Label a) (hs : Label s) :
    Label (occupied a s) := (ha.add hs).add (ha.mul hs)

theorem simple_slope {a s : G → Bit} (h : Simple a s) (u : G → Bit) :
    slope a s u = conv u u + conv (occupied a s) u := by
  unfold slope occupied
  rcases h with rfl | rfl | rfl
  · simp [conv_comm 0]
  · simp [conv_comm 0]
  · rw [add_assoc (conv _ u),add_twice (conv a (a*u)),add_zero]

theorem diag_slope {a s b t : G → Bit} (h : Simple a s) (g : Simple b t) (u : G → Bit) :
    slope a s u + slope b t u = conv (occupied a s+occupied b t) u := by
  rw [simple_slope h, simple_slope g, add_add_add_comm, add_twice, zero_add, add_conv]

namespace Family

variable (F : Family G) [DecidableEq G]

def residue (u : Move G) (d : G) : Bit :=
  if d = 0 then 0 else ((F.value d u / 8 : ℤ) : Bit)

theorem residue_label (u : Move G) : Label (F.residue u) :=
  ⟨by simp [residue], by simp [residue,value,total_neg]⟩

theorem direction (ho : Odd (Fintype.card G)) {w : Move G} (hw : Valid w) (d : G) :
    (F.cuts d w : Bit) = (slope F.a F.s w.1 + slope F.b F.t w.2) d := by
  rw [cuts, Int.cast_add, left, right, cost_slope ho F.hc F.ha F.hs hw.fst,
    cost_slope ho F.hc F.hb F.ht hw.snd, Pi.add_apply]

theorem move_mod16 (ho : Odd (Fintype.card G)) (he : det F.s F.t F.a F.b = E)
    {u w : Move G} (hu : Valid u) (hw : Valid w) (d : G) (hd : d ≠ 0) :
    16 ∣ F.value d (u+w) ↔ (F.cuts d w : Bit) = F.residue u d := by
  have h0 : 8 ∣ F.value d u :=
    (build_mod8 ho F.hc F.ha F.hb F.hs F.ht hu.fst hu.snd).mpr he d hd
  rw [residue,ite_eq_right hd,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,
    F.polar hu hw,F.change hw]
  norm_num
  omega

theorem direction_iff (ho : Odd (Fintype.card G)) (he : det F.s F.t F.a F.b = E)
    {u w : Move G} (hu : Valid u) (hw : Valid w) (f : G → Bit) (hf : Label f)
    (heq : ∀ d, (F.cuts d w : Bit) = f d) :
    ModOK (signs (F.word (u+w))) 16 ↔ f = F.residue u := by
  constructor
  · intro hm
    ext d
    by_cases hd : d=0
    · rw [hd,hf.zero,(F.residue_label u).zero]
    rw [← heq,← F.move_mod16 ho he hu hw d hd]
    exact hm d hd
  · intro h d hd
    exact (F.move_mod16 ho he hu hw d hd).mpr ((heq d).trans (congrFun h d))

/-- Includes the Williamson labels a=b=0, s+t=E. More generally one pair
can have a duplicated word and the other two words can be symmetric. -/
theorem diag_iff (ho : Odd (Fintype.card G)) (he : det F.s F.t F.a F.b = E)
    (h₁ : Simple F.a F.s) (h₂ : Simple F.b F.t) {u : Move G} (hu : Valid u)
    {z : G → Bit} (hz : Label z) :
    ModOK (signs (F.word (u+(z,z)))) 16 ↔
      conv (occupied F.a F.s+occupied F.b F.t) z = F.residue u := by
  have hv : Valid (z,z) := ⟨hz,hz⟩
  refine F.direction_iff ho he hu hv _ (((occupied_label F.ha F.hs).add
    (occupied_label F.hb F.ht)).convolve hz ho) ?_
  intro d
  rw [F.direction ho hv,diag_slope h₁ h₂]

/-- One explicit diagonal update, when the two nonzero colour sets differ
by a convolution unit. -/
theorem diag_unique (ho : Odd (Fintype.card G)) (he : det F.s F.t F.a F.b = E)
    (h₁ : Simple F.a F.s) (h₂ : Simple F.b F.t) {u : Move G} (hu : Valid u) {j : G → Bit}
    (hi : Inverse (occupied F.a F.s+occupied F.b F.t) j) :
    ∃! z, Label z ∧ ModOK (signs (F.word (u+(z,z)))) 16 := by
  have hz := hi.right.convolve (F.residue_label u) ho
  refine ⟨_,⟨hz,(F.diag_iff ho he h₁ h₂ hu hz).mpr ?_⟩,?_⟩
  · rw [← conv_assoc,hi.unit,(F.residue_label u).unit ho]
  · rintro z ⟨h,g⟩
    rw [← (F.diag_iff ho he h₁ h₂ hu h).mp g,← conv_assoc,conv_comm j,hi.unit,h.unit ho]

theorem williamson (ho : Odd (Fintype.card G)) (ha : F.a = 0) (hb : F.b = 0)
    (h : F.s+F.t = E) {u : Move G} (hu : Valid u) {z : G → Bit} (hz : Label z) :
    ModOK (signs (F.word (u+(z,z)))) 16 ↔ z = F.residue u := by
  have he : det F.s F.t F.a F.b = E := by
    rw [det_product,ha,hb,h,zero_add,conv_comm 0,conv_comm 0,
      conv_zero,conv_zero,label_E.unit ho,add_zero,add_zero]
  rw [F.diag_iff ho he (.inl ha) (.inl hb) hu hz]
  simp only [occupied,ha,hb,zero_add,zero_mul,add_zero,h,hz.unit ho]

/-- If one pair consists of a repeated symmetric word, the orientation bits
of that pair are forced by the other pair, by reading doubled shifts. -/
theorem repeated_iff (ho : Odd (Fintype.card G)) (he : det F.s F.t F.a F.b = E)
    (ha : F.a = 0) (hs : F.s = 0) {u : Move G} (hu : Valid u)
    {z : G → Bit} (hz : Label z) :
    ModOK (signs (F.word (u+(z,0)))) 16 ↔ z = fun x => F.residue u (x+x) := by
  have hv : Valid (z,0) := ⟨hz,zeroLabel⟩
  have e : ∀ d, (F.cuts d (z,0) : Bit) = conv z z d := by
    intro d
    rw [F.direction ho hv]
    simp [slope,ha,hs,conv_comm 0]
  rw [F.direction_iff ho he hu hv _ (hz.convolve hz ho) e]
  constructor
  · intro hg
    funext x
    rw [← hg,conv_sq_double ho]
  · intro hg
    funext d
    obtain ⟨x,rfl⟩ := centre_exists ho d
    rw [conv_sq_double ho,hg]

theorem repeated_repair (ho : Odd (Fintype.card G)) (he : det F.s F.t F.a F.b = E)
    (ha : F.a = 0) (hs : F.s = 0) {u : Move G} (hu : Valid u) :
    ∃! z, Label z ∧ ModOK (signs (F.word (u+(z,0)))) 16 := by
  have hz : Label (fun x => F.residue u (x+x)) := by
    refine ⟨by simp [(F.residue_label u).zero],fun x => ?_⟩
    simp only [← neg_add,(F.residue_label u).symm]
  refine ⟨_,⟨hz,(F.repeated_iff ho he ha hs hu hz).mpr rfl⟩,?_⟩
  rintro z ⟨h,g⟩
  exact (F.repeated_iff ho he ha hs hu h).mp g

end Family
end Bin
end TwoPair
