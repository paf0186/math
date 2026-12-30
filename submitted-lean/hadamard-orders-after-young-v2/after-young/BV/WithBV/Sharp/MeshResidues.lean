/- Source: young/mesh-2313, MeshResidues.lean. -/
import WithBV.Sharp.MeshPackets

/-!
# Residues as products of two good odd representatives

If almost every input in each bit range is good, both factors can be
chosen good. Multiplication then costs the maximum of the two widths.
-/

open Finset ButsonTowers.ShortIntervalBound
open scoped Classical
namespace Young.Explicit.MeshResidues
open GolayLevels

set_option exponentiation.threshold 32000

theorem few (h : Young.Window.BMOR12) : Two.FewAt 1103 := by
  have m32 : min (2 ^ 32000) 3900 = 3900 :=
    Nat.min_eq_right ((show 3900 ≤ 2 ^ 12 by norm_num).trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  have f : FewW (GoodW 1103 9) Balanced.cap :=
    level_step (by decide) (by decide) Filler.twoProducts_cap (MeshPackets.middle h)
      (by rw [m32]; exact base_good (by decide) SmallMesh.strong3900)
      (base_good (by decide) SmallMesh.strong3900)
  exact f

noncomputable def failures (w R : ℕ) : Finset ℕ :=
  (Ico 1 (2^R)).filter fun n => ¬Two.GoodAt w n

theorem sparse {w : ℕ} (hw : 1 ≤ w) (f : Two.FewAt w) (R : ℕ) (lim : R ≤ Balanced.cap) :
    8 * (failures w R).card ≤ 2^R := by
  induction R with
  | zero => simp [failures]
  | succ r ih =>
    by_cases zero : r = 0
    · subst r
      have eq : failures w 1 = ∅ := by
        rw [failures,filter_eq_empty_iff]
        intro n hn no
        have e : n = 1 := by rw [mem_Ico] at hn; norm_num at hn; omega
        subst n
        exact no ⟨0,by simp,by simpa using packetAt_widen hw packetAt_unit⟩
      simp [eq]
    have sub : failures w (r+1) ⊆ failures w r ∪ Two.badAt w (r+1) := by
      intro n hn
      obtain ⟨⟨lo,hi⟩,bad⟩ := by simpa only [failures,mem_filter,mem_Ico] using hn
      rw [mem_union]
      rcases lt_or_ge n (2^r) with h|h
      · exact Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,h⟩,bad⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨h,hi⟩,bad⟩)
    have count := (card_le_card sub).trans (card_union_le ..)
    have b : 16 ≤ (r+1)^11 := (show 16 ≤ (2:ℕ)^11 by decide).trans
      (Nat.pow_le_pow_left (by omega) _)
    have fewBad := (Nat.mul_le_mul_left _ b).trans (f (r+1) (by omega) lim)
    have prev := ih (by omega)
    rw [pow_succ] at fewBad ⊢
    omega

/-- An odd factor has a unique complementary odd residue. -/
theorem complement {q R a : ℕ} (oq : Odd q) (hr : 1 ≤ R) (oa : Odd a) :
    ∃ b : ℕ, Odd b ∧ b < 2^R ∧ a*b ≡ q [MOD 2^R] := by
  let M := 2^R
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  let b := ((a : ZMod M)⁻¹*(q : ZMod M)).val
  have cp := Nat.coprime_two_right.mpr oa
  have eq : a*b ≡ q [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, show (b : ZMod M) = _ from
      ZMod.natCast_zmod_val ((a:ZMod M)⁻¹*(q:ZMod M)), ← mul_assoc,
      ZMod.coe_mul_inv_eq_one _ (cp.pow_right _), one_mul]
  have odd : Odd (a*b) := Nat.odd_iff.mpr
    (Eq.trans (eq.of_dvd (dvd_pow_self 2 (by omega : R ≠ 0))) (Nat.odd_iff.mp oq))
  exact ⟨b,(Nat.odd_mul.mp odd).2,ZMod.val_lt _,eq⟩

theorem goodPair {w q R : ℕ} (hw : 1 ≤ w) (f : Two.FewAt w) (oq : Odd q)
    (hr : 1 ≤ R) (lim : R ≤ Balanced.cap) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ a < 2^R ∧ b < 2^R ∧
      a*b ≡ q [MOD 2^R] ∧ Two.GoodAt w a ∧ Two.GoodAt w b := by
  let a : ℕ → ℕ := fun i => 2*i+1
  have oddA (i : ℕ) : Odd (a i) := ⟨i,rfl⟩
  choose b ob lb eq using fun i => complement oq hr (oddA i)
  let S := range (2^(R-1))
  have twice : 2^R = 2 * 2^(R-1) := by rw [← pow_succ',Nat.sub_add_cancel hr]
  have la (i : ℕ) (hi : i ∈ S) : a i < 2^R := by
    have := mem_range.mp hi
    unfold a
    omega
  by_contra no
  let good := fun i => Two.GoodAt w (a i)
  have left : (S.filter (fun i => ¬good i)).card ≤ (failures w R).card := by
    apply card_le_card_of_injOn a
    · intro i hi
      obtain ⟨mem,ng⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(oddA i).pos,la i mem⟩,ng⟩
    · intro i _ j _ e
      unfold a at e
      omega
  have right : (S.filter good).card ≤ (failures w R).card := by
    apply card_le_card_of_injOn b
    · intro i hi
      obtain ⟨mem,g⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(ob i).pos,lb i⟩,fun gb => ?_⟩
      exact no ⟨a i,b i,oddA i,ob i,la i mem,lb i,eq i,g,gb⟩
    · intro i hi j hj e
      have ai := la i (mem_filter.mp hi).1
      have aj := la j (mem_filter.mp hj).1
      have both := (eq i).trans (eq j).symm
      rw [e] at both
      have same : a i ≡ a j [MOD 2^R] := Nat.ModEq.cancel_right_of_coprime
        (((Nat.coprime_two_right.mpr (ob j)).pow_right R).symm) both
      have same' : a i = a j := by
        unfold Nat.ModEq at same
        rwa [Nat.mod_eq_of_lt ai, Nat.mod_eq_of_lt aj] at same
      unfold a at same'
      omega
  have total := card_filter_add_card_filter_not (s := S) good
  have size : S.card = 2^(R-1) := card_range _
  have bound := sparse hw f R lim
  have : 0 < (2:ℕ)^(R-1) := by positivity
  omega

theorem reps {w : ℕ} (hw : 377 ≤ w) (f : Two.FewAt w) : Balanced.RepsAt w := by
  intro q R oq hr lim
  by_cases small : R ≤ 3900
  · exact Balanced.base_rep oq hr small (by decide) hw
  obtain ⟨a,b,oa,ob,la,lb,eq,⟨i,hi,pa⟩,⟨j,hj,pb⟩⟩ :=
    goodPair (by omega) f oq hr lim
  have e : i+j+1 ≤ R/25 := by
    have ha := (Nat.log2_lt oa.pos.ne').mpr la
    have hb := (Nat.log2_lt ob.pos.ne').mpr lb
    omega
  have r : Balanced.Rep q R 5 w (i+j+1) := by
    refine ⟨a*b,oa.mul ob,eq,?_,?_⟩
    · apply (Nat.mul_lt_mul_of_lt_of_lt la lb).trans_le
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · convert packetAt_product pa pb using 1
      rw [pow_succ,pow_add]
      ring
  exact r.raise (by omega) e

theorem packets (h : Young.Window.BMOR12) : Golay.Packets Balanced.cap 2771 :=
  Balanced.finishAt (u := 1655) (w := 1107) (by decide) (MeshPackets.weak h)
    (Balanced.shortAt (by decide : 377 ≤ 1103) (reps (by decide) (few h)))

end Young.Explicit.MeshResidues
