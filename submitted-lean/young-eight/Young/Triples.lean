import Young.Density
import Young.Auxiliary

open Finset
namespace Young

structure Triple where
  u : ℕ
  v : ℕ
  q : ℕ
  deriving DecidableEq

namespace Triple

def L (t : Triple) := t.u + 2*t.v
def value (t : Triple) := t.q*t.L + 2*t.v
def width (t : Triple) := 8 * t.u.lcm t.v
def side (t : Triple) := t.value - t.u

structure Valid (t : Triple) (Δ : ℕ) : Prop where
  ou : Odd t.u
  ov : Odd t.v
  oq : Odd t.q
  uv : t.u ≤ t.v
  pu : (2*t.u-1).Prime
  pv : (2*t.v-1).Prime
  pl : (2*t.L-1).Prime
  pq : t.q.Prime
  large : t.L < t.q
  residue : 2*Δ ∣ t.side

variable {t s : Triple} {Δ : ℕ}

theorem Valid.odd (h : t.Valid Δ) : Odd t.value := by
  exact (h.oq.mul (h.ou.add_even (even_two_mul _))).add_even (even_two_mul _)

theorem Valid.widthVal (h : t.Valid Δ) : ¬16 ∣ t.width := by
  have odd := (h.ou.mul h.ov).of_dvd_nat (Nat.lcm_dvd_mul _ _)
  exact fun hd => odd.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) hd)

theorem Valid.widthBound (h : t.Valid Δ) {Y : ℕ} (hu : t.u ≤ 2*Y) (hv : t.v ≤ 3*Y) :
    t.width ≤ 48*Y^2 := by
  unfold width
  calc
    _ ≤ 8*(2*Y*(3*Y)) := Nat.mul_le_mul_left _ ((Nat.lcm_le_mul h.ou.pos h.ov.pos).trans
      (Nat.mul_le_mul hu hv))
    _ = _ := by ring

theorem Valid.sideEq (h : t.Valid Δ) : t.side + t.u = t.value := by
  have hle : t.L ≤ t.q*t.L := Nat.le_mul_of_pos_left _ h.pq.pos
  unfold side value
  unfold L at *
  omega

theorem Valid.diagonal (h : t.Valid Δ) (k : s.Valid Δ) (eq : t.value = s.value)
    (v : t.v = s.v) : t = s := by
  unfold value at eq
  rw [v] at eq
  have e := Nat.add_right_cancel eq
  have unique (a b : Triple) (ha : a.Valid Δ) (hb : b.Valid Δ)
      (hab : a.q*a.L = b.q*b.L) (le : b.q ≤ a.q) : a.q = b.q := by
    have hd : a.q ∣ b.q*b.L := hab ▸ Nat.dvd_mul_right _ _
    rcases ha.pq.dvd_mul.mp hd with d|d
    · exact (Nat.prime_dvd_prime_iff_eq ha.pq hb.pq).mp d
    · exact False.elim ((not_le_of_gt (hb.large.trans_le le))
        (Nat.le_of_dvd (Nat.add_pos_left hb.ou.pos _) d))
  have q : t.q = s.q := (le_total s.q t.q).elim (unique t s h k e)
    (fun le => (unique s t k h e.symm le).symm)
  rw [← q] at e
  have l := Nat.eq_of_mul_eq_mul_left h.pq.pos e
  unfold L at l
  rw [v] at l
  have u := Nat.add_right_cancel l
  cases t; cases s; simp_all

end Triple

def collisions (T : Finset Triple) :=
  (T ×ˢ T).filter fun z => z.1.value = z.2.value ∧ z.1.v ≠ z.2.v

theorem tripleMoment {T : Finset Triple} {Δ : ℕ} (hv : ∀ t ∈ T, t.Valid Δ) :
    ∑ n ∈ T.image Triple.value, (T.filter fun t => t.value = n).card ^ 2 =
      T.card + (collisions T).card := by
  let D := (T ×ˢ T).filter fun z => z.1.value = z.2.value
  have maps : Set.MapsTo (fun z : Triple × Triple => z.1.value) D (T.image Triple.value) :=
    fun z hz => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1
  have hd : D.card = ∑ n ∈ T.image Triple.value, (T.filter fun t => t.value = n).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro n _
    rw [sq, ← card_product]
    congr 1
    ext z
    simp [D]
    grind
  rw [← hd]
  have diag : D.filter (fun z => z.1.v = z.2.v) = T.image (fun t => (t,t)) := by
    ext ⟨t,s⟩
    simp [D]
    constructor
    · rintro ⟨⟨⟨ht,hs⟩,eq⟩,v⟩
      have e := (hv t ht).diagonal (hv s hs) eq v
      subst s; simp [ht]
    · rintro ⟨ht,rfl⟩
      simp [ht]
  have off : D.filter (fun z => z.1.v ≠ z.2.v) = collisions T := by
    ext z; simp [D, collisions, and_assoc]
  have split := card_filter_add_card_filter_not (s := D) (fun z => z.1.v = z.2.v)
  rw [diag, off, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)] at split
  exact split.symm

theorem distinctValues {T : Finset Triple} {Δ : ℕ} (hv : ∀ t ∈ T, t.Valid Δ)
    {B : ℝ} (size : 0 < T.card)
    (bound : B * (T.card + (collisions T).card : ℝ) ≤ (T.card : ℝ)^2) :
    B ≤ (T.image Triple.value).card := by
  let S := T.image Triple.value
  let f (n : ℕ) : ℝ := (T.filter fun t => t.value = n).card
  have first : ∑ n ∈ S, f n = (T.card : ℝ) := by
    unfold f
    exact_mod_cast (card_eq_sum_card_fiberwise
      (show Set.MapsTo Triple.value T S from fun _ h => mem_image_of_mem _ h)).symm
  have second : ∑ n ∈ S, f n ^ 2 = (T.card : ℝ) + (collisions T).card := by
    unfold f S
    exact_mod_cast tripleMoment hv
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, first, second] at cs
  exact le_of_mul_le_mul_right (bound.trans cs) (by positivity)
end Young
