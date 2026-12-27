import Young.Place
import Young.Endpoint

namespace Young
open Layout

theorem pairing {l a c d q : ℕ} (hq : q.Prime) (ho : Odd q)
    (hc : 0 < c) (hl : 3*c ≤ l) (ha : a = (q+1)*l - 2*c)
    (hd : 0 < d) (cr : c ∣ d) (rr : l-c ∣ d) (hin : FourInputs l (l-c) c a) :
    R (8*(a+c)) (4*d) := by
  have hq' := hq.pos
  have hle := Nat.le_mul_of_pos_left l (show 0 < q+1 by omega)
  have apos : 0 < a := by omega
  obtain ⟨T⟩ : Nonempty (Table q l a c) :=
    exists_lists (by simp) (by simp) hl (by simp [ha])
  obtain ⟨HL,HR,HC,HA,bl,br,bc,ba,lr,ac⟩ := hin
  have big := largePattern hq ho (by omega : 0 < l) (by omega : 0 < l-c)
    hd rr bl br lr T.large (fun g i => (T.large_selects g i).1)
  have little := smallPattern apos hc hd cr ba bc ac T.pick (fun i => (T.pick_selects i).1)
  have hweight : q*l+(l-c) = a+c := by rw [Nat.add_mul,one_mul] at ha; omega
  rw [hweight] at big
  rw [show 8*(a+c) = 2*(4*(a+c)) by ring]
  refine Layout.assemble (S := T.small) (C := Fin c) (D := Dup d)
    (by omega) ?_ ?_ (placeLarge T big) (placeSmall T little)
  · simp [Base,Dup,F4]; ring
  · simp [Base,F4]; ring

theorem pairConstruction : PairConstruction := by
  intro t Δ h hh
  have hr : t.L-t.u = 2*t.v := by unfold Triple.L; omega
  have ha : t.side = (t.q+1)*t.L - 2*t.u := by
    rw [Nat.add_mul,one_mul]
    unfold Triple.side Triple.value Triple.L
    omega
  have inputs := fourInputs h hh
  rw [← hr] at inputs
  have up := h.ou.pos
  have vp := h.ov.pos
  have uv := h.uv
  have pos := Nat.lcm_pos up vp
  have left := (Nat.dvd_lcm_left t.u t.v).trans (dvd_mul_left _ 2)
  have right := Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_right t.u t.v)
  rw [← hr] at right
  have result := pairing h.pq h.oq up (by unfold Triple.L; omega) ha
    (Nat.mul_pos (by decide : 0 < 2) pos) left right inputs
  rw [h.sideEq, ← Nat.mul_assoc 4 2] at result
  exact result

open ButsonTowers.ShortIntervalLengths in
theorem density_from_estimates {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (analytic : AnalyticEstimates) : PositiveDensity :=
  density smooth pairConstruction analytic

end Young
