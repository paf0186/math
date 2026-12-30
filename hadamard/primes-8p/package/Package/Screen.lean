import Package.Rates

open Finset
open scoped Classical

namespace Young.SignedOrders
open PrimeOrders PrimeOrders.Primes

theorem rateFills_onGrid {b X p : Nat} {i : Fin 32}
    (hp : Membership.mem (rateFills b i X) p) :
    Membership.mem (onGridFills .extended X 8) p :=
  (mem_filter.mp (mem_filter.mp hp).1).1

private theorem inverse_residue :
    forall u : Fin 64, u.val % 8 = 1 -> u.val * (66 - u.val) % 64 = 1 := by
  decide

/-- The filter indexed by the odd residue of the target supplies a safe cofactor. -/
theorem of_class_hits {b m : Nat} (hm : Odd m)
    (all : forall i : Fin 32, ClassHit b i m) : Hit b m := by
  let i : Fin 32 := Fin.mk ((m % 64) / 2) (by omega)
  have hi : 2 * i.val + 1 = m % 64 := by
    have odd := Nat.odd_iff.mp hm
    dsimp [i]
    omega
  refine (all i).elim fun X hX => hX.2.2.2.2.elim fun p h => ?_
  refine Exists.intro X (And.intro hX.1 (And.intro hX.2.1 (And.intro hX.2.2.1
    (And.intro hX.2.2.2.1 (Exists.intro p (And.intro (mem_filter.mpr ?_) h.2))))))
  have hp := h.1
  have dvd := h.2.1
  refine And.intro (mem_filter.mp hp).1 ?_
  have hg := (mem_filter.mp (rateFills_onGrid hp)).1
  have pr := (mem_filter.mp hg).2.1
  have cong := Nat.dvd_iff_mod_eq_zero.mp (mem_filter.mp hg).2.2
  have hp8 : p % 8 = 1 := by
    have := pr.two_le
    omega
  let u : Fin 64 := Fin.mk (p % 64) (Nat.mod_lt _ (by decide))
  have hu : u.val % 8 = 1 := by
    change p % 64 % 8 = 1
    rwa [Nat.mod_mod_of_dvd _ (by decide : Dvd.dvd 8 64)]
  have inv : Nat.ModEq 64 (p * (66 - p % 64)) 1 :=
    ((Nat.mod_modEq p 64).symm.mul_right _).trans (inverse_residue u hu)
  have modEq : Nat.ModEq 64 (m / p) ((2 * i.val + 1) * (66 - p % 64)) := by
    have cancel := inv.mul_left (m / p)
    rw [<- Nat.mul_assoc, Nat.div_mul_cancel dvd, Nat.mul_one] at cancel
    rw [hi]
    exact cancel.symm.trans ((Nat.mod_modEq m 64).symm.mul_right _)
  have safe := (mem_filter.mp hp).2
  unfold Safe at safe
  unfold Safe
  rw [modEq.of_dvd (by decide : Dvd.dvd 4 64), modEq.of_dvd (by decide : Dvd.dvd 8 64),
    modEq.of_dvd (by decide : Dvd.dvd 32 64), modEq.of_dvd (by decide : Dvd.dvd 16 64), modEq]
  exact safe
