module

public import Switch.Weighing

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
variable {l : ℕ} {R C : Groups n l} {t u v : Fin l} {B D : MatC l}
variable {r c : Fin l → Fin n → ℂ} {z : Fin l → ℂ}


theorem unit_pair {a b s : ℂ} (u : U a) (v : U b) (us : U s) (ne : a ≠ 1)
    (ns : s ≠ -1) (eq : a + s * conj b = 1+s) : a = s := by
  let d := s * conj b
  have vd := us.mul v.bar
  have sum : a + d = 1 + s := eq
  have nz : 1 + s ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left ns
  have prod : a*d = s := by
    apply mul_right_cancel₀ nz
    calc
      _ = a*d * (conj (a+d) * s) := by
        rw [sum,map_add,map_one,add_mul,one_mul,us.cancel,add_comm s]
      _ = (d * (a * conj a) + a * (d * conj d)) * s := by rw [map_add]; ring
      _ = _ := by
        rw [show a * conj a = 1 from u,show d * conj d = 1 from vd,mul_one,mul_one,
          add_comm d,sum,mul_comm]
  have zero : (a - 1) * (a - s) = 0 := by
    calc
      _ = a * (a + d - (1+s)) - (a*d - s) := by ring
      _ = 0 := by rw [sum,prod,sub_self,sub_self,mul_zero,sub_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne))

theorem Phase.minus (a : Phase B z) (tu : t ≠ u) (e : B t u * B u t = -1) :
    z t = conj (z u) := by
  have f := a t u tu
  rw [e,neg_one_mul,add_neg_cancel] at f
  exact sub_eq_zero.mp f

theorem Phase.propagate {y : Fin l → ℂ} (a : Phase B z) (b : Phase B y)
    (e : z t = y t) : z = y := by
  funext u
  by_cases ut : u = t
  · rwa [ut]
  have f := a u t ut
  rw [e,← b u t ut] at f
  exact add_right_cancel f

theorem Phase.real (a : Phase B z) (unit : ∀ i, U (z i) ∧ z i ≠ 1)
    (all : ∀ i j, i ≠ j → B i j * B j i = -1)
    (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v) : z t = -1 := by
  have x := a.minus tu (all t u tu)
  have y := a.minus tv (all t v tv)
  have w := a.minus uv (all u v uv)
  rw [w,starRingEnd_self_apply] at x
  have e : z t = conj (z t) := by rw [x]; exact x.symm.trans y
  have zero : (z t - 1) * (z t + 1) = 0 := by
    calc
      _ = z t * z t - 1 := by ring
      _ = 0 := by
        have h := (unit t).1
        unfold U at h
        rw [← e] at h
        rw [h,sub_self]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr (unit t).2))

theorem phase_unique {y : Fin l → ℂ} (e : ∀ t u, U (B t u)) (big : 3 ≤ l)
    (a : Phase B z) (b : Phase B y) (unit : ∀ i, U (z i) ∧ z i ≠ 1)
    (other : ∀ i, U (y i) ∧ y i ≠ 1) : z = y := by
  by_cases all : ∀ i j, i ≠ j → B i j * B j i = -1
  · obtain ⟨t,u,v,_,_,_,tu,tv,uv⟩ := two_lt_card_iff.mp
      (show 2 < (univ : Finset (Fin l)).card by simp; omega)
    exact a.propagate b ((a.real unit all tu tv uv).trans (b.real other all tu tv uv).symm)
  push Not at all
  obtain ⟨t,u,tu,h⟩ := all
  have pair := (e t u).mul (e u t)
  exact a.propagate b ((unit_pair (unit t).1 (unit u).1 pair (unit t).2 h (a t u tu)).trans
    (unit_pair (other t).1 (other u).1 pair (other t).2 h (b t u tu)).symm)
end

end Switch.Weighing
