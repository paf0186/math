module

public import Levels.HallCensus.Reduction
import Mathlib.Tactic

/-! The outside columns fix the four missing columns up to order. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Marked
open Finset _root_.Levels _root_.Levels.Hall

variable {X Y Z : M} {v : Nat}

theorem labels {T : Type} [Fintype T] (a b : T -> I)
    (inj : Function.Injective a) (hits : forall i, Exists fun j => a i = b j) :
    Exists fun f : Equiv.Perm T => forall i, a i = b (f i) := by
  choose f e using hits
  have hf : Function.Injective f := by
    intro i j h
    exact inj ((e i).trans ((congrArg b h).trans (e j).symm))
  exact Exists.intro (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)) e

theorem left_labels {a b : Lab} (h : smalls a = smalls b) :
    Exists fun f : Equiv.Perm A => forall i : A, a (.inl i) = b (.inl (f i)) := by
  apply labels (fun i : A => a (.inl i)) (fun i : A => b (.inl i))
    (by intro i j e; exact Sum.inl.inj (a.injective e))
  intro i
  have t : Membership.mem (smalls b) (a (.inl i)) := by rw [<- h,left]; rfl
  cases mem_image.mp t with | intro j hj => exact Exists.intro j hj.2.symm

theorem right_labels {a b : Lab} (h : smalls a = smalls b) :
    Exists fun f : Equiv.Perm L => forall i : L, a (.inr i) = b (.inr (f i)) := by
  apply labels (fun i : L => a (.inr i)) (fun i : L => b (.inr i))
    (by intro i j e; exact Sum.inr.inj (a.injective e))
  intro i
  cases b.surjective (a (.inr i)) with | intro j hj =>
    cases j with
    | inr j => exact Exists.intro j hj.symm
    | inl j =>
      have t : Membership.mem (smalls a) (a (.inr i)) := by rw [h,<- hj,left]; rfl
      simp [left] at t

theorem Copy.missing (z : Copy X Y) (i : L) (j : A) :
    univ.sum (fun k : L => positive z.f z.g z.D (.inl j) (.inr k) *
      positive z.f z.g z.D (.inr i) (.inr k)) =
      2 * positive z.f z.g z.D (.inr i) (.inl j) := by
  change univ.sum (fun k : L => _root_.Levels.Hall.P j (z.g k) * z.D i k) =
    2 * _root_.Levels.Hall.P j (z.f i)
  rw [weighted_field_sum z.g (_root_.Levels.Hall.P j) (z.D i)]
  simp [z.fs.1,mul_ite,mul_comm]

theorem unique (h : Based X Z v) (g : Based Y Z v) : Equivalent Y X := by
  cases h with | intro a ha =>
  cases g with | intro b hb =>
    have hr := ha.1.trans hb.1.symm
    have hk : a.c pivot0 = b.c pivot0 := Fin.ext (ha.2.trans hb.2.symm)
    have hc : smalls a.c = smalls b.c := by rw [<- a.cut,hr,hk,b.cut]
    cases left_labels hr with | intro r h1 =>
    cases right_labels hr with | intro u h2 =>
    cases right_labels hc with | intro t h3 =>
      let p := Equiv.sumCongr r u
      let q := Equiv.sumCongr r t
      let F := positive a.f a.g a.D
      let G := positive b.f b.g b.D
      have le (i : J) : a.r i = b.r (p i) := by
        cases i with
        | inl i => exact h1 i
        | inr i => exact h2 i
      have outside (i : J) (j : L) : F i (.inr j) = G (p i) (.inr (t j)) := by
        have e := a.outside i j
        rw [hr,hk,le,h3,b.outside] at e
        change (if (p i).isLeft then 2 else -2) * G (p i) (.inr (t j)) =
          (if i.isLeft then 2 else -2) * F i (.inr j) at e
        have l : (p i).isLeft = i.isLeft := by cases i <;> rfl
        rw [l] at e
        split at e <;> omega
      have entries (i j : J) : F i j = G (p i) (q j) := by
        cases j with
        | inr j => exact outside i j
        | inl j =>
          cases i with
          | inl i =>
            change _root_.Levels.Hall.P i j = _root_.Levels.Hall.P (r i) (r j)
            simp [_root_.Levels.Hall.P,r.injective.eq_iff]
          | inr i =>
            have eq : univ.sum (fun k : L => F (.inl j) (.inr k) * F (.inr i) (.inr k)) =
                univ.sum (fun k : L => G (.inl (r j)) (.inr k) * G (.inr (u i)) (.inr k)) := by
              apply Fintype.sum_equiv t
              intro k
              rw [outside,outside]
              rfl
            have e : 2 * F (.inr i) (.inl j) = 2 * G (.inr (u i)) (.inl (r j)) :=
              (a.missing i j).symm.trans (eq.trans (b.missing (u i) (r j)))
            change F (.inr i) (.inl j) = G (.inr (u i)) (.inl (r j))
            omega
      refine Exists.intro (a.e.symm.trans (p.trans b.e)) (Exists.intro (a.d.symm.trans
        (q.trans b.d)) (Exists.intro (fun _ => a.s) (Exists.intro (fun _ => b.s) ?_)))
      ext i j
      cases a.e.surjective i with | intro k hi =>
      cases a.d.surjective j with | intro l hj =>
        subst i
        subst j
        simp only [signed,Matrix.of_apply,Matrix.submatrix_apply,Equiv.trans_apply,
          Equiv.symm_apply_apply,a.pos,b.pos]
        change pm a.s * F k l = if a.s = b.s then pm b.s * G (p k) (q l)
          else -(pm b.s * G (p k) (q l))
        rw [entries]
        rcases Bool.eq_false_or_eq_true a.s with f|f <;>
          rcases Bool.eq_false_or_eq_true b.s with e|e <;> simp [pm,f,e]

end NearMiss.Levels.HallCensus.Marked
