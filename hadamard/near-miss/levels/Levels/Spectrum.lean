module

public import Levels.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! The spectrum in the open interval, relative to a Hadamard target. -/
@[expose] public section
namespace NearMiss.Levels

open Cutoff Finset
variable {n : Nat} {X H : Mat n} {S : Finset (Fin n)}

theorem symmetric_dvd (f : Fin n -> Fin n -> Int)
    (hs : forall i j, f i j = f j i) (hz : forall i, f i i = 0)
    (hd : forall i j, Dvd.dvd 16 (f i j)) (T : Finset (Fin n)) :
    Dvd.dvd 32 (T.sum fun i => T.sum (f i)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have h : (T.sum fun i => f i a) = T.sum (f a) := sum_congr rfl (fun i _ => hs i a)
    have h' : Dvd.dvd 16 (T.sum (f a)) := Finset.dvd_sum fun i _ => hd a i
    simp only [sum_insert ha,hz,zero_add,sum_add_distrib,h]
    change Dvd.dvd 32 (T.sum (f a) + (T.sum (f a) + T.sum (fun i => T.sum (f i))))
    omega

def bitAt (S : Finset (Fin n)) (i : Fin n) : Int := if Membership.mem S i then 1 else 0

theorem cut_mass (S : Finset (Fin n)) :
    (univ.sum fun i => univ.sum fun j => base S i j ^ 2) =
      8 * (S.card:Int) * ((n:Int)-S.card) := by
  have h (i j : Fin n) : base S i j ^ 2 =
      4*(bitAt S i + bitAt S j - 2 * bitAt S i * bitAt S j) := by
    by_cases hi : Membership.mem S i <;> by_cases hj : Membership.mem S j <;>
      simp [base,bitAt,hi,hj]
  have hb : univ.sum (bitAt S) = (S.card:Int) := by
    unfold bitAt
    simp
  simp only [h,<- mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,<- sum_mul,hb]
  ring

theorem cut_budget (hx : IsSign X) (p : Partition X S) :
    And (8 * (S.card:Int) * ((n:Int)-S.card) <= E X)
      (Dvd.dvd 32 (E X - 8 * (S.card:Int) * ((n:Int)-S.card))) := by
  let f (i j : Fin n) := defect X i j ^ 2 - base S i j ^ 2
  have h (i j : Fin n) : And (0 <= f i j) (Dvd.dvd 16 (f i j)) := by
    cases p.dots i j with | intro z hz =>
      have he : defect X i j = base S i j + 4*z := by omega
      have hb : Or (base S i j = 0) (base S i j = 2) := by unfold base; split <;> simp
      unfold f
      rw [he]
      rcases hb with hb|hb
      . rw [hb]
        exact And.intro (by norm_num; nlinarith [sq_nonneg z]) (Dvd.intro (z^2) (by ring))
      . rw [hb]
        refine And.intro ?_ (Dvd.intro (z*(z+1)) (by ring))
        rcases (show Or (z <= -1) (0 <= z) by omega) with hz'|hz' <;> nlinarith
  have hs (i j : Fin n) : f i j = f j i := by
    unfold f
    rw [defect_comm X i j]
    by_cases hi : Membership.mem S i <;> by_cases hj : Membership.mem S j <;>
      simp [base,hi,hj]
  have ha : 0 <= (univ.sum fun i => univ.sum (f i)) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => (h i j).1
  have hd := symmetric_dvd f hs (fun i => by simp [f,base,defect_self hx])
    (fun i j => (h i j).2) univ
  have he : (univ.sum fun i => univ.sum (f i)) =
      E X - 8 * (S.card:Int) * ((n:Int)-S.card) := by
    simp only [f,sum_sub_distrib,cut_mass,E_defect hx]
  rw [he] at ha hd
  exact And.intro (sub_nonneg.mp ha) hd

theorem small_cut (hx : IsSign X) (p : Partition X S)
    (h : E X < 32 * ((n:Int)-4)) : S.card <= 3 := by
  have a := (cut_budget hx p).1
  have b := p.small
  by_contra hc
  nlinarith [mul_nonneg (by omega : 0 <= (S.card:Int)-4)
    (by omega : 0 <= (n:Int)-S.card-4)]

theorem energy_mod (hx : IsSign X) (h4 : Dvd.dvd 4 n) :
    E X % 32 = if total X % 2 = 0 then 0 else 24 := by
  cases partition_exists hx h4 with | intro S p =>
    have hd := (cut_budget hx p).2
    have hp := p.parity
    have hn : Dvd.dvd (4:Int) n := by omega
    cases hn with | intro a ha =>
      let z := (S.card:Int) / 2
      have u : (S.card:Int) % 2 + 2*z = (S.card:Int) := by unfold z; omega
      split
      case isTrue h0 =>
        have hs : (S.card:Int) = 2*z := by omega
        have he : 8 * (S.card:Int) * ((n:Int)-S.card) = 32 * (z*(2*a-z)) := by
          rw [ha,hs]; ring
        rw [he] at hd
        omega
      case isFalse h0 =>
        have hs : (S.card:Int) = 2*z+1 := by omega
        have he : 8 * (S.card:Int) * ((n:Int)-S.card) =
            32 * (a*(2*z+1)-z*(z+1)) - 8 := by rw [ha,hs]; ring
        rw [he] at hd
        omega

theorem d_sum (X H : Mat n) : d X H =
    univ.sum fun i => univ.sum fun j => if Ne (X i j) (H i j) then (1:Int) else 0 := by
  unfold d k changed
  simp only [sum_boole]

theorem d_parity (hx : IsSign X) (h4 : Dvd.dvd 4 n) (hh : IsHadamard H) :
    d X H % 2 = total X % 2 := by
  have ht : Dvd.dvd 2 (d X H - total X - total H) := by
    rw [d_sum]
    unfold total weight
    simp only [<- sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    apply Finset.dvd_sum
    intro j _
    rcases hx i j with a|a <;> rcases hh.1 i j with b|b <;> rw [a,b] <;> decide
  have h := energy_mod hh.1 h4
  rw [(zero_iff hh.1).mpr hh] at h
  split at h <;> omega

def tripleLevel (n : Nat) (e : Int) : Prop :=
  Exists fun j : Int => And (0 <= j) (And (j <= 3)
    (e = 24 * ((n:Int)-3) + 32*j))

theorem triple_necessary (hx : IsSign X) (h4 : Dvd.dvd 4 n) (hh : IsHadamard H)
    (hd : d X H = 3) : tripleLevel n (E X) := by
  have h := Sharp.bounds hx hh
  rw [hd] at h
  have hp := d_parity hx h4 hh
  have hm := energy_mod hx h4
  refine Exists.intro ((E X - 24 * ((n:Int)-3))/32) ?_
  split at hm <;> omega

theorem open_interval (hx : IsSign X) (h4 : Dvd.dvd 4 n)
    (lo : 16 * (n:Int) < E X) (hi : E X < 32 * ((n:Int)-4)) (hh : IsHadamard H) :
    Or (And (d X H = 3) (tripleLevel n (E X))) ((n:Int)-3 <= d X H) := by
  have b := Sharp.bounds hx hh
  have hn := d_nonneg X H
  by_cases he : d X H <= 2
  . exfalso
    have h : Or (d X H = 0) (Or (d X H = 1) (d X H = 2)) := by omega
    rcases h with h|h|h <;> rw [h] at b <;> omega
  by_cases hd : d X H = 3
  . exact Or.inl (And.intro hd (triple_necessary hx h4 hh hd))
  right
  by_contra h
  have h1 : 0 <= d X H - 4 := by omega
  have h2 : 0 <= (n:Int)-4-d X H := by omega
  nlinarith [mul_nonneg h1 h2,b.1]

end NearMiss.Levels
