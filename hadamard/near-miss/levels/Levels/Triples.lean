module

public import Levels.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-! Three edits in distinct rows and columns realize the whole short spectrum. -/
@[expose] public section
namespace NearMiss.Levels
open Cutoff Finset

variable {n : Nat} {X H : Mat n} {i j k p q r : Fin n}

theorem d_symm (X H : Mat n) : d H X = d X H := by
  simp only [d_sum,ne_eq,eq_comm]

theorem nearest_of_half (hh : IsHadamard H) (hd : 2 * d X H <= (n:Int)) :
    minDist X = d X H := by
  have hm := minDist_spec X (Exists.intro _ hh)
  apply le_antisymm (hm.2 (Exists.intro _ (And.intro hh rfl)))
  cases hm.1 with | intro K hK =>
    rw [<- hK.2]
    by_cases he : H = K
    . rw [he]
    have ht := triangle H X K
    rw [d_symm X H] at ht
    have := separation hh hK.1 he
    omega

/-- Two prescribed relative signs in a triple of rows still occur after
excluding any two columns. -/
theorem choose_col (hh : IsHadamard H) (hn : 12 <= n)
    (hij : Ne i j) (hik : Ne i k) (hjk : Ne j k)
    {u v : Int} (hu : Or (u = 1) (u = -1)) (hv : Or (v = 1) (v = -1))
    (T : Finset (Fin n)) (ht : T.card <= 2) :
    Exists fun c => And (Not (Membership.mem T c))
      (And (H i c * H j c = u) (H i c * H k c = v)) := by
  let f (c : Fin n) := 1 + u * (H i c * H j c) + v * (H i c * H k c) +
    (u*v) * (H j c * H k c)
  have hs : univ.sum f = (n:Int) := by
    simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,<- mul_sum]
    change _ + u * rowDot H i j + v * rowDot H i k + (u*v) * rowDot H j k = _
    simp [hh.rowDot_eq,hij,hik,hjk]
  have hf (c : Fin n) : Or (f c = 0)
      (And (f c = 4) (And (H i c * H j c = u) (H i c * H k c = v))) := by
    unfold f
    rcases hu with a|a <;> rcases hv with b|b <;> rcases hh.1 i c with x|x <;>
      rcases hh.1 j c with y|y <;> rcases hh.1 k c with z|z <;> rw [a,b,x,y,z] <;> decide
  by_contra hc
  have hh' : T.sum f = univ.sum f := by
    apply sum_subset (subset_univ _)
    intro c _ h
    rcases hf c with h0|h4
    . exact h0
    exact False.elim (hc (Exists.intro c (And.intro h h4.2)))
  have h : T.sum f <= T.sum (fun _ => (4:Int)) := by
    apply sum_le_sum
    intro c _
    change f c <= 4
    rcases hf c with h|h
    . rw [h]; decide
    exact le_of_eq h.1
  rw [hh',hs,sum_const,nsmul_eq_mul] at h
  omega

theorem clean_row (hh : IsHadamard H) (hij : Ne i j) (p : Fin n) (l : Fin n) :
    defect (Cutoff.flip H i p) j l = if l = i then -2 * H i p * H j p else 0 := by
  have z (a b : Fin n) : defect H a b = 0 := by simp [defect,hh.2]
  by_cases h : l = i
  . rw [h,ite_eq_left rfl,defect_comm,defect_flip _ _ _ _ hij.symm,z]
    ring
  rw [ite_eq_right h,defect_other _ _ _ _ _ hij.symm h,z]

theorem score_two (hh : IsHadamard H) (hij : Ne i j) (hpq : Ne p q) :
    score (Cutoff.flip H i p) j q = -2 * ((H i p * H j p) * (H j q * H i q)) := by
  rw [score,Matrix.mul_apply]
  simp only [clean_row hh hij,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  simp [Cutoff.flip,hij.symm,hpq.symm]
  ring

theorem score_three (hh : IsHadamard H) (hij : Ne i j) (hik : Ne i k) (hjk : Ne j k)
    (hpr : Ne p r) (hqr : Ne q r) :
    score (Cutoff.flip (Cutoff.flip H i p) j q) k r =
      -2 * ((H i p * H k p) * (H k r * H i r) + (H j q * H k q) * (H k r * H j r)) := by
  let Y := Cutoff.flip (Cutoff.flip H i p) j q
  have hd (l : Fin n) : defect Y k l = (if l = i then -2*H i p*H k p else 0) +
      (if l = j then -2*H j q*H k q else 0) := by
    unfold Y
    by_cases hl : l = j
    . rw [hl,defect_comm,defect_flip _ _ _ _ hjk.symm,defect_comm (Cutoff.flip H i p) j k,
        clean_row hh hik]
      simp [Cutoff.flip,hij.symm,hik.symm]
    rw [defect_other _ _ _ _ _ hjk.symm hl,clean_row hh hik,ite_eq_right hl,add_zero]
  change score Y k r = _
  rw [score,Matrix.mul_apply]
  simp only [hd,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  simp [Y,Cutoff.flip,hjk.symm,hik.symm,hij,hij.symm,hpr.symm,hqr.symm]
  ring

theorem at_three (hx : IsSign X) (hh : IsHadamard H) (hn : 12 <= n)
    (hd : d X H <= 3) (he : 16*(n:Int) < E X) :
    And (d X H = 3) (minDist X = 3) := by
  have h := (Sharp.bounds hx hh).2
  have b := d_nonneg X H
  have eq : d X H = 3 := by
    by_contra hne
    have h' : Or (d X H = 0) (Or (d X H = 1) (d X H = 2)) := by omega
    rcases h' with h'|h'|h' <;> rw [h'] at h <;> omega
  exact And.intro eq ((nearest_of_half hh (by omega)).trans eq)

theorem prescribe (hh : IsHadamard H) (hn : 12 <= n)
    {a b c : Int} (ha : Or (a = 1) (a = -1)) (hb : Or (b = 1) (b = -1))
    (hc : Or (c = 1) (c = -1)) :
    Exists fun Y => And (IsSign Y) (And (E Y = 24*((n:Int)-1) + 16*(a+b+c))
      (And (d Y H = 3) (minDist Y = 3))) := by
  let i : Fin n := Fin.mk 0 (by omega)
  let j : Fin n := Fin.mk 1 (by omega)
  let k : Fin n := Fin.mk 2 (by omega)
  have ij : Ne i j := by simp [i,j]
  have ik : Ne i k := by simp [i,k]
  have jk : Ne j k := by simp [j,k]
  have unit : Or ((1:Int) = 1) ((1:Int) = -1) := Or.inl rfl
  cases choose_col hh hn ij ik jk unit unit (EmptyCollection.emptyCollection) (by simp) with
  | intro p hp =>
    cases choose_col hh hn ij.symm jk ik ha unit {p} (by simp) with
    | intro q hq =>
      have pq : Ne p q := Ne.symm (by simpa using hq.1)
      cases choose_col hh hn ik.symm jk.symm ij hb hc {p,q} (by simp [pq]) with
      | intro r hr =>
        have pr : Ne p r := fun h => hr.1 (by simp [h])
        have qr : Ne q r := fun h => hr.1 (by simp [h])
        let U := Cutoff.flip H i p
        let V := Cutoff.flip U j q
        let Y := Cutoff.flip V k r
        have hu := flip_sign hh.1 i p
        have hv := flip_sign hu j q
        have hy := flip_sign hv k r
        have he : E Y = 24*((n:Int)-1) + 16*(a+b+c) := by
          unfold Y V U
          rw [mark_flip _ hv,mark_flip _ hu,flip_from_zero hh.1 ((zero_iff hh.1).mpr hh),
            score_two hh ij pq,score_three hh ij ik jk pr qr,
            hp.2.1,hp.2.2,hq.2.1,hq.2.2,hr.2.1,hr.2.2]
          ring
        have hd : d Y H <= 3 := by
          rw [d_symm H Y]
          have h1 : d H U = 1 := dist_flip hh.1 i p
          have h2 : d U V = 1 := dist_flip hu j q
          have h3 : d V Y = 1 := dist_flip hv k r
          have := triangle H U V
          have := triangle H V Y
          omega
        exact Exists.intro Y (And.intro hy (And.intro he (at_three hy hh hn hd (by
          rw [he]; omega))))

theorem triple_spectrum (hh : IsHadamard H) (hn : 12 <= n) (h4 : Dvd.dvd 4 n) (e : Int) :
    Iff (tripleLevel n e)
      (Exists fun X => And (IsSign X) (And (E X = e) (And (d X H = 3) (minDist X = 3)))) := by
  constructor
  . rintro h
    cases h with | intro j hj =>
      have u : Or ((1:Int) = 1) ((1:Int) = -1) := Or.inl rfl
      have v : Or ((-1:Int) = 1) ((-1:Int) = -1) := Or.inr rfl
      have h' : Or (j = 0) (Or (j = 1) (Or (j = 2) (j = 3))) := by omega
      rcases h' with h|h|h|h
      . rw [show e = 24*((n:Int)-1) + 16*((-1)+(-1)+(-1)) by omega]; exact prescribe hh hn v v v
      . rw [show e = 24*((n:Int)-1) + 16*(1+(-1)+(-1)) by omega]; exact prescribe hh hn u v v
      . rw [show e = 24*((n:Int)-1) + 16*(1+1+(-1)) by omega]; exact prescribe hh hn u u v
      . rw [show e = 24*((n:Int)-1) + 16*(1+1+1) by omega]; exact prescribe hh hn u u u
  . intro h
    cases h with | intro Y hy =>
      rw [<- hy.2.1]
      exact triple_necessary hy.1 h4 hh hy.2.2.1

end NearMiss.Levels
