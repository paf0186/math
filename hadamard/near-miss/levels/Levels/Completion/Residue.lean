module

public import Levels.Completion.Bessel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! An obstruction by residue classes, valid at every quarter-order. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Pair
open Matrix Finset
variable {q k : Nat} (p : Pair q)

def Residue (e w : Vec q) : Prop :=
  let t := p.U.transpose.mulVec e
  And (forall i, Dvd.dvd (a q) (t i))
    (And (Dvd.dvd (2*a q) (univ.sum t - a q))
      (forall i, Dvd.dvd (2*a q) (w i - (t i - p.V.transpose.mulVec e i))))

theorem residue_dot {e w c d : Vec q} (h : p.Residue e w)
    (hrel : p.Rel c d) (hs : Signs (join c d)) :
    Dvd.dvd (2*a q) (dotProduct c w - a q) := by
  let t := p.U.transpose.mulVec e
  have g : Dvd.dvd (2*a q) (dotProduct (c+d) t - univ.sum t) := by
    unfold dotProduct
    rw [<- sum_sub_distrib]
    apply dvd_sum
    intro i _
    have si : Sign ((c+d) i) := hs (.inl i)
    rw [<- sub_one_mul]
    exact mul_dvd_mul (show Dvd.dvd 2 ((c+d) i - 1) by rcases si with h|h <;> omega) (h.1 i)
  have f : Dvd.dvd (2*a q) (dotProduct c (w - (t - p.V.transpose.mulVec e))) :=
    dvd_sum fun i _ => dvd_mul_of_dvd_right (h.2.2 i) (c i)
  have link : dotProduct c (p.V.transpose.mulVec e) = -dotProduct d t := by
    unfold t
    rw [dotProduct_transpose_mulVec,
      dotProduct_transpose_mulVec,show p.V.mulVec c = _ from hrel,dotProduct_neg]
  rw [dotProduct_sub,dotProduct_sub,link] at f
  have hh : Dvd.dvd (2*a q) (univ.sum t - a q) := h.2.1
  rw [add_dotProduct] at g
  convert dvd_add (dvd_add f g) hh using 1
  ring

theorem residue_bound (hk : p.Adds k) {e w : Vec q} (h : p.Residue e w) :
    (k:Int)*a q <= dotProduct w w := by
  apply p.bound hk
  intro c d hrel hs
  cases p.residue_dot h hrel hs
  rename_i t ht
  apply multiple_bound (t := 1+2*t) p.apos _ (by omega)
  linear_combination ht

theorem residue_pick (s : Mask q) (e w : Vec q)
    (h : forall i, Dvd.dvd (a q) (p.U.transpose.mulVec e i))
    (ho : Dvd.dvd (2*a q) (univ.sum (p.U.transpose.mulVec e) - a q))
    (hw : forall i, Dvd.dvd (2*a q)
      (w i - (p.U.transpose.mulVec e i - p.V.transpose.mulVec (act s e) i))) :
    (p.pick s).Residue (act s e) w := by
  have e2 : act s (act s e) = e := by funext i; cases hs : s i <;> simp [act,hs]
  unfold Residue
  change And (forall i, Dvd.dvd (a q) ((twist s p.U).transpose.mulVec (act s e) i)) _
  simp only [pick,twist_transpose,e2]
  exact And.intro h (And.intro ho hw)

end NearMiss.Levels.Completion.Pair
