module

public import Levels.Completion.Small.Cover
import Mathlib.Tactic

/-! Row and column sign normalization on a fixed support. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small

variable {q : Nat} {s : Support} {X : Sq q} {x y : Int}

def Supported (s : Support) (X : Sq q) : Prop :=
  forall i j, if (s i.val).testBit j.val then Sign (X i j) else X i j = 0

theorem times (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rw [sign_sq]
  calc
    _ = (x*x)*(y*y) := by ring
    _ = 1 := by rw [sign_sq.mp hx,sign_sq.mp hy,one_mul]

def change (r c : Vec q) (X : Sq q) : Sq q :=
  Matrix.of fun i j => r i * (c j * X i j)

theorem normalize_signs (h : Supported s X) :
    Exists fun r : Vec q => Exists fun c : Vec q =>
      And (Signs r) (And (Signs c) (Normalized s (change r c X))) := by
  let good (r c : Vec q) (i : Idx q) := forall j : Idx q,
    Exists fun d => And (Membership.mem (digits (2*q) s i.val j.val) d)
      (And (d < 4) (change r c X i j = (d:Int)-1))
  have step (k : Nat) (hk : k <= 2*q) : Exists fun r : Vec q => Exists fun c : Vec q =>
      And (Signs r) (And (Signs c) (forall i : Idx q, i.val < k -> good r c i)) := by
    induction k with
    | zero => exact Exists.intro (fun _ => 1) (Exists.intro (fun _ => 1)
        (And.intro (fun _ => Or.inl rfl) (And.intro (fun _ => Or.inl rfl) (by intros; omega))))
    | succ k ih =>
      cases ih (by omega) with | intro r hr =>
      cases hr with | intro c hc =>
      let i : Idx q := Fin.mk k hk
      let P := fun j : Idx q => And (pivot (2*q) s k = some j.val) ((s k).testBit j.val = true)
      have ex : Exists fun t : Int => And (Sign t) (forall j, P j -> t = c j * X i j) := by
        by_cases hp : Exists P
        . cases hp with | intro j hj =>
          have hx := h i j
          change if (s k).testBit j.val then _ else _ at hx
          rw [ite_eq_left hj.2] at hx
          refine Exists.intro _ (And.intro (times (hc.2.1 j) hx) ?_)
          intro l hl
          have e : j = l := Fin.ext (Option.some.inj (hj.1.symm.trans hl.1))
          rw [e]
        exact Exists.intro 1 (And.intro (Or.inl rfl) (fun j hj => False.elim (hp (Exists.intro j hj))))
      cases ex with | intro t ht =>
      let r' : Vec q := fun l => if l = i then t else r l
      let c' : Vec q := fun j => if used s k j.val then c j
        else if (s k).testBit j.val then t * X i j else c j
      have cr (l) : Sign (r' l) := by unfold r'; split <;> [exact ht.1; exact hc.1 _]
      have cc (j) : Sign (c' j) := by
        unfold c'
        split
        . exact hc.2.1 _
        split
        next e => exact times ht.1 (by simpa [i,e] using h i j)
        exact hc.2.1 _
      refine Exists.intro r' (Exists.intro c' (And.intro cr (And.intro cc ?_)))
      intro l hl j
      by_cases lt : l.val < k
      . have prev := hc.2.2 l lt j
        have ne : Ne l i := fun e => by subst l; change k < k at lt; omega
        have eq : change r' c' X l j = change r c X l j := by
          simp only [change,Matrix.of_apply,r',ite_eq_right ne]
          by_cases a : (s l.val).testBit j.val = true
          . have u : used s k j.val = true :=
              List.any_eq_true.mpr (Exists.intro l.val (And.intro (List.mem_range.mpr lt) a))
            simp [c',u]
          have z : X l j = 0 := by simpa [a] using h l j
          simp [z]
        simpa only [eq] using prev
      have e : l = i := Fin.ext (by change l.val = k; omega)
      subst l
      have rr : r' i = t := by simp [r']
      by_cases a : (s k).testBit j.val = true
      case neg =>
        have z : X i j = 0 := by simpa [i,a] using h i j
        exact Exists.intro 1 (by simp [digits,i,a,change,z])
      have hx : Sign (X i j) := by simpa [i,a] using h i j
      have v : Sign (change r' c' X i j) := times (cr i) (times (cc j) hx)
      by_cases b : (used s k j.val && (pivot (2*q) s k != some j.val)) = true
      . rcases v with v|v
        . exact Exists.intro 2 (by simp only [v]; simp [digits,i,a,b])
        exact Exists.intro 0 (by simp only [v]; simp [digits,i,a,b])
      have pos : change r' c' X i j = 1 := by
        change r' i * (c' j * X i j) = 1
        rw [rr]
        by_cases u : used s k j.val = true
        . have eq : pivot (2*q) s k = some j.val := by simpa [u] using b
          rw [show c' j = c j by simp [c',u],<- ht.2 j (And.intro eq a),sign_sq.mp ht.1]
        rw [show c' j = t * X i j by simp [c',u,a],mul_assoc t (X i j),
          sign_sq.mp hx,mul_one,sign_sq.mp ht.1]
      exact Exists.intro 2 (by simp only [pos]; simp [digits,i,a,b])
  cases step (2*q) le_rfl with | intro r hr =>
  cases hr with | intro c hc =>
    exact Exists.intro r (Exists.intro c (And.intro hc.1
      (And.intro hc.2.1 (fun i => hc.2.2 i i.isLt))))

end NearMiss.Levels.Completion.Small
