import Teravainen.Inputs

/-! Finite integer cubes in the normalization of T Section 1. -/

open Finset Review.Lemma1
noncomputable section
namespace Teravainen

scoped notation:50 a:51 " IN " s:51 => Membership.mem s a

variable {k : Nat} {S T : Finset Int}

theorem mem_seg {X H : Real} {n : Int} :
    n IN seg X H <-> X < (n : Real) /\ (n : Real) <= X + H := by
  simp [seg, Int.floor_lt, Int.le_floor]

theorem mem_cubes {p : Cube k} :
    p IN cubes k S <-> forall v : Vertex k, vtx p.1 p.2 v IN S := by
  refine Iff.intro (fun hp => (mem_filter.mp hp).2) ?_
  intro h
  refine mem_filter.mpr (And.intro ?_ h)
  refine mem_image.mpr (Exists.intro (p.1, fun i => p.1 + p.2 i) (And.intro ?_ ?_))
  next =>
    refine mem_product.mpr (And.intro ?_ (Fintype.mem_piFinset.mpr ?_))
    next => simpa only [vtx_zero] using h (fun _ => false)
    next =>
      intro i
      simpa only [vtx_single] using h (Pi.single i true)
  next =>
    simp

theorem cubes_upper (k : Nat) (S : Finset Int) :
    (cubes k S).card <= S.card ^ (k + 1) := by
  unfold cubes
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  erw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    pow_succ, mul_comm]

theorem cubes_pos (k : Nat) (h : S.Nonempty) : 0 < (cubes k S).card := by
  cases h with | intro x hx =>
  apply card_pos.mpr
  exact Exists.intro (x, 0) (mem_cubes.mpr fun v => by simp [vtx, hx])

def mask (S : Finset Int) (f : Int -> Real) (x : Int) : Real :=
  if x IN S then f x else 0

def term (F : Vertex k -> Int -> Real) (p : Cube k) : Real :=
  univ.prod fun v => F v (vtx p.1 p.2 v)

theorem term_mask (F : Vertex k -> Int -> Real) (p : Cube k) :
    term (fun v => mask S (F v)) p = if p IN cubes k S then term F p else 0 := by
  classical
  split
  next hp =>
    exact prod_congr rfl fun v _ => ite_eq_left (mem_cubes.mp hp v)
  next hp =>
    rw [mem_cubes] at hp
    push Not at hp
    cases hp with | intro v hv =>
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

theorem mix_restrict (F : Vertex k -> Int -> Real)
    (h : forall n, n IN T -> n IN S) :
    mix S (fun v => mask T (F v)) = mix T F := by
  change (cubes k S).sum (term _) = _
  simp_rw [term_mask]
  rw [<- sum_filter]
  have eq : (cubes k S).filter (fun p => p IN cubes k T) = cubes k T := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp fun hp =>
      mem_cubes.mpr fun v => h _ (mem_cubes.mp hp v))
  rw [eq]
  rfl

theorem gZ_real (k : Nat) (X H : Real) (f : Int -> Real) :
    gZ k (fun n => complexify f n * ind X H n) =
      (mix (seg X H) (fun _ : Vertex k => f) : Complex) := by
  unfold gZ mix
  rw [tsum_eq_sum (s := cubes k (seg X H)) ?_, Complex.ofReal_sum]
  next =>
    refine sum_congr rfl fun p hp => ?_
    rw [Complex.ofReal_prod]
    refine prod_congr rfl fun v _ => ?_
    have hv := mem_seg.mp (mem_cubes.mp hp v)
    simp [cj, complexify, ind, hv]
  next =>
    intro p hp
    rw [mem_cubes] at hp
    push Not at hp
    cases hp with | intro v hv =>
    exact cubeProd_eq_zero _ _ _ v (by simp [ind, <- mem_seg, hv])

theorem gZ_ind (k : Nat) (X H : Real) :
    gZ k (ind X H) = ((cubes k (seg X H)).card : Complex) := by
  simpa [complexify, mix] using gZ_real k X H (fun _ => 1)

def energy (k : Nat) (S : Finset Int) (f : Int -> Real) : Real :=
  mix S (fun _ : Vertex k => f)

theorem norm_eq (k : Nat) (X H : Real) (f : Int -> Real) :
    normI k X H (complexify f) =
      energy k (seg X H) f ^ (1 / (2 : Real) ^ k : Real) /
        ((cubes k (seg X H)).card : Real) ^ (1 / (2 : Real) ^ k : Real) := by
  rw [normI, gZ_real, gZ_ind, Complex.ofReal_re, Complex.natCast_re]
  rfl

end Teravainen
