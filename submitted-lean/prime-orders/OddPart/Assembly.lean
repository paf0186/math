module
public import OddPart.Dyadic

/-! Assembly for Young 2612.10047, Lemma 3.1(ii). -/
@[expose] public section
namespace OddPart
open Matrix

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A B H : Sq I} {Z Y V : Sq D} {x y c G : Nat}

theorem Skew.apartOne (h : Skew A x) : Apart 1 A := by
  intro i j
  by_cases e : i = j
  . subst j
    right
    have t : A i i = -A i i :=
      congrArg (fun M : Sq I => M i i) h.tr
    omega
  . exact Or.inl (Matrix.one_apply_ne e)

theorem Pair.assemble (a : Pair A H x) (b : Pair B H y) (ab : Anti A B)
    (d : Apart A B) (f : Factors Z Y V c G) :
    Pair ((1 : Sq I) *K Z + A *K Y + B *K V) (H *K V) (c+x*2+y*G) := by
  have t : Skew ((1 : Sq I) *K Z) c := by
    simpa using (symOne (I:=I)).kronSkew f.small
  have u := t.add (a.skew.kron f.two) (a.skew.apartOne.kron Z Y)
    (f.zy.kronR (by rw [one_mul, mul_one]))
  refine Pair.mk (u.add (b.skew.kron f.full)
    ((b.skew.apartOne.kron Z V).add (d.kron Y V))
    ((f.zv.kronR (by rw [one_mul, mul_one])).addL (ab.kronL f.yv)))
    (a.had.kronecker f.had) ?_ ?_
  . rw [kTr, a.sym, f.full.tr]
  . exact ((f.zv.kronR (by rw [one_mul, mul_one])).addL (a.anti.kronL f.yv)).addL
      (b.anti.kronL rfl)

structure Split (a r x y : Nat) where
  m : Masks a r
  left : Finset (Fin r)
  right : Finset (Fin r)
  apart : Disjoint left right
  normL : (left.sum fun i => m.b i * (m.b i)^T) = (x:Int) .* (1 : Sq (Cycle a))
  normR : (right.sum fun i => m.b i * (m.b i)^T) = (y:Int) .* (1 : Sq (Cycle a))

theorem Split.weigh {a r k : Nat} (b : Split a r x y) (hc : c < 2^k) :
    HasPair (16^r*(2*a+1)*(4*2^k)) (c+4*16^r*x+2*16^r*(4*2^k)*y) := by
  cases families r with | intro T t =>
  cases t with | intro f t =>
  cases t with | intro d t =>
  cases t with | intro s =>
  cases dyadic k c hc with | intro R p =>
  cases p with | intro W p =>
  have h1 := Pair.mk (b.m.skew s _ b.normL) (b.m.H_hadamard s) (b.m.H_symm s)
    (b.m.K_anti_H s _)
  have h2 := Pair.mk (b.m.skew s _ b.normR) (b.m.H_hadamard s) (b.m.H_symm s)
    (b.m.K_anti_H s _)
  have pair := h1.assemble h2 (b.m.K_anti s _ _ b.apart) (b.m.K_apart s _ _ b.apart)
    (factors p (Fintype.card_fin _))
  rw [show c+4*16^r*x+2*16^r*(4*2^k)*y = c+2*16^r*x*2+2*16^r*y*(4*2^k) by ring]
  exact pair.exists_fin (by simp [s.size, Cycle])

end OddPart
