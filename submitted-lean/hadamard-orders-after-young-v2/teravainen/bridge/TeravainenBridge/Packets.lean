import TeravainenBridge.Factors
import TeravainenBridge.Grouping

/-! From the moment estimates to all components of (6.27)
in arXiv:2610.03707v2. -/

open Filter Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity

theorem packet {X : Real} (hx : 1 < X) (p : Indices X)
    (h : Ne (boxTerm (root X) ArithmeticFunction.log p.2) 0) :
    exists m, exists b : Blocks X m, univ.prod b.f = boxTerm (root X) ArithmeticFunction.log p.2 := by
  let j := p.1.val
  let D := Sum (Fin (j+1)) (Sum (Fin j) Unit)
  let a : D -> Atom := Sum.elim (fun _ => Atom.mu)
    (Sum.elim (fun _ => Atom.one) (fun _ => Atom.log))
  let t : D -> Nat := Sum.elim (fun i => (p.2.1 i).val)
    (Sum.elim (fun i => (p.2.2.1 i).val) (fun _ => p.2.2.2.val))
  have hd : Fintype.card D <= 20 := by
    simp only [D, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have : j < 10 := p.1.isLt
    omega
  have hl : forall i k, a i = Atom.log -> a k = Atom.log -> i = k := by
    intro i k
    rcases i with i | i | i <;> rcases k with k | k | k <;> simp [a]
  have he : (univ.prod fun i => dyad (source (root X) (a i)) (t i)) =
      boxTerm (root X) ArithmeticFunction.log p.2 := by
    simp [D, j, Fintype.prod_sum_type, a, t, boxTerm, product, source, mul_assoc]
  rw [<- he] at h
  rw [<- he]
  exact raw_blocks a t hd hl hx h

theorem zero_component {I : Finset Int} {g : Weight} {X R : Real}
    (hr : 1 <= R) (hz : forall n, n IN I -> g n = 0) : Component X I R g := by
  have hr' : 0 <= R := by linarith
  refine Or.inl (Exists.intro 0 (Exists.intro 0 (And.intro ?_ (And.intro ?_
    (And.intro ?_ (Exists.intro 1 (And.intro le_rfl (And.intro (by simpa using hr) ?_))))))))
  next => intro n hn; simp [hz n hn, TeraPrimes.convolution]
  next => intro d _ h; simp at h
  next => intro Y; simpa using mul_nonneg hr' (Nat.cast_nonneg Y)
  next => exact Exists.intro 0 (by simp [hr'])

/-- Divisor moment corollary of Matomaki, Shao, Tao and Teravainen,
arXiv:2204.03754v4, Lemma 2.17 at q = 1, as used in Teravainen,
arXiv:2610.03707v2, proof of Lemma 6.6, p. 37. -/
def ProductMoments (e : Real) : Prop :=
  exists C : Nat, large X, forall R, Real.log X ^ C <= R ->
    forall I, Window e X I -> forall m, forall b : Blocks X m,
    X / 2^20 <= b.Y -> b.Y <= 3*X -> b.Moments I R

end Teravainen.Identity
