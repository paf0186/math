import Teravainen.Partition
import TeraPrimes.Components

/-! The individual products in arXiv:2204.03754v4, (4.12). -/

open Filter Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity

def asArith (f : AF) : Arith := fun n => (f n : Complex)

theorem convolve (f g : AF) :
    asArith (f * g) = convolution (asArith f) (asArith g) := by
  funext n
  simp only [asArith, ArithmeticFunction.mul_apply, TeraPrimes.convolution,
    Nat.sum_divisorsAntidiagonal (fun i j => f i * g j), Complex.ofReal_sum, Complex.ofReal_mul]

theorem fold {m : Nat} (f : Fin m -> AF) :
    asArith (univ.prod f) =
      (List.ofFn (fun i => asArith (f i))).foldr convolution (fun n => if n = 1 then 1 else 0) := by
  induction m with
  | zero =>
    funext n
    simp [asArith, ArithmeticFunction.one_apply, apply_ite]
  | succ m ih =>
    rw [Fin.prod_univ_succ, convolve, ih, List.ofFn_succ, List.foldr_cons]

structure Blocks (X : Real) (m : Nat) where
  count : m <= 20
  a : Fin m -> Atom
  L : Fin m -> Real
  U : Fin m -> Real
  f : Fin m -> AF
  lengths : forall i, 1 <= L i /\ L i < U i /\ U i <= 2 * L i
  mu : forall i, a i = Atom.mu -> L i <= (3 * X) ^ (1/10 : Real)
  log : (univ.filter (fun i => a i = Atom.log)).card <= 1
  value : forall i, asArith (f i) = block (a i) (L i) (U i)

variable {m : Nat} {X R : Real} (b : Blocks X m)

def Blocks.Y := univ.prod b.L
def Blocks.alpha (i : Fin m) := Real.log (b.L i) / Real.log b.Y

theorem Blocks.pos (i : Fin m) : 0 < b.L i := zero_lt_one.trans_le (b.lengths i).1

theorem Blocks.range_prod (S : Finset (Fin m)) (n : Nat) (hn : Ne ((S.prod b.f) n) 0) :
    S.prod b.L <= (n : Real) /\ (n : Real) <= 2 ^ S.card * S.prod b.L := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    have : n = 1 := by
      by_contra h
      simp [h] at hn
    simp [this]
  | @insert i S hi ih =>
    rw [prod_insert hi, ArithmeticFunction.mul_apply] at hn
    cases exists_ne_zero_of_sum_ne_zero hn with | intro p hp =>
    have he := (Nat.mem_divisorsAntidiagonal.mp hp.1).1
    have hh := (mul_ne_zero_iff.mp hp.2)
    have hu : Ne (block (b.a i) (b.L i) (b.U i) p.1) 0 := by
      rw [<- b.value]
      simpa [asArith] using hh.1
    have hl : b.L i < (p.1 : Real) /\ (p.1 : Real) <= b.U i := by
      by_contra hc
      simp [block, hc] at hu
    have h := ih p.2 hh.2
    have hL := b.pos i
    have hs := Finset.prod_pos (s := S) (fun j _ => b.pos j)
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ, <- he, Nat.cast_mul]
    refine And.intro (mul_le_mul hl.1.le h.1 hs.le (by positivity)) ?_
    refine (mul_le_mul (hl.2.trans (b.lengths i).2.2) h.2 (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)

theorem Blocks.size {I : Finset Int} {g : Weight} (hi : Inside X I)
    (hc : agrees I g (asArith (univ.prod b.f))) {n : Int} (hn : n IN I) (hg : Ne (g n) 0)
    (hx : 0 < X) : X / 2^20 <= b.Y /\ b.Y <= 3 * X := by
  rw [hc n hn, asArith] at hg
  have h := b.range_prod univ n.toNat (by exact_mod_cast hg)
  have hm := hi n hn
  have hnn : 0 <= n := by exact_mod_cast hx.le.trans hm.1
  have h' : (n.toNat : Real) = n := by exact_mod_cast Int.toNat_of_nonneg hnn
  rw [h', card_univ, Fintype.card_fin] at h
  refine And.intro ?_ (h.1.trans hm.2)
  change X / 2^20 <= univ.prod b.L
  field_simp
  have hp : 0 <= b.Y := (prod_pos (s := univ) (fun i _ => b.pos i)).le
  have h2 : (2:Real)^m <= 2^20 := by have := b.count; gcongr; norm_num
  have hh := (hm.1.trans h.2).trans (mul_le_mul_of_nonneg_right h2 hp)
  linarith

theorem Blocks.sum (hy : 1 < b.Y) : univ.sum b.alpha = 1 := by
  unfold Blocks.alpha
  rw [<- Finset.sum_div, <- Real.log_prod (fun i _ => (b.pos i).ne')]
  exact div_self (Real.log_pos hy).ne'

theorem Blocks.balanced {I : Finset Int} {g : Weight}
    (hc : agrees I g (asArith (univ.prod b.f))) (hy : 1 < b.Y)
    (hY : X / 2^20 <= b.Y /\ b.Y <= 3*X) (hu : forall i, b.alpha i < 3/8) :
    Balanced X I g := by
  have hm : 1 <= m := by
    by_contra! h
    have := b.sum hy
    have hem : (univ : Finset (Fin m)) = {} := by
      apply Finset.eq_empty_of_forall_notMem
      intro i
      have := i.isLt
      omega
    rw [hem] at this
    simp at this
  cases three (b.sum hy) hu with | intro p hp =>
  refine Exists.intro m (And.intro hm (And.intro b.count
    (Exists.intro b.a (Exists.intro b.L (Exists.intro b.U (Exists.intro p
      (And.intro b.lengths (And.intro b.mu (And.intro b.log (And.intro ?_
      (And.intro hY.1 (And.intro hY.2 hp))))))))))))
  have he : (fun i => block (b.a i) (b.L i) (b.U i)) = fun i => asArith (b.f i) :=
    funext (fun i => (b.value i).symm)
  rw [he, <- fold]
  exact hc

end Teravainen.Identity
