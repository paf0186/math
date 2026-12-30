import Teravainen.Identity

/-! Dyadic division of the Heath-Brown products,
arXiv:2204.03754v4, Lemma 2.16 and arXiv:2610.03707v2, (6.27). -/

open Finset ArithmeticFunction
noncomputable section
namespace Teravainen.Identity

variable {D L Z N n : Nat}

def dyad (f : AF) (a : Nat) : AF :=
  ZeroHom.mk (fun n => if Nat.clog 2 n = a then f n else 0) (by simp)

theorem dyad_succ (f : AF) (a n : Nat) :
    dyad f (a+1) n = if 2 ^ a < n /\ n <= 2 ^ (a+1) then f n else 0 := by
  have h : Nat.clog 2 n = a+1 <-> 2 ^ a < n /\ n <= 2 ^ (a+1) := by
    rw [<- Nat.lt_clog_iff_pow_lt (by decide), <- Nat.clog_le_iff_le_pow (by decide)]
    omega
  simp [dyad, h]

theorem dyad_zero (f : AF) (n : Nat) : dyad f 0 n = if n = 1 then f n else 0 := by
  by_cases hn : n = 0
  next => simp [hn]
  have h : Nat.clog 2 n = 0 <-> n = 1 := by
    rw [<- Nat.le_zero, Nat.clog_le_iff_le_pow (by decide), pow_zero]
    omega
  simp [dyad, h]

def pieces (D : Nat) (f : AF) : AF := univ.sum fun a : Fin D => dyad f a

def Same (N : Nat) (f g : AF) : Prop := forall n, n <= N -> f n = g n

theorem pieces_same (h : Nat.clog 2 N < D) (f : AF) : Same N (pieces D f) f := by
  intro n hn
  change eval n (univ.sum fun a : Fin D => dyad f a) = _
  rw [map_sum]
  let i : Fin D := Fin.mk (Nat.clog 2 n) ((Nat.clog_mono_right 2 hn).trans_lt h)
  rw [sum_eq_single i]
  next => change dyad f i n = f n; simp [dyad, i]
  next =>
    intro j _ hj
    have he : Ne (Nat.clog 2 n) j.val := fun h' => hj (Fin.ext h'.symm)
    change dyad f j n = 0
    simp [dyad, he]
  next => simp

theorem Same.mul {f g a b : AF} (hf : Same N f g) (ha : Same N a b) :
    Same N (f*a) (g*b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun p hp => ?_
  rw [hf _ ((Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).trans hn),
      ha _ ((Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).trans hn)]

theorem Same.pow {f g : AF} (h : Same N f g) (j : Nat) : Same N (f^j) (g^j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero]; exact fun _ _ => rfl
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul h

abbrev Box (j D : Nat) :=
  Prod (Fin (j+1) -> Fin D) (Prod (Fin j -> Fin D) (Fin D))

abbrev Index (L D : Nat) := Sigma (fun j : Fin L => Box j.val D)

def product {j : Nat} (f : AF) (a : Fin j -> Fin D) : AF :=
  univ.prod fun i => dyad f (a i)

def boxTerm {j : Nat} (Z : Nat) (g : AF) (p : Box j D) : AF :=
  product (mu Z) p.1 * product (zeta : AF) p.2.1 * dyad g p.2.2

theorem product_sum (D j : Nat) (f : AF) :
    (univ.sum fun a : Fin j -> Fin D => product f a) = pieces D f ^ j := by
  unfold product pieces
  rw [<- Fintype.prod_sum (fun _ : Fin j => fun i : Fin D => dyad f i)]
  simp

theorem boxes (j Z : Nat) (g : AF) (h : Nat.clog 2 N < D) (hn : n <= N) :
    term Z j g n = univ.sum fun p : Box j D => boxTerm Z g p n := by
  have hh := (((pieces_same h (mu Z)).pow (j+1)).mul
    ((pieces_same h (zeta : AF)).pow j)).mul (pieces_same h g)
  have b : univ.sum (fun p : Box j D => boxTerm Z g p) =
      pieces D (mu Z) ^ (j+1) * pieces D (zeta : AF) ^ j * pieces D g := by
    rw [<- product_sum, <- product_sum]
    simp only [Box, boxTerm, Fintype.sum_prod_type, <- mul_sum, <- sum_mul, pieces]
  have hv := congrArg (eval n) b
  rw [map_sum] at hv
  exact ((hh n hn).symm).trans hv.symm

theorem dyadic_mangoldt (h : Nat.clog 2 N < D) (hn : n <= N) (hz : n < (Z+1) ^ L) :
    vonMangoldt n = univ.sum fun p : Index L D =>
      (coeff L p.1.val : Real) * boxTerm Z ArithmeticFunction.log p.2 n := by
  rw [mangoldt L Z n hz, Fintype.sum_sigma, <- Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [boxes _ _ _ h hn, mul_sum]

theorem index_card (hD : 1 <= D) :
    Fintype.card (Index L D) <= L * D ^ (2*L) := by
  rw [Fintype.card_sigma]
  calc
    _ <= univ.sum (fun _ : Fin L => D ^ (2*L)) := by
      refine sum_le_sum fun j _ => ?_
      simp only [Box, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [<- mul_assoc, <- pow_add, <- pow_succ]
      exact Nat.pow_le_pow_right hD (by omega)
    _ = _ := by simp

end Teravainen.Identity
