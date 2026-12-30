import TeraPrimes.Twist
import TeraPrimes.Partition

/-! Partial summation over progressions, T (6.37) to (6.42). -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

def after (q : Nat) (m n : Int) : Prop := m <= n /\ n.toNat % q = m.toNat % q

instance (q : Nat) (m n : Int) : Decidable (after q m n) := by
  unfold after
  infer_instance

/-- The coefficients are the first value on each residue class
followed by successive differences on that class. -/
def VariationOn (I : Finset Int) (F G : Weight) (B : Real) : Prop :=
  exists q : Nat, 0 < q /\ (q : Real) <= B /\ exists c : Weight,
    I.sum (fun m => Norm.norm (c m)) <= B /\
    forall n, n IN I -> F n = (I.filter (fun m => after q m n)).sum c * G n

theorem suffix_progression {I P : Finset Int} {r q : Nat} (hp : Progression I P r)
    (hq : 0 < q) (m : Int) (h : (P.filter (after q m)).Nonempty) :
    Progression I (P.filter (after q m)) (Nat.lcm r q) := by
  let b := fun n : Int => if m <= n then (1 : Nat) else 0
  have hm : Monotone b := by
    intro i j hij
    unfold b
    split_ifs <;> omega
  have eq : P.filter (after q m) =
      piece P (fun n => (b n, n.toNat % q)) (1, m.toNat % q) := by
    ext n
    simp [piece, b, after]
  rw [eq] at h
  rw [eq]
  exact piece_progression hp hq b hm _ h

theorem partial_summation {I P : Finset Int} {F G f : Weight} {B R : Real} {r : Nat}
    (h : VariationOn I F G B) (hp : Progression I P r)
    (hb : 0 < B) (hr : 0 < R) (hc : Big I P f F R) :
    exists Q t, Progression I Q t /\ Big I Q f G (2 * R * B) := by
  cases h with | intro q h =>
  cases h.2.2 with | intro c h' =>
  let Q := fun m => P.filter (after q m)
  have he : corr P f F = I.sum (fun m => c m * corr (Q m) f G) := by
    unfold corr Q
    simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm (s := I)]
    refine sum_congr rfl fun n hn => ?_
    rw [h'.2 n (hp.subset _ hn), sum_filter, sum_mul, mul_sum]
    exact sum_congr rfl fun m _ => by split <;> ring
  have hs : P SUB I := fun {_} h => hp.subset _ h
  have hn : 0 < (I.card : Real) := by
    exact_mod_cast (card_pos.mpr hp.2.1).trans_le (card_le_card hs)
  by_contra! hbad
  have hlow (m : Int) : Norm.norm (corr (Q m) f G) <= (I.card : Real) / (2 * R * B) := by
    cases (Q m).eq_empty_or_nonempty with
    | inl h0 => rw [h0, corr, sum_empty, norm_zero]; positivity
    | inr h1 =>
      have he := hbad (Q m) _ (suffix_progression hp h.1 m h1)
      unfold Big at he
      field_simp
      linarith
  have hmain : Norm.norm (corr P f F) <= B * ((I.card : Real) / (2 * R * B)) := by
    rw [he]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h'.1
      (by positivity : 0 <= (I.card : Real) / (2 * R * B))))
    rw [sum_mul]
    refine sum_le_sum fun m _ => ?_
    rw [_root_.norm_mul]
    exact mul_le_mul_of_nonneg_left (hlow m) (norm_nonneg _)
  have ht := le_trans hc (mul_le_mul_of_nonneg_left hmain hr.le)
  field_simp at ht
  linarith

theorem phase_dist (x y : Real) :
    Norm.norm (Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)) <= |x-y| := by
  rw [show Complex.exp ((x : Complex) * Complex.I) - Complex.exp (y * Complex.I) =
    (Complex.exp (Complex.I * (x-y : Real)) - 1) * Complex.exp (y * Complex.I) by
      rw [sub_mul, <- Complex.exp_add, Complex.ofReal_sub, one_mul]
      congr 2
      ring, _root_.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:Real)<2)]
  linarith [Real.abs_sin_le_abs (x := (x-y)/2), abs_div (x-y) 2,
    show |(2 : Real)| = 2 by norm_num]

theorem twist_change {X : Real} (T : Real) (n : Int) (hx : 0 < X)
    (hn : X <= ((n-1).toNat : Real)) :
    Norm.norm (twist T n - twist T (n-1)) <= |T| / X := by
  let u : Real := (n-1).toNat
  have hu : 0 < u := lt_of_lt_of_le hx hn
  have hp : 0 < (n-1).toNat := by unfold u at hu; exact_mod_cast hu
  have hn' : (n.toNat : Real) = u + 1 := by unfold u; exact_mod_cast (by omega :
    n.toNat = (n-1).toNat + 1)
  refine (phase_dist _ _).trans ?_
  rw [<- mul_sub, abs_mul, hn', abs_of_nonneg (sub_nonneg.mpr
    (log_le_log hu (by linarith : u <= u+1))), div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  change log (u + 1) - log u <= 1 / X
  rw [<- log_div (by linarith) hu.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  have : X <= u := hn
  field_simp
  linarith

theorem telescope (g : Weight) (a b : Int) (hab : a <= b) :
    (Ioc a b).sum (fun n => g n - g (n-1)) = g b - g a := by
  have h : b = a + ((b-a).toNat : Int) := by omega
  rw [h]
  generalize (b-a).toNat = j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, <- add_assoc, <- insert_Ioc_right_eq_Ioc_add_one (by omega :
      a <= a + (j : Int)), sum_insert (by simp), ih]
    simp

theorem twist_variation {X e : Real} {I : Finset Int} (hi : Window e X I) (hx : 0 < X)
    (T : Real) : VariationOn I (twist T) (fun _ => 1) (1 + |T| * I.card / X) := by
  cases hi.shape with | intro y hy =>
  cases hy with | intro z hz =>
  subst I
  let g := fun n : Int => if (y : Int) < n then twist T n else 0
  refine Exists.intro 1 (And.intro (by decide) (And.intro (by simp; positivity)
    (Exists.intro (fun n => g n - g (n-1)) (And.intro ?_ ?_))))
  next =>
    calc
      _ <= (interval y z).sum (fun n => (if n = (y : Int)+1 then (1 : Real) else 0) + |T| / X) := by
        refine sum_le_sum fun n hn => ?_
        have hm := mem_Ioc.mp hn
        by_cases hn1 : n = (y : Int)+1
        next =>
          simp only [g, ite_eq_left hm.1, ite_eq_right (show Not ((y : Int) < n-1) by omega),
            sub_zero, ite_eq_left hn1]
          exact (unit_twist T n).trans (le_add_of_nonneg_right (by positivity))
        next =>
          simp only [g, ite_eq_left hm.1, ite_eq_left (show (y : Int) < n-1 by omega),
            ite_eq_right hn1, zero_add]
          apply twist_change T n hx
          have hn' : n-1 IN interval y z := mem_Ioc.mpr (by omega)
          have ht : ((n-1).toNat : Real) = ((n-1 : Int) : Real) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega : 0 <= n-1)
          rw [ht]
          exact (hi.inside _ hn').1
      _ <= _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
        split <;> linarith [show ((interval y z).card : Real) * (|T|/X) =
          |T| * (interval y z).card / X by ring]
  next =>
    intro n hn
    have hh := mem_Ioc.mp hn
    have eq : (interval y z).filter (fun m => after 1 m n) = Ioc (y : Int) n := by
      ext m
      simp only [after, interval, mem_filter, mem_Ioc, Nat.mod_one, and_true]
      omega
    rw [eq, telescope g _ _ hh.1.le]
    simp [g, hh.1]

end TeraPrimes
