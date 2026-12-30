import TeraPrimes.Nil

/-! T Lemma 3.9 and the extraction in (7.21) to (7.24). -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

def times (c : Real) (F : Weight) : Weight := fun n => (c : Complex) * F n

/-- Leng, Sah and Sawhney, arXiv:2402.17994v3, Theorem 1.2, s = k-1.
The test before normalization is K times a unit-bounded test. -/
def LSS (S : NilData) (k : Nat) : Prop :=
  Efficient fun _ R B => forall (N : Nat) (f : Weight), 0 < N ->
    bounded (seg 0 N) f 1 -> 1 / R <= cyclicNorm k N f ->
    exists s, s < k /\ exists G K, Test S k s B G /\ 0 < K /\ K <= B /\
      (N : Real) <= B * Norm.norm (corr (seg 0 N) f (times K G))

theorem corr_shift {X H : Real} (hH : 0 <= H) (f F : Weight) :
    corr (seg 0 ((seg X H).card : Real)) (shift (Int.floor X) f) F =
      corr (seg X H) f (shift (-Int.floor X) F) := by
  refine sum_equiv (Equiv.addLeft (Int.floor X)) (seg_shift hH) ?_
  intro i _
  simp [shift]

theorem norm_corr_times (P : Finset Int) (f F : Weight) {K : Real} (hk : 0 < K) :
    Norm.norm (corr P f (times K F)) = K * Norm.norm (corr P f F) := by
  have h : corr P f (times K F) = (K : Complex) * corr P f F := by
    unfold corr times
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h, _root_.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]

theorem norm_corr_scale (P : Finset Int) (f F : Weight) {c : Real} (hc : 0 < c) :
    Norm.norm (corr P (times c f) F) = c * Norm.norm (corr P f F) := by
  rw [<- norm_corr_times P f F hc]
  congr 1
  exact sum_congr rfl fun n _ => by unfold times; ring

/-- T Lemma 3.9 for positive real endpoints, in the normalized integer
cube convention. The normalization loses at most a factor of B. -/
theorem inverse {S : NilData} {k : Nat} (h : LSS S k) {b : Real} (hb : Small b) :
    exists a, Small a /\ a < b /\ large X, forall H : Real, 0 <= H ->
      (seg X H).Nonempty -> forall f, bounded (seg X H) f 1 ->
      1 / scale X a <= normI k X H f ->
      exists s, s < k /\ exists F, Test S k s (scale X b) F /\
        Big (seg X H) (seg X H) f F (scale X b) := by
  cases Efficient.use h hb.half with | intro a ha =>
  have hlt : b/2 < b := by linarith [hb.1]
  refine Exists.intro a (And.intro ha.1 (And.intro (ha.2.1.trans hlt) ?_))
  filter_upwards [ha.2.2, scale_pow hlt 2, log_large 1] with X hi hsq hx
  intro H hH hn f hf hu
  let N := (seg X H).card
  let x := Int.floor X
  have bound : bounded (seg 0 N) (shift x f) 1 :=
    fun m hm => hf _ ((seg_shift hH m).mp hm)
  have hu' : 1 / scale X a <= cyclicNorm k N (shift x f) := by
    rwa [cyclicNorm_eq, norm_shift hH]
  cases hi N (shift x f) (card_pos.mpr hn) bound hu' with | intro s hs =>
  cases hs.2 with | intro G hG =>
  cases hG with | intro K hK =>
  refine Exists.intro s (And.intro hs.1 (Exists.intro (shift (-x) G)
    (And.intro ((hK.1.translate _).mono (scale_mono hx hlt.le)) ?_)))
  have hj := hK.2.2.2
  rw [norm_corr_times _ _ _ hK.2.1, corr_shift hH, <- mul_assoc] at hj
  exact le_trans hj (mul_le_mul_of_nonneg_right (le_trans
    (mul_le_mul_of_nonneg_left hK.2.2.1 (scale_pos _ _).le)
    (by rw [<- sq]; exact hsq)) (norm_nonneg _))

theorem detect_of_large_norm {S : NilData} {k : Nat} (h : LSS S k)
    {b : Real} (hb : Small b) :
    exists c, 0 < c /\ large X, forall H : Real, 0 < H -> (seg X H).Nonempty ->
    Inside X (seg X H) -> 1 / scale X c < normI k X H (errorWeight X) ->
    exists s, s < k /\ Detect S k s (seg X H) X (scale X b) := by
  cases inverse h hb with | intro a ha =>
  let c := a / 2
  have hc : 0 < c := ha.1.half.1
  have hca : c < a := by unfold c; linarith [ha.1.1]
  refine Exists.intro c (And.intro hc ?_)
  filter_upwards [ha.2.2, scale_pow hca 2, pointwise hc, scale_large hc 1,
    eventually_ge_atTop 0] with X hi hs hp hlarge hx
  intro H hH hn hin hu
  let u := 1 / scale X c
  have hu0 : 0 < u := one_div_pos.mpr (scale_pos _ _)
  have hu1 : u <= 1 := one_div_le_one_div_of_le (by norm_num) hlarge |>.trans (by norm_num)
  let f := times u (errorWeight X)
  have hf : bounded (seg X H) f 1 := by
    intro n hy
    rw [show f n = (u : Complex) * errorWeight X n from rfl, _root_.norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    have := hp _ hin n hy
    refine (mul_le_mul_of_nonneg_left this hu0.le).trans ?_
    unfold u
    have := scale_pos X c
    field_simp
    exact le_rfl
  have he : f = complexify (fun n => u * delta (cutoff X) n) := by
    funext n
    simp [f, times, errorWeight, complexify]
  have hu' : 1 / scale X a <= normI k X H f := by
    rw [he, TeraPrimes.norm_mul hu0]
    have low : 1 / scale X a <= u * u := by
      unfold u
      rw [<- sq, div_pow, one_pow]
      exact one_div_le_one_div_of_le (pow_pos (scale_pos _ _) _) hs
    exact low.trans (mul_le_mul_of_nonneg_left hu.le hu0.le)
  cases hi H hH.le hn f hf hu' with | intro s hS =>
  cases hS.2 with | intro F hF =>
  refine Exists.intro s (And.intro hS.1 (Exists.intro (seg X H)
    (Exists.intro 1 (And.intro (full_progression hx hn) (Exists.intro F (And.intro hF.1 ?_))))))
  have hb' := hF.2
  unfold Big f at hb'
  rw [norm_corr_scale _ _ _ hu0] at hb'
  exact le_trans hb' (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) hu1) (scale_pos _ _).le)

theorem cutoff_of_quiet {S : NilData} {k : Nat} {e : Real} (hk : 2 <= k)
    (he : 0 < e) (he' : e < 3/16) (h : LSS S k) (u : Uniform S k (k-1) (e/2)) :
    exists c : Real, 0 < c /\ exists C : Real, 0 < C /\ exists X0 : Real, 3 <= X0 /\
    forall X H : Real, X0 <= X -> X ^ (5 / 8 + e) <= H -> H <= X ^ (1 - e) ->
      normI k X H (complexify (delta (cutoff X))) <= C * exp (-(log X ^ c)) := by
  cases u with | intro b hb =>
  cases detect_of_large_norm h hb.1 with | intro c hc =>
  have ev := (rounding he he').and (hb.2.and (hc.2.and (eventually_ge_atTop 3)))
  cases eventually_atTop.mp ev with | intro U hU =>
  refine Exists.intro c (And.intro hc.1 (Exists.intro 1 (And.intro zero_lt_one
    (Exists.intro U (And.intro (hU U le_rfl).2.2.2 ?_)))))
  intro X H hx hmin hmax
  have hX := hU X hx
  have hw := hX.1 H hmin hmax
  have hn : (seg X H).Nonempty := card_pos.mp (by
    exact_mod_cast hw.2.pos (by linarith [hX.2.2.2]))
  rw [one_mul, Real.exp_neg, <- one_div]
  by_contra! hu
  cases hX.2.2.1 H hw.1 hn hw.2.inside hu with | intro s hs =>
  exact hX.2.1 _ hw.2 s (by omega) hs.2

end TeraPrimes
