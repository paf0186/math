import Young.GolayStep

open ButsonTowers.ShortIntervalBound
namespace Young.Explicit.Golay

theorem realize {i d g n P Q : ℕ} {y r : ℝ} (gp : 1 ≤ g) (_pp : 0 < P)
    (low : ratio i g ≤ y) (high : y < ratio i g + (1+ratio i g)*r)
    (eq : (n:ℝ) = (1+2^d*y)*P) (small : (2:ℝ)^d*y < 1)
    (move : 2^(i-d)*Q = (2^(i-d)+g)*P) :
    ∃ y' : ℝ, 0 ≤ y' ∧ y' < r ∧ (2:ℝ)^d*y' < 1 ∧ (n:ℝ) = (1+2^d*y')*Q := by
  let v := ratio i g
  let D : ℝ := 2^d
  have dp : 1 ≤ D := one_le_pow₀ (by norm_num)
  have vp : 0 < v := by unfold v ratio; positivity
  have qp : (Q:ℝ) = (1+D*v)*P := by
    rw [show D*v = ratio (i-d) g from (scale_move gp small low).2]
    have h : (2:ℝ)^(i-d)*Q = (2^(i-d)+(g:ℝ))*P := by exact_mod_cast move
    unfold ratio
    field_simp
    linarith
  have rp : 0 < r := by
    have pos : 0 < (1+v)*r := by unfold v; linarith
    exact pos_of_mul_pos_right pos (by positivity)
  have den : 0 < 1+D*v := by positivity
  change v ≤ y at low
  change y < v+(1+v)*r at high
  change D*y < 1 at small
  refine ⟨(y-v)/(1+D*v),div_nonneg (sub_nonneg.mpr low) den.le,?_,?_,?_⟩
  · rw [div_lt_iff₀ den]
    nlinarith [mul_le_mul_of_nonneg_right dp (by positivity : 0 ≤ v*r)]
  · change D*((y-v)/(1+D*v)) < 1
    rw [← mul_div_assoc,div_lt_iff₀ den]
    nlinarith
  · rw [qp,eq]
    change (1+D*y)*(P:ℝ) = (1+D*((y-v)/(1+D*v)))*((1+D*v)*P)
    field_simp
    ring

theorem follow_cover {B L d n : ℕ} (lengths : Lengths) (cover : Cover B L)
    (dl : d ≤ L) (bl : 2 ≤ B) (lo : 2^(B+(L-d)-1) ≤ n) (hi : n < 2^(B+(L-d))) :
    ∃ z : ℕ, PacketAt 3 z ∧ 2*z ≤ n ∧ 2^(L-d)*n < (2^(L-d)+1)*(2*z) := by
  obtain ⟨c,c0,_,row⟩ := cover
  have go (fuel m : ℕ) (hm : m ≤ 4*L) (rem : 4*L-m ≤ fuel) (R P : ℕ) (budget : c m ≤ R+d)
      (good : Greedy.Good R P) (pp : 0 < P) (y : ℝ) (yp : 0 ≤ y) (yr : y < radius m)
      (small : (2:ℝ)^d*y < 1) (eq : (n:ℝ) = (1+2^d*y)*P) :
      ∃ z : ℕ, PacketAt 3 z ∧ 2*z ≤ n ∧ 2^(L-d)*n < (2^(L-d)+1)*(2*z) := by
    induction fuel using Nat.strong_induction_on generalizing m R P y with
    | ind fuel ih =>
      rcases lt_or_eq_of_le hm with lt|rfl
      · obtain ⟨dec,steps⟩ := row m lt
        rcases steps y yp yr with skip|⟨i,a,b,j,mj,jl,cost,le,up⟩
        · exact ih (4*L-(m+1)) (by omega) (m+1) (by omega) le_rfl R P
            (by omega) good pp y yp skip small eq
        · have gp : 1 ≤ 10^a*26^b := by exact Nat.succ_le_of_lt (by positivity)
          have di := (scale_move gp small le).1
          let R' := R-(i-d+1)
          have hR : R = R'+(i-d)+1 := by unfold R'; omega
          rw [hR] at good
          obtain ⟨Q,move,next⟩ := advance (R := R') (i := i-d) (by omega) (lengths a b) good
          obtain ⟨y',yp',yr',small',eq'⟩ := realize gp pp le up eq small move
          have qp : 0 < Q := Nat.pos_of_mul_pos_left (by
            rw [move]; positivity : 0 < 2^(i-d)*Q)
          exact ih (4*L-j) (by omega) j jl le_rfl R' Q (by omega) next qp y' yp' yr' small' eq'
      · obtain ⟨z,hz,pz⟩ := finish_good good
        have pn : (P:ℝ) ≤ n := by rw [eq]; nlinarith [show 0 ≤ (2:ℝ)^d*y*P by positivity]
        have endY : y < 1/(2:ℝ)^L := by
          have hr : radius (4*L) = 1/(2:ℝ)^L := by
            simp [radius,mul_comm 4 L]
            field_simp
          exact yr.trans_eq hr
        have lt : (2:ℝ)^(L-d)*n < (2^(L-d)+1)*(P:ℝ) := by
          rw [eq]
          have e : (2:ℝ)^(L-d)*2^d = 2^L := by rw [← pow_add,Nat.sub_add_cancel dl]
          rw [lt_div_iff₀ (by positivity),mul_comm,← e] at endY
          nlinarith only [mul_lt_mul_of_pos_right endY (by positivity : (0:ℝ) < P)]
        rw [hz] at pn lt
        exact ⟨z,pz,by exact_mod_cast pn,by exact_mod_cast lt⟩
  let k := B+(L-d)-1
  have kp : 1 ≤ k := by unfold k; omega
  let P : ℕ := 2^k
  let y := ((n:ℝ)-P)/(2^d*P)
  have pp : 0 < P := by unfold P; positivity
  have le : (P:ℝ) ≤ n := by exact_mod_cast lo
  have nh : (n:ℝ) < 2*P := by
    rw [show B+(L-d) = k+1 by unfold k; omega,pow_succ'] at hi
    exact_mod_cast hi
  have yp : 0 ≤ y := div_nonneg (sub_nonneg.mpr le) (by positivity)
  have small : (2:ℝ)^d*y < 1 := by unfold y; field_simp; linarith
  refine go (4*L) 0 (by omega) (by omega) k P (by unfold k; omega) (Or.inl ⟨k,rfl,le_rfl,kp⟩)
    pp y yp ?_ small ?_
  · norm_num [radius]
    exact (le_mul_of_one_le_left yp (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_lt small
  · unfold y
    field_simp
    ring

def Packets (B w : ℕ) := ∀ n : ℕ, 0 < n → n < 2^B → PacketAt w n

theorem cover_range {B L w : ℕ} (lengths : Lengths) (cover : Cover B L)
    (bl : 2 ≤ B) (prev : Packets B w) : Packets (B+L) (w+4) := by
  intro n hn hi
  by_cases sm : n < 2^B
  · exact packetAt_widen (by omega) (prev n hn sm)
  have bits := (Nat.log2_lt hn.ne').mpr hi
  have big := (Nat.le_log2 hn.ne').mpr (le_of_not_gt sm)
  let d := B+L-(n.log2+1)
  have dl : d ≤ L := by unfold d; omega
  have e : B+(L-d) = n.log2+1 := by unfold d; omega
  have lo : 2^(B+(L-d)-1) ≤ n := (Nat.le_log2 hn.ne').mp (by omega)
  have nh : n < 2^(B+(L-d)) := (Nat.log2_lt hn.ne').mp (by omega)
  obtain ⟨z,pz,zn,err⟩ := follow_cover lengths cover dl bl lo nh
  obtain ⟨t,rfl⟩ : ∃ t, n = 2*z+t := ⟨n-2*z,by omega⟩
  rcases Nat.eq_zero_or_pos t with rfl|tp
  · exact packetAt_widen (w := 3) (by omega) (by simpa using Greedy.packetAt_double pz)
  have less : 2^(L-d)*t < 2*z := by nlinarith
  rw [pow_add,mul_comm (2^B)] at nh
  have th : t < 2^B := Nat.lt_of_mul_lt_mul_left (less.trans_le (by omega : 2*z ≤ 2^(L-d)*2^B))
  exact packetAt_widen (by omega) (packetAt_insert pz (prev t tp th))

end Young.Explicit.Golay
