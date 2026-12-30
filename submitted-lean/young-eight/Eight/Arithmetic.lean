import Eight.Packets

/- The finite hypotheses in Young 2612.10047, Theorem 2.1 and Section 8.
The packet cutoff x stands for floor (4 X). -/
namespace Young.Eight

def B (k : Nat) := 2^(k+1)
def g (k : Nat) := 16^(6*B k)
def G (k : Nat) := 64*g k
def D (k : Nat) := 2*g k*G k
def M (k : Nat) := D k*g k

theorem B_dvd_M (k : Nat) : Dvd.dvd (2*2^k) (M k) := by
  have small : k+1 <= 6*B k := by
    have h : k+1 < B k := Nat.lt_two_pow_self
    omega
  rw [mul_comm 2, <- pow_succ]
  apply dvd_trans (Nat.pow_dvd_pow 2 small)
  exact dvd_trans (pow_dvd_pow_of_dvd (by decide : Dvd.dvd 2 16) (6*B k))
    (dvd_mul_left (g k) (D k))

structure Dimensions (x k start n e u Q : Nat) : Prop where
  oddE : Odd e
  oddU : Odd u
  enough : start <= u
  positive : 0 < Q
  multiple : Dvd.dvd (g k) Q
  order : Q*(D k*e) = n+u
  limit : n+u <= x
  prime : Nat.Prime (n-u-1)
  small : 8*g k*(G k)^2 <= u
  large : 8*g k*(G k)^2 <= D k*e-u
  room : 100*(u+1) <= D k*e
  logRoom : (u : Real) * Real.log u ^ 3 <= (D k*e : Nat)

/-- Section 8 with explicit room for the eventual size estimates.
The endpoint z is h*(n/h), where h is the block length H_R. -/
structure Test (x k start C m r n e p h : Nat) : Prop where
  factor : m = r*n
  odd : Odd m
  primeR : r.Prime
  limitR : r <= x
  residue : Dvd.dvd (M k) (r-1)
  primeE : e.Prime
  bigE : 2 < e
  primeP : p.Prime
  lower : h*(n/h) <= p+4*h
  upper : p+3*h < h*(n/h)
  divisor : Dvd.dvd (M k*e) (2*n-1-p)
  block : 0 < h
  far : 5*h+3 <= n
  limit : n+5*h <= x
  enough : start <= 3*h
  minimum : 8*g k*(G k)^2 <= 3*h
  room : 100*(5*h) <= D k*e
  logRoom : ((5*h : Nat) : Real) * Real.log (5*h : Nat) ^ 3 <= (D k*e : Nat)
  fits : (1+5*C)*(B k)^2*(D k*e)^14 * 2^k <= r

variable {x k start C m r n e p h : Nat}

theorem Test.dimensions (T : Test x k start C m r n e p h) :
    Exists fun Q => Dimensions x k start n e (n-1-p) Q := by
  let u := n-1-p
  have nh := Nat.div_add_mod n h
  have low := T.lower
  have high := T.upper
  have rem := Nat.mod_lt n T.block
  have far := T.far
  have pos := T.block
  have pr : 2 < p := by omega
  have bounds : 3*h <= u /\ u <= 5*h-2 := by unfold u; omega
  have on : Odd n := (Nat.odd_mul.mp (show Odd (r*n) by rw [<- T.factor]; exact T.odd)).2
  have op := T.primeP.odd_of_ne_two (by omega)
  have ou : Odd u := by
    rw [Nat.odd_iff] at on op
    rw [Nat.odd_iff]
    unfold u
    omega
  have room := T.room
  have w : 2*n-1-p = n+u := by unfold u; omega
  have dv := T.divisor
  rw [w] at dv
  cases dv with
  | intro j hj =>
    have eq : g k*j*(D k*e) = n+u := by rw [hj]; unfold M; ring
    have qp : 0 < g k*j := Nat.pos_of_mul_pos_right (by rw [eq]; omega)
    refine Exists.intro (g k*j)
      { oddE := T.primeE.odd_of_ne_two (by have := T.bigE; omega)
        oddU := ou
        enough := T.enough.trans bounds.1
        positive := qp
        multiple := dvd_mul_right _ _
        order := eq
        limit := by have := T.limit; omega
        prime := by rw [show n-(n-1-p)-1 = p by omega]; exact T.primeP
        small := T.minimum.trans bounds.1
        large := by have := T.minimum; omega
        room := by omega
        logRoom := ?_ }
    have up : (u : Real) <= (5*h : Nat) := by exact_mod_cast (show u <= 5*h by omega)
    have upos : (1 : Real) <= u := by exact_mod_cast (show 1 <= u by omega)
    have logpos := Real.log_nonneg upos
    apply le_trans _ T.logRoom
    change (u : Real) * Real.log u ^ 3 <= _
    gcongr

end Young.Eight
