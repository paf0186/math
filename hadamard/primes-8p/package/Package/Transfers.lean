import Package.Transfers.Determinant
import Package.Transfers.Scale

/-! Prime orders from the quaternary matrix at the odd part of the
predecessor. The valuation is the exponent in `p - 1 = 2^j * m`, with
`m` odd. -/

namespace Young.SignedOrders
open Eight.Rows.Signed Primes8p

set_option autoImplicit false

theorem quaternaryPredecessor {p m j : Nat} (hj : 2 <= j) (eq : p-1 = 2^j*m)
    (h : Quaternary (4*m)) : Quaternary (p-1) := by
  have pow : 2^j = 2^(j-2)*4 := by
    calc
      2^j = 2^((j-2)+2) := congrArg (fun n : Nat => 2^n) (by omega)
      _ = _ := by rw [pow_add]; rfl
  rw [eq, pow, mul_assoc]
  exact quaternaryMul (quaternaryOfReal (sylvester (j-2))) h

theorem predecessorRow {p m j : Nat} (hp : p.Prime) (ho : Odd p)
    (hj : 2 <= j) (eq : p-1 = 2^j*m) (h : Quaternary (4*m)) :
    And (Quaternary (p-1)) (And (Tiled (p-1)) (Row (4*p))) := by
  have hq := quaternaryPredecessor hj eq h
  refine And.intro hq (And.intro (tiledOfQuaternary hq) (rowOfQuaternary ?_))
  simpa using scaleTransfer hp ho (s := 1) (Or.inl rfl) (by simpa using hq)

theorem row16 {p m j : Nat} (hp : p.Prime) (ho : Odd p) (hj : 1 <= j)
    (eq : p-1 = 2^j*m) (h : Quaternary (4*m)) : Row (16*p) := by
  apply rowOfQuaternary
  by_cases he : j = 1
  . subst j
    have hs : Quaternary (2*(p-1)) := by rwa [eq, show (2 : Nat)^1 = 2 by decide, <- mul_assoc]
    simpa using scaleTransfer hp ho (s := 2) (Or.inr rfl) hs
  . have qr := (predecessorRow hp ho (by omega) eq h).2.2.1
    rw [show 16*p = 2^2*(4*p) by ring]
    exact quaternaryMul (quaternaryOfReal (sylvester 2)) qr

theorem row2 {p m j : Nat} (hp : p.Prime) (hj : 3 <= j)
    (eq : p-1 = 2^j*m) (h : Quaternary (4*m)) : Row (2*p) := by
  have e : p-1 = 2*(2^(j-3)*(4*m)) := by
    rw [eq]
    conv_lhs => rw [show j = (j-3)+3 by omega, pow_add]
    ring
  have res : p % 4 = 1 := by
    have pr := hp.two_le
    have h4 : p-1 = 4*(2*(2^(j-3)*m)) := e.trans (by ring)
    omega
  have half : (p-1)/2 = 2^(j-3)*(4*m) := by omega
  exact rowOfQuaternary (determinantTransfer hp res (by
    rw [half]
    exact quaternaryMul (quaternaryOfReal (sylvester (j-3))) h))

theorem tableOfOddPart {p m j : Nat} (hp : p.Prime) (ho : Odd p) (hj : 1 <= j)
    (eq : p-1 = 2^j*m) (h : Quaternary (4*m)) : Table p j := by
  have all := row16 hp ho hj eq h
  have common : H (32*p) := by
    rw [show 32*p = 2*(16*p) by ring]
    exact all.2.2
  refine And.intro common (And.intro (fun _ => all) (And.intro ?_
    (And.intro ?_ (fun hj => row2 hp hj eq h))))
  . intro hj
    have pred := predecessorRow hp ho hj eq h
    refine And.intro pred.1 (And.intro pred.2.1 ?_)
    rw [show 8*p = 2*(4*p) by ring]
    exact pred.2.2.2.2
  . intro he
    exact (predecessorRow hp ho (by omega) eq h).2.2

end Young.SignedOrders
