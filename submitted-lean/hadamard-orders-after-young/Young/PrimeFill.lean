import Young.PrimeLarge
import Young.PrimeSmall
import Young.PatternFinish
import Young.PatternOps

namespace Young
open Aux

def fillArrange (a s : ℕ) : (Label (Fin a) × Fin s × Fin s) × Bool ≃
    (((Fin a ⊕ Bool) ⊕ (Fin a ⊕ Bool)) × Fin s × Fin s) ⊕
      ((Fin a ⊕ Fin a) × Fin s × Fin s) :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((arrange true).prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _))))

theorem fillFromPatterns {a s : ℕ} (hs : 0 < s) (hw : H s)
    (large : Pattern (s*(a+1)) (primeLargeSeen (a := a) (s := s)))
    (small : Pattern (s*(a+1)) (primeSmallSeen (a := a) (s := s))) :
    H (4*s^2*(a+1)) := by
  have pt := (large.directSum small).reindex (fillArrange a s) (g := fun i =>
    Sum.elim primeLargeSeen primeSmallSeen (fillArrange a s i)) (fun _ _ => Iff.rfl)
  have r : R (2*(s*(a+1))) (2*s) := by
    apply Pattern.finish (by positivity) _ _ pt
    · rintro ⟨((i|i)|b),x,y⟩ ⟨((j|j)|c),z⟩
      all_goals try cases b
      all_goals try cases c
      all_goals simp [fillArrange,arrange,primeLargeSeen,primeSmallSeen]
    · simp [Label]; ring
    · simp; ring
  rw [show 4*s^2*(a+1) = 2*(s*(a+1))*(2*s) by ring]
  exact r.fill (H.two.mul hw)

theorem primeFill {p s : ℕ} (hp : p.Prime) (ho : Odd p) (hs : 0 < s)
    (hw : H s) (hh : H (s*(p-1))) : H (4*s^2*p) := by
  have p2 := hp.two_le
  have eq : p-1+1 = p := by omega
  have ha : 0 < p-1 := by omega
  have result := fillFromPatterns hs hw (primeLargePattern ha hs (by rwa [eq]) (by rwa [eq]) hw)
    (primeSmallPattern ha hs hh hw)
  rwa [eq] at result

theorem prime4096 {p : ℕ} (hp : p.Prime) (ho : Odd p) (hh : H (32*(p-1))) :
    H (4096*p) := primeFill hp ho (by decide : 0 < 32) (sylvester 5) hh

theorem prime4096_of_odd_part {p m j : ℕ} (hp : p.Prime) (ho : Odd p)
    (eq : p-1 = 2^(j+1)*m) (hm : H (64*m)) : H (4096*p) := by
  apply prime4096 hp ho
  rw [eq,pow_succ,show 32*(2^j*2*m) = 2^j*(64*m) by ring]
  exact (sylvester j).mul hm

end Young
