import Young.Widths

namespace Young.Primes8p

/-- Kline, Zenodo 24597897 v0.1.0, Definition 3. Both pairings are fixed.
    The parameter counts pairs, so the order is twice k. -/
def Tiled (k : Nat) : Prop :=
  Exists fun A : Matrix (Prod (Fin k) Bool) (Prod (Fin k) Bool) Real =>
    And A.IsHadamard (forall i j,
      A (i,false) (j,false) * A (i,false) (j,true) *
      A (i,true) (j,false) * A (i,true) (j,true) = -1)

end Young.Primes8p
