import Mathlib.Data.Matrix.Mul

open Lean

namespace TensorRepair.Ascii

/-! ASCII input for the standard operators used in the tensor repair proofs. -/

scoped notation:50 a:50 " mem " b:50 => Membership.mem b a
scoped infix:50 " <> " => Ne
scoped infixr:35 " >< " => Prod
scoped infixr:73 " #* " => HSMul.hSMul
scoped infixr:73 " *v " => Matrix.mulVec
scoped postfix:max "^T" => Matrix.transpose

scoped syntax "sum " ident ", " term:67 : term
scoped syntax "sum " ident " : " term ", " term:67 : term
scoped syntax "sum " ident " in " term ", " term:67 : term
macro_rules
  | `(sum $i:ident, $f) => `(Finset.sum Finset.univ (fun $i => $f))
  | `(sum $i:ident : $t, $f) => `(Finset.sum (Finset.univ : Finset $t) (fun $i => $f))
  | `(sum $i:ident in $s, $f) => `(Finset.sum $s (fun $i => $f))

/-- Use the usual anonymous constructor with an ASCII delimiter. -/
scoped syntax:max "ctor[" term,* "]" : term
macro_rules
  | `(ctor[$fields,*]) =>
    return (mkNode ``Lean.Parser.Term.anonymousCtor
      #[mkAtom (String.singleton (Char.ofNat 0x27e8)), mkNullNode fields.elemsAndSeps,
        mkAtom (String.singleton (Char.ofNat 0x27e9))]).raw

end TensorRepair.Ascii
