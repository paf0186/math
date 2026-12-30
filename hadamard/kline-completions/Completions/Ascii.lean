import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Filter.Basic

open Lean

namespace Completions.Ascii

/-! ASCII notation for standard Lean operators used in these proofs. -/

scoped infix:50 " <> " => Ne
scoped infix:50 " divides " => Dvd.dvd
scoped notation:50 a:50 " mem " b:50 => Membership.mem b a
scoped infixr:25 " equiv " => Equiv
scoped infixr:25 " embeds " => Function.Embedding
scoped infixr:35 " >< " => Prod
scoped infixr:73 " *s " => HSMul.hSMul
scoped infixr:90 " comp " => Function.comp
scoped notation:50 a:50 " =eventually[" F "] " b:50 => Filter.EventuallyEq F a b

/-- Use the usual anonymous constructor with an ASCII delimiter. -/
scoped syntax:max "ctor[" term,* "]" : term
macro_rules
  | `(ctor[$fields,*]) =>
    return (mkNode ``Lean.Parser.Term.anonymousCtor
      #[mkAtom (String.singleton (Char.ofNat 0x27e8)), mkNullNode fields.elemsAndSeps,
        mkAtom (String.singleton (Char.ofNat 0x27e9))]).raw

/-- Refer to a standard Mathlib name ending with a subscript zero. -/
scoped macro "subscriptZero[" lemmaName:ident "]" : term =>
  return mkIdentFrom lemmaName
    (lemmaName.getId.appendAfter (String.singleton (Char.ofNat 0x2080)))

end Completions.Ascii
