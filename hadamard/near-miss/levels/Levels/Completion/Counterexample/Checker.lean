module

public import Levels.Completion.Pair
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-! Checking short odd witnesses on subcubes of the sign choices. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Counterexample
open Matrix Finset

abbrev I := Fin 16
abbrev Vec := I -> Int
abbrev Mat := Matrix I I Int

structure Cube where
  care : Nat
  bits : Nat
  word : Nat
  residues : Nat

def Cube.w (c : Cube) (i : I) : Int :=
  2 * (((c.word >>> (3*i.val)) % 8 : Nat) : Int) - 7

def Cube.z (c : Cube) (i : I) : Int :=
  (((c.residues >>> (3*i.val)) % 8 : Nat) : Int)

def signed (b : Bool) (z : Int) : Int := if b then -z else z

def numerator (U : Mat) (s : I -> Bool) (v : Vec) (j : I) : Int :=
  univ.sum fun i => U i j * signed (s i) (v i)

def Cube.Check (c : Cube) (V U : Mat) : Prop :=
  And (dotProduct c.w c.w = 56)
    (And (forall i, And (dotProduct (V i) c.w % 7 = c.z i)
                         (c.care.testBit i = false -> c.z i = 0))
         (forall j, numerator U (fun i => c.bits.testBit i) c.z j % 7 = 0))

instance (c : Cube) (V U : Mat) : Decidable (c.Check V U) := by
  unfold Cube.Check
  infer_instance

def Cube.Compatible (c : Cube) (s : I -> Bool) : Prop :=
  forall i : I, c.care.testBit i = true -> s i = c.bits.testBit i

abbrev ShortOdd (V U : Mat) (s : I -> Bool) : Prop :=
  Exists fun w : Vec => And (forall i, w i % 2 = 1)
    (And (dotProduct w w = 56)
         (forall j, Dvd.dvd 7 (numerator U s (fun i => dotProduct (V i) w) j)))

theorem Cube.sound {c : Cube} {V U : Mat} (hc : c.Check V U)
    {s : I -> Bool} (hs : c.Compatible s) : ShortOdd V U s := by
  refine Exists.intro c.w (And.intro (fun i => ?_) (And.intro hc.1 fun j => ?_))
  . unfold Cube.w
    omega
  have hz (i : I) : signed (s i) (c.z i) = signed (c.bits.testBit i) (c.z i) := by
    cases e : c.care.testBit i
    . rw [(hc.2.1 i).2 e]
      cases s i <;> cases c.bits.testBit i <;> simp [signed]
    rw [hs i e]
  have hd (i : I) : Dvd.dvd 7
      (signed (s i) (dotProduct (V i) c.w) - signed (s i) (c.z i)) := by
    have ha := Int.dvd_neg.mpr (Int.dvd_sub_self_of_emod_eq (hc.2.1 i).1)
    rw [neg_sub] at ha
    cases s i
    . simpa [signed] using ha
    unfold signed
    simp only [ite_true]
    rw [show -(dotProduct (V i) c.w) - -(c.z i) =
          -(dotProduct (V i) c.w - c.z i) by ring]
    exact Int.dvd_neg.mpr ha
  apply (Int.dvd_iff_dvd_of_dvd_sub (c := numerator U (fun i => c.bits.testBit i) c.z j) ?_).2
  . exact Int.dvd_iff_emod_eq_zero.mpr (hc.2.2 j)
  unfold numerator
  rw [<- Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => by
    rw [<- mul_sub, <- hz i]
    exact dvd_mul_of_dvd_right (hd i) _

theorem shortOdd_not {V U : Mat} {s : I -> Bool}
    (h : ShortOdd V U (fun i => !(s i))) : ShortOdd V U s := by
  cases h
  rename_i w hw
  refine Exists.intro w (And.intro hw.1 (And.intro hw.2.1 fun j => ?_))
  have eq (j : I) : numerator U (fun i => !(s i)) (fun i => dotProduct (V i) w) j =
      -(numerator U s (fun i => dotProduct (V i) w) j) := by
    unfold numerator
    rw [<- Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hsi : s i <;> simp [signed, hsi, mul_neg]
  have hd := hw.2.2 j
  rw [eq j] at hd
  exact Int.dvd_neg.mp hd

def Cube.fits (c : Cube) (mask : Nat) : Bool :=
  (mask &&& c.care == c.bits) || (mask &&& c.care == c.bits ^^^ c.care)

theorem Cube.fromFits {c : Cube} {V U : Mat} (hc : c.Check V U)
    {mask : Nat} (hm : c.fits mask = true) :
    ShortOdd V U (fun i => mask.testBit i) := by
  rw [Cube.fits, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hm
  rcases hm with hm | hm
  . apply Cube.sound hc
    intro i hi
    have e := congrArg (fun k : Nat => k.testBit i) hm
    simpa [hi] using e
  apply shortOdd_not (Cube.sound hc ?_)
  intro i hi
  have e := congrArg (fun k : Nat => k.testBit i) hm
  simp [hi] at e
  simp [e]

def encode : {n : Nat} -> (Fin n -> Bool) -> Nat
  | 0, _ => 0
  | n+1, s => 2 * encode (fun i : Fin n => s i.succ) + if s 0 then 1 else 0

theorem encode_lt {n : Nat} (s : Fin n -> Bool) : encode s < 2^n := by
  induction n with
  | zero => change 0 < 1; decide
  | succ n ih =>
    have e := ih (fun i : Fin n => s i.succ)
    rw [encode, pow_succ]
    split <;> omega

theorem encode_corr {n : Nat} (s : Fin n -> Bool) (i : Fin n) :
    (encode s).testBit i = s i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    . rw [encode]
      change Nat.testBit (2 * encode (fun k : Fin n => s k.succ) +
        if s 0 then 1 else 0) 0 = s 0
      rw [Nat.testBit_zero]
      cases s 0 <;> simp
    rw [encode]
    change Nat.testBit (2 * encode (fun k : Fin n => s k.succ) +
      if s 0 then 1 else 0) (j.val + 1) = s j.succ
    rw [Nat.testBit_succ]
    have e : (2 * encode (fun k : Fin n => s k.succ) +
        if s 0 then 1 else 0) / 2 = encode (fun k : Fin n => s k.succ) := by
      cases s 0 <;> simp; omega
    rw [e]
    exact ih _ _

def bucketSize : Nat := 128

def coveredBucket (table : Array Cube) (block : Nat) (refs : List Nat) : Bool :=
  let cubes := refs.filterMap fun i => table[i]?
  (List.range bucketSize).all fun lo => cubes.any fun c => c.fits (block*bucketSize + lo)

def covered (table : Array Cube) (start : Nat) : List (List Nat) -> Bool
  | [] => true
  | refs :: tail => coveredBucket table start refs && covered table (start+1) tail

theorem covered_append (table : Array Cube) (a b : List (List Nat)) (start : Nat)
    (ha : covered table start a = true)
    (hb : covered table (start+a.length) b = true) :
    covered table start (a ++ b) = true := by
  induction a generalizing start with
  | nil => exact hb
  | cons refs a ih =>
    rw [covered, Bool.and_eq_true] at ha
    rw [List.cons_append, covered, Bool.and_eq_true]
    exact And.intro ha.1 (ih (start+1) ha.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb))

theorem covered_find {table : Array Cube} {start : Nat} {rows : List (List Nat)}
    (h : covered table start rows = true) {mask : Nat}
    (hl : start*bucketSize <= mask) (hh : mask < (start+rows.length)*bucketSize) :
    Exists fun c => And (Membership.mem table c) (c.fits mask = true) := by
  induction rows generalizing start with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hh
    exact (Nat.not_lt_of_ge hl hh).elim
  | cons refs rest ih =>
    rw [covered, Bool.and_eq_true] at h
    by_cases hb : mask < (start+1)*bucketSize
    . have he : mask = start*bucketSize + (mask-start*bucketSize) := by omega
      have hr : mask-start*bucketSize < bucketSize := by
        rw [Nat.add_mul, Nat.one_mul] at hb
        omega
      have a := List.all_eq_true.mp (show (List.range bucketSize).all _ = true from h.1)
        _ (List.mem_range.mpr hr)
      cases List.any_eq_true.mp a with
      | intro c hc =>
        cases List.mem_filterMap.mp hc.1 with
        | intro j hj =>
          refine Exists.intro c (And.intro (Array.mem_of_getElem? hj.2) ?_)
          rw [he]
          exact hc.2
    apply ih h.2 (Nat.le_of_not_gt hb)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hh

end NearMiss.Levels.Completion.Counterexample
