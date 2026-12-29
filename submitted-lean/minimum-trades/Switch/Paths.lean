module

public import Switch.Relabel

/-! Rectangular paths and an invariant of signed permutations. -/
@[expose] public section
open Matrix Finset
namespace Switch.Twenty
variable {n : Nat} {A B D : Mat n}

theorem Equivalent.refl (A : Mat n) : Equivalent A A :=
  Equivalent.make 1 1 (fun _ => 1) (fun _ => 1) (fun _ => .inl rfl) (fun _ => .inl rfl) (by simp)

theorem Equivalent.trans (e : Equivalent A B) (f : Equivalent B D) : Equivalent A D := by
  refine Equivalent.elim e fun p q a b ha hb h => ?_
  refine Equivalent.elim f fun r s c d hc hd g => ?_
  refine Equivalent.make (r.trans p) (s.trans q) (fun i => c i * a (r i)) (fun j => d j * b (s j))
    (fun i => (hc _).mul (ha _)) (fun j => (hd _).mul (hb _)) (fun i j => ?_)
  rw [g,h,Equiv.trans_apply,Equiv.trans_apply]
  ring

/-- Allow a signed relabelling at any stage, including either endpoint. -/
inductive Path : Mat n -> Mat n -> Prop
  | start (A : Mat n) : Path A A
  | relabel {A B D : Mat n} : Path A B -> Equivalent B D -> Path A D
  | rectangle {A B D : Mat n} {R C : Finset (Fin n)} : Path A B -> IsHadamard B -> IsHadamard D ->
      Masked B D R C -> R.Nonempty -> C.Nonempty -> Path A D

theorem path_equivalent {A B : Mat 20} (p : Path A B) : Equivalent A B := by
  induction p with
  | start => exact .refl _
  | relabel _ e ih => exact ih.trans e
  | rectangle _ h g m r c ih => exact ih.trans (equivalent h g m r c)

/-- Product of four rows, signed to be positive at the chosen column. -/
def score (A : Mat n) (a b i j k : Fin n) : Int :=
  let v := fun p => A a p * A i p * A j p * A k p
  v b * univ.sum v

def Clear (A : Mat n) := exists a b, forall i j k, Ne (score A a b i j k) (-12)

theorem Equivalent.clear (e : Equivalent A B) (c : Clear A) : Clear B := by
  refine Equivalent.elim e fun p q r s hr hs h => ?_
  refine c.elim fun a0 z => z.elim fun b0 t => ?_
  refine (p.surjective a0).elim fun a ea => ?_
  subst a0
  refine (q.surjective b0).elim fun b eb => ?_
  subst b0
  refine Exists.intro a (Exists.intro b (fun i j k => ?_))
  suffices score B a b i j k = score A (p a) (q b) (p i) (p j) (p k) by
    rw [this]
    exact t _ _ _
  let z := r a * r i * r j * r k
  have zz : z * z = 1 := (((hr a).mul (hr i)).mul (hr j) |>.mul (hr k)).sq
  have v (l) : B a l * B i l * B j l * B k l =
      z * (A (p a) (q l) * A (p i) (q l) * A (p j) (q l) * A (p k) (q l)) := by
    simp only [h]
    calc
      _ = z * (A (p a) (q l) * A (p i) (q l) * A (p j) (q l) * A (p k) (q l)) *
          (s l * s l) * (s l * s l) := by unfold z; ring
      _ = _ := by rw [(hs l).sq,mul_one,mul_one]
  unfold score
  dsimp only
  simp_rw [v]
  rw [<- mul_sum, Equiv.sum_comp q (fun l => A (p a) l * A (p i) l * A (p j) l * A (p k) l),
    mul_mul_mul_comm, zz, one_mul]

end Switch.Twenty
