import Teravainen.Cubes

/-! Filtered nilmanifolds in global exponential coordinates.
T means arXiv:2610.03707v2. LSS means arXiv:2402.17994v3. -/

open Finset
noncomputable section
namespace Teravainen.Malcev

abbrev V (m : Nat) := Fin m -> Real

variable {G : Type} [Group G] {m k s : Nat} {B : Real}

def height (B a : Real) : Prop :=
  exists q : Rat, a = (q : Real) /\ |(q.num : Real)| <= B /\ (q.den : Real) <= B

/-- The mixed partial of the commutator in the two basis directions. -/
def bracket (E : Equiv (V m) G) (i j l : Fin m) : Real :=
  deriv (fun a : Real => deriv (fun b : Real =>
    let x := E (Pi.single i a)
    let y := E (Pi.single j b)
    E.symm (x * y * (Inv.inv x) * (Inv.inv y)) l) 0) 0

def compactMod (E : Equiv (V m) G) (D H : Subgroup G) : Prop :=
  exists K : Set (V m), IsCompact K /\ forall x, x IN H ->
    exists d, d IN D /\ d IN H /\ E.symm (x * d) IN K

def full (G : Type) [Group G] : Subgroup G := Top.top

def step (H : Subgroup G) (s : Nat) : Prop :=
  H.lowerCentralSeries s = Bot.bot /\
  (0 < s -> Ne (H.lowerCentralSeries (s-1)) Bot.bot)

/-- T Definitions 3.1 and 3.4. The chart E identifies the group with
real coordinate space, with one-parameter subgroups along its rays.
The second chart A uses the ordered product, as in LSS Definition 3.3. -/
structure Space (G : Type) [Group G] (m k s : Nat) (B : Real) where
  E : Equiv (V m) G
  unit : E 0 = 1
  ray : forall (x : V m) (a b : Real),
    E (fun i => a * x i) * E (fun i => b * x i) = E (fun i => (a+b) * x i)
  smooth : forall n : Nat, ContDiff Real n
    (fun p : Prod (V m) (V m) => E.symm (E p.1 * E p.2))
  structureConstants : forall i j l, height B (bracket E i j l) /\
    (l <= max i j -> bracket E i j l = 0)
  A : Equiv (V m) G
  ordered : forall x, A x = (List.ofFn (fun i : Fin m => E (Pi.single i (x i)))).prod
  lattice : Subgroup G
  grid : forall x, x IN lattice <-> forall i, exists a : Int, A.symm x i = (a : Real)
  layer : Nat -> Subgroup G
  descending : Antitone layer
  first : layer 1 = full G
  last : layer k = Bot.bot
  comm : forall i j x y, x IN layer i -> y IN layer j ->
    x * y * (Inv.inv x) * (Inv.inv y) IN layer (i+j)
  adapted : forall i, exists r : Nat, forall x, x IN layer i <->
    forall j : Fin m, j.val < r -> E.symm x j = 0
  compact : forall i, compactMod E lattice (layer i)
  exactStep : step (full G) s
  dimension : (m : Real) <= Real.log B
  complexity : 2 <= B

def diff (g : Int -> G) (h : Int) : Int -> G := fun n => g (n+h) * (Inv.inv (g n))

/-- T Definition 3.2 in one variable. -/
def Polynomial (M : Space G m k s B) (g : Int -> G) : Prop :=
  forall (hs : List Int) (n : Int), hs.foldl diff g n IN M.layer hs.length

def shift (a : Int) (g : Int -> G) : Int -> G := fun n => g (a+n)

theorem Polynomial.shift {M : Space G m k s B} {g : Int -> G} (h : Polynomial M g)
    (a : Int) : Polynomial M (Malcev.shift a g) := by
  have e (hs : List Int) (f : Int -> G) :
      hs.foldl diff (Malcev.shift a f) = Malcev.shift a (hs.foldl diff f) := by
    induction hs generalizing f with
    | nil => rfl
    | cons i hs ih =>
      have d : diff (Malcev.shift a f) i = Malcev.shift a (diff f i) := by
        funext n
        simp [diff, Malcev.shift, add_assoc]
      rw [List.foldl_cons, d, ih, List.foldl_cons]
  intro hs n
  rw [e]
  exact h hs (a+n)

variable (M : Space G m k s B)

/-- LSS Definition 3.4. -/
def edge (x y : G) : Real :=
  min (Norm.norm (M.A.symm (x * (Inv.inv y)))) (Norm.norm (M.A.symm (y * (Inv.inv x))))

def costs (x y : G) : Set Real :=
  {r : Real | exists n : Nat, exists p : Nat -> G, p 0 = x /\ p n = y /\
    r = (range n).sum fun i => edge M (p i) (p (i+1))}

def distance (x y : G) : Real := sInf (costs M x y)

def quotient (x y : G) : Real :=
  sInf {r : Real | exists a b : G, a IN M.lattice /\ b IN M.lattice /\
    r = distance M (x*a) (y*b)}

/-- T Definition 3.1, with functions pulled back to the group. -/
structure Observable (F : G -> Complex) : Prop where
  invariant : forall x d, d IN M.lattice -> F (x*d) = F x
  unit : forall x, Norm.norm (F x) <= 1
  lip : exists U L : Real, 0 <= U /\ 0 <= L /\ U + L <= B /\
    (forall x, Norm.norm (F x) <= U) /\
    (forall x y, Norm.norm (F x - F y) <= L * quotient M x y)

def phase (t : Real) : Complex := Complex.exp (2 * Real.pi * Complex.I * t)

/-- T Definitions 3.5 and 3.6, with the one-dimensional last group
and nonzero frequency of Lemma 3.10(ii). -/
def Frequency (F : G -> Complex) : Prop :=
  let H := (full G).lowerCentralSeries (s-1)
  1 <= s /\
  (exists v : V m, Ne v 0 /\ forall x, x IN H <->
    exists t : Real, M.E.symm x = fun i => t * v i) /\
  exists c : V m,
    let xi := fun x : G => univ.sum fun i => c i * M.E.symm x i
    (exists x, x IN H /\ Ne (xi x) 0) /\
    (forall x y, x IN H -> y IN H -> xi (x*y) = xi x + xi y) /\
    (forall x, x IN H -> x IN M.lattice -> exists n : Int, xi x = (n : Real)) /\
    (forall x y, x IN H -> y IN H ->
      Norm.norm (phase (xi x) - phase (xi y)) <= B * quotient M x y) /\
    (forall x y, x IN H -> F (x*y) = phase (xi x) * F y)

def Sequence (k s : Nat) (B : Real) (f : Int -> Complex) : Prop :=
  exists (G : Type) (_inst : Group G) (m : Nat) (M : Space G m k s B)
    (g : Int -> G) (F : G -> Complex),
    Polynomial M g /\ Observable M F /\ forall n, f n = F (g n)

def Vertical (k s : Nat) (B : Real) (f : Int -> Complex) : Prop :=
  exists (G : Type) (_inst : Group G) (m : Nat) (M : Space G m k s B)
    (g : Int -> G) (F : G -> Complex),
    Polynomial M g /\ Observable M F /\ Frequency M F /\ forall n, f n = F (g n)

variable {f : Int -> Complex}

theorem Sequence.bound (h : Sequence k s B f) (n : Int) : Norm.norm (f n) <= 1 := by
  cases h with | intro G h =>
  cases h with | intro i h =>
  cases h with | intro m h =>
  cases h with | intro M h =>
  cases h with | intro g h =>
  cases h with | intro F h =>
  rw [h.2.2]
  exact h.2.1.unit _

theorem Sequence.translate (h : Sequence k s B f) (a : Int) :
    Sequence k s B (fun n => f (a+n)) := by
  cases h with | intro G h =>
  cases h with | intro i h =>
  cases h with | intro m h =>
  cases h with | intro M h =>
  cases h with | intro g h =>
  cases h with | intro F h =>
  use G, i, m, M, shift a g, F
  exact And.intro (h.1.shift a) (And.intro h.2.1 (fun n => h.2.2 _))

theorem Sequence.constant (h : Sequence k 0 B f) :
    exists c : Complex, forall n, f n = c := by
  cases h with | intro G h =>
  cases h with | intro i h =>
  cases h with | intro m h =>
  cases h with | intro M h =>
  cases h with | intro g h =>
  cases h with | intro F h =>
  have ht : (full G) = Bot.bot := M.exactStep.1
  refine Exists.intro (F 1) fun n => ?_
  have hx : g n IN full G := Subgroup.mem_top _
  rw [ht, Subgroup.mem_bot] at hx
  rw [h.2.2, hx]

theorem Vertical.sequence (h : Vertical k s B f) : Sequence k s B f := by
  cases h with | intro G h =>
  cases h with | intro i h =>
  cases h with | intro m h =>
  cases h with | intro M h =>
  cases h with | intro g h =>
  cases h with | intro F h =>
  use G, i, m, M, g, F
  exact And.intro h.1 (And.intro h.2.1 h.2.2.2)

end Teravainen.Malcev
