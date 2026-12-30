import Teravainen.Cubes

/-! Reflection in a cube face, for the mixed sum bound on p. 52 of T. -/

open Finset Review.Lemma1 Function
noncomputable section
namespace Teravainen

variable {k : Nat} (S : Finset Int) (i : Fin k)

private def dirs : Finset (Fin k -> Int) :=
  (cubes k S).image (fun p => update p.2 i 0)

private def joinFaces (t : Prod (Fin k -> Int) (Prod Int Int)) : Cube k :=
  (t.2.1, update t.1 i (t.2.2 - t.2.1))

private def splitFaces (p : Cube k) : Prod (Fin k -> Int) (Prod Int Int) :=
  (update p.2 i 0, p.1, p.1 + p.2 i)

private theorem sum_faces (F : Vertex k -> Int -> Real) :
    mix S F = (dirs S i).sum (fun h => S.sum fun x => S.sum fun y =>
      term (fun v => mask S (F v)) (joinFaces i (h,x,y))) := by
  let D := SProd.sprod (dirs S i) (SProd.sprod S S)
  have inj : Set.InjOn (joinFaces i) D := by
    have inv : forall t, t IN D -> splitFaces i (joinFaces i t) = t := by
      intro t ht
      have h := (mem_product.mp ht).1
      cases mem_image.mp h with | intro p hp =>
      have he : t.1 i = 0 := by rw [<- hp.2, update_self]
      simp [splitFaces, joinFaces, update_idem, <- he]
    intro t ht u hu e
    rw [<- inv t ht, <- inv u hu, e]
  have sub : (cubes k S : Finset (Cube k)) <= D.image (joinFaces i) := by
    intro p hp
    have hp' := mem_cubes.mp hp
    refine mem_image.mpr (Exists.intro (splitFaces i p) (And.intro ?_ ?_))
    next =>
      refine mem_product.mpr (And.intro (mem_image_of_mem _ hp)
        (mem_product.mpr (And.intro ?_ ?_)))
      next => simpa [splitFaces, vtx_zero] using hp' (fun _ => false)
      next => simpa [splitFaces, vtx_single] using hp' (Pi.single i true)
    next => simp [joinFaces, splitFaces, update_idem]
  have eq : (D.image (joinFaces i)).sum (term (fun v => mask S (F v))) = mix S F := by
    simp_rw [term_mask]
    rw [<- sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
    rfl
  rw [<- eq, sum_image inj]
  unfold D
  rw [sum_product]
  exact sum_congr rfl fun h _ => by rw [sum_product]

private def base : Finset (Vertex k) := univ.filter (fun v => v i = false)

private theorem prod_faces (g : Vertex k -> Real) :
    univ.prod g = (base i).prod (fun v => g (update v i false)) *
      (base i).prod (fun v => g (update v i true)) := by
  rw [<- prod_filter_mul_prod_filter_not univ (fun v : Vertex k => v i = false)]
  congr 1
  next =>
    refine prod_congr rfl fun v hv => ?_
    rw [show update v i false = v by rw [<- (show v i = false from (mem_filter.mp hv).2), update_eq_self]]
  next =>
    symm
    refine prod_bij' (fun v _ => update v i true) (fun v _ => update v i false)
      (by simp) (by simp [base]) ?_ ?_ (by simp)
    next =>
      intro v hv
      have h : v i = false := (mem_filter.mp hv).2
      rw [update_idem, <- h, update_eq_self]
    next =>
      intro v hv
      have h : v i = true := by simpa using (mem_filter.mp hv).2
      rw [update_idem, <- h, update_eq_self]

private theorem vtx_face (h : Fin k -> Int) (x y : Int) (v : Vertex k)
    (hv : v IN base i) (b : Bool) :
    vtx x (update h i (y-x)) (update v i b) = vtx (if b then y else x) h v := by
  have hv0 : v i = false := (mem_filter.mp hv).2
  unfold vtx
  rw [<- sum_erase_add _ _ (mem_univ i), <- sum_erase_add univ (fun j =>
    if v j then h j else 0) (mem_univ i)]
  have he : (univ.erase i).sum (fun j => if update v i b j then
      update h i (y-x) j else 0) = (univ.erase i).sum (fun j => if v j then h j else 0) := by
    refine sum_congr rfl fun j hj => ?_
    simp [update_of_ne (ne_of_mem_erase hj)]
  rw [he]
  cases b <;> simp [hv0]
  ring

private def face (F : Vertex k -> Int -> Real) (b : Bool) (h : Fin k -> Int) : Real :=
  S.sum fun x => (base i).prod fun v => mask S (F (update v i b)) (vtx x h v)

private theorem factor (F : Vertex k -> Int -> Real) :
    mix S F = (dirs S i).sum fun h => face S i F false h * face S i F true h := by
  rw [sum_faces S i F]
  refine sum_congr rfl fun h _ => ?_
  unfold face
  rw [sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold term joinFaces
  rw [prod_faces i]
  congr 1
  all_goals
    refine prod_congr rfl fun v hv => ?_
    simp only [vtx_face i h x y v hv, Bool.false_eq_true, ite_false, ite_true]

def reflect (F : Vertex k -> Int -> Real) (b : Bool) (v : Vertex k) : Int -> Real :=
  F (update v i b)

theorem mix_reflect (F : Vertex k -> Int -> Real) :
    2 * mix S F <= mix S (reflect i F false) + mix S (reflect i F true) := by
  rw [factor S i, factor S i, factor S i, mul_sum, <- sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have he (a b : Bool) : face S i (reflect i F a) b h = face S i F a h := by
    simp only [face, reflect, update_idem]
  simp only [he]
  nlinarith [sq_nonneg (face S i F false h - face S i F true h)]

theorem energy_nonneg (hk : 0 < k) (f : Int -> Real) : 0 <= energy k S f := by
  unfold energy
  rw [factor S (Fin.mk 0 hk)]
  refine sum_nonneg fun h _ => ?_
  exact mul_self_nonneg _


/-- Equal upper bounds on all the diagonal sums suffice in T, p. 52. -/
theorem mix_le (F : Vertex k -> Int -> Real) {M : Real}
    (h : forall v, energy k S (F v) <= M) : mix S F <= M := by
  suffices aux : forall t : Finset (Fin k), forall G : Vertex k -> Int -> Real,
      (forall v, energy k S (G v) <= M) ->
      (forall u v : Vertex k, (forall j, j IN t -> u j = v j) -> G u = G v) ->
      mix S G <= M from
    aux univ F h fun u v huv => congrArg F (funext fun i => huv i (mem_univ _))
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro G he hg
    let z : Vertex k := fun _ => false
    have e : G = fun _ => G z := funext fun u => hg u z (by simp)
    rw [e]
    exact he z
  | @insert j t _ ih =>
    intro G he hg
    have bound (b : Bool) : mix S (reflect j G b) <= M := by
      refine ih _ (fun v => he (update v j b)) ?_
      intro u v huv
      apply hg
      intro l hl
      by_cases eq : l = j
      next => simp [eq]
      next =>
        rw [update_of_ne eq, update_of_ne eq]
        exact huv l ((mem_insert.mp hl).resolve_left eq)
    linarith [mix_reflect S j G, bound false, bound true]

theorem energy_sum {A : Type} [Fintype A] (k : Nat) (f : A -> Int -> Real) :
    energy k S (fun n => univ.sum fun a => f a n) =
      univ.sum fun j : Vertex k -> A => mix S (fun v => f (j v)) := by
  unfold energy mix
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun p _ => ?_
  exact Fintype.prod_sum (fun v a => f a (vtx p.1 p.2 v))

theorem card_vertices (k : Nat) : Fintype.card (Vertex k) = 2 ^ k := by
  simp [Vertex]

theorem energy_add (k : Nat) (f g : Int -> Real) {M : Real}
    (hf : energy k S f <= M) (hg : energy k S g <= M) :
    energy k S (fun n => f n + g n) <= (2 : Real) ^ (2 ^ k) * M := by
  let a : Bool -> Int -> Real := fun b => if b then f else g
  have he : (fun n => f n + g n) = fun n => univ.sum fun b => a b n := by
    funext n
    simp [a]
  rw [he, energy_sum]
  refine (sum_le_sum (g := fun _ => M) (fun j _ => mix_le S _ fun v => ?_)).trans ?_
  next => unfold a; split <;> assumption
  next =>
    rw [sum_const, card_univ, Fintype.card_fun, card_vertices, Fintype.card_bool,
      nsmul_eq_mul]
    simp

theorem energy_bound (k : Nat) (f : Int -> Real) {M : Real}
    (h : forall n, n IN S -> |f n| <= M) :
    energy k S f <= M ^ (2 ^ k) * (cubes k S).card := by
  unfold energy mix
  rw [mul_comm, <- nsmul_eq_mul, <- sum_const]
  refine sum_le_sum fun p hp => (le_abs_self _).trans ?_
  rw [abs_prod, <- card_vertices, <- card_univ, <- prod_const]
  gcongr with v hv
  exact h _ (mem_cubes.mp hp v)

end Teravainen
