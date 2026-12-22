import OMAStatements.S_mo_445034
import Mathlib

-- Problem: mo-445034
-- Upstream: https://mathoverflow.net/questions/445034
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_445034
open OMA.S_mo_445034

def P : Fin 15 → Pt3 := ![
  ⟨139, -569, -279⟩,
  ⟨1085, -333, -498⟩,
  ⟨1420, 536, -133⟩,
  ⟨768, 1008, 461⟩,
  ⟨-197, 745, 449⟩,
  ⟨-562, 165, -279⟩,
  ⟨-831, -773, -498⟩,
  ⟨-246, -1497, -133⟩,
  ⟨489, -1169, 461⟩,
  ⟨744, -202, 449⟩,
  ⟨424, 405, -279⟩,
  ⟨-254, 1107, -498⟩,
  ⟨-1174, 961, -133⟩,
  ⟨-1257, 161, 461⟩,
  ⟨-547, -543, 449⟩]

theorem near : ∀ i j : Fin 15, j ≠ i → j ≠ cycNext i → j ≠ cycPrev i →
    distSq (P i) (P (cycNext i)) < distSq (P i) (P j) ∧
    distSq (P i) (P (cycPrev i)) < distSq (P i) (P j) := by
  decide +kernel

local instance (a b c : Pt3) : Decidable (onSegXY a b c) := by unfold onSegXY; infer_instance
local instance (a b c d : Pt3) : Decidable (closedSegIntersectXY a b c d) := by unfold closedSegIntersectXY; infer_instance
local instance (a b c d : Pt3) : Decidable (transverseOverXY a b c d) := by unfold transverseOverXY; dsimp only; infer_instance
local instance (i j : Fin 15) : Decidable (nonAdjEdge i j) := by unfold nonAdjEdge; infer_instance

theorem diagram : Realizes3ArcTrefoil P := by
  unfold Realizes3ArcTrefoil IsRegularPolyDiagram
  refine ⟨⟨?_, ?_, ?_⟩, 13, 3, 8, 0, 5, 10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_13 =>
    refine ⟨id, ?_, 0, 1, by decide⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  all_goals
    decide +kernel

variable (W : OrderedWeight)
local instance : Zero W.α := ⟨W.zero⟩
local instance : Add W.α := ⟨W.add⟩
local instance : AddCommMonoid W.α where
  add := W.add
  zero := W.zero
  add_assoc := W.add_assoc
  add_comm := W.add_comm
  zero_add := W.zero_add
  add_zero a := (W.add_comm _ _).trans (W.zero_add a)
  nsmul := nsmulRec

theorem auxSum (f : Fin 15 → W.α) (k : ℕ) (h : k ≤ 15) :
    sumFinAux W k 15 h f = ∑ i : Fin k, f (i.castLE h) := by
  induction k with
  | zero => simp [sumFinAux]; rfl
  | succ k ih =>
    rw [sumFinAux, Fin.sum_univ_castSucc, ih]
    rfl

abbrev V := Fin 15

def edge (i j : V) := W.w (distSq (P i) (P j))

theorem symmEdge (i j : V) : edge W i j = edge W j i := by
  unfold edge distSq
  simp only [← Int.natAbs_neg ((P i).x - _), ← Int.natAbs_neg ((P i).y - _),
    ← Int.natAbs_neg ((P i).z - _), neg_sub]

def incident (π : Perm 15) (i : V) :=
  edge W (π.toFun i) (π.toFun (cycNext i)) + edge W (π.toFun i) (π.toFun (cycPrev i))

theorem twice (π : Perm 15) :
    ∑ i, incident W π i = W.add (tourLength W P π) (tourLength W P π) := by
  let e : V ≃ V := ⟨cycPrev, cycNext, by decide, by decide⟩
  unfold tourLength incident
  rw [Finset.sum_add_distrib, auxSum]
  congr 1
  apply Fintype.sum_equiv e
  intro i
  change edge W _ _ = edge W (π.toFun (cycPrev i)) (π.toFun (cycNext (cycPrev i)))
  rw [show cycNext (cycPrev i) = i from e.left_inv i, symmEdge]

theorem compareSum (f g : V → W.α) (h : ∀ i, W.le (f i) (g i)) (s : Finset V) :
    W.le (∑ i ∈ s, f i) (∑ i ∈ s, g i) ∧
    ((∃ i ∈ s, W.lt (f i) (g i)) → W.lt (∑ i ∈ s, f i) (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨W.le_refl _, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨W.add_le_add _ _ _ _ (h a) ih.1, ?_⟩
    rintro ⟨i, hi, hl⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact W.lt_of_lt_of_le _ _ _ (W.add_lt_add_right _ _ _ hl)
        (W.add_le_add _ _ _ _ (W.le_refl _) ih.1)
    · exact W.lt_of_le_of_lt _ _ _ (W.add_le_add _ _ _ _ (h a) (W.le_refl _))
        (W.add_lt_add_left _ _ _ (ih.2 ⟨i, hi, hl⟩))

theorem pairBound (i j k : V) (hj : j ≠ i) (hk : k ≠ i) (hd : j ≠ k) :
    W.le (incident W (permId 15) i) (edge W i j + edge W i k) ∧
    (¬ (j = cycNext i ∨ j = cycPrev i) →
      W.lt (incident W (permId 15) i) (edge W i j + edge W i k)) := by
  have hn (x : V) (hx : x ≠ i) (h : x ≠ cycPrev i) :
      W.le (edge W i (cycNext i)) (edge W i x) := by
    by_cases e : x = cycNext i
    · subst x; exact W.le_refl _
    exact W.le_of_lt _ _ (W.w_strictMono _ _ (near i x hx e h).1)
  have hp (x : V) (hx : x ≠ i) (h : x ≠ cycNext i) :
      W.le (edge W i (cycPrev i)) (edge W i x) := by
    by_cases e : x = cycPrev i
    · subst x; exact W.le_refl _
    exact W.le_of_lt _ _ (W.w_strictMono _ _ (near i x hx h e).2)
  change W.le (edge W i (cycNext i) + edge W i (cycPrev i)) _ ∧ _
  by_cases a : j = cycNext i
  · subst j
    exact ⟨W.add_le_add _ _ _ _ (W.le_refl _) (hp k hk (Ne.symm hd)), fun h => (h (.inl rfl)).elim⟩
  by_cases b : j = cycPrev i
  · subst j
    rw [add_comm (edge W i (cycPrev i)) (edge W i k)]
    exact ⟨W.add_le_add _ _ _ _ (hn k hk (Ne.symm hd)) (W.le_refl _), fun h => (h (.inr rfl)).elim⟩
  suffices h : W.lt (incident W (permId 15) i) (edge W i j + edge W i k) from
    ⟨W.le_of_lt _ _ h, fun _ => h⟩
  by_cases c : k = cycNext i
  · subst k
    rw [add_comm (edge W i j)]
    exact W.add_lt_add_left _ _ _ (W.w_strictMono _ _ (near i j hj a b).2)
  exact W.lt_of_lt_of_le _ _ _
    (W.add_lt_add_right _ _ (edge W i (cycPrev i)) (W.w_strictMono _ _ (near i j hj a b).1))
    (W.add_le_add _ _ _ _ (W.le_refl _) (hp k hk c))

theorem shortest : IsUniqueShortestTour P := by
  intro w π
  let e : V ≃ V := ⟨π.toFun, π.invFun, π.left_inv, π.right_inv⟩
  have h (i : V) := pairBound w (π.toFun i) (π.toFun (cycNext i)) (π.toFun (cycPrev i))
    (e.injective.ne ((by decide : ∀ x : V, cycNext x ≠ x) i))
    (e.injective.ne ((by decide : ∀ x : V, cycPrev x ≠ x) i))
    (e.injective.ne ((by decide : ∀ x : V, cycNext x ≠ cycPrev x) i))
  have hs := compareSum w (fun i => incident w (permId 15) (e i)) (incident w π)
    (fun i => (h i).1) Finset.univ
  rw [Equiv.sum_comp e (incident w (permId 15)), twice, twice] at hs
  refine ⟨w.le_of_double_le _ _ hs.1, fun bad => w.lt_of_double_lt _ _ (hs.2 ?_)⟩
  obtain ⟨i, hi⟩ := not_forall.mp bad
  exact ⟨i, Finset.mem_univ _, (h i).2 hi⟩

end OMA.Aux_mo_445034

open OMA.S_mo_445034 OMA.Aux_mo_445034 in
theorem OMA.solution : type_of% @OMA.S_mo_445034.main := by
  refine ⟨⟨P, shortest, diagram⟩, by decide, by decide, ?_, ?_, ?_⟩
  · intro a b c
    let r (x y : Fin 3) : Fin 3 := ⟨(2*x.val + 3 - y.val) % 3, Nat.mod_lt _ (by decide)⟩
    refine ⟨r a b, r a c, r (r a b) (r a c), r b c, r a (r b c), ?_⟩
    unfold r
    revert c b a
    decide +kernel
  · rintro o ⟨f, _, a, b, h⟩
    exact h (congrArg f (Subsingleton.elim _ _))
  · rintro o p ⟨f, hf, a, b, h⟩
    have he := hf ⟨o, 0, 1⟩ (by exact List.mem_cons_self)
    change 2 * (f o).val % 3 = ((f 0).val + (f 1).val) % 3 at he
    have eq : f 0 = f 1 := by
      have rule : ∀ x y : Fin 3, 2 * x.val % 3 = (x.val + y.val) % 3 → x = y := by decide
      fin_cases o
      · exact rule _ _ he
      · rw [Nat.add_comm (f 0).val] at he
        exact (rule _ _ he).symm
    fin_cases a <;> fin_cases b <;> simp [eq] at h
