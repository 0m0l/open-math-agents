import OMAStatements.S_mo_224394

open OMA.S_mo_224394

open Abelianization

private theorem computeH {G : Type} [Group G] (D : Symmetries G) :
    of (D.s D.base) ≠ 1 ∧
    ∀ x : Abelianization G, x = 1 ∨ x = of (D.s D.base) := by
  constructor
  · obtain ⟨A, inst, d, hd⟩ := D.detect
    intro e
    apply hd
    rw [← Abelianization.lift_apply_of d, e, map_one]
  have edge (v w : D.V) (h : D.edge v w) : of (D.s v) = of (D.s w) := by
    obtain ⟨u, hu⟩ := D.localRel v w h
    have e := congrArg (of : G →* Abelianization G) hu
    rw [map_mul, map_mul, mul_comm (of (D.s w))] at e
    exact mul_left_cancel e
  have same (v : D.V) : of (D.s v) = of (D.s D.base) := by
    rcases D.diameter v D.base with h | h | ⟨z, h, k⟩
    · rw [h]
    · exact edge _ _ h
    · exact (edge _ _ h).trans (edge _ _ k)
  intro x
  refine QuotientGroup.induction_on x fun g => ?_
  change of g = 1 ∨ of g = of (D.s D.base)
  obtain ⟨l, rfl⟩ := D.generate g
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, same]
    rcases ih with h | h
    · exact Or.inr (by rw [h, mul_one])
    · exact Or.inl (by rw [h, ← map_mul, D.invol, map_one])

theorem OMA.solution : type_of% @OMA.S_mo_224394.main := by
  intro G H _ _ D E f hf
  obtain ⟨ne, c⟩ := computeH D
  obtain ⟨ne', c'⟩ := computeH E
  refine ⟨ne, c, ?_, ?_⟩
  · intro x y h
    rcases c x with rfl | rfl <;> rcases c y with rfl | rfl <;>
      simp_all only [map_one, Abelianization.map_of, hf, ne', Ne.symm ne', not_false_eq_true]
  · intro y
    rcases c' y with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨of (D.s D.base), by rw [Abelianization.map_of, hf]⟩
