import OMAStatements.S_arxiv_1807_02388
import Mathlib

open OMA.S_arxiv_1807_02388 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02388.main := by
  intro I L _ _ X _ f θ γ i j hi hfix m _
  have hgi : decoratedGenerator X f θ γ i = f i := by
    simp only [decoratedGenerator, dif_pos hi]
  rw [hgi]
  by_cases hj : j ∈ X
  · simp only [decoratedGenerator, dif_pos hj]
  · simp only [decoratedGenerator, dif_neg hj]
    have key : ∀ m : ℕ, (fun x : L => ⁅f i, x⁆)^[m] (f j + γ ⟨j, hj⟩ • θ (f j)) =
        (fun x : L => ⁅f i, x⁆)^[m] (f j) +
          γ ⟨j, hj⟩ • θ ((fun x : L => ⁅f i, x⁆)^[m] (f j)) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        simp only [lie_add, lie_smul, LieEquiv.map_lie, hfix]
    exact key m
