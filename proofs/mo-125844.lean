import OMAStatements.S_mo_125844
import Mathlib

/-!
The statement is false. Take `r = 2`, `n = 1`, `k = 0`, `u = of 0`, `a 0 = of 1` and
`a 1 = (of 1)⁻¹ * of 0`. Then `W = a 0 * x⁻¹ * u ^ 0 * x * a 1 = of 0 = u ^ 1` for every `x`.
With `S = {1, of 1}` the conjugates `of 0` and `(of 1)⁻¹ * of 0 * of 1` are distinct, so the
conjugation map is injective on `S`, but `S.card = 2 > 1 = n`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125844.main) := by
  intro h
  have hne : (1 : FreeGroup (Fin 2)) ≠ FreeGroup.of 1 := by decide
  have key := h 2 1 le_rfl one_pos
    (fun i => if i = 0 then FreeGroup.of 1 else (FreeGroup.of 1)⁻¹ * FreeGroup.of 0)
    (FreeGroup.of 0) (fun _ => 0) (by decide) (by decide) {1, FreeGroup.of 1} ?_ ?_
  · rw [Finset.card_pair hne] at key
    omega
  · intro x _
    refine ⟨1, ?_⟩
    simp [OMA.S_mo_125844.W]
    decide
  · intro x hx y hy hxy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · rfl
