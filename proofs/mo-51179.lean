import OMAStatements.S_mo_51179
import Mathlib

/-!
The two subsets are independent. Take the whole real line as domain
and the empty set as the smooth subset.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51179.main) := by
  intro h
  have hz := h (E := ℝ) ⟨Set.univ, ∅⟩ 0 (Set.mem_univ _)
  change (0 : ℝ) ∈ closure (∅ : Set ℝ) at hz
  rw [closure_empty] at hz
  exact hz
