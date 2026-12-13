import OMAStatements.S_mo_447455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447455.main := by
  intro n
  have hn : (0:ℚ) ≤ n := by positivity
  have h0 : (n:ℚ) + 1 ≠ 0 := by positivity
  have h1 : (n:ℚ) + 1 + 1 ≠ 0 := by positivity
  have h2 : (n:ℚ) + 2 + 1 ≠ 0 := by positivity
  have e : ∀ m : ℚ, m + 1 ≠ 0 → OMA.S_mo_447455.alpha m = m ^ 2 - m + 1 := by
    intro m hm
    unfold OMA.S_mo_447455.alpha
    rw [div_eq_iff hm]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e _ h2, e _ h0, e _ (by positivity)]
    ring
  · simp only [OMA.S_mo_447455.beta]; ring
  · simp only [OMA.S_mo_447455.gamma]; ring
