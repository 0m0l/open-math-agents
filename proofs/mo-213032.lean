import OMAStatements.S_mo_213032
import Mathlib

-- Credit: @pankajarm
-- The complete graph K3 has degree 2, diameter 1 = n + 1 with n = 0, attains the Moore bound
-- 3 = 1 + 2, but its radius-0 ball has one vertex, so 3 ≤ 2 * 1 fails.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_213032.main) := by
  intro h
  have := (h 3 2 0 (⊤ : SimpleGraph (Fin 3)) (by decide) (by decide) ⟨0, 1, by decide⟩
    (by decide) 0).2.1
  revert this
  decide
