import OMAStatements.S_mo_442862
import Mathlib

-- Problem: Parallel Jacobi fields in a Hadamard manifold
-- Upstream: formal-conjectures statements/mo-442862.lean:0 (declaration OMA.S_mo_442862.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV h0
  have hVc : ∀ s t, V s = V t :=
    is_const_of_deriv_eq_zero (fun t => (hV t).differentiableAt) (fun t => (hV t).deriv)
  have hVz : ∀ t, V t = 0 := fun t => (hVc t 0).trans (h0 0 le_rfl)
  exact ⟨hVz, is_const_of_deriv_eq_zero (fun t => (hY t).differentiableAt)
    (fun t => by rw [(hY t).deriv, hVz])⟩

