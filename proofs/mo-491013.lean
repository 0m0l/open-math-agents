import OMAStatements.S_mo_491013

-- Problem: Embedding Iwahori-Hecke algebra inside $q$-Schur algebra
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_491013.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo491013

theorem perm2 : ∀ σ τ : Equiv.Perm (Fin 2), σ 0 = τ 0 → σ = τ := by decide

/-- For `n = 2`, `r = 1` the two matrices (identity and swap) are linearly independent. -/
theorem indep : LinearIndependent ℚ (OMA.S_mo_491013.P 2 1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc σ
  have h := congrFun (congrFun hc (σ ∘ fun _ : Fin 1 => (0 : Fin 2))) (fun _ => 0)
  simp only [Matrix.sum_apply, Matrix.smul_apply, OMA.S_mo_491013.P, smul_eq_mul,
    Matrix.zero_apply] at h
  have key : ∀ τ : Equiv.Perm (Fin 2),
      (if (σ ∘ fun _ : Fin 1 => (0 : Fin 2)) = τ ∘ (fun _ : Fin 1 => (0 : Fin 2))
        then (1 : ℚ) else 0) = if τ = σ then 1 else 0 := by
    intro τ
    by_cases hτ : τ = σ
    · subst hτ
      simp
    · rw [if_neg hτ, if_neg]
      intro he
      exact hτ (perm2 τ σ (congrFun he 0).symm)
  simp only [key] at h
  simpa using h

end Mo491013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by
  intro h
  have h2 := (h 2 1 le_rfl).mp Mo491013.indep
  omega
