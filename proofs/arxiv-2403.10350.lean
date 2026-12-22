import OMAStatements.S_arxiv_2403_10350
import Mathlib

open OMA.S_arxiv_2403_10350 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) := by
  intro h
  have hc : IsCone (d := 3) {x | 0 < x 0} := by
    refine ⟨by simp, fun x hx r hr => ?_⟩
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *
    positivity
  obtain ⟨C, -, hC⟩ := h 3 le_rfl _ _ hc hc (fun x hx hx' => by
    simp only [Set.mem_setOf_eq, Pi.neg_apply] at hx hx'; linarith)
  obtain ⟨s, hs, -⟩ := hC ![2, 0, 0]
  have hmem : ∀ m : ℤ, (![1, m, 0] : Fin 3 → ℤ) ∈ s := by
    intro m; rw [hs]; simp [latticeVector]
  have hinj : Function.Injective (fun m : ℤ => (⟨![1, m, 0], hmem m⟩ : s)) := by
    intro a b hab
    have := congrArg (fun x : s => (x : Fin 3 → ℤ) 1) hab
    simpa using this
  exact Infinite.not_finite (Finite.of_injective _ hinj)
