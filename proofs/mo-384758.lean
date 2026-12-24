import OMAStatements.S_mo_384758
import Mathlib

open OMA.S_mo_384758

lemma son52_line (c : ℂ) (S : Set (Fin 2 → ℂ))
    (hS : ∀ y : ℂ, y ≠ 0 → (![c * y, y] : Fin 2 → ℂ) ∈ S) :
    (![0, 0] : Fin 2 → ℂ) ∈ zcl S := by
  intro f hf
  have hcont : Continuous (fun y : ℂ => MvPolynomial.eval (![c * y, y] : Fin 2 → ℂ) f) := by
    have : Continuous (fun y : ℂ => (![c * y, y] : Fin 2 → ℂ)) := by
      refine continuous_pi (fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact (MvPolynomial.continuous_eval f).comp this
  have := hcont.ext_on (dense_compl_singleton (0 : ℂ)) (g := fun _ => 0) continuous_const
    (fun y hy => hf _ (hS y hy))
  have h0 := congrFun this 0
  simpa using h0

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro h
  have hmem : (![0, 0] : Fin 2 → ℂ) ∈ zcl (Z₁ \ Y) ∩ zcl (Z₂ \ Y) := by
    constructor
    · apply son52_line 0
      intro y hy
      refine ⟨?_, ?_⟩
      · simp [Z₁]
      · simpa [Y] using hy
    · apply son52_line 1
      intro y hy
      refine ⟨?_, ?_⟩
      · simp [Z₂]
      · simpa [Y] using hy
  rw [h] at hmem
  have := hmem 1 (by
    rintro s ⟨⟨h1, h2⟩, h3⟩
    exfalso
    apply h3
    simp only [Z₁, Z₂, Set.mem_setOf_eq] at h1 h2
    simp only [Y, Set.mem_setOf_eq]
    rw [← h2, h1])
  simp at this
