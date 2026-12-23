import OMAStatements.S_mo_384758
import Mathlib

open OMA.S_mo_384758 in
theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro h
  have key : ∀ (S : Set (Fin 2 → ℂ)) (γ : ℂ → (Fin 2 → ℂ)), Continuous γ → (∀ t : ℂ, t ≠ 0 → γ t ∈ S) →
      γ 0 ∈ zcl S := by
    intro S γ hγ hS f hf
    have hc : Continuous (fun t => MvPolynomial.eval (γ t) f) :=
      (MvPolynomial.continuous_eval f).comp hγ
    have hcl : IsClosed {t : ℂ | MvPolynomial.eval (γ t) f = 0} := isClosed_eq hc continuous_const
    have hsub : ({0}ᶜ : Set ℂ) ⊆ {t : ℂ | MvPolynomial.eval (γ t) f = 0} := fun t ht => hf _ (hS t ht)
    have := closure_minimal hsub hcl
    rw [dense_compl_singleton 0 |>.closure_eq] at this
    exact this (Set.mem_univ 0)
  have h1 : (![0, 0] : Fin 2 → ℂ) ∈ zcl (Z₁ \ Y) := by
    have := key (Z₁ \ Y) (fun t => ![0, t]) (by fun_prop) (by
      intro t ht; simp [Z₁, Y, ht])
    simpa using this
  have h2 : (![0, 0] : Fin 2 → ℂ) ∈ zcl (Z₂ \ Y) := by
    have := key (Z₂ \ Y) (fun t => ![t, t]) (by fun_prop) (by
      intro t ht; simp [Z₂, Y, ht])
    simpa using this
  have h3 : (![0, 0] : Fin 2 → ℂ) ∈ zcl ((Z₁ ∩ Z₂) \ Y) := by
    rw [← h]; exact ⟨h1, h2⟩
  have := h3 1 (by
    intro s hs
    simp [Set.mem_diff, Z₁, Z₂, Y] at hs
    obtain ⟨⟨a, b⟩, hy⟩ := hs
    exfalso
    exact hy (by rw [← b, a]))
  simp at this
