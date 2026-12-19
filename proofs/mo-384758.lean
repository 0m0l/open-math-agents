import OMAStatements.S_mo_384758
import Mathlib

namespace OMA.W275b

lemma line_mem (c : ℂ) (S : Set (Fin 2 → ℂ)) (hS : ∀ t : ℂ, t ≠ 0 → (![c * t, t] : Fin 2 → ℂ) ∈ S) :
    (0 : Fin 2 → ℂ) ∈ OMA.S_mo_384758.zcl S := by
  intro f hf
  have hg : Continuous fun t : ℂ => MvPolynomial.eval (![c * t, t] : Fin 2 → ℂ) f :=
    (MvPolynomial.continuous_eval f).comp (by fun_prop)
  have hcl : IsClosed ((fun t : ℂ => MvPolynomial.eval (![c * t, t] : Fin 2 → ℂ) f) ⁻¹' {0}) :=
    isClosed_singleton.preimage hg
  have hsub : ({0}ᶜ : Set ℂ) ⊆ (fun t : ℂ => MvPolynomial.eval (![c * t, t] : Fin 2 → ℂ) f) ⁻¹' {0} := by
    intro t ht
    exact hf _ (hS t ht)
  have h0 : (0 : ℂ) ∈ (fun t : ℂ => MvPolynomial.eval (![c * t, t] : Fin 2 → ℂ) f) ⁻¹' {0} := by
    have := hcl.closure_subset_iff.mpr hsub
    rw [dense_compl_singleton (0 : ℂ) |>.closure_eq] at this
    exact this (Set.mem_univ _)
  have e : (![c * 0, 0] : Fin 2 → ℂ) = 0 := by
    funext i; fin_cases i <;> simp
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at h0
  rw [e] at h0
  exact h0

end OMA.W275b

open OMA.W275b in
theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro h
  have h1 : (0 : Fin 2 → ℂ) ∈ OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₁ \ OMA.S_mo_384758.Y) := by
    apply OMA.W275b.line_mem 0
    intro t ht
    simp [OMA.S_mo_384758.Z₁, OMA.S_mo_384758.Y, ht]
  have h2 : (0 : Fin 2 → ℂ) ∈ OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₂ \ OMA.S_mo_384758.Y) := by
    apply OMA.W275b.line_mem 1
    intro t ht
    simp [OMA.S_mo_384758.Z₂, OMA.S_mo_384758.Y, ht]
  have h3 : (0 : Fin 2 → ℂ) ∈ OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₁ \ OMA.S_mo_384758.Y) ∩
      OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₂ \ OMA.S_mo_384758.Y) := ⟨h1, h2⟩
  rw [h] at h3
  have := h3 (MvPolynomial.C 1) (by
    rintro s ⟨⟨hs1, hs2⟩, hs3⟩
    exact absurd (show s 1 = 0 by rw [← (hs2 : s 0 = s 1)]; exact hs1) hs3)
  simp at this
