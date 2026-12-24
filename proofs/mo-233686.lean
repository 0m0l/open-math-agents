import OMAStatements.S_mo_233686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233686.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Finite-index kernel trivialization of monodromy ρ : π →* Γ
    intro π Γ _ _ _ ρ
    have hdvd : ρ.ker.index ∣ Nat.card Γ := by
      have h1 : ρ.ker.index = Nat.card ρ.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
      rw [h1]
      exact Subgroup.card_subgroup_dvd_card ρ.range
    have hpos : 0 < Nat.card Γ := Nat.card_pos
    exact ⟨ρ.normal_ker, hdvd, Nat.le_of_dvd hpos hdvd, fun _ hg ↦ hg⟩
  · -- 2. Fiber-preserving automorphisms and their inverses
    intro S C φ f fC hcompat
    refine ⟨fun x y hxy ↦ by rw [hcompat x, hcompat y, hxy], fun x ↦ ?_⟩
    apply fC.injective
    rw [← hcompat (f.symm x), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · -- 3. Monodromy-compatibility subgroup of Aut(π)
    intro π Γ _ _ ρ Compat
    refine ⟨⟨1, fun g ↦ by simp⟩, ?_, ?_⟩
    · rintro α ⟨γ₁, h₁⟩ β ⟨γ₂, h₂⟩
      refine ⟨γ₁ * γ₂, fun g ↦ ?_⟩
      change ρ (α (β g)) = (γ₁ * γ₂) * ρ g * (γ₁ * γ₂)⁻¹
      rw [h₁ (β g), h₂ g]; group
    · rintro α ⟨γ, h⟩
      refine ⟨γ⁻¹, fun g ↦ ?_⟩
      have h' := h (α⁻¹ g)
      rw [show α (α⁻¹ g) = g from α.apply_symm_apply g] at h'
      calc ρ (α⁻¹ g) = γ⁻¹ * (γ * ρ (α⁻¹ g) * γ⁻¹) * γ := by group
        _ = γ⁻¹ * ρ g * (γ⁻¹)⁻¹ := by rw [← h']; group
  · -- 4. Possible cover degrees for |Γ| = 2, 4, 6
    intro π Γ _ _ _ ρ
    have hdvd : ρ.ker.index ∣ Nat.card Γ := by
      have h1 : ρ.ker.index = Nat.card ρ.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
      rw [h1]
      exact Subgroup.card_subgroup_dvd_card ρ.range
    refine ⟨fun h2 ↦ ?_, fun h4 ↦ ?_, fun h6 ↦ ?_⟩
    · rw [h2] at hdvd
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases ρ.ker.index <;> simp_all
    · rw [h4] at hdvd
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases ρ.ker.index <;> simp_all
    · rw [h6] at hdvd
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases ρ.ker.index <;> simp_all
