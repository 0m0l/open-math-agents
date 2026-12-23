import OMAStatements.S_arxiv_1810_00022
import Mathlib

open Matrix.SpecialLinearGroup ModularGroup CongruenceSubgroup

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00022.main := by
  intro ℓ hp H hH
  have := Fact.mk hp
  by_cases h : H ≤ Gamma0 ℓ
  · exact Or.inl (le_antisymm h hH)
  right
  obtain ⟨g, hgH, hg0⟩ := Set.not_subset.mp h
  rw [SetLike.mem_coe, Gamma0_mem] at hg0
  have hT : ∀ m : ℤ, T ^ m ∈ Gamma0 ℓ := by
    intro m
    rw [Gamma0_mem, coe_T_zpow]
    simp
  set n : ℤ := ((-((g 1 1 : ℤ) : ZMod ℓ) * ((g 1 0 : ℤ) : ZMod ℓ)⁻¹).val : ℤ) with hn
  have key : g * T ^ n * S ∈ Gamma0 ℓ := by
    rw [Gamma0_mem]
    simp only [coe_mul, coe_T_zpow, coe_S, Matrix.mul_apply, Fin.sum_univ_two]
    simp [hn]
    rw [mul_left_comm, mul_inv_cancel₀ hg0, mul_one, neg_add_cancel]
  have hS : S ∈ H := by
    have h1 : g * T ^ n ∈ H := H.mul_mem hgH (hH (hT n))
    have h2 : g * T ^ n * S ∈ H := hH key
    have : S = (g * T ^ n)⁻¹ * (g * T ^ n * S) := by group
    rw [this]; exact H.mul_mem (H.inv_mem h1) h2
  have hT1 : T ∈ H := by simpa using hH (hT 1)
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact hS
  · exact hT1
