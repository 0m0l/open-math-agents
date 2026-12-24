import OMAReductions.R_opg_multicolour_erdos_hajnal_conjecture_R1
import Mathlib

theorem OMA.solution : OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1.H1 := by
  intro h k m χ hk hm
  obtain ⟨t, ht, hcore⟩ := h k m χ hk hm
  refine ⟨((t : ℕ) : ℝ)⁻¹, by positivity, fun n col => ?_⟩
  rcases hcore n col with hc | ⟨S, hS, hcol⟩
  · exact Or.inl hc
  · refine Or.inr ⟨S, ?_, hcol⟩
    have h1 : (n : ℝ) ≤ (S.card : ℝ) ^ t := by exact_mod_cast hS
    calc (n : ℝ) ^ ((t : ℝ)⁻¹) ≤ ((S.card : ℝ) ^ t) ^ ((t : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (S.card : ℝ) := Real.pow_rpow_inv_natCast (by positivity) (by omega)
