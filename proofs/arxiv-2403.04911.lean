import OMAStatements.S_arxiv_2403_04911
import Mathlib

open OMA.S_arxiv_2403_04911

lemma OMA.P2403.apply {d : ℕ} (k x : Fin d → ℝ) :
    leray k x = x - ((k ⬝ᵥ k)⁻¹ * (k ⬝ᵥ x)) • k := by
  simp [leray, mul_smul]

lemma OMA.P2403.ker {d : ℕ} (k : Fin d → ℝ) (hk : k ≠ 0) :
    LinearMap.ker (leray k) = Submodule.span ℝ {k} := by
  have hkk : k ⬝ᵥ k ≠ 0 := by
    intro h
    exact hk (dotProduct_self_eq_zero.mp h)
  ext x
  rw [LinearMap.mem_ker, OMA.P2403.apply, Submodule.mem_span_singleton, sub_eq_zero]
  constructor
  · intro h
    exact ⟨_, h.symm⟩
  · rintro ⟨a, rfl⟩
    rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_comm (k ⬝ᵥ k)⁻¹ a, mul_assoc,
      inv_mul_cancel₀ hkk, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_04911.main := by
  intro d k hk
  refine ⟨OMA.P2403.ker k hk, ?_⟩
  have h := LinearMap.finrank_range_add_finrank_ker (leray k)
  rw [OMA.P2403.ker k hk, finrank_span_singleton hk, Module.finrank_fin_fun] at h
  omega
