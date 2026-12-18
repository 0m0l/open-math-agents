import OMAStatements.S_arxiv_2604_26000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q s _ st hst
  constructor
  · rintro ⟨L, f, hL, hf, h⟩
    refine ⟨st / L, f / L, by positivity, by positivity, ?_⟩
    have : s = L⁻¹ • (f • q - st • p) := by
      rw [← h]; simp [smul_smul, hL.ne']
    rw [this]
    simp only [smul_sub, smul_smul, smul_neg, div_eq_inv_mul]
    abel
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨st / a, b * (st / a), by positivity, by positivity, ?_⟩
    rw [h]
    simp only [smul_add, smul_neg, smul_smul]
    rw [show st / a * a = st by field_simp]
    abel_nf
    simp [mul_comm]
