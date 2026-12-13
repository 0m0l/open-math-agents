import OMAStatements.S_arxiv_2308_11832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11832.main := by
  intro V _ _ Q h0 h2 Φ₂ Ψ
  dsimp only
  have hb : Real.sqrt (4 - Q ^ 2) ^ 2 = 4 - Q ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc : Q / 2 * (Q / 2) + Real.sqrt (4 - Q ^ 2) / 2 * (Real.sqrt (4 - Q ^ 2) / 2) = 1 := by
    nlinarith
  constructor
  · rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [show (Q / 2 * (Q / 2)) • Φ₂ + (Q / 2 * (Real.sqrt (4 - Q ^ 2) / 2)) • Ψ +
        ((Real.sqrt (4 - Q ^ 2) / 2 * (Real.sqrt (4 - Q ^ 2) / 2)) • Φ₂ -
          (Real.sqrt (4 - Q ^ 2) / 2 * (Q / 2)) • Ψ) =
        (Q / 2 * (Q / 2) + Real.sqrt (4 - Q ^ 2) / 2 * (Real.sqrt (4 - Q ^ 2) / 2)) • Φ₂ +
        (Q / 2 * (Real.sqrt (4 - Q ^ 2) / 2) - Real.sqrt (4 - Q ^ 2) / 2 * (Q / 2)) • Ψ by
      rw [add_smul, sub_smul]; abel]
    rw [hc, mul_comm (Q / 2), sub_self, zero_smul, add_zero, one_smul]
  · rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [show (Real.sqrt (4 - Q ^ 2) / 2 * (Q / 2)) • Φ₂ +
        (Real.sqrt (4 - Q ^ 2) / 2 * (Real.sqrt (4 - Q ^ 2) / 2)) • Ψ -
        ((Q / 2 * (Real.sqrt (4 - Q ^ 2) / 2)) • Φ₂ - (Q / 2 * (Q / 2)) • Ψ) =
        (Real.sqrt (4 - Q ^ 2) / 2 * (Q / 2) - Q / 2 * (Real.sqrt (4 - Q ^ 2) / 2)) • Φ₂ +
        (Q / 2 * (Q / 2) + Real.sqrt (4 - Q ^ 2) / 2 * (Real.sqrt (4 - Q ^ 2) / 2)) • Ψ by
      rw [add_smul, sub_smul]; abel]
    rw [hc, mul_comm (Q / 2), sub_self, zero_smul, zero_add, one_smul]
