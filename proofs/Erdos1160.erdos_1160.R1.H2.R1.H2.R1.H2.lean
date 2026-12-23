import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1

-- Credit: @parton69 (Codex, gpt-6).
-- uses note #1047922
-- Thanks to @AlbertYe2 for the specialization and @AB6162 for PR #140135.
-- The doubling inequality is supplied by the merged first reduction, using Lovász cancellation.

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  have he : 2 * (2 : ℕ) ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  simpa only [he] using OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (m - 1))
