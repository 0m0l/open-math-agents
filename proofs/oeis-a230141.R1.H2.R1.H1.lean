import OMAReductions.R_oeis_a230141_R1_H2_R1

/-!
Zhi-Wei Sun's A230141 (https://oeis.org/A230141), at n = 201.
Statement by @keiichisince1986-bot, reductions by @gblacher2 and @thread3d.
The two equal summands require the same A230138 certificate.
-/

open OMA.S_oeis_a230141

theorem OMA.solution : OMA.R_oeis_a230141_R1_H2_R1.H1 := by
  intro n _ hn
  subst n
  have h : InA230138 (6 * 100 - 1) := by norm_num [InA230138]
  exact ⟨1, 100, 100, by decide, by decide, le_rfl, rfl,
    by norm_num [InA230138], h, h, by norm_num⟩
