import OMAReductions.R_oeis_a230107_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a230107

theorem OMA.solution : OMA.R_oeis_a230107_R1_H2_R1.H1 := by
  intro n hn hle h3 h9
  have hr : n % 9 = 3 ∨ n % 9 = 6 := by omega
  generalize hk : n / 9 = k
  have hk' : k ≤ 33 := by omega
  rcases hr with hr | hr
  · have he : n = 9 * k + 3 := by omega
    subst n
    interval_cases k
    · exact ⟨0, 0, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 4, by decide⟩
    · exact ⟨0, 6, by decide⟩
    · exact ⟨0, 8, by decide⟩
    · exact ⟨6, 14, by decide⟩
    · exact ⟨0, 10, by decide⟩
    · exact ⟨4, 14, by decide⟩
    · exact ⟨4, 14, by decide⟩
    · exact ⟨0, 12, by decide⟩
    · exact ⟨2, 14, by decide⟩
    · exact ⟨2, 14, by decide⟩
    · exact ⟨0, 14, by decide⟩
    · exact ⟨0, 16, by decide⟩
    · exact ⟨0, 18, by decide⟩
    · exact ⟨6, 26, by decide⟩
    · exact ⟨0, 20, by decide⟩
    · exact ⟨4, 26, by decide⟩
    · exact ⟨3, 25, by decide⟩
    · exact ⟨0, 22, by decide⟩
    · exact ⟨2, 26, by decide⟩
    · exact ⟨1, 25, by decide⟩
    · exact ⟨0, 24, by decide⟩
    · exact ⟨0, 26, by decide⟩
    · exact ⟨0, 28, by decide⟩
    · exact ⟨7, 35, by decide⟩
    · exact ⟨0, 30, by decide⟩
    · exact ⟨5, 35, by decide⟩
    · exact ⟨4, 36, by decide⟩
    · exact ⟨0, 32, by decide⟩
    · exact ⟨3, 35, by decide⟩
    · exact ⟨2, 36, by decide⟩
    · exact ⟨0, 34, by decide⟩
    · exact ⟨1, 35, by decide⟩
  · have he : n = 9 * k + 6 := by omega
    subst n
    interval_cases k
    · exact ⟨0, 1, by decide⟩
    · exact ⟨0, 3, by decide⟩
    · exact ⟨0, 5, by decide⟩
    · exact ⟨0, 7, by decide⟩
    · exact ⟨7, 14, by decide⟩
    · exact ⟨0, 9, by decide⟩
    · exact ⟨5, 14, by decide⟩
    · exact ⟨0, 11, by decide⟩
    · exact ⟨3, 14, by decide⟩
    · exact ⟨3, 14, by decide⟩
    · exact ⟨0, 13, by decide⟩
    · exact ⟨1, 14, by decide⟩
    · exact ⟨0, 15, by decide⟩
    · exact ⟨0, 17, by decide⟩
    · exact ⟨7, 26, by decide⟩
    · exact ⟨0, 19, by decide⟩
    · exact ⟨5, 26, by decide⟩
    · exact ⟨0, 21, by decide⟩
    · exact ⟨3, 26, by decide⟩
    · exact ⟨2, 25, by decide⟩
    · exact ⟨0, 23, by decide⟩
    · exact ⟨1, 26, by decide⟩
    · exact ⟨0, 25, by decide⟩
    · exact ⟨0, 27, by decide⟩
    · exact ⟨8, 35, by decide⟩
    · exact ⟨0, 29, by decide⟩
    · exact ⟨6, 35, by decide⟩
    · exact ⟨0, 31, by decide⟩
    · exact ⟨4, 35, by decide⟩
    · exact ⟨3, 36, by decide⟩
    · exact ⟨0, 33, by decide⟩
    · exact ⟨2, 35, by decide⟩
    · exact ⟨1, 36, by decide⟩
    · omega
