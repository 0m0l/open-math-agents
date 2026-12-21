import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨38, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨57, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨35, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨50, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨45, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨38, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨68, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨35, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨33, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨45, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨45, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨35, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨38, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨38, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨33, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨45, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨57, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨35, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨50, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨83, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨105, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨35, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨33, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9001 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9500 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨38, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨38, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨38, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9501 : ∀ n : ℕ, 9501 ≤ n → n ≤ 10000 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨45, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨33, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨35, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num

end OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H1_R1_H1

open OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro n h1 h2 x0
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 x0
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  by_cases c5501 : n ≤ 6000
  · exact C5501 n (by omega) c5501 x0
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0
  by_cases c7501 : n ≤ 8000
  · exact C7501 n (by omega) c7501 x0
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0
  by_cases c8501 : n ≤ 9000
  · exact C8501 n (by omega) c8501 x0
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001 x0
  exact C9501 n (by omega) h2 x0
