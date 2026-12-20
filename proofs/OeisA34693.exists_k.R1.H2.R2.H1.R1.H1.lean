import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2001 : ∀ m : ℕ, 2001 ≤ m → m ≤ 2500 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨23, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨16, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2501 : ∀ m : ℕ, 2501 ≤ m → m ≤ 3000 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨16, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ m : ℕ, 3001 ≤ m → m ≤ 3500 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨16, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ m : ℕ, 3501 ≤ m → m ≤ 4000 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨23, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨30, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨16, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)

end OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H1

open OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1.H1 := by
  intro m h1 h2 x0
  by_cases c2001 : m ≤ 2500
  · exact C2001 m (by omega) c2001 x0
  by_cases c2501 : m ≤ 3000
  · exact C2501 m (by omega) c2501 x0
  by_cases c3001 : m ≤ 3500
  · exact C3001 m (by omega) c3001 x0
  exact C3501 m (by omega) h2 x0
