import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ m : ℕ, 6001 ≤ m → m ≤ 6500 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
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
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨16, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨25, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ m : ℕ, 6501 ≤ m → m ≤ 7000 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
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
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨20, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨32, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨16, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨22, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ m : ℕ, 7001 ≤ m → m ≤ 7500 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨30, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨18, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨22, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ m : ℕ, 7501 ≤ m → m ≤ 8000 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨19, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨14, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨18, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨11, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨21, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨16, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨30, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨25, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨17, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨15, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨13, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨10, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨16, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨12, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · exact absurd x0 (by decide)

end OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H3

open OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1.H3 := by
  intro m h1 h2 x0
  by_cases c6001 : m ≤ 6500
  · exact C6001 m (by omega) c6001 x0
  by_cases c6501 : m ≤ 7000
  · exact C6501 m (by omega) c6501 x0
  by_cases c7001 : m ≤ 7500
  · exact C7001 m (by omega) c7001 x0
  exact C7501 m (by omega) h2 x0
