import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C4001 : ∀ m : ℕ, 4001 ≤ m → m ≤ 4500 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m <;> first | (exfalso; revert x0; decide; done) | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨12, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨14, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨15, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨18, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨20, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨16, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨24, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨42, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨38, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨26, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C4501 : ∀ m : ℕ, 4501 ≤ m → m ≤ 5000 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m <;> first | (exfalso; revert x0; decide; done) | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨12, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨14, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨15, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨18, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨20, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨16, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨24, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨42, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨38, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨26, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C5001 : ∀ m : ℕ, 5001 ≤ m → m ≤ 5500 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m <;> first | (exfalso; revert x0; decide; done) | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨12, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨14, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨15, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨18, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨20, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨16, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨24, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨42, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨38, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨26, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C5501 : ∀ m : ℕ, 5501 ≤ m → m ≤ 6000 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m <;> first | (exfalso; revert x0; decide; done) | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨12, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨14, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨15, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨18, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨20, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨16, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨24, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨42, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨38, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨26, ?_, ?_⟩ <;> norm_num; done)

end OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H2

open OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1.H2 := by
  intro m h1 h2 x0
  by_cases c4001 : m ≤ 4500
  · exact C4001 m (by omega) c4001 x0
  by_cases c4501 : m ≤ 5000
  · exact C4501 m (by omega) c4501 x0
  by_cases c5001 : m ≤ 5500
  · exact C5001 m (by omega) c5001 x0
  exact C5501 m (by omega) h2 x0
