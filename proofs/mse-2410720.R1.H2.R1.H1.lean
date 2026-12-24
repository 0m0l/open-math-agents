import OMAReductions.R_mse_2410720_R1_H2_R1

namespace OMA.Sol_mse_2410720_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2001 : ∀ m : ℕ, 2001 ≤ m → m ≤ 2150 → 
    ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime := by
  intro m h1 h2 
  interval_cases m
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨51, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨71, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨67, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨27, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num

end OMA.Sol_mse_2410720_R1_H2_R1_H1

open OMA.Sol_mse_2410720_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_2410720_R1_H2_R1.H1 := by
  intro m h1 h2 
  exact C2001 m (by omega) h2 
