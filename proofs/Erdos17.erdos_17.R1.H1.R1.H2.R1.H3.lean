import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1

namespace OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C9001 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9500 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨101, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨151, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨103, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C9501 : ∀ n : ℕ, 9501 ≤ n → n ≤ 10000 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨101, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨151, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨103, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C10001 : ∀ n : ℕ, 10001 ≤ n → n ≤ 10500 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨101, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨151, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨103, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C10501 : ∀ n : ℕ, 10501 ≤ n → n ≤ 11000 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨101, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨151, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨103, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C11001 : ∀ n : ℕ, 11001 ≤ n → n ≤ 11500 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨101, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨151, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨103, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C11501 : ∀ n : ℕ, 11501 ≤ n → n ≤ 12000 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨101, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨151, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨103, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done)

end OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H3

open OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1.H3 := by
  intro n h1 h2
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001
  by_cases c9501 : n ≤ 10000
  · exact C9501 n (by omega) c9501
  by_cases c10001 : n ≤ 10500
  · exact C10001 n (by omega) c10001
  by_cases c10501 : n ≤ 11000
  · exact C10501 n (by omega) c10501
  by_cases c11001 : n ≤ 11500
  · exact C11001 n (by omega) c11001
  exact C11501 n (by omega) h2
