import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1

namespace OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C3001 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3500 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨109, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨157, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C3501 : ∀ n : ℕ, 3501 ≤ n → n ≤ 4000 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨109, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨157, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨109, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨157, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨109, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨157, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨109, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨157, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨109, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨157, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done)

end OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H1

open OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2
  by_cases c3001 : n ≤ 3500
  · exact C3001 n (by omega) c3001
  by_cases c3501 : n ≤ 4000
  · exact C3501 n (by omega) c3501
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001
  exact C5501 n (by omega) h2
