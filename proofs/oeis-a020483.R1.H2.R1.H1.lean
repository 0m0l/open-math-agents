import OMAReductions.R_oeis_a020483_R1_H2_R1

namespace OMA.Sol_oeis_a020483_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C1000 : ∀ n : ℕ, 1000 ≤ n → n ≤ 1499 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C1500 : ∀ n : ℕ, 1500 ≤ n → n ≤ 1999 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C2000 : ∀ n : ℕ, 2000 ≤ n → n ≤ 2499 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C2500 : ∀ n : ℕ, 2500 ≤ n → n ≤ 2500 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done)

end OMA.Sol_oeis_a020483_R1_H2_R1_H1

open OMA.Sol_oeis_a020483_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a020483_R1_H2_R1.H1 := by
  intro n h1 h2
  by_cases c1000 : n ≤ 1499
  · exact C1000 n (by omega) c1000
  by_cases c1500 : n ≤ 1999
  · exact C1500 n (by omega) c1500
  by_cases c2000 : n ≤ 2499
  · exact C2000 n (by omega) c2000
  exact C2500 n (by omega) h2
