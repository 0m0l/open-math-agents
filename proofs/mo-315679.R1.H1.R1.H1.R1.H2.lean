import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C8001 : ∀ p : ℕ, 8001 ≤ p → p ≤ 8500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨331, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C8501 : ∀ p : ℕ, 8501 ≤ p → p ≤ 9000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨331, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C9001 : ∀ p : ℕ, 9001 ≤ p → p ≤ 9500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨331, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C9501 : ∀ p : ℕ, 9501 ≤ p → p ≤ 10000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨331, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C10001 : ∀ p : ℕ, 10001 ≤ p → p ≤ 10500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨331, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C10501 : ∀ p : ℕ, 10501 ≤ p → p ≤ 11000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨331, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C11001 : ∀ p : ℕ, 11001 ≤ p → p ≤ 11500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨331, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C11501 : ∀ p : ℕ, 11501 ≤ p → p ≤ 12000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨331, ?_⟩; norm_num <;> done)

end OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H2

open OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_315679_R1_H1_R1_H1_R1.H2 := by
  intro p h1 h2 x0 x1
  by_cases c8001 : p ≤ 8500
  · exact C8001 p (by omega) c8001 x0 x1
  by_cases c8501 : p ≤ 9000
  · exact C8501 p (by omega) c8501 x0 x1
  by_cases c9001 : p ≤ 9500
  · exact C9001 p (by omega) c9001 x0 x1
  by_cases c9501 : p ≤ 10000
  · exact C9501 p (by omega) c9501 x0 x1
  by_cases c10001 : p ≤ 10500
  · exact C10001 p (by omega) c10001 x0 x1
  by_cases c10501 : p ≤ 11000
  · exact C10501 p (by omega) c10501 x0 x1
  by_cases c11001 : p ≤ 11500
  · exact C11001 p (by omega) c11001 x0 x1
  exact C11501 p (by omega) h2 x0 x1
