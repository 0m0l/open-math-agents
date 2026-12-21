import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C4097 : ∀ p : ℕ, 4097 ≤ p → p ≤ 4596 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨283, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨151, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C4597 : ∀ p : ℕ, 4597 ≤ p → p ≤ 5096 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨283, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨151, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C5097 : ∀ p : ℕ, 5097 ≤ p → p ≤ 5596 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨283, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨151, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C5597 : ∀ p : ℕ, 5597 ≤ p → p ≤ 6096 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨283, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨151, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6097 : ∀ p : ℕ, 6097 ≤ p → p ≤ 6596 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨283, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨151, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6597 : ∀ p : ℕ, 6597 ≤ p → p ≤ 7096 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨283, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨151, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C7097 : ∀ p : ℕ, 7097 ≤ p → p ≤ 7596 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨283, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨151, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C7597 : ∀ p : ℕ, 7597 ≤ p → p ≤ 8000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨283, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨151, ?_⟩; norm_num <;> done) | (refine ⟨181, ?_⟩; norm_num <;> done)

end OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H1

open OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_315679_R1_H1_R1_H1_R1.H1 := by
  intro p h1 h2 x0 x1
  by_cases c4097 : p ≤ 4596
  · exact C4097 p (by omega) c4097 x0 x1
  by_cases c4597 : p ≤ 5096
  · exact C4597 p (by omega) c4597 x0 x1
  by_cases c5097 : p ≤ 5596
  · exact C5097 p (by omega) c5097 x0 x1
  by_cases c5597 : p ≤ 6096
  · exact C5597 p (by omega) c5597 x0 x1
  by_cases c6097 : p ≤ 6596
  · exact C6097 p (by omega) c6097 x0 x1
  by_cases c6597 : p ≤ 7096
  · exact C6597 p (by omega) c6597 x0 x1
  by_cases c7097 : p ≤ 7596
  · exact C7097 p (by omega) c7097 x0 x1
  exact C7597 p (by omega) h2 x0 x1
