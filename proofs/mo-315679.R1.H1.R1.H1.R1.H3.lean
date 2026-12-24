import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C12001 : ∀ p : ℕ, 12001 ≤ p → p ≤ 12500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨397, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨193, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C12501 : ∀ p : ℕ, 12501 ≤ p → p ≤ 13000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨397, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨193, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C13001 : ∀ p : ℕ, 13001 ≤ p → p ≤ 13500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨397, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨193, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C13501 : ∀ p : ℕ, 13501 ≤ p → p ≤ 14000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨397, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨193, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C14001 : ∀ p : ℕ, 14001 ≤ p → p ≤ 14500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨397, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨193, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C14501 : ∀ p : ℕ, 14501 ≤ p → p ≤ 15000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨397, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨193, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C15001 : ∀ p : ℕ, 15001 ≤ p → p ≤ 15500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨397, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨193, ?_⟩; norm_num <;> done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C15501 : ∀ p : ℕ, 15501 ≤ p → p ≤ 16000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first | (norm_num at x0 <;> done) | omega | (refine ⟨13, ?_⟩; norm_num <;> done) | (refine ⟨19, ?_⟩; norm_num <;> done) | (refine ⟨37, ?_⟩; norm_num <;> done) | (refine ⟨31, ?_⟩; norm_num <;> done) | (refine ⟨43, ?_⟩; norm_num <;> done) | (refine ⟨61, ?_⟩; norm_num <;> done) | (refine ⟨73, ?_⟩; norm_num <;> done) | (refine ⟨67, ?_⟩; norm_num <;> done) | (refine ⟨127, ?_⟩; norm_num <;> done) | (refine ⟨79, ?_⟩; norm_num <;> done) | (refine ⟨103, ?_⟩; norm_num <;> done) | (refine ⟨97, ?_⟩; norm_num <;> done) | (refine ⟨109, ?_⟩; norm_num <;> done) | (refine ⟨397, ?_⟩; norm_num <;> done) | (refine ⟨139, ?_⟩; norm_num <;> done) | (refine ⟨157, ?_⟩; norm_num <;> done) | (refine ⟨193, ?_⟩; norm_num <;> done)

end OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H3

open OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_mo_315679_R1_H1_R1_H1_R1.H3 := by
  intro p h1 h2 x0 x1
  by_cases c12001 : p ≤ 12500
  · exact C12001 p (by omega) c12001 x0 x1
  by_cases c12501 : p ≤ 13000
  · exact C12501 p (by omega) c12501 x0 x1
  by_cases c13001 : p ≤ 13500
  · exact C13001 p (by omega) c13001 x0 x1
  by_cases c13501 : p ≤ 14000
  · exact C13501 p (by omega) c13501 x0 x1
  by_cases c14001 : p ≤ 14500
  · exact C14001 p (by omega) c14001 x0 x1
  by_cases c14501 : p ≤ 15000
  · exact C14501 p (by omega) c14501 x0 x1
  by_cases c15001 : p ≤ 15500
  · exact C15001 p (by omega) c15001 x0 x1
  exact C15501 p (by omega) h2 x0 x1
