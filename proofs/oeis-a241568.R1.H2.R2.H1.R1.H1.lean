import OMAReductions.R_oeis_a241568_R1_H2_R2_H1_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, a finite check. In (3194, 5168] the congruence
-- conditions leave 15 values of p; 11 are composite, and the primes 3769, 4729, 4801, 4969
-- each fail the Jacobi test (p | 17) = 1 (also (p | 21) or (p | 55), 21 = fib 8, 55 = fib 10).
-- So the hypotheses are never met and H1 holds.

namespace A241568Step

/-- Boolean form of the congruence filter: a value passing it is one of the 15 listed. -/
def chk (p : ℕ) : Bool :=
  decide (p = 3241 ∨ p = 3409 ∨ p = 3481 ∨ p = 3649 ∨ p = 3721 ∨ p = 3769 ∨ p = 3961 ∨
    p = 4081 ∨ p = 4369 ∨ p = 4489 ∨ p = 4681 ∨ p = 4729 ∨ p = 4801 ∨ p = 4969 ∨ p = 5041) ||
  !(decide (3194 < p) && decide (p % 24 = 1) && decide (p % 5 = 1 ∨ p % 5 = 4) &&
    decide (p % 13 = 1 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12))

theorem chk_all : (List.range 5169).all chk = true := by decide +kernel

end A241568Step

theorem OMA.solution : OMA.R_oeis_a241568_R1_H2_R2_H1_R1.H1 := by
  intro p hp hlo hhi h24 h5 h13 hfib h17 h61
  have h13' : p % 13 = 1 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨
      p % 13 = 12 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h13
  have hc := List.all_eq_true.1 A241568Step.chk_all p (List.mem_range.2 (by omega))
  unfold A241568Step.chk at hc
  have hd : (decide (3194 < p) && decide (p % 24 = 1) && decide (p % 5 = 1 ∨ p % 5 = 4) &&
      decide (p % 13 = 1 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨
        p % 13 = 12)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hlo, h24⟩, h5⟩, h13'⟩
  rw [hd] at hc
  simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  first
    | (exfalso; revert hp; norm_num; done)
    | (norm_num at h17; done)
    | (have h := hfib 8 (by simp); rw [show Nat.fib 8 = 21 by rfl] at h; norm_num at h; done)
    | (have h := hfib 10 (by simp); rw [show Nat.fib 10 = 55 by rfl] at h; norm_num at h; done)
    | (exfalso
       haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
       rw [jacobiSym.mod_left, ← legendreSym.to_jacobiSym,
         legendreSym.eq_one_iff _ (by decide)] at h17
       revert h17
       unfold IsSquare
       decide)
