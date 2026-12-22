import OMAReductions.R_oeis_a072341_R1
open OMA.S_oeis_a072341
theorem OMA.solution : OMA.R_oeis_a072341_R1.H1 := λ n _ b => ((by decide +kernel : ∀ n < 61, 1 ≤ n → ∃ k < n + 1, 0 < k * sigma n ∧ (k * sigma n + 1).minFac = k * sigma n + 1) n (by omega) b).elim λ k h => ⟨k, by omega, Nat.prime_def_minFac.2 ⟨by omega, h.2.2⟩⟩
