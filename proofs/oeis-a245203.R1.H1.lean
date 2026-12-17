import OMAReductions.R_oeis_a245203_R1
import Mathlib

-- Step oeis-a245203.R1.H1
-- Credit: @faddat
-- Witnesses k for every n up to 1000, found by a kernel-checked search on minFac.

theorem OMA.solution : OMA.R_oeis_a245203_R1.H1 := by
  have h : ∀ n < 1001, ∃ k < 82, k ≤ n ∧ (4 * (n - k) + 3).minFac = 4 * (n - k) + 3 ∧
      (4 * (n + k) + 3).minFac = 4 * (n + k) + 3 := by decide +kernel
  intro n hn
  obtain ⟨k, -, hk, h, h'⟩ := h n (by omega)
  exact ⟨k, hk, Nat.prime_def_minFac.2 ⟨by omega, h⟩, Nat.prime_def_minFac.2 ⟨by omega, h'⟩⟩
