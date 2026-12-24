import OMAReductions.R_oeis_a397526_R1

-- Seventeen choices of p cover all 200 inputs. Check the complement q = 6n - p
-- and both auxiliary primes with Mathlib's least-factor criterion.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a397526_R1.H1 := by
  have cover : ∀ i : Fin 200, ∃ p ∈ ([5, 23, 11, 113, 29, 131, 53, 191, 89,
      281, 359, 41, 431, 761, 3, 179, 491] : List ℕ),
      let m := 6 * (i.val + 1)
      let q := m - p
      q.Prime ∧ (4 * q + 1).Prime ∧ p.Prime ∧ (2 * p + 1).Prime ∧ m = p + q := by
    simp only [Nat.prime_def_minFac]
    decide +kernel
  intro n hn hpos
  obtain ⟨p, _, h⟩ := cover ⟨n - 1, by omega⟩
  simp only [Nat.sub_add_cancel hpos] at h
  exact ⟨p, 6 * n - p, h.2.2.1, h.1, h.2.2.2.2, h.2.2.2.1, h.2.1⟩
