import OMAReductions.R_oeis_a092951_R1

-- Step oeis-a092951.R1.H2: hypothesis H2 of reduction oeis-a092951.R1
-- Credit: @58trgrgy2s-oss
-- H2: if s contains a prime p, the sup of its primes is ≥ p ≥ 2, hence ≠ 0.

theorem OMA.solution : OMA.R_oeis_a092951_R1.H2 := by
  rintro s ⟨p, hps, hp⟩
  have hle : p ≤ (s.filter Nat.Prime).sup id :=
    Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hps, hp⟩)
  have := hp.two_le
  omega
