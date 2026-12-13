import OMAReductions.R_oeis_a078173_R1

-- Step oeis-a078173.R1.H2: largest middle coordinate over Sol is 2*n
-- Credit: adapted from @xor2k (oeis-a078173) and @Ciphore (R1.H1)

open OMA.S_oeis_a078173

theorem OMA.solution : OMA.R_oeis_a078173_R1.H2 := by
  intro n hn
  refine ⟨⟨1, 2 * n + 1, by omega, by omega, by nlinarith, by ring⟩, ?_⟩
  rintro s ⟨r, t, hr, hrs, hst, heq⟩
  by_contra! hc
  have hrs_gt : n < r * s := by
    by_contra hle
    push_neg at hle
    nlinarith [Nat.mul_le_mul_right t hle]
  have hsum : r + s ≤ r * s + 1 := by nlinarith
  nlinarith [Nat.mul_le_mul_right (n * n) hrs_gt,
    Nat.mul_le_mul_left n hsum, Nat.mul_le_mul_left r hc,
    show r * s * t = n * (r + s + t) from heq]
