import OMAReductions.R_oeis_a337455_R1

/-!
# Proof of `oeis-a337455.R1.H1`: eventual natural linear bound implies global real linear bound

Given natural constants `C, N` such that `a n ≤ C * n` for all `n ≥ N`, set
`M := (Finset.range N).sup OMA.S_oeis_a337455.a` and choose the real constant `((C + M : ℕ) : ℝ)`.
For `n ≥ N`, `a n ≤ C * n ≤ (C + M) * n`; for `1 ≤ n < N`, `a n ≤ M ≤ M * n ≤ (C + M) * n`.
-/

theorem OMA.solution : OMA.R_oeis_a337455_R1.H1 := by
  rintro ⟨C, N, hCN⟩
  let M : ℕ := (Finset.range N).sup OMA.S_oeis_a337455.a
  refine ⟨((C + M : ℕ) : ℝ), fun n hn => ?_⟩
  have hnat : OMA.S_oeis_a337455.a n ≤ (C + M) * n := by
    by_cases hN : N ≤ n
    · exact (hCN n hN).trans (Nat.mul_le_mul_right n (Nat.le_add_right C M))
    · have hlt : n < N := Nat.lt_of_not_ge hN
      have hleM : OMA.S_oeis_a337455.a n ≤ M :=
        Finset.le_sup (f := OMA.S_oeis_a337455.a) (Finset.mem_range.mpr hlt)
      calc OMA.S_oeis_a337455.a n ≤ M := hleM
        _ = M * 1 := (Nat.mul_one M).symm
        _ ≤ M * n := Nat.mul_le_mul_left M hn
        _ ≤ (C + M) * n := Nat.mul_le_mul_right n (Nat.le_add_left M C)
  simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
