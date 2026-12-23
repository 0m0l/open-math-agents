import OMAReductions.R_oeis_a394782_R1

/-!
# Proof of `oeis-a394782.R1.H1`

If `x` is the greatest element of `S n`, then `x = P / d + d` for some divisor `d ∣ P` of
`P = primorial (pr n) > 0`. Writing `P = d * k` with `1 ≤ d` and `1 ≤ k`, we have
`k + d ≤ d * k + 1 = P + 1`.
-/

theorem OMA.solution : OMA.R_oeis_a394782_R1.H1 := by
  intro n x hx
  rcases hx.1 with ⟨_, d, ⟨k, hk⟩, rfl⟩
  have hP : 0 < primorial (OMA.S_oeis_a394782.pr n) := primorial_pos _
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at hk
    omega
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hdiv : primorial (OMA.S_oeis_a394782.pr n) / d = k := by
    rw [hk, Nat.mul_div_right k (by omega : 0 < d)]
  rw [hdiv, hk]
  nlinarith
