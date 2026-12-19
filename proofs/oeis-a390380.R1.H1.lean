import OMAReductions.R_oeis_a390380_R1

/-!
`6563` is not `x ^ 2 + y ^ 2 - z ^ 2` with all three squares at most `6563`. Such squares force
`|x|, |y|, |z| ≤ 81`, and a finite check over `0 ≤ a, b, c ≤ 81` shows that
`a ^ 2 + b ^ 2 = 6563 + c ^ 2` has no solution.
-/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a390380_R1.H1 := by
  unfold OMA.R_oeis_a390380_R1.H1 OMA.S_oeis_a390380.exceptions
  simp only [Set.mem_ofPred_eq]
  rintro ⟨x, y, z, hx, hy, hz, h⟩
  have key : ∀ a < 82, ∀ b < 82, ∀ c < 82, a ^ 2 + b ^ 2 ≠ 6563 + c ^ 2 := by
    intro a ha
    interval_cases a <;> decide +kernel
  have bound : ∀ w : ℤ, w ^ 2 ≤ 6563 → w.natAbs < 82 := by
    intro w hw
    have h1 : (w.natAbs : ℤ) ^ 2 ≤ 6563 := by rwa [Int.natAbs_sq]
    have h2 : w.natAbs ^ 2 ≤ 6563 := by exact_mod_cast h1
    nlinarith
  refine key x.natAbs (bound x hx) y.natAbs (bound y hy) z.natAbs (bound z hz) ?_
  have e : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = ((6563 + z.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs, sq_abs, sq_abs]
    linarith
  exact_mod_cast e
