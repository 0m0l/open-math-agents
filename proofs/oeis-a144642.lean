import OMAStatements.S_oeis_a144642

-- Source: https://oeis.org/A144642
-- The witness is from OEIS. Earlier formal proofs by @agchua and @SystemSculpt.
-- Test the only possible square root for each triangular and Fibonacci pair.
set_option maxRecDepth 23000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a144642.main := by
  intro f
  obtain ⟨x,y,m,h⟩ := f 3970902 (by decide)
  have l : m < 34 := by
    by_contra! n
    have := Nat.fib_mono n
    have : Nat.fib 34 = 5702887 := by decide
    omega
  have g : y < 2818 := by
    by_contra! n
    have := Nat.mul_le_mul n (Nat.add_le_add_right n 1)
    omega
  have test : ∀ i < 34, ∀ j ∈ List.range 2818,
      let s := j*(j+1)/2+Nat.fib i
      (3970902-s).sqrt^2+s ≠ 3970902 := by
    intro i hi
    interval_cases i <;> decide +kernel
  apply test m l y (List.mem_range.mpr g)
  rw [show 3970902-(y*(y+1)/2+Nat.fib m)=x^2 by omega,Nat.sqrt_eq']
  omega
