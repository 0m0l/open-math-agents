import OMAStatements.S_oeis_a184674

-- Original proof: @hubertgabrys; statement: @Heart-galaxy.
-- Compute both floors by division of the integral numerator by four.
-- Independent extension of our earlier scaled-floor proof.
open OMA.S_oeis_a184674 in
theorem OMA.solution : type_of% @OMA.S_oeis_a184674.main := by
  intro n hn
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  let x : ℚ := ((n : ℚ)/2 - 1/(2*n))^2
  have hf : ⌊4*x⌋ = (n : ℤ)^2-2 := by
    rw [show 4*x = (n : ℚ)^2-2+1/(n : ℚ)^2 by dsimp [x]; field_simp; ring,
      Int.floor_eq_iff]
    push_cast
    have hu : 1/(n : ℚ)^2 < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
    constructor <;> linarith [show 0 ≤ 1/(n : ℚ)^2 by positivity]
  have hr : (n : ℤ)^2 % 4 ≤ 1 := by
    rcases Int.even_or_odd (n : ℤ) with ⟨k,h⟩ | ⟨k,h⟩ <;> rw [h] <;> ring_nf <;> omega
  unfold a b
  change (n : ℤ)+⌊x⌋ = _
  rw [← Int.cast_mul_floor_div_cancel_of_pos (n:=4) (by decide) x]
  norm_num only [Int.cast_ofNat]
  rw [hf, show (((n-1 : ℕ) : ℚ)^2+6*((n-1 : ℕ) : ℚ)+1)/4 =
    (((n : ℤ)^2+4*n-4 : ℤ) : ℚ)/(↑(4 : ℤ) : ℚ) by
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring,
    Int.floor_div_cast_of_nonneg (n:=4) (by decide), Int.floor_intCast]
  omega
