import OMAReductions.R_oeis_a053289_R1

/-!
# The diagonal case of Pillai's equation

If `x ^ 2 - y ^ 2 = k ≥ 1` in `ℕ`, then `y < x`, so `x ^ 2 - y ^ 2 = (x - y) * (x + y) ≥ x + y`,
and `x + y > x`. Hence `x ≤ k`.
-/

namespace OMA.R_oeis_a053289_R1.H2Proof

theorem main : OMA.R_oeis_a053289_R1.H2 := by
  intro k x y hk hx hy h
  have hyx : y < x := by
    by_contra hc
    have : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 2
    omega
  obtain ⟨d, rfl⟩ : ∃ d, x = y + 1 + d := ⟨x - (y + 1), by omega⟩
  have e : (y + 1 + d) ^ 2 = y ^ 2 + (2 * y * (d + 1) + (d + 1) ^ 2) := by ring
  rw [e, Nat.add_sub_cancel_left] at h
  nlinarith

end OMA.R_oeis_a053289_R1.H2Proof

theorem OMA.solution : OMA.R_oeis_a053289_R1.H2 := OMA.R_oeis_a053289_R1.H2Proof.main
