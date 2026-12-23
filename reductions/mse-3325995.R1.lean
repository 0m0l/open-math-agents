import OMAStatements.S_mse_3325995

namespace OMA.R_mse_3325995_R1

open OMA.S_mse_3325995

private lemma distToInt_le_abs (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| :=
  round_le x k

private lemma distToInt_pos_of_not_int (x : ℝ) (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    0 < distToInt x :=
  abs_pos.mpr (sub_ne_zero.mpr (hx (round x)))

/-- Non-integrality of Ramanujan's constant `exp (π * √163)`. -/
def H1 : Prop :=
  ∀ k : ℤ, Real.exp (Real.pi * Real.sqrt 163) ≠ (k : ℝ)

/-- For every `ε > 0`, some `exp (π * √n)` (`n > 0`) lies within `ε` of an integer. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ |Real.exp (Real.pi * Real.sqrt (n : ℝ)) - (k : ℝ)| < ε

theorem main : H1 → H2 → type_of% @OMA.S_mse_3325995.main := by
  intro h1 h2
  have hpos : 0 < distToInt (Real.exp (Real.pi * Real.sqrt 163)) :=
    distToInt_pos_of_not_int _ h1
  obtain ⟨n, k, hn, hk⟩ := h2 _ hpos
  exact ⟨n, hn, lt_of_le_of_lt (distToInt_le_abs _ k) hk⟩

end OMA.R_mse_3325995_R1
