import OMAReductions.R_mo_325886_R1

/- Half-integer normalization for Hucht's matrix (MathOverflow 325886).
   The rational weights and choice of row and column factors are from reduction #160467.
   Desk plan #1308504. -/
namespace HuchtNormalization

private def weight (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range n, (2 * (k : ℚ) + 1) / (2 * (k + 1))

private lemma half_weight (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * (weight n : ℝ) * Real.Gamma ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [weight, -one_div, Real.Gamma_one_half_eq]
  | succ n ih =>
    have hw : weight (n + 1) = weight n * ((2 * (n : ℚ) + 1) / (2 * (n + 1))) :=
      Finset.prod_range_succ _ _
    push_cast
    rw [show (n : ℝ) + 1 + 1 / 2 = (n + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (show (n : ℝ) + 1 / 2 ≠ 0 by positivity), ih,
      Real.Gamma_add_one (show (n : ℝ) + 1 ≠ 0 by positivity), hw]
    push_cast
    field_simp

private lemma prefactor (i j : ℕ) :
    2 / Real.pi * (Real.Gamma ((i : ℝ) + 1 - 1 / 2) *
      Real.Gamma ((j : ℝ) + 1 + 1 / 2) /
      (Real.Gamma ((i : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1))) =
      (weight i : ℝ) * (2 * (j : ℝ) + 1) * (weight j : ℝ) := by
  rw [show (i : ℝ) + 1 - 1 / 2 = i + 1 / 2 by ring,
    show (j : ℝ) + 1 + 1 / 2 = (j + 1 / 2) + 1 by ring,
    Real.Gamma_add_one (show (j : ℝ) + 1 / 2 ≠ 0 by positivity),
    half_weight, half_weight]
  have hi := (Real.Gamma_pos_of_pos (show 0 < (i : ℝ) + 1 by positivity)).ne'
  have hj := (Real.Gamma_pos_of_pos (show 0 < (j : ℝ) + 1 by positivity)).ne'
  field_simp [hi, hj, Real.pi_ne_zero]
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

end HuchtNormalization

open HuchtNormalization

theorem OMA.solution : OMA.R_mo_325886_R1.H1 := by
  intro M q
  ext i j
  dsimp only [OMA.S_mo_325886.X]
  let entry : ℚ := weight i * ((i.val : ℚ) + 1/4) * ((2*(j.val : ℚ)+1) * weight j) /
    (((i.val : ℚ)+1/4)^2 - ((j.val : ℚ)+3/4)^2)
  change _ = (entry : ℝ) * q ^ (i.val+j.val+1)
  dsimp only [entry]
  rw [prefactor]
  push_cast
  rw [show (i.val : ℝ) + 1 - 3/4 = i.val + 1/4 by ring,
    show (j.val : ℝ) + 1 - 1/4 = j.val + 3/4 by ring]
  ring
