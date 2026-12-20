import OMAStatements.S_oeis_a273929

-- Reduction oeis-a273929.R1 of A273929: Numbers that are congruent to {5, 6, 7} mod 8 and are squarefree.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a273929_R1

/-- Every squarefree natural number congruent to 5 modulo 8 admits a non-2-torsion rational point
on the congruent number elliptic curve `y^2 = x^3 - n^2 x`. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 5 → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

/-- Every squarefree natural number congruent to 6 modulo 8 admits a non-2-torsion rational point
on the congruent number elliptic curve `y^2 = x^3 - n^2 x`. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 6 → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

/-- Every squarefree natural number congruent to 7 modulo 8 admits a non-2-torsion rational point
on the congruent number elliptic curve `y^2 = x^3 - n^2 x`. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 7 → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

lemma congruent_of_elliptic_point (n : ℕ) (hn : 0 < n) (x y : ℚ)
    (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    OMA.S_oeis_a273929.IsCongruentNumber n := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hy_pos : (0 : ℚ) < |y| := abs_pos.mpr hy
  have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hprod : (x ^ 2 - (n : ℚ) ^ 2) * x = y ^ 2 := by linarith
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, mul_zero] at hprod
    exact hy2_ne hprod.symm
  have hdiff : x ^ 2 - (n : ℚ) ^ 2 ≠ 0 := by
    intro hd0
    rw [hd0, zero_mul] at hprod
    exact hy2_ne hprod.symm
  have hx_pos : (0 : ℚ) < |x| := abs_pos.mpr hx
  have hdiff_pos : (0 : ℚ) < |x ^ 2 - (n : ℚ) ^ 2| := abs_pos.mpr hdiff
  refine ⟨hn, |x ^ 2 - (n : ℚ) ^ 2| / |y|, (2 * (n : ℚ) * |x|) / |y|, (x ^ 2 + (n : ℚ) ^ 2) / |y|,
    div_pos hdiff_pos hy_pos, div_pos (by positivity) hy_pos, div_pos (by positivity) hy_pos, ?_, ?_⟩
  · have hy_abs_ne : |y| ≠ 0 := ne_of_gt hy_pos
    field_simp [hy_abs_ne]
    rw [sq_abs, sq_abs]
    ring
  · have hy_abs_ne : |y| ≠ 0 := ne_of_gt hy_pos
    have habs_prod : |x ^ 2 - (n : ℚ) ^ 2| * |x| = y ^ 2 := by
      rw [← abs_mul, hprod, abs_of_nonneg (sq_nonneg y)]
    have hysq : |y| * |y| = y ^ 2 := by
      rw [← sq, sq_abs]
    calc
      (|x ^ 2 - (n : ℚ) ^ 2| / |y|) * ((2 * (n : ℚ) * |x|) / |y|) / 2
          = (n : ℚ) * (|x ^ 2 - (n : ℚ) ^ 2| * |x|) / (|y| * |y|) := by ring
      _ = (n : ℚ) * y ^ 2 / y ^ 2 := by rw [habs_prod, hysq]
      _ = (n : ℚ) := by field_simp [hy2_ne]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a273929.main := by
  intro h1 h2 h3 n ⟨hsq, hmod⟩
  have hn : 0 < n := by omega
  refine ⟨hsq, ?_⟩
  rcases hmod with h5 | h6 | h7
  · obtain ⟨x, y, hy, hcurve⟩ := h1 n hsq h5
    exact congruent_of_elliptic_point n hn x y hy hcurve
  · obtain ⟨x, y, hy, hcurve⟩ := h2 n hsq h6
    exact congruent_of_elliptic_point n hn x y hy hcurve
  · obtain ⟨x, y, hy, hcurve⟩ := h3 n hsq h7
    exact congruent_of_elliptic_point n hn x y hy hcurve

end OMA.R_oeis_a273929_R1
