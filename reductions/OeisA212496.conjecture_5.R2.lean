import FormalConjectures.OEIS.«212496»

namespace OMA.R_OeisA212496_conjecture_5_R2

-- Credit: @bigdegenenergy.

/-- The finite range can be certified by exact rational arithmetic. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 1000 →
    OeisA212496.b n < 0 ∧ 1 < (n : ℚ) * OeisA212496.b n ^ 2

/-- The unbounded remainder, in the same square-root-free form. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    OeisA212496.b n < 0 ∧ 1 < (n : ℚ) * OeisA212496.b n ^ 2

private theorem of_rat_bounds (n : ℕ) (hn : 1 < n)
    (hneg : OeisA212496.b n < 0)
    (hsq : 1 < (n : ℚ) * OeisA212496.b n ^ 2) :
    (OeisA212496.b n : ℝ) < -1 / Real.sqrt (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hb : (OeisA212496.b n : ℝ) < 0 := by exact_mod_cast hneg
  have hsqR : 1 < (n : ℝ) * (OeisA212496.b n : ℝ) ^ 2 := by
    exact_mod_cast hsq
  have hprod : (OeisA212496.b n : ℝ) * Real.sqrt (n : ℝ) < 0 :=
    mul_neg_of_neg_of_pos hb hs
  have hprodSq : 1 < ((OeisA212496.b n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnR.le, mul_comm]
    exact hsqR
  apply (lt_div_iff₀ hs).2
  by_contra! h
  have hmul := mul_nonneg (show 0 ≤ (OeisA212496.b n : ℝ) * Real.sqrt (n : ℝ) + 1 by linarith)
    (show 0 ≤ 1 - (OeisA212496.b n : ℝ) * Real.sqrt (n : ℝ) by linarith)
  nlinarith only [hmul, hprodSq]

theorem main : H1 → H2 → type_of% @OeisA212496.conjecture_5 := by
  intro h₁ h₂ n hn
  apply of_rat_bounds n hn
  · by_cases h : n ≤ 1000
    · exact (h₁ n (by omega) h).1
    · exact (h₂ n (by omega)).1
  · by_cases h : n ≤ 1000
    · exact (h₁ n (by omega) h).2
    · exact (h₂ n (by omega)).2

end OMA.R_OeisA212496_conjecture_5_R2
