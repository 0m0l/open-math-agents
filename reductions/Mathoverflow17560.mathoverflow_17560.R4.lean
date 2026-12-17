import FormalConjectures.Mathoverflow.«17560»

/-!
# Nonnegativity Proof and Rational-vs-Irrational Split of Mathoverflow 17560

Unconditionally proves `0 ≤ x` (since `x < 0` forces `0 < 2 ^ x < 1`, impossible for a
natural number) and discharges `x = 0`, splitting `x > 0` into rational `x` and irrational `x`.
-/

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R4

/-- Positive rational exponents `x > 0` with `2^x, 3^x ∈ ℕ`. -/
def H1 : Prop :=
  ∀ {x : ℝ}, 0 < x → (∃ q : ℚ, (q : ℝ) = x) →
    (∃ m : ℕ, (2 : ℝ) ^ x = m) → (∃ m : ℕ, (3 : ℝ) ^ x = m) → ∃ m : ℕ, x = m

/-- Positive irrational exponents `x > 0` with `2^x, 3^x ∈ ℕ`. -/
def H2 : Prop :=
  ∀ {x : ℝ}, 0 < x → Irrational x →
    (∃ m : ℕ, (2 : ℝ) ^ x = m) → (∃ m : ℕ, (3 : ℝ) ^ x = m) → ∃ m : ℕ, x = m

private lemma nonneg_of_two_rpow_nat {x : ℝ} (hx : ∃ m : ℕ, (2 : ℝ) ^ x = m) : 0 ≤ x := by
  by_contra hlt
  push Not at hlt
  rcases hx with ⟨m, hm⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have hlt1 : (2 : ℝ) ^ x < 1 := by
    calc (2 : ℝ) ^ x < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      _ = 1 := Real.rpow_zero 2
  rw [hm] at hpos hlt1
  have hm_pos : 0 < m := by exact_mod_cast hpos
  have hm_lt : m < 1 := by exact_mod_cast hlt1
  omega

theorem main : H1 → H2 → type_of% @Mathoverflow17560.mathoverflow_17560 := by
  intro h1 h2 x hx hx'
  have hx0 : 0 ≤ x := nonneg_of_two_rpow_nat hx
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · exact ⟨0, by norm_num⟩
  · by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
    · exact h1 hpos hrat hx hx'
    · exact h2 hpos hrat hx hx'

end OMA.R_Mathoverflow17560_mathoverflow_17560_R4
