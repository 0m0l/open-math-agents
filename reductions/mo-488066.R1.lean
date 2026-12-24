import OMAStatements.S_mo_488066

-- Credit: @bigdegenenergy

namespace OMA.R_mo_488066_R1

open OMA.S_mo_488066 (Constructible)

/-- Rational squared distances cannot double the cube, regardless of constructibility. -/
def H1 : Prop :=
  ∀ a b : ℂ, (∃ q : ℚ, (q : ℝ) = dist a b ^ 2) → dist a b ^ 3 ≠ 2

/-- The remaining geometric case: both points are constructible and their squared distance
is irrational. -/
def H2 : Prop :=
  ∀ a b : ℂ, Constructible a → Constructible b →
    Irrational (dist a b ^ 2) → dist a b ^ 3 ≠ 2

theorem rational_squared_distance_case : H1 := by
  intro a b hq hc
  obtain ⟨q, hq⟩ := hq
  have h4 : (q : ℝ) ^ 3 = 4 := calc
    (q : ℝ) ^ 3 = (dist a b ^ 3) ^ 2 := by rw [hq]; ring
    _ = 4 := by rw [hc]; norm_num
  have h4q : q ^ 3 = 4 := by exact_mod_cast h4
  have hd : q.den ^ 3 = 1 ^ 3 := by
    rw [← Rat.den_pow, h4q]
    decide
  have hden : q.den = 1 := Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) hd
  have hz : (q.num : ℚ) = q := Rat.coe_int_num_of_den_eq_one hden
  have hcast : (q.num : ℝ) = dist a b ^ 2 := by
    calc
      (q.num : ℝ) = (q : ℝ) := by exact_mod_cast hz
      _ = dist a b ^ 2 := hq
  have hnonneg : (0 : ℝ) ≤ (q.num : ℝ) := by rw [hcast]; positivity
  have h4z : (q.num : ℝ) ^ 3 = 4 := by rw [hcast, ← hq]; exact h4
  have hlo : (1 : ℝ) < (q.num : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 3 hnonneg
    rw [h4z]
    norm_num
  have hhi : (q.num : ℝ) < 2 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [h4z]
    norm_num
  have hlo' : (1 : ℤ) < q.num := by exact_mod_cast hlo
  have hhi' : q.num < (2 : ℤ) := by exact_mod_cast hhi
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_488066.main := by
  intro h1 h2 a b ha hb
  by_cases hr : ∃ q : ℚ, (q : ℝ) = dist a b ^ 2
  · exact h1 a b hr
  · exact h2 a b ha hb hr

end OMA.R_mo_488066_R1
