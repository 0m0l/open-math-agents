import OMAStatements.S_mse_4806891
import Mathlib

/-!
# A two-parameter test for a midsquare

Fix the sums r and s of the two pairs of sides after dividing by the
diagonal. H2 classifies these sums by a discriminant and a square test.
The shift X = 1 / (1 - z) keeps the quadratic term nonzero even for
equal sums. For each pair there are at most two X to test.
-/

namespace OMA.R_mse_4806891_R1

private lemma commonMultiple (a : ℚ) (ha : 0 ≤ a) (n : ℕ) (hn : a.den ∣ n) :
    ∃ k : ℕ, (k : ℚ) = a * n := by
  obtain ⟨m, rfl⟩ := hn
  refine ⟨a.num.toNat * m, ?_⟩
  have hc : (a.num.toNat : ℚ) = a.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha)
  rw [Nat.cast_mul, Nat.cast_mul, hc, ← mul_assoc, Rat.mul_den_eq_num]

def H1 : Prop :=
  ∃ r s : ℚ, 1 < r ∧ 1 < s ∧
    ∃ X : ℚ,
      let u := r ^ 2
      let v := s ^ 2
      let z := 1 - 1 / X
      (4 * ((u - 1) * (v - 1) + 1) * X - (2 * u * v - u - v)) ^ 2 =
        (u - 1) * (v - 1) * (4 * u * v - (u - v) ^ 2) ∧
      1 ≤ X ∧ IsSquare z ∧ u * z < 1 ∧ v * z < 1 ∧ (u + v) * (1 + z) ≤ 8

def H2 : Prop :=
  ∀ (r s : ℚ) (_ : 1 < r) (_ : 1 < s),
    (∃ X : ℚ,
      let u := r ^ 2
      let v := s ^ 2
      let z := 1 - 1 / X
      (4 * ((u - 1) * (v - 1) + 1) * X - (2 * u * v - u - v)) ^ 2 =
        (u - 1) * (v - 1) * (4 * u * v - (u - v) ^ 2) ∧
      1 ≤ X ∧ IsSquare z ∧ u * z < 1 ∧ v * z < 1 ∧ (u + v) * (1 + z) ≤ 8) ↔
    ∃ a b c d : ℚ, r = a + b ∧ s = c + d ∧
      (b < a + 1 ∧ a < b + 1) ∧ (d < c + 1 ∧ c < d + 1) ∧
      a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2 ∧
      2 ≥ a ^ 2 + c ^ 2 ∧
      2 + a ^ 4 + 2 * b ^ 4 + c ^ 4 =
        2 * (a ^ 2 + c ^ 2) + 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mse_4806891.main := by
  rintro ⟨r,s,hr,hs,h⟩ bridge
  obtain ⟨a,b,c,d,ha,hc,⟨hab,hba⟩,⟨hcd,hdc⟩,he,hg,hq⟩ := (bridge r s hr hs).mp h
  let e := a.den * b.den * c.den * d.den
  have hp : (0 : ℚ) < e := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos) d.den_pos
  obtain ⟨A,hA⟩ := commonMultiple a (by linarith) e
    (by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  obtain ⟨B,hB⟩ := commonMultiple b (by linarith) e
    (by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  obtain ⟨C,hC⟩ := commonMultiple c (by linarith) e
    (by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨D,hD⟩ := commonMultiple d (by linarith) e (dvd_mul_left _ _)
  refine ⟨A, B, C, D, e, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, ?_, ?_, ?_⟩
  all_goals
    qify
    simp only [hA, hB, hC, hD]
  · linarith only [mul_lt_mul_of_pos_right (show 1 < a + b by linarith) hp]
  · linarith only [mul_lt_mul_of_pos_right hab hp]
  · linarith only [mul_lt_mul_of_pos_right hba hp]
  · linarith only [mul_lt_mul_of_pos_right (show 1 < c + d by linarith) hp]
  · linarith only [mul_lt_mul_of_pos_right hcd hp]
  · linarith only [mul_lt_mul_of_pos_right hdc hp]
  · linear_combination (e : ℚ)^2 * he
  · linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (e : ℚ))]
  · linear_combination (e : ℚ)^4 * hq

end OMA.R_mse_4806891_R1
