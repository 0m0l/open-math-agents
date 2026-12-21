import OMAReductions.R_mo_450483_R1
import Mathlib

-- Reduction mo-450483.R1.H2.R1 of step mo-450483.R1.H2
-- Credit: @EleInsufficient

/-!
For a positive integral value n of the projective form a b (a² - b²),
look for a fourth root of -1 modulo n with a prescribed lift modulo 2n.
The search in H1 concerns adjacent fractions h/k and j/l bracketing
r/(2n). It can use the Euclidean algorithm without enumerating x and y.

The determinant bounds the error u = r k - 2 n h by 2 n / l.
The two denominator bounds put u⁴ + k⁴ strictly below 17 n.
The lift and the parity of k make its quotient by n odd.
H2 is a separate divisor gap, independent of the projective form:
an odd prime below 17 cannot divide r⁴ + 1, and if it divides
u⁴ + v⁴ it must divide both bases, hence its fourth power divides the sum.
-/

namespace OMA.R_mo_450483_R1_H2_R1

/-- Find a large jump in denominators of adjacent bounding fractions. -/
def H1 : Prop :=
  ∃ (a b : ℚ) (n r m h k j l : ℤ),
    b ≠ 0 ∧ 0 < n ∧ a * b * (a ^ 2 - b ^ 2) = (n : ℚ) ∧
    r ^ 4 + 1 = n * (2 * m + 1) ∧
    0 < k ∧ Odd k ∧ 2 * k ^ 4 < 17 * n ∧
    0 < l ∧ 32 * n ^ 3 < 17 * l ^ 4 ∧
    j * k - h * l = 1 ∧ 2 * n * h ≤ r * k ∧ r * l ≤ 2 * n * j

/-- Exclude the possible small odd excess factors, even for nonprimitive pairs. -/
def H2 : Prop :=
  ∀ n r u v q : ℤ, 0 < n → n ∣ r ^ 4 + 1 →
    0 < q → Odd q → q < 17 → u ^ 4 + v ^ 4 = n * q → q = 1

theorem main : H1 → H2 → OMA.R_mo_450483_R1.H2 := by
  intro search gap
  obtain ⟨a, b, n, r, m, h, k, j, l, hb, hn, hab, hr, hk, hodd, hsmall,
    hl, hlarge, hdet, hlo, hhi⟩ := search
  let u := r * k - 2 * n * h
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have herr : u * l ≤ 2 * n := by
    calc
      u * l = r * l * k - 2 * n * (h * l) := by dsimp only [u]; ring
      _ ≤ 2 * n * j * k - 2 * n * (h * l) :=
        sub_le_sub (mul_le_mul_of_nonneg_right hhi hk.le) le_rfl
      _ = 2 * n * (j * k - h * l) := by ring
      _ = 2 * n := by rw [hdet, mul_one]
  have hub : 2 * u ^ 4 < 17 * n := by
    apply (mul_lt_mul_iff_of_pos_right (show 0 < l ^ 4 by positivity)).mp
    calc
      2 * u ^ 4 * l ^ 4 = 2 * (u * l) ^ 4 := by ring
      _ ≤ 2 * (2 * n) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hu hl.le) herr 4) (by decide)
      _ = 32 * n ^ 3 * n := by ring
      _ < 17 * l ^ 4 * n := mul_lt_mul_of_pos_right hlarge hn
      _ = 17 * n * l ^ 4 := by ring
  let s := (u + r * k) * (u ^ 2 + (r * k) ^ 2)
  let q := (2 * m + 1) * k ^ 4 - 2 * h * s
  have hid : u ^ 4 + k ^ 4 = n * q := by
    calc
      _ = (r ^ 4 + 1) * k ^ 4 + (u - r * k) * s := by dsimp only [s]; ring
      _ = n * q := by rw [hr]; dsimp only [q, u, s]; ring
  have hqo : Odd q := by
    obtain ⟨t, ht⟩ := (show Odd (k ^ 4) from hodd.pow)
    refine ⟨m * k ^ 4 + t - h * s, ?_⟩
    dsimp only [q]
    rw [ht]
    ring
  have hqp : 0 < q := by
    by_contra! he
    have hnq := mul_nonpos_of_nonneg_of_nonpos hn.le he
    rw [← hid] at hnq
    exact (not_le_of_gt (show 0 < u ^ 4 + k ^ 4 by positivity)) hnq
  have hqt : q < 17 := by
    apply (mul_lt_mul_iff_of_pos_left hn).mp
    rw [← hid]
    linarith only [hsmall, hub]
  have hq := gap n r u k q hn ⟨2 * m + 1, hr⟩ hqp hqo hqt hid
  rw [hq, mul_one] at hid
  have hcast : (u : ℚ) ^ 4 + (k : ℚ) ^ 4 = (n : ℚ) := by exact_mod_cast hid
  refine ⟨(u : ℚ) / b, (k : ℚ) / b, a / b, ?_, ?_⟩
  · calc
      (a / b) ^ 3 - a / b = a * b * (a ^ 2 - b ^ 2) / b ^ 4 := by field_simp <;> ring
      _ = ((u : ℚ) ^ 4 + (k : ℚ) ^ 4) / b ^ 4 := by rw [hab, hcast]
      _ = _ := by rw [add_div, div_pow, div_pow]
  · rw [div_pow, div_pow, ← add_div, hcast]
    exact div_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero 4 hb)

end OMA.R_mo_450483_R1_H2_R1
