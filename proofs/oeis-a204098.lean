import OMAStatements.S_oeis_a204098
import Mathlib

/-- Polynomial consequence of the Heron relation, with `p = (a+b+c)(a-b+c)`. -/
theorem a204098_key (a b c : ℚ)
    (h : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 16) :
    16 * c ^ 2 * b ^ 2 * ((a + b + c) * (a - b + c)) ^ 2 =
      (4 * ((a + b + c) * (a - b + c)) * c ^ 2 - ((a + b + c) * (a - b + c)) ^ 2 + 16) ^ 2
        + 64 * ((a + b + c) * (a - b + c)) ^ 2 := by
  linear_combination
    (4 * ((a + b + c) * (a - b + c)) ^ 2
      + 2 * ((a + b + c) * (a - b + c))
          * (4 * c ^ 2 - (a + b + c) * (a - b + c) + (-a + b + c) * (a + b - c))
      + (16 - (a + b + c) * (a - b + c) * ((-a + b + c) * (a + b - c)))) * h

/-- From a positive `p` satisfying the key relation to a point of the quartic with `-1 < x < 1`. -/
theorem a204098_forward_aux (c b p : ℚ) (hp : 0 < p)
    (hk : 16 * c ^ 2 * b ^ 2 * p ^ 2 = (4 * p * c ^ 2 - p ^ 2 + 16) ^ 2 + 64 * p ^ 2) :
    ∃ x y : ℚ, -1 < x ∧ x < 1 ∧ y ^ 2 =
      (c ^ 4 + 4) * x ^ 4 + 8 * c ^ 2 * x ^ 3 - 2 * (c ^ 4 - 4) * x ^ 2 - 8 * c ^ 2 * x
        + (c ^ 4 + 4) := by
  have hp4 : 0 < p + 4 := by linarith
  have hp4' : p + 4 ≠ 0 := ne_of_gt hp4
  refine ⟨(p - 4) / (p + 4), 16 * p * c * b / (p + 4) ^ 2, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hp4]; linarith
  · rw [div_lt_iff₀ hp4]; linarith
  · have e1 : (16 * p * c * b / (p + 4) ^ 2) ^ 2
        = 16 * (16 * c ^ 2 * b ^ 2 * p ^ 2) / (p + 4) ^ 4 := by
      field_simp
    have e2 : (c ^ 4 + 4) * ((p - 4) / (p + 4)) ^ 4 + 8 * c ^ 2 * ((p - 4) / (p + 4)) ^ 3
          - 2 * (c ^ 4 - 4) * ((p - 4) / (p + 4)) ^ 2 - 8 * c ^ 2 * ((p - 4) / (p + 4))
          + (c ^ 4 + 4)
        = 16 * ((4 * p * c ^ 2 - p ^ 2 + 16) ^ 2 + 64 * p ^ 2) / (p + 4) ^ 4 := by
      field_simp
      ring
    rw [e1, e2, hk]

theorem a204098_forward (c a b : ℚ) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    (h2 : c + a > b)
    (h : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 16) :
    ∃ x y : ℚ, -1 < x ∧ x < 1 ∧ y ^ 2 =
      (c ^ 4 + 4) * x ^ 4 + 8 * c ^ 2 * x ^ 3 - 2 * (c ^ 4 - 4) * x ^ 2 - 8 * c ^ 2 * x
        + (c ^ 4 + 4) :=
  a204098_forward_aux c b ((a + b + c) * (a - b + c))
    (mul_pos (by linarith) (by linarith)) (a204098_key a b c h)

/-- Positive sides with positive Heron product satisfy the strict triangle inequalities. -/
theorem a204098_tri (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 16) :
    a + b > c ∧ c + a > b ∧ c + b > a := by
  have hS : 0 < a + b + c := by linarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    have hZ : 0 ≤ -(a + b - c) := by linarith
    have hX : 0 < -a + b + c := by linarith
    have hY : 0 < a - b + c := by linarith
    nlinarith [mul_nonneg (mul_pos (mul_pos hS hX) hY).le hZ]
  · by_contra hn
    have hY : 0 ≤ -(a - b + c) := by linarith
    have hX : 0 < -a + b + c := by linarith
    have hZ : 0 < a + b - c := by linarith
    nlinarith [mul_nonneg (mul_pos (mul_pos hS hX) hZ).le hY]
  · by_contra hn
    have hX : 0 ≤ -(-a + b + c) := by linarith
    have hY : 0 < a - b + c := by linarith
    have hZ : 0 < a + b - c := by linarith
    nlinarith [mul_nonneg (mul_pos (mul_pos hS hY) hZ).le hX]

/-- The Heron product of the triangle built from a point of the quartic, as a rational identity. -/
theorem a204098_heron_alg (c x : ℚ) (hc : c ≠ 0) (hw : 1 - x ^ 2 ≠ 0) :
    ((2 * (1 + x ^ 2) / (c * (1 - x ^ 2)) + c) ^ 2
        - ((c ^ 4 + 4) * x ^ 4 + 8 * c ^ 2 * x ^ 3 - 2 * (c ^ 4 - 4) * x ^ 2 - 8 * c ^ 2 * x
            + (c ^ 4 + 4)) / (c * (1 - x ^ 2)) ^ 2)
      * (((c ^ 4 + 4) * x ^ 4 + 8 * c ^ 2 * x ^ 3 - 2 * (c ^ 4 - 4) * x ^ 2 - 8 * c ^ 2 * x
            + (c ^ 4 + 4)) / (c * (1 - x ^ 2)) ^ 2
        - (2 * (1 + x ^ 2) / (c * (1 - x ^ 2)) - c) ^ 2) = 16 := by
  field_simp
  ring

theorem a204098_backward (c x y : ℚ) (hc : 0 < c) (hx1 : -1 < x) (hx2 : x < 1)
    (hy : y ^ 2 = (c ^ 4 + 4) * x ^ 4 + 8 * c ^ 2 * x ^ 3 - 2 * (c ^ 4 - 4) * x ^ 2
      - 8 * c ^ 2 * x + (c ^ 4 + 4)) :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a + b > c ∧ c + a > b ∧ c + b > a ∧
      (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 16 := by
  have hw : 0 < 1 - x ^ 2 := by nlinarith
  have hcw : 0 < c * (1 - x ^ 2) := mul_pos hc hw
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    nlinarith [sq_nonneg (c ^ 2 * (1 - x ^ 2) - 4 * x), mul_pos hw hw]
  obtain ⟨a, ha_def⟩ : ∃ a : ℚ, a = 2 * (1 + x ^ 2) / (c * (1 - x ^ 2)) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℚ, b = |y| / (c * (1 - x ^ 2)) := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [ha_def]
    exact div_pos (by positivity) hcw
  have hb : 0 < b := by
    rw [hb_def]
    exact div_pos (abs_pos.mpr hy0) hcw
  have hb2 : b ^ 2 = ((c ^ 4 + 4) * x ^ 4 + 8 * c ^ 2 * x ^ 3 - 2 * (c ^ 4 - 4) * x ^ 2
      - 8 * c ^ 2 * x + (c ^ 4 + 4)) / (c * (1 - x ^ 2)) ^ 2 := by
    rw [hb_def, div_pow, sq_abs, hy]
  have hH : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 16 := by
    have e : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)
        = ((a + c) ^ 2 - b ^ 2) * (b ^ 2 - (a - c) ^ 2) := by ring
    rw [e, hb2, ha_def]
    exact a204098_heron_alg c x (ne_of_gt hc) (ne_of_gt hw)
  obtain ⟨t1, t2, t3⟩ := a204098_tri a b c ha hb hc hH
  exact ⟨a, b, ha, hb, t1, t2, t3, hH⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a204098.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    have hc : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    unfold OMA.S_oeis_a204098.HasTriangle OMA.S_oeis_a204098.quartic
    constructor
    · rintro ⟨a, b, ha, hb, h1, h2, h3, hH⟩
      exact a204098_forward (n : ℚ) a b hc ha hb h2 hH
    · rintro ⟨x, y, hx1, hx2, hy⟩
      exact a204098_backward (n : ℚ) x y hc hx1 hx2 hy
  · unfold OMA.S_oeis_a204098.HasTriangle
    refine ⟨401 / 858, 4097 / 858, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
