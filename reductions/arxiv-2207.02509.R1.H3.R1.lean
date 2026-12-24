import OMAReductions.R_arxiv_2207_02509_R1

-- Reduction arxiv-2207.02509.R1.H3.R1 of step arxiv-2207.02509.R1.H3
-- Credit: @Logic61

/-!
# Quartic models for the two non-reflecting charts

Parametrize the unit hyperbola in each chart, using different coordinates
to obtain a split quartic and a diagonal quartic. The equivalences work
for every positive rational p; the prime and congruence assumptions only
enter in the two remaining arithmetic problems. The nonvanishing conditions
keep the inverse maps defined and ensure strict inequality x > p.
-/

namespace OMA.R_arxiv_2207_02509_R1_H3_R1

private theorem split_chart {p : ℚ} (hp : 0 < p) :
    (∃ x u v w : ℚ, p < x ∧ x + p = p * u ^ 2 ∧ x = p * v ^ 2 ∧ x - p = 1 * w ^ 2) ↔
      ∃ t z : ℚ, t ≠ 0 ∧ z ≠ 0 ∧
        z ^ 2 = p * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1)) := by
  constructor
  · rintro ⟨x, u, v, w, hx, ha, hb, hc⟩
    have h : u ^ 2 - v ^ 2 = 1 := by
      apply mul_left_cancel₀ (ne_of_gt hp)
      linear_combination hb - ha
    have hw : w ≠ 0 := by
      intro e
      rw [e] at hc
      linarith
    let t := u + v
    have ht : t ≠ 0 := by
      have hh : t * (u - v) = 1 := by dsimp [t]; linear_combination h
      exact left_ne_zero_of_mul_eq_one hh
    have hv : 2 * t * v = t ^ 2 - 1 := by dsimp [t]; linear_combination -h
    refine ⟨t, 2 * t * w, ht, mul_ne_zero (mul_ne_zero two_ne_zero ht) hw, ?_⟩
    calc
      (2 * t * w) ^ 2 = p * ((2 * t * v) ^ 2 - 4 * t ^ 2) := by
        linear_combination 4 * t ^ 2 * (hb - hc)
      _ = _ := by rw [hv]; ring
  · rintro ⟨t, z, ht, hz, he⟩
    let v := (t ^ 2 - 1) / (2 * t)
    let u := (t ^ 2 + 1) / (2 * t)
    let w := z / (2 * t)
    have hw : w ≠ 0 := div_ne_zero hz (mul_ne_zero two_ne_zero ht)
    have hc : p * v ^ 2 - p = 1 * w ^ 2 := by
      dsimp [v, w]
      field_simp [ht]
      linear_combination -he
    refine ⟨p * v ^ 2, u, v, w, ?_, ?_, rfl, hc⟩
    · rw [← sub_pos, hc, one_mul]
      exact sq_pos_of_ne_zero hw
    · dsimp [u, v]
      field_simp [ht]
      ring

private theorem diagonal_chart {p : ℚ} (hp : 0 < p) :
    (∃ x u v w : ℚ, p < x ∧ x + p = 1 * u ^ 2 ∧ x = p * v ^ 2 ∧ x - p = p * w ^ 2) ↔
      ∃ q y : ℚ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ y ^ 2 = 2 * p * (q ^ 4 + 1) := by
  constructor
  · rintro ⟨x, u, v, w, hx, ha, hb, hc⟩
    have h : v ^ 2 - w ^ 2 = 1 := by
      apply mul_left_cancel₀ (ne_of_gt hp)
      linear_combination hc - hb
    have hw : w ≠ 0 := by
      intro e
      rw [e] at hc
      linarith
    let q := (v + 1) / w
    have h₁ : (v - 1) * q = w := by
      dsimp [q]
      field_simp [hw]
      linear_combination h
    have h₂ : q * w = v + 1 := div_mul_cancel₀ _ hw
    have hq : q ≠ 0 := by
      intro e
      rw [e, mul_zero] at h₁
      exact hw h₁.symm
    have hv : v * (q ^ 2 - 1) = q ^ 2 + 1 := by linear_combination q * h₁ + h₂
    have hs : q ^ 2 ≠ 1 := by
      intro e
      rw [e] at hv
      linarith
    refine ⟨q, (q ^ 2 - 1) * u, hq, hs, ?_⟩
    calc
      ((q ^ 2 - 1) * u) ^ 2 = p * ((v * (q ^ 2 - 1)) ^ 2 + (q ^ 2 - 1) ^ 2) := by
        linear_combination (q ^ 2 - 1) ^ 2 * (hb - ha)
      _ = _ := by rw [hv]; ring
  · rintro ⟨q, y, hq, hs, he⟩
    let v := (q ^ 2 + 1) / (q ^ 2 - 1)
    let u := y / (q ^ 2 - 1)
    let w := 2 * q / (q ^ 2 - 1)
    have hd : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hw : w ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hq) hd
    have hc : p * v ^ 2 - p = p * w ^ 2 := by
      dsimp [v, w]
      field_simp [hd]
      ring
    refine ⟨p * v ^ 2, u, v, w, ?_, ?_, rfl, hc⟩
    · rw [← sub_pos, hc]
      exact mul_pos hp (sq_pos_of_ne_zero hw)
    · dsimp [u, v]
      field_simp [hd]
      linear_combination -he

/-- A rational point on the split quartic gives one on the diagonal quartic. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 1 →
    (∃ t z : ℚ, t ≠ 0 ∧ z ≠ 0 ∧
      z ^ 2 = (p : ℚ) * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1))) →
      ∃ q y : ℚ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ y ^ 2 = 2 * (p : ℚ) * (q ^ 4 + 1)

/-- A rational point on the diagonal quartic gives one on the split quartic. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 1 →
    (∃ q y : ℚ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ y ^ 2 = 2 * (p : ℚ) * (q ^ 4 + 1)) →
      ∃ t z : ℚ, t ≠ 0 ∧ z ≠ 0 ∧
        z ^ 2 = (p : ℚ) * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1))

theorem main : H1 → H2 → OMA.R_arxiv_2207_02509_R1.H3 := by
  intro f g p hp hmod
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  exact (split_chart hp').trans
    ((Iff.intro (f p hp hmod) (g p hp hmod)).trans (diagonal_chart hp').symm)

end OMA.R_arxiv_2207_02509_R1_H3_R1

