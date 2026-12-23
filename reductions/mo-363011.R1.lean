import OMAStatements.S_mo_363011
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/- Credit: @bigdegenenergy.
   The bounded-denominator case uses the gaps (2/5, 3/7) and (13/9, 3/2).
   The other hypothesis concerns only denominators outside the verified range. -/

namespace OMA.R_mo_363011_R1

private lemma exp_quartic (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |Real.exp x - (1 + x + x^2 / 2 + x^3 / 6 + x^4 / 24)| ≤ x^5 / 100 := by
  have h := Real.exp_bound (x := x) (n := 5) (by simpa [abs_of_nonneg hx] using hx')
    (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hx] at h
  convert h using 1 <;> ring

private lemma omega_bounds (w : ℝ) (hw : 0 < w) (he : w * Real.exp w = 1) :
    (0.56 : ℝ) < w ∧ w < 0.57 := by
  have h₁ := (abs_le.mp (exp_quartic 0.56 (by norm_num) (by norm_num))).2
  have h₂ := (abs_le.mp (exp_quartic 0.57 (by norm_num) (by norm_num))).1
  have ha : (0.56 : ℝ) * Real.exp 0.56 < 1 := by norm_num at h₁ ⊢; linarith
  have hb : (1 : ℝ) < 0.57 * Real.exp 0.57 := by norm_num at h₂ ⊢; linarith
  constructor
  · by_contra! hn
    have hmul : w * Real.exp w ≤ 0.56 * Real.exp 0.56 :=
      mul_le_mul hn (Real.exp_le_exp.mpr hn) (Real.exp_pos _).le (by norm_num)
    linarith
  · by_contra! hn
    have hmul : 0.57 * Real.exp 0.57 ≤ w * Real.exp w :=
      mul_le_mul hn (Real.exp_le_exp.mpr hn) (Real.exp_pos _).le hw.le
    linarith

private lemma exp_gap (w : ℝ) (ha : (0.56 : ℝ) < w) (hb : w < 0.57) :
    (2 : ℝ) / 5 < Real.exp (-(Real.pi * w) / 2) ∧
      Real.exp (-(Real.pi * w) / 2) < 3 / 7 := by
  have hp : (0 : ℝ) < w := by linarith
  have hm₁ : (3.14 : ℝ) * 0.56 < Real.pi * w := by
    gcongr <;> first | exact Real.pi_gt_d2 | positivity
  have hm₂ : Real.pi * w < (3.15 : ℝ) * 0.57 := by
    gcongr <;> first | exact Real.pi_lt_d2 | positivity
  have he₁ := (abs_le.mp (exp_quartic 0.87 (by norm_num) (by norm_num))).1
  have he₂ := (abs_le.mp (exp_quartic 0.9 (by norm_num) (by norm_num))).2
  have hl : (2 : ℝ) / 5 < Real.exp (-0.9) := by
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
    norm_num at he₂ ⊢
    linarith
  have hu : Real.exp (-0.87) < (3 : ℝ) / 7 := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]
    norm_num at he₁ ⊢
    linarith
  exact ⟨hl.trans (Real.exp_lt_exp.mpr (by linarith)),
    (Real.exp_lt_exp.mpr (by linarith)).trans hu⟩

private lemma rpow_gap (w : ℝ) (ha : (0.56 : ℝ) < w) (hb : w < 0.57) :
    (13 : ℝ) / 9 < Real.rpow 2 w ∧ Real.rpow 2 w < 3 / 2 := by
  have hp : (0 : ℝ) < w := by linarith
  have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 < 0.70 := by linarith [Real.log_two_lt_d9]
  have hlog : 0 < Real.log 2 := by linarith
  have hm₁ : (0.69 : ℝ) * 0.56 < Real.log 2 * w := by
    gcongr <;> positivity
  have hm₂ : Real.log 2 * w < (0.70 : ℝ) * 0.57 := by
    gcongr <;> positivity
  have he₁ := (abs_le.mp (exp_quartic 0.38 (by norm_num) (by norm_num))).1
  have he₂ := (abs_le.mp (exp_quartic 0.4 (by norm_num) (by norm_num))).2
  have h₁ : (13 : ℝ) / 9 < Real.exp 0.38 := by norm_num at he₁ ⊢; linarith
  have h₂ : Real.exp 0.4 < (3 : ℝ) / 2 := by norm_num at he₂ ⊢; linarith
  change 13 / 9 < (2 : ℝ) ^ w ∧ (2 : ℝ) ^ w < 3 / 2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨h₁.trans (Real.exp_lt_exp.mpr (by linarith)),
    (Real.exp_lt_exp.mpr (by linarith)).trans h₂⟩

/-- Cross-multiplication gives two positive integers; the Farey determinant
    makes their weighted sum equal to the denominator. -/
private lemma den_ge_add (q : ℚ) (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hdet : b * c - a * d = 1)
    (hlo : (a : ℝ) / (b : ℝ) < (q : ℝ))
    (hhi : (q : ℝ) < (c : ℝ) / (d : ℝ)) : b + d ≤ (q.den : ℤ) := by
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [Rat.cast_def] at hlo hhi
  have h₁ : a * (q.den : ℤ) < q.num * b := by
    exact_mod_cast (div_lt_div_iff₀ hb' hden).mp hlo
  have h₂ : q.num * d < c * (q.den : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hden hd').mp hhi
  have h₁' : 1 ≤ q.num * b - a * (q.den : ℤ) := by omega
  have h₂' : 1 ≤ c * (q.den : ℤ) - q.num * d := by omega
  calc
    b + d ≤ b * (c * (q.den : ℤ) - q.num * d) + d * (q.num * b - a * (q.den : ℤ)) := by
      simpa only [mul_one] using
        add_le_add (mul_le_mul_of_nonneg_left h₂' hb.le) (mul_le_mul_of_nonneg_left h₁' hd.le)
    _ = (b * c - a * d) * (q.den : ℤ) := by ring
    _ = (q.den : ℤ) := by rw [hdet, one_mul]

/-- No rational with reduced denominator at most ten represents either value. -/
def H1 : Prop :=
  ∀ ω : ℝ, 0 < ω → ω * Real.exp ω = 1 →
    ∀ q : ℚ, q.den ≤ 10 →
      Real.exp (-(Real.pi * ω) / 2) ≠ (q : ℝ) ∧ Real.rpow 2 ω ≠ (q : ℝ)

/-- The remaining rational candidates have reduced denominator strictly greater than ten. -/
def H2 : Prop :=
  ∀ ω : ℝ, 0 < ω → ω * Real.exp ω = 1 →
    ∀ q : ℚ, 10 < q.den →
      Real.exp (-(Real.pi * ω) / 2) ≠ (q : ℝ) ∧ Real.rpow 2 ω ≠ (q : ℝ)

theorem boundedDenominator : H1 := by
  intro w hw he q hq
  obtain ⟨ha, hb⟩ := omega_bounds w hw he
  obtain ⟨hx₁, hx₂⟩ := exp_gap w ha hb
  obtain ⟨hy₁, hy₂⟩ := rpow_gap w ha hb
  have hq' : (q.den : ℤ) ≤ 10 := by exact_mod_cast hq
  constructor
  · intro h
    rw [h] at hx₁ hx₂
    have := den_ge_add q 2 5 3 7 (by decide) (by decide) (by decide)
      (by simpa using hx₁) (by simpa using hx₂)
    omega
  · intro h
    rw [h] at hy₁ hy₂
    have := den_ge_add q 13 9 3 2 (by decide) (by decide) (by decide)
      (by simpa using hy₁) (by simpa using hy₂)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_363011.main := by
  intro hsmall hlarge ω hω he
  have excludes (q : ℚ) :
      Real.exp (-(Real.pi * ω) / 2) ≠ (q : ℝ) ∧ Real.rpow 2 ω ≠ (q : ℝ) := by
    rcases le_or_gt q.den 10 with hq | hq
    · exact hsmall ω hω he q hq
    · exact hlarge ω hω he q hq
  exact ⟨fun q => (excludes q).1, fun q => (excludes q).2⟩

end OMA.R_mo_363011_R1
