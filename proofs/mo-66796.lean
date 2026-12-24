import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq hqQ h3 h4
  by_contra hcon
  push Not at hcon
  have hq0 : (0:ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hQ2 : (0:ℝ) < Q ^ 2 := by positivity
  have hq2 : (q:ℝ) ^ 2 ≤ Q ^ 2 := by
    exact pow_le_pow_left₀ hq0.le hqQ 2
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hu
  set L : ℝ := (u:ℝ) * (α / β) + v + γ / β with hL
  have hΛ : (u : ℝ) * α + (v : ℝ) * β + γ = β * L := by
    rw [hL]
    field_simp
  have hβ' : 0 < |β| := abs_pos.mpr hβ
  have hLlt : |L| < 1 / Q ^ 2 := by
    rw [hΛ, abs_mul, div_eq_mul_one_div] at hcon
    exact lt_of_mul_lt_mul_left hcon hβ'.le
  have key : ∀ x B : ℝ, 0 ≤ x → x < B / Q ^ 2 → 0 ≤ B → (q:ℝ)^2 * x < B := by
    intro x B hx hxB hB
    have e1 : x * Q ^ 2 < B := (lt_div_iff₀ hQ2).mp hxB
    have e2 : (q:ℝ)^2 * x ≤ Q^2 * x := mul_le_mul_of_nonneg_right hq2 hx
    nlinarith
  have k1 : (q:ℝ)^2 * |L| < 1 := key _ 1 (abs_nonneg _) hLlt (by norm_num)
  have k2 : (q:ℝ)^2 * |θ₁ - α / β| < 1/100 := by
    refine key _ (1/100) (abs_nonneg _) ?_ (by norm_num)
    have e : (1:ℝ) / 100 / Q ^ 2 = 1 / (100 * Q ^ 2) := by
      rw [div_div]
    rw [e]
    exact h1
  have k3 : (q:ℝ)^2 * |θ₂ - γ / β| < 1 := key _ 1 (abs_nonneg _) h2 (by norm_num)
  have k4 : (q:ℝ)^2 * |θ₁ - (p : ℝ) / q| < 1 := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ)^2)).mp h3
    linarith
  have hid : (q:ℝ) * θ₂ - ((-(u * p + q * v) : ℤ) : ℝ)
      = (q:ℝ) * L + (q:ℝ) * u * (θ₁ - α / β) + (-((u:ℝ) * q * (θ₁ - (p : ℝ) / q)))
        + (q:ℝ) * (θ₂ - γ / β) := by
    rw [hL]
    push_cast
    field_simp
    ring
  have hr := round_le ((q:ℝ) * θ₂) (-(u * p + q * v) : ℤ)
  rw [hid] at hr
  have tri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    have t1 := abs_add_le (a + b + c) d
    have t2 := abs_add_le (a + b) c
    have t3 := abs_add_le a b
    linarith
  have hr2 := le_trans hr (tri _ _ _ _)
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos hq0] at hr2
  have hr3 := mul_le_mul_of_nonneg_left hr2 hq0.le
  have m2 : |(u:ℝ)| * ((q:ℝ)^2 * |θ₁ - α / β|) ≤ A * (1/100) :=
    mul_le_mul hu k2.le (by positivity) hA
  have m4 : |(u:ℝ)| * ((q:ℝ)^2 * |θ₁ - (p : ℝ) / q|) ≤ A * 1 :=
    mul_le_mul hu k4.le (by positivity) hA
  nlinarith [h4, hr3, k1, k3, m2, m4]
