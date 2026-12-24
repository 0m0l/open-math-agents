import OMAReductions.R_RiemannHypothesis_robin_criterion_R2
import Mathlib

-- Reduction RiemannHypothesis.robin_criterion.R2.H2.R1 of step RiemannHypothesis.robin_criterion.R2.H2
-- Credit: @lee-pedri
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/reductions/RiemannHypothesis.robin_criterion.R1.H1.R3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/reductions/RiemannHypothesis.robin_criterion.R1.H1.R3.H2.R2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/reductions/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/reductions/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)

/-!
# Complete four-part decomposition of Robin's criterion on even abundant integers

This reduces `OMA.R_RiemannHypothesis_robin_criterion_R2.H2` (the equivalence between the Riemann
Hypothesis and Robin's inequality on even abundant integers `n > 5040`) into four independent
components, each fitting within the single-file submission cap:

* `H1`: Robin's finite-range bound (`5040 < n`, `log n < 74500`), the weighted prime-cost
  comparison for `log n ≥ 74500`, and the lcm transfer bound for Nicolas's oscillation.
* `H2`: Mertens's partial summation with one-sided Euler correction and Nicolas's upper comparison
  between the finite Mertens product and the Chebyshev psi-error tail.
* `H3`: The critical-line zero expansion of `-ζ'/ζ` under the Riemann Hypothesis.
* `H4`: Negative Omega excursions of Nicolas's prime-power error integral when RH fails.

Together `H1`, `H2`, `H3` establish the forward implication `RH → Robin` for all `n > 5040`, while
`H1`, `H2`, `H4` produce arbitrarily large even abundant `n = lcm(1, ..., P) > 5040` violating
Robin's inequality when `¬ RH`, closing `R2.H2` and therefore `RiemannHypothesis.robin_criterion`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R2_H2_R1

open Real Finset Filter MeasureTheory Set Asymptotics
open scoped ArithmeticFunction.sigma Topology

/-- Finite-range Robin bound, weighted prime-cost comparison for large `n`, and lcm transfer for
Nicolas's oscillation. -/
def H1 : Prop :=
  (∀ n : ℕ, 5040 < n → log n < 74500 →
    (σ 1 n : ℝ) < (exp eulerMascheroniConstant) * n * log (log n)) ∧
  ((∃ M : ℝ, (∀ S : Finset ℕ, M - eulerMascheroniConstant ≤
        ∑ p ∈ S, if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
      ∀ x : ℝ, 2 ≤ x →
        IntegrableOn (fun t : ℝ => (Chebyshev.theta t - t) *
          ((1 / log t + 1 / (log t)^2) / t^2)) (Ioi x) ∧
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) =
          log (log x) + M + (Chebyshev.theta x - x) / (x * log x) -
            ∫ t in Ioi x, (Chebyshev.theta t - t) * ((1 / log t + 1 / (log t)^2) / t^2)) →
    (∃ (ι : Type) (ρ : ι → ℂ) (c : ℂ),
      (∀ p, ρ p ≠ 0) ∧ (∀ p, (ρ p).re = 1/2) ∧
      Summable (fun p => (‖ρ p‖⁻¹) ^ (3/2 : ℝ)) ∧
      Summable (fun p => (‖ρ p‖⁻¹) ^ (2 : ℕ)) ∧
      (∑' p, (‖ρ p‖⁻¹) ^ (2 : ℕ)) = eulerMascheroniConstant + 2 - log (4 * π) ∧
      (-2 : ℂ) * c = (eulerMascheroniConstant : ℂ) + 2 - (log (4 * π) : ℂ) ∧
      ∀ s : ℂ, 1 < s.re → -deriv riemannZeta s / riemannZeta s =
        -c - (∑' p, (1 / (s - ρ p) + 1 / ρ p)) +
        1 / (s - 1) - (1/2 : ℂ) * log π + (1/2 : ℂ) * Complex.digamma (s / 2 + 1)) →
    ∀ n : ℕ, 74500 ≤ log n →
      let H := log n
      let b := 113 / 50 * (H^(-(1/2 : ℝ)) * (log H)⁻¹)
      let cost := ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (log p / (H * log H)) (((p : ℝ)⁻¹)^2)
      log ((σ 1 n : ℝ) / n) - eulerMascheroniConstant - log (log H) < b - cost ∧ b ≤ cost) ∧
  (∀ b : ℝ, 0 < b → b < 1/2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    let n := Nat.lcmUpto ⌊x⌋₊;
    -(log (exp eulerMascheroniConstant * log (Chebyshev.theta x) *
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)))) - ε * x ^ (-b) ≤
      log ((σ 1 n : ℝ) / n) - eulerMascheroniConstant - log (log (log n)))

/-- Exact Mertens partial summation with one-sided Euler correction, together with Nicolas's upper
comparison between the finite Mertens product and the Chebyshev psi-error tail. -/
def H2 : Prop :=
  (∃ M : ℝ, (∀ S : Finset ℕ, M - eulerMascheroniConstant ≤
        ∑ p ∈ S, if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
      ∀ x : ℝ, 2 ≤ x →
        IntegrableOn (fun t : ℝ => (Chebyshev.theta t - t) *
          ((1 / log t + 1 / (log t)^2) / t^2)) (Ioi x) ∧
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) =
          log (log x) + M + (Chebyshev.theta x - x) / (x * log x) -
            ∫ t in Ioi x, (Chebyshev.theta t - t) * ((1 / log t + 1 / (log t)^2) / t^2)) ∧
  (∀ᶠ x : ℝ in atTop,
    log (exp eulerMascheroniConstant * log (Chebyshev.theta x) *
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ≤
      (∫ t in Ioi x, (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t)^2) / t^2)) + 4 / x)

/-- The critical-line zero expansion of `-ζ'/ζ` under the Riemann Hypothesis. -/
def H3 : Prop :=
  RiemannHypothesis → ∃ (ι : Type) (ρ : ι → ℂ) (c : ℂ),
    (∀ p, ρ p ≠ 0) ∧ (∀ p, (ρ p).re = 1/2) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (3/2 : ℝ)) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (2 : ℕ)) ∧
    (∑' p, (‖ρ p‖⁻¹) ^ (2 : ℕ)) = eulerMascheroniConstant + 2 - log (4 * π) ∧
    (-2 : ℂ) * c = (eulerMascheroniConstant : ℂ) + 2 - (log (4 * π) : ℂ) ∧
    ∀ s : ℂ, 1 < s.re → -deriv riemannZeta s / riemannZeta s =
      -c - (∑' p, (1 / (s - ρ p) + 1 / ρ p)) +
      1 / (s - 1) - (1/2 : ℂ) * log π + (1/2 : ℂ) * Complex.digamma (s / 2 + 1)

/-- Off-line zeros force negative Omega excursions of Nicolas's prime-power error integral. -/
def H4 : Prop :=
  ¬ RiemannHypothesis → ∃ b c : ℝ, 0 < b ∧ b < 1/2 ∧ 0 < c ∧
    ∃ᶠ x : ℝ in atTop, c * x ^ (-b) ≤
      -(∫ t in Ioi x, (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t)^2) / t^2))

lemma height {P : ℕ} (hP : 40 ≤ P) : (P : ℝ) / 8 ≤ log (Nat.lcmUpto P) := by
  have P40 : (40 : ℝ) ≤ P := by exact_mod_cast hP
  have Ppos : (0 : ℝ) < P + 1 := by positivity
  have hlog := log_le_sub_one_of_pos (show 0 < ((P : ℝ) + 1) / 4 by positivity)
  rw [log_div (by positivity) (by norm_num)] at hlog
  have hfour : log 4 < 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_lt_d9]
  have hhalf : (1 : ℝ) / 2 < log 2 := by linarith only [log_two_gt_d9]
  have h := Chebyshev.psi_ge P
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  nlinarith [mul_le_mul_of_nonneg_left hhalf.le (show (0 : ℝ) ≤ P by positivity)]

lemma additive {a v z : ℝ} (ha : 0 < a) (hv : 1 ≤ v) (hz : 0 ≤ z)
    (h : z ≤ log a - log v) : v + z ≤ a := by
  have vp : 0 < v := by linarith
  have ex := exp_le_exp.mpr h
  rw [exp_sub, exp_log ha, exp_log vp] at ex
  have h1 := (le_div_iff₀ vp).mp ((add_one_le_exp z).trans ex)
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) hz]

lemma rpow_neg_one_isLittleO_rpow_neg {b : ℝ} (hb : b < 1) :
    Asymptotics.IsLittleO atTop
      (fun x : ℝ => x ^ (-(1 : ℝ)))
      (fun x : ℝ => x ^ (-b)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hDecay : Tendsto (fun x : ℝ => x ^ (-(1 - b))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hSmall : Filter.Eventually (fun x : ℝ => x ^ (-(1 - b)) < c) atTop :=
    hDecay.eventually_lt_const hc
  filter_upwards [hSmall, eventually_gt_atTop (0 : ℝ)] with x hxSmall hxPos
  have hRecipPos : 0 < x ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos hxPos _
  have hMainPos : 0 < x ^ (-b) := Real.rpow_pos_of_pos hxPos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hRecipPos, abs_of_pos hMainPos]
  have hFactor : x ^ (-(1 : ℝ)) = x ^ (-b) * x ^ (-(1 - b)) := by
    rw [← Real.rpow_add hxPos]
    congr 1
    ring
  rw [hFactor]
  calc
    x ^ (-b) * x ^ (-(1 - b)) ≤ x ^ (-b) * c :=
      mul_le_mul_of_nonneg_left hxSmall.le hMainPos.le
    _ = c * x ^ (-b) := by ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_robin_criterion_R2.H2 := by
  intro h1 h2 h3 h4
  rcases h1 with ⟨hFinite, hCompare, hLcmLoss⟩
  rcases h2 with ⟨hMertens, hNicolasCmp⟩
  dsimp only [OMA.R_RiemannHypothesis_robin_criterion_R2.H2]
  constructor
  · intro hRH n hn _ _
    by_cases hcut : log (n : ℝ) < 74500
    · exact hFinite n hn hcut
    · have hge : (74500 : ℝ) ≤ log (n : ℝ) := not_lt.mp hcut
      have hn0 : n ≠ 0 := by omega
      have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hσ : 0 < (σ 1 n : ℝ) := by
        have hpos : 0 < σ 1 n := by
          rw [ArithmeticFunction.sigma_apply]
          exact Finset.sum_pos (fun i hi => pow_pos (Nat.pos_of_mem_divisors hi) _)
            ⟨1, Nat.one_mem_divisors.mpr hn0⟩
        exact_mod_cast hpos
      have hlog : 0 < log (log (n : ℝ)) := log_pos (by linarith)
      obtain ⟨hUpper, hLower⟩ := hCompare hMertens (h3 hRH) n hge
      have hlt : log ((σ 1 n : ℝ) / n) < eulerMascheroniConstant + log (log (log (n : ℝ))) := by
        exact sub_lt_iff_lt_add'.mp (sub_lt_iff_lt_add.mp
          (lt_of_lt_of_le hUpper (sub_nonpos.mpr hLower)) |>.trans_eq (zero_add _))
      rw [mul_right_comm, ← div_lt_iff₀ hn']
      apply (log_lt_log_iff (div_pos hσ hn') (mul_pos (exp_pos _) hlog)).mp
      rwa [log_mul (exp_pos _).ne' hlog.ne', log_exp]
  · intro hRobin
    by_contra hNotRH
    obtain ⟨b, c, bp, bh, cp, hOsc⟩ := h4 hNotRH
    have sm : (fun x : ℝ => x ^ (-(1 : ℝ))) =o[atTop] (fun x : ℝ => x ^ (-b)) :=
      rpow_neg_one_isLittleO_rpow_neg (by linarith)
    have errSmall := sm.bound (show 0 < c / 8 by positivity)
    have hProdOsc : ∃ᶠ x : ℝ in atTop, (c / 2) * x ^ (-b) ≤
        -(log (exp eulerMascheroniConstant * log (Chebyshev.theta x) *
          ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)))) := by
      apply (hOsc.and_eventually (hNicolasCmp.and (errSmall.and (eventually_gt_atTop (0 : ℝ))))).mono
      rintro x ⟨hx, hc, he, hp⟩
      simp only [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hp _)] at he
      rw [rpow_neg_one] at he
      rw [div_eq_mul_inv] at hc
      linarith
    have both := hProdOsc.and_eventually (hLcmLoss b bp bh (c / 4) (by positivity))
    obtain ⟨x, hx, exc, err⟩ := frequently_atTop.mp both (5041 : ℝ)
    let P := ⌊x⌋₊
    let n := Nat.lcmUpto P
    have xp : 0 < x := by linarith
    have P5041 : 5041 ≤ P := (Nat.le_floor_iff xp.le).mpr (by exact_mod_cast hx)
    have P40 : 40 ≤ P := (by decide : 40 ≤ 5041).trans P5041
    have Pn : P ≤ n := by
      apply Nat.le_of_dvd (Nat.lcmUpto_pos _)
      exact Finset.dvd_lcm (s := Finset.Icc 1 P) (f := id)
        (Finset.mem_Icc.mpr ⟨(by decide : 1 ≤ 5041).trans P5041, le_rfl⟩)
    have hn5040 : n > 5040 := lt_of_lt_of_le (by decide : 5040 < 5041) (P5041.trans Pn)
    have hEven : Even n := by
      rw [even_iff_two_dvd]
      exact Finset.dvd_lcm (s := Finset.Icc 1 P) (f := id)
        (Finset.mem_Icc.mpr ⟨by decide, (by decide : 2 ≤ 5041).trans P5041⟩)
    have np : (0 : ℝ) < n := by exact_mod_cast Nat.lcmUpto_pos P
    have hP : (40 : ℝ) ≤ P := by exact_mod_cast P40
    have hL : (P : ℝ) / 8 ≤ log n := height P40
    have lp : 0 < log n := by linarith
    have logOne : 1 ≤ log (log n) :=
      ((lt_log_iff_exp_lt lp).mpr (by linarith [exp_one_lt_three])).le
    let B := exp eulerMascheroniConstant * log (log n)
    have B1 : 1 ≤ B := by
      have e : (1 : ℝ) ≤ exp eulerMascheroniConstant :=
        one_le_exp (by linarith [one_half_lt_eulerMascheroniConstant])
      exact one_le_mul_of_one_le_of_one_le e logOne
    have ap : 0 < (σ 1 n : ℝ) / n := by
      apply div_pos _ np
      exact_mod_cast ArithmeticFunction.sigma_pos 1 n (Nat.ne_of_gt (Nat.lcmUpto_pos P))
    have zpos : 0 < (c / 4) * x ^ (-b) := mul_pos (by positivity) (rpow_pos_of_pos xp _)
    have hgap : (c / 4) * x ^ (-b) ≤ log ((σ 1 n : ℝ) / n) - log B := by
      change _ ≤ log ((σ 1 n : ℝ) / n) - eulerMascheroniConstant - log (log (log n)) at err
      have logB : log B = eulerMascheroniConstant + log (log (log n)) := by
        rw [show B = exp eulerMascheroniConstant * log (log n) by rfl,
          log_mul (exp_pos _).ne' (by linarith), log_exp]
      rw [logB]
      linarith only [exc, err]
    have bound := additive ap B1 zpos.le hgap
    have hge_robin : exp eulerMascheroniConstant * (n : ℝ) * log (log n) < (σ 1 n : ℝ) := by
      have h1 : B < (σ 1 n : ℝ) / n := by linarith
      have h2 := (lt_div_iff₀ np).mp h1
      dsimp [B] at h2
      linarith [show exp eulerMascheroniConstant * log (log n) * (n : ℝ) =
        exp eulerMascheroniConstant * (n : ℝ) * log (log n) by ring]
    have hAbund : 2 * n < σ 1 n := by
      by_contra hnab
      have hlt := OMA.R_RiemannHypothesis_robin_criterion_R2.robin_of_not_abundant hn5040 hnab
      linarith
    have hlt_robin := hRobin n hn5040 hEven hAbund
    linarith

end OMA.R_RiemannHypothesis_robin_criterion_R2_H2_R1
