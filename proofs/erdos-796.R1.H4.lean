import OMAReductions.R_erdos_796_R1
import Mathlib

/-!
# Proof of `erdos-796.R1.H4`: The Prime Number Theorem

We prove `OMA.R_erdos_796_R1.H4`:
`Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1)`
via D. J. Newman's (1980) Tauberian proof as presented by D. Zagier (1997), using a pure
rectangular Cauchy contour (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`)
on top of Mathlib's `riemannZeta_ne_zero_of_one_le_re`, `riemannZeta_residue_one`,
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`, `Chebyshev.theta_le_log4_mul_x`,
`Chebyshev.psi_sub_theta_le_mul_sqrt`, and `Chebyshev.primeCounting_sub_theta_div_log_isBigO`.
-/

namespace OMA.P_erdos_796_R1_H4

open Filter MeasureTheory Complex Set
open scoped Topology ArithmeticFunction.vonMangoldt Chebyshev Real Interval

/-! ### Part 1: Reduction from `ψ(x) / x → 1` to `H4` and Zagier's Elementary Tauberian Step -/

/-- `ψ(x) / x → 1` implies `π(n) / (n / log n) → 1`. -/
private lemma pnt_of_psi_tendsto
    (hpsi : Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1)) :
    OMA.R_erdos_796_R1.H4 := by
  -- Step 1: θ(x) / x → 1 from ψ(x) - θ(x) ≤ C √x
  have htheta : Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) := by
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    have hdiff : Tendsto (fun x : ℝ => (ψ x - θ x) / x) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
      refine squeeze_zero' ?_ ?_ h0
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
        calc (ψ x - θ x) / x ≤ (C * Real.sqrt x) / x :=
              div_le_div_of_nonneg_right (hC x) hx.le
          _ = C / Real.sqrt x := by
              have hsqne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
              field_simp [hx.ne', hsqne]; rw [sq, hsq]
    have hsub := hpsi.sub hdiff
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    ring
  -- Step 2: (π ⌊x⌋₊ - θ x / log x) / (x / log x) → 0 from primeCounting_sub_theta_div_log_isBigO
  have hbigO := Chebyshev.primeCounting_sub_theta_div_log_isBigO
  have hrem : Tendsto (fun n : ℕ =>
      ((Nat.primeCounting n : ℝ) - θ (n : ℝ) / Real.log (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    rw [Asymptotics.isBigO_iff] at hbigO
    obtain ⟨C, hC⟩ := hbigO
    have hC0 : 0 ≤ C := by
      obtain ⟨x, hx⟩ := (hC.and (eventually_gt_atTop (2 : ℝ))).exists
      have hpos : 0 < ‖x / Real.log x ^ 2‖ := by
        have hl : 0 < Real.log x := Real.log_pos (by linarith [hx.2])
        have hx0 : 0 < x := by linarith [hx.2]
        rw [norm_pos_iff]; positivity
      have := hx.1
      nlinarith [norm_nonneg ((Nat.primeCounting ⌊x⌋₊ : ℝ) - θ x / Real.log x)]
    have hlim : Tendsto (fun n : ℕ => C / Real.log (n : ℝ)) atTop (𝓝 0) :=
      by simpa using tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hC, eventually_ge_atTop 3] with n hn hn3
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [Nat.floor_natCast] at hn
    rw [norm_div, Real.norm_of_nonneg (div_nonneg hn0.le hl0.le)]
    have h1 : ‖(Nat.primeCounting n : ℝ) - θ (n : ℝ) / Real.log (n : ℝ)‖ ≤ C * ((n : ℝ) / Real.log (n : ℝ) ^ 2) := by
      rwa [Real.norm_of_nonneg (div_nonneg hn0.le (sq_nonneg _))] at hn
    calc ‖(Nat.primeCounting n : ℝ) - θ (n : ℝ) / Real.log (n : ℝ)‖ / ((n : ℝ) / Real.log (n : ℝ))
        ≤ (C * ((n : ℝ) / Real.log (n : ℝ) ^ 2)) / ((n : ℝ) / Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = C / Real.log (n : ℝ) := by field_simp [hn0.ne', hl0.ne']
  -- Step 3: Add θ(n)/n → 1 and remainder → 0
  have hth_nat : Tendsto (fun n : ℕ => θ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    htheta.comp tendsto_natCast_atTop_atTop
  have hsum := hth_nat.add hrem
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  field_simp [hn0.ne', hl0.ne']; ring

/-- Linear upper bound on `ψ(x)` for `x ≥ 0`: `∃ B > 0, ∀ x ≥ 0, ψ x ≤ B * x`. -/
private lemma psi_le_const_mul : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → ψ x ≤ B * x := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨Real.log 4 + max C 0 + 1, by positivity, fun x hx => ?_⟩
  by_cases hx1 : x < 1
  · have h0 : ψ x = 0 := by
      unfold Chebyshev.psi
      have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
      rw [hfl]; simp
    rw [h0]; positivity
  · push Not at hx1
    have hsq : Real.sqrt x ≤ x := by
      rw [Real.sqrt_le_left hx]; nlinarith
    have h1 := Chebyshev.theta_le_log4_mul_x hx
    have h2 := hC x
    have h3 : C * Real.sqrt x ≤ max C 0 * x :=
      calc C * Real.sqrt x ≤ max C 0 * Real.sqrt x :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
        _ ≤ max C 0 * x := mul_le_mul_of_nonneg_left hsq (le_max_right _ _)
    nlinarith

/-- Zagier's elementary Tauberian lemma: if `∫ t in 0..T, (ψ (exp t) * exp (-t) - 1)` converges
as `T → ∞`, then `ψ x / x → 1`. -/
private lemma psi_tendsto_of_integral_converges {L : ℝ}
    (hL : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (ψ (Real.exp t) * Real.exp (-t) - 1)) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1) := by
  have hmono : Monotone fun t : ℝ => ψ (Real.exp t) :=
    Chebyshev.psi_mono.comp Real.exp_monotone
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => ψ (Real.exp t) * Real.exp (-t) - 1) volume a b := by
    intro a b
    have h1 : IntervalIntegrable (fun t => ψ (Real.exp t)) volume a b := hmono.intervalIntegrable
    have h2 : IntervalIntegrable (fun t => ψ (Real.exp t) * Real.exp (-t)) volume a b :=
      h1.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn
    exact h2.sub intervalIntegrable_const
  -- Cauchy property of the integral
  have hcauchy : ∀ δ > 0, ∃ T₀ : ℝ, ∀ a b : ℝ, T₀ ≤ a → a ≤ b →
      |∫ t in a..b, (ψ (Real.exp t) * Real.exp (-t) - 1)| < δ := by
    intro δ hδ
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨T₀, hT₀⟩ := hL (δ / 2) (by linarith)
    refine ⟨max T₀ 0, fun a b ha hab => ?_⟩
    have ha0 : T₀ ≤ a := (le_max_left _ _).trans ha
    have hb0 : T₀ ≤ b := ha0.trans hab
    have hsplit : (∫ t in a..b, (ψ (Real.exp t) * Real.exp (-t) - 1)) =
        (∫ t in (0 : ℝ)..b, (ψ (Real.exp t) * Real.exp (-t) - 1)) -
        (∫ t in (0 : ℝ)..a, (ψ (Real.exp t) * Real.exp (-t) - 1)) := by
      have := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
      linarith
    rw [hsplit]
    have hda := hT₀ a ha0
    have hdb := hT₀ b hb0
    rw [Real.dist_eq] at hda hdb
    calc |(∫ t in (0 : ℝ)..b, _) - (∫ t in (0 : ℝ)..a, _)|
        = |((∫ t in (0 : ℝ)..b, _) - L) - ((∫ t in (0 : ℝ)..a, _) - L)| := by ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..b, _) - L| + |(∫ t in (0 : ℝ)..a, _) - L| := abs_sub _ _
      _ < δ / 2 + δ / 2 := add_lt_add hdb hda
      _ = δ := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη_le : η ≤ ε := min_le_left _ _
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  -- Lower bound for the integral on [u, u + log(1 + η)] when ψ(e^u) ≥ (1 + η) e^u
  set c₁ : ℝ := η - Real.log (1 + η)
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    have h := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + η) (by linarith)
    linarith
  -- Lower bound for -(integral) on [u + log(1 - η), u] when ψ(e^u) ≤ (1 - η) e^u
  set c₂ : ℝ := -Real.log (1 - η) - η
  have hc₂ : 0 < c₂ := by
    dsimp [c₂]
    have h := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - η) (by linarith)
    linarith
  obtain ⟨T₀, hT₀⟩ := hcauchy (min c₁ c₂) (lt_min hc₁ hc₂)
  refine ⟨Real.exp (max T₀ 0 + 1), fun x hx => ?_⟩
  rw [Real.dist_eq]
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set u := Real.log x
  have hxu : Real.exp u = x := Real.exp_log hxpos
  have hu : max T₀ 0 + 1 ≤ u := by
    rw [← Real.log_exp (max T₀ 0 + 1)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have huT₀ : T₀ ≤ u := by linarith [le_max_left T₀ 0]
  have hu_low : T₀ ≤ u + Real.log (1 - η) := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (1 - η) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2 : (-1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h3
    linarith [le_max_left T₀ 0]
  rw [abs_lt]
  constructor
  · -- Show 1 - ε < ψ x / x (contradict ψ x / x ≤ 1 - η)
    by_contra hle; push Not at hle
    have hpsi_le : ψ (Real.exp u) ≤ (1 - η) * Real.exp u := by
      rw [hxu]; exact (div_le_iff₀ hxpos).mp (by linarith)
    set a := u + Real.log (1 - η)
    have hau : a ≤ u := by
      have : Real.log (1 - η) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      linarith
    have hint_le : (∫ t in a..u, (ψ (Real.exp t) * Real.exp (-t) - 1)) ≤ -c₂ := by
      have hpw : ∀ t ∈ Set.Icc a u,
          ψ (Real.exp t) * Real.exp (-t) - 1 ≤ (1 - η) * Real.exp (u - t) - 1 := by
        intro t ht
        have hm := hmono ht.2
        have hmul : ψ (Real.exp t) * Real.exp (-t) ≤ ((1 - η) * Real.exp u) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (hm.trans hpsi_le) (Real.exp_pos _).le
        rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at hmul
        linarith
      have hcont : IntervalIntegrable (fun t => (1 - η) * Real.exp (u - t) - 1) volume a u :=
        (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).const_mul _).sub
          continuous_const).intervalIntegrable a u
      have h1 := intervalIntegral.integral_mono_on hau (hint a u) hcont hpw
      have h2 : (∫ t in a..u, ((1 - η) * Real.exp (u - t) - 1)) = -c₂ := by
        have hderiv : ∀ t ∈ Set.uIcc a u,
            HasDerivAt (fun t => -(1 - η) * Real.exp (u - t) - t)
              ((1 - η) * Real.exp (u - t) - 1) t := by
          intro t _
          have hd1 : HasDerivAt (fun t : ℝ => u - t) (-1) t :=
            (hasDerivAt_id t).const_sub u
          have hd2 := (Real.hasDerivAt_exp (u - t)).comp t hd1
          have hd3 : HasDerivAt (fun t : ℝ => -(1 - η) * Real.exp (u - t) - t)
              (-(1 - η) * (Real.exp (u - t) * (-1)) - 1) t :=
            (hd2.const_mul (-(1 - η))).sub (hasDerivAt_id t)
          convert hd3 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
        have hexp : Real.exp (u - a) = (1 - η)⁻¹ := by
          have : u - a = -Real.log (1 - η) := by dsimp [a]; ring
          rw [this, Real.exp_neg, Real.exp_log (by linarith)]
        rw [sub_self, Real.exp_zero, hexp]
        have hne : (1 - η) ≠ 0 := by linarith
        dsimp [a, c₂]
        field_simp [hne]; ring
      linarith
    have hlt := hT₀ a u hu_low hau
    have hlt' : -(∫ t in a..u, (ψ (Real.exp t) * Real.exp (-t) - 1)) < min c₁ c₂ :=
      (neg_le_abs _).trans_lt hlt
    linarith [min_le_right c₁ c₂]
  · -- Show ψ x / x < 1 + ε (contradict ψ x / x ≥ 1 + η)
    by_contra hge; push Not at hge
    have hpsi_ge : (1 + η) * Real.exp u ≤ ψ (Real.exp u) := by
      rw [hxu]; exact (le_div_iff₀ hxpos).mp (by linarith)
    set b := u + Real.log (1 + η)
    have hub : u ≤ b := by
      have : 0 ≤ Real.log (1 + η) := Real.log_nonneg (by linarith)
      linarith
    have hint_ge : c₁ ≤ ∫ t in u..b, (ψ (Real.exp t) * Real.exp (-t) - 1) := by
      have hpw : ∀ t ∈ Set.Icc u b,
          (1 + η) * Real.exp (u - t) - 1 ≤ ψ (Real.exp t) * Real.exp (-t) - 1 := by
        intro t ht
        have hm := hmono ht.1
        have hmul : ((1 + η) * Real.exp u) * Real.exp (-t) ≤ ψ (Real.exp t) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (hpsi_ge.trans hm) (Real.exp_pos _).le
        rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at hmul
        linarith
      have hcont : IntervalIntegrable (fun t => (1 + η) * Real.exp (u - t) - 1) volume u b :=
        (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).const_mul _).sub
          continuous_const).intervalIntegrable u b
      have h1 := intervalIntegral.integral_mono_on hub hcont (hint u b) hpw
      have h2 : (∫ t in u..b, ((1 + η) * Real.exp (u - t) - 1)) = c₁ := by
        have hderiv : ∀ t ∈ Set.uIcc u b,
            HasDerivAt (fun t => -(1 + η) * Real.exp (u - t) - t)
              ((1 + η) * Real.exp (u - t) - 1) t := by
          intro t _
          have hd1 : HasDerivAt (fun t : ℝ => u - t) (-1) t :=
            (hasDerivAt_id t).const_sub u
          have hd2 := (Real.hasDerivAt_exp (u - t)).comp t hd1
          have hd3 : HasDerivAt (fun t : ℝ => -(1 + η) * Real.exp (u - t) - t)
              (-(1 + η) * (Real.exp (u - t) * (-1)) - 1) t :=
            (hd2.const_mul (-(1 + η))).sub (hasDerivAt_id t)
          convert hd3 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
        have hexp : Real.exp (u - b) = (1 + η)⁻¹ := by
          have : u - b = -Real.log (1 + η) := by dsimp [b]; ring
          rw [this, Real.exp_neg, Real.exp_log (by linarith)]
        rw [sub_self, Real.exp_zero, hexp]
        have hne : (1 + η) ≠ 0 := by linarith
        dsimp [b, c₁]
        field_simp [hne]; ring
      linarith
    have hlt := hT₀ u b huT₀ hub
    have hlt' : (∫ t in u..b, (ψ (Real.exp t) * Real.exp (-t) - 1)) < min c₁ c₂ :=
      (le_abs_self _).trans_lt hlt
    linarith [min_le_left c₁ c₂]

/-! ### Part 2: Rectangle Cauchy Residue Lemma (Zero `circleIntegral` Needed!) -/

/-- Boundary integral of `1 / z` around `[a, b] × [-R, R]` with `a < 0 < b` and `0 < R`
equals `2 * π * I`, proved directly via elementary `Real.arctan` antiderivatives. -/
private lemma rect_integral_inv {a b R : ℝ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℝ) * I)⁻¹) -
    (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℝ) * I)⁻¹) +
    I • (∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I)⁻¹) -
    I • (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹) = 2 * Real.pi * I := by
  -- Helper: ∫ t in c..d, (t + k * I)⁻¹ = (1/2) log ((d^2+k^2)/(c^2+k^2)) - I * (arctan(d/k) - arctan(c/k))
  -- Wait: for k ≠ 0, d/dt [1/2 * log(t^2 + k^2) - I * arctan(t/k)] = t/(t^2+k^2) - I * (1/k)/(1 + t^2/k^2)
  --       = (t - I * k) / (t^2 + k^2) = (t + k * I)⁻¹!
  have hhoriz : ∀ (k : ℝ), k ≠ 0 →
      (∫ x : ℝ in a..b, ((x : ℂ) + (k : ℂ) * I)⁻¹) =
        (((1 / 2 : ℝ) * Real.log (b ^ 2 + k ^ 2) - (1 / 2 : ℝ) * Real.log (a ^ 2 + k ^ 2) : ℝ) : ℂ) -
        (((Real.arctan (b / k) - Real.arctan (a / k) : ℝ) : ℂ) * I) := by
    intro k hk
    have hF : ∀ x : ℝ, HasDerivAt
        (fun x : ℝ => (((1 / 2 : ℝ) * Real.log (x ^ 2 + k ^ 2) : ℝ) : ℂ) -
          ((Real.arctan (x / k) : ℝ) : ℂ) * I)
        (((x : ℂ) + (k : ℂ) * I)⁻¹) x := by
      intro x
      have hpos : 0 < x ^ 2 + k ^ 2 := by positivity
      have hd1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (x ^ 2 + k ^ 2))
          (x / (x ^ 2 + k ^ 2)) x := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + k ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const (k ^ 2)
        exact ((h1.log hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ => Real.arctan (x / k)) (k / (x ^ 2 + k ^ 2)) x := by
        have h1 : HasDerivAt (fun x : ℝ => x / k) (1 / k) x := by
          simpa using (hasDerivAt_id x).div_const k
        refine ((Real.hasDerivAt_arctan (x / k)).comp x h1).congr_deriv ?_
        have hden : 1 + (x / k) ^ 2 ≠ 0 := by positivity
        field_simp [hk, hpos.ne', hden]; ring
      have hd : HasDerivAt (fun x : ℝ => (((1 / 2 : ℝ) * Real.log (x ^ 2 + k ^ 2) : ℝ) : ℂ) -
          ((Real.arctan (x / k) : ℝ) : ℂ) * I)
          (((x / (x ^ 2 + k ^ 2) : ℝ) : ℂ) - ((k / (x ^ 2 + k ^ 2) : ℝ) : ℂ) * I) x :=
        (hd1.ofReal_comp).sub ((hd2.ofReal_comp).mul_const I)
      refine hd.congr_deriv ?_
      have hden : (x : ℂ) ^ 2 + (k : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
      apply eq_inv_of_mul_eq_one_right
      push_cast
      field_simp [hden]
      ring_nf; rw [I_sq]; ring
    have hcont : Continuous fun x : ℝ => ((x : ℂ) + (k : ℂ) * I)⁻¹ := by
      refine continuous_iff_continuousAt.mpr fun x => ContinuousAt.inv₀ (by fun_prop) ?_
      intro h; have := congr_arg Complex.im h; simp at this; exact hk this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hcont.intervalIntegrable a b)]
    push_cast; ring
  have hvert : ∀ (c : ℝ), c ≠ 0 →
      (∫ y : ℝ in (-R)..R, ((c : ℂ) + (y : ℂ) * I)⁻¹) =
        ((2 * Real.arctan (R / c) : ℝ) : ℂ) := by
    intro c hc
    have hF : ∀ y : ℝ, HasDerivAt
        (fun y : ℝ => ((Real.arctan (y / c) : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * Real.log (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I)
        (((c : ℂ) + (y : ℂ) * I)⁻¹) y := by
      intro y
      have hpos : 0 < c ^ 2 + y ^ 2 := by positivity
      have hd1 : HasDerivAt (fun y : ℝ => Real.arctan (y / c)) (c / (c ^ 2 + y ^ 2)) y := by
        have h1 : HasDerivAt (fun y : ℝ => y / c) (1 / c) y := by
          simpa using (hasDerivAt_id y).div_const c
        refine ((Real.hasDerivAt_arctan (y / c)).comp y h1).congr_deriv ?_
        have hden : 1 + (y / c) ^ 2 ≠ 0 := by positivity
        field_simp [hc, hpos.ne', hden]
      have hd2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (c ^ 2 + y ^ 2))
          (y / (c ^ 2 + y ^ 2)) y := by
        have h1 : HasDerivAt (fun y : ℝ => c ^ 2 + y ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add (c ^ 2)
        exact ((h1.log hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      have hd : HasDerivAt (fun y : ℝ => ((Real.arctan (y / c) : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * Real.log (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I)
          (((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y :=
        (hd1.ofReal_comp).sub ((hd2.ofReal_comp).mul_const I)
      refine hd.congr_deriv ?_
      have hden : (c : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
      apply eq_inv_of_mul_eq_one_right
      push_cast
      field_simp [hden]
      ring_nf; rw [I_sq]; ring
    have hcont : Continuous fun y : ℝ => ((c : ℂ) + (y : ℂ) * I)⁻¹ := by
      refine continuous_iff_continuousAt.mpr fun y => ContinuousAt.inv₀ (by fun_prop) ?_
      intro h; have := congr_arg Complex.re h; simp at this; exact hc this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y) (hcont.intervalIntegrable (-R) R)]
    have hneg : (-R) ^ 2 = R ^ 2 := by ring
    have harctan_neg : Real.arctan ((-R) / c) = -Real.arctan (R / c) := by
      rw [neg_div, Real.arctan_neg]
    rw [hneg, harctan_neg]
    push_cast; ring
  have h1 := hhoriz (-R) (neg_ne_zero.mpr hR.ne')
  have h2 := hhoriz R hR.ne'
  have h3 := hvert b hb.ne'
  have h4 := hvert a ha.ne
  have h1' : (∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℝ) * I)⁻¹) =
      (((1 / 2 : ℝ) * Real.log (b ^ 2 + (-R) ^ 2) - (1 / 2 : ℝ) * Real.log (a ^ 2 + (-R) ^ 2) : ℝ) : ℂ) -
      (((Real.arctan (b / (-R)) - Real.arctan (a / (-R)) : ℝ) : ℂ) * I) := by
    simpa [ofReal_neg] using h1
  simp only [smul_eq_mul]
  rw [h1', h2, h3, h4]
  have hsqR : (-R) ^ 2 = R ^ 2 := by ring
  rw [hsqR]
  have hpi1 : Real.arctan (b / R) + Real.arctan (R / b) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos hb hR)
    rw [inv_div] at this; linarith
  have hpi2 : Real.arctan ((-a) / R) + Real.arctan (R / (-a)) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) hR)
    rw [inv_div] at this; linarith
  have hb_neg : Real.arctan (b / (-R)) = -Real.arctan (b / R) := by rw [div_neg, Real.arctan_neg]
  have ha_neg1 : Real.arctan (a / (-R)) = Real.arctan ((-a) / R) := by rw [div_neg, ← neg_div]
  have ha_neg2 : Real.arctan (a / R) = -Real.arctan ((-a) / R) := by
    have : a / R = -((-a) / R) := by ring
    rw [this, Real.arctan_neg]
  have ha_neg3 : Real.arctan (R / a) = -Real.arctan (R / (-a)) := by
    have : R / a = -(R / (-a)) := by ring
    rw [this, Real.arctan_neg]
  rw [hb_neg, ha_neg1, ha_neg2, ha_neg3]
  have hcomb : (2 * Real.arctan (b / R) + 2 * Real.arctan ((-a) / R) +
      2 * Real.arctan (R / b) + 2 * Real.arctan (R / (-a))) = 2 * Real.pi := by linarith
  have hcast : ((2 * Real.arctan (b / R) + 2 * Real.arctan ((-a) / R) +
      2 * Real.arctan (R / b) + 2 * Real.arctan (R / (-a)) : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by
    exact_mod_cast hcomb
  calc _ = ((2 * Real.arctan (b / R) + 2 * Real.arctan ((-a) / R) +
        2 * Real.arctan (R / b) + 2 * Real.arctan (R / (-a)) : ℝ) : ℂ) * I := by push_cast; ring
    _ = 2 * Real.pi * I := by rw [hcast]

/-- Rectangle Cauchy residue formula for `H(z) / z`: if `H` is differentiable on
`[a, b] × [-R, R]` with `a < 0 < b` and `0 < R`, then the rectangle boundary integral
of `H(z) / z` equals `2 * π * I * H(0)`. -/
private lemma rect_integral_div_eq {a b R : ℝ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H ([[a, b]] ×ℂ [[-R, R]])) :
    (∫ x : ℝ in a..b, H (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I)) -
    (∫ x : ℝ in a..b, H (x + (R : ℝ) * I) / (x + (R : ℝ) * I)) +
    I • (∫ y : ℝ in (-R)..R, H (b + y * I) / (b + y * I)) -
    I • (∫ y : ℝ in (-R)..R, H (a + y * I) / (a + y * I)) = 2 * Real.pi * I * H 0 := by
  let S : Set ℂ := [[a, b]] ×ℂ [[-R, R]]
  have h0S : (0 : ℂ) ∈ interior S := by
    have hopen : IsOpen (Ioo a b ×ℂ Ioo (-R) R) := isOpen_Ioo.reProdIm isOpen_Ioo
    have hsub : Ioo a b ×ℂ Ioo (-R) R ⊆ S := by
      intro z hz
      exact ⟨Ioo_subset_Icc_self (by simpa [min_eq_left (by linarith : a ≤ b), max_eq_right (by linarith : a ≤ b)] using hz.1),
        Ioo_subset_Icc_self (by simpa [min_eq_left (by linarith : -R ≤ R), max_eq_right (by linarith : -R ≤ R)] using hz.2)⟩
    exact interior_maximal hsub hopen ⟨⟨ha, hb⟩, ⟨neg_lt_zero.mpr hR, hR⟩⟩
  have hS_nhds : S ∈ 𝓝 (0 : ℂ) := mem_interior_iff_mem_nhds.mp h0S
  -- dslope H 0 is differentiable on S!
  have hdslope : DifferentiableOn ℂ (dslope H 0) S :=
    (differentiableOn_dslope hS_nhds).mpr hH
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope H 0)
    ((a : ℂ) + (-R : ℝ) * I) ((b : ℂ) + (R : ℝ) * I) (by
      simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hdslope)
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at hzero
  -- On every boundary point z ≠ 0, H(z) / z = dslope H 0 z + H 0 * z⁻¹
  have hdecomp : ∀ z : ℂ, z ≠ 0 → H z / z = dslope H 0 z + H 0 * z⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, div_eq_mul_inv]
    ring
  have hcont_dslope : ContinuousOn (dslope H 0) S := hdslope.continuousOn
  have hbot : (∫ x : ℝ in a..b, H (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I)) =
      (∫ x : ℝ in a..b, dslope H 0 (x + (-R : ℝ) * I)) +
      H 0 * (∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℝ) * I)⁻¹) := by
    have h1 : ∀ x ∈ Set.uIcc a b, H (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I) =
        dslope H 0 (x + (-R : ℝ) * I) + H 0 * ((x : ℂ) + (-R : ℝ) * I)⁻¹ := fun x _ =>
      hdecomp _ (fun h => by have := congr_arg Complex.im h; simp at this; linarith)
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul]
    · exact (hcont_dslope.comp (Continuous.continuousOn (by fun_prop)) fun x hx =>
        ⟨by simpa using hx, by simp⟩).intervalIntegrable
    · exact ((continuous_iff_continuousAt.mpr fun x => ContinuousAt.inv₀ (by fun_prop)
        (fun h => by have := congr_arg Complex.im h; simp at this; linarith)).const_mul _).intervalIntegrable a b
  have htop : (∫ x : ℝ in a..b, H (x + (R : ℝ) * I) / (x + (R : ℝ) * I)) =
      (∫ x : ℝ in a..b, dslope H 0 (x + (R : ℝ) * I)) +
      H 0 * (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℝ) * I)⁻¹) := by
    have h1 : ∀ x ∈ Set.uIcc a b, H (x + (R : ℝ) * I) / (x + (R : ℝ) * I) =
        dslope H 0 (x + (R : ℝ) * I) + H 0 * ((x : ℂ) + (R : ℝ) * I)⁻¹ := fun x _ =>
      hdecomp _ (fun h => by have := congr_arg Complex.im h; simp at this; linarith)
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul]
    · exact (hcont_dslope.comp (Continuous.continuousOn (by fun_prop)) fun x hx =>
        ⟨by simpa using hx, by simp⟩).intervalIntegrable
    · exact ((continuous_iff_continuousAt.mpr fun x => ContinuousAt.inv₀ (by fun_prop)
        (fun h => by have := congr_arg Complex.im h; simp at this; linarith)).const_mul _).intervalIntegrable a b
  have hright : (∫ y : ℝ in (-R)..R, H (b + y * I) / (b + y * I)) =
      (∫ y : ℝ in (-R)..R, dslope H 0 (b + y * I)) +
      H 0 * (∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I)⁻¹) := by
    have h1 : ∀ y ∈ Set.uIcc (-R) R, H (b + y * I) / (b + y * I) =
        dslope H 0 (b + y * I) + H 0 * ((b : ℂ) + (y : ℂ) * I)⁻¹ := fun y _ =>
      hdecomp _ (fun h => by have := congr_arg Complex.re h; simp at this; linarith)
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul]
    · exact (hcont_dslope.comp (Continuous.continuousOn (by fun_prop)) fun y hy =>
        ⟨by simp, by simpa using hy⟩).intervalIntegrable
    · exact ((continuous_iff_continuousAt.mpr fun y => ContinuousAt.inv₀ (by fun_prop)
        (fun h => by have := congr_arg Complex.re h; simp at this; linarith)).const_mul _).intervalIntegrable (-R) R
  have hleft : (∫ y : ℝ in (-R)..R, H (a + y * I) / (a + y * I)) =
      (∫ y : ℝ in (-R)..R, dslope H 0 (a + y * I)) +
      H 0 * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹) := by
    have h1 : ∀ y ∈ Set.uIcc (-R) R, H (a + y * I) / (a + y * I) =
        dslope H 0 (a + y * I) + H 0 * ((a : ℂ) + (y : ℂ) * I)⁻¹ := fun y _ =>
      hdecomp _ (fun h => by have := congr_arg Complex.re h; simp at this; linarith)
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul]
    · exact (hcont_dslope.comp (Continuous.continuousOn (by fun_prop)) fun y hy =>
        ⟨by simp, by simpa using hy⟩).intervalIntegrable
    · exact ((continuous_iff_continuousAt.mpr fun y => ContinuousAt.inv₀ (by fun_prop)
        (fun h => by have := congr_arg Complex.re h; simp at this; linarith)).const_mul _).intervalIntegrable (-R) R
  rw [hbot, htop, hright, hleft]
  have hinv := rect_integral_inv ha hb hR
  simp only [smul_eq_mul] at hzero hinv ⊢
  calc _ = ((∫ x : ℝ in a..b, dslope H 0 (x + (-R : ℝ) * I)) -
        (∫ x : ℝ in a..b, dslope H 0 (x + (R : ℝ) * I)) +
        I * (∫ y : ℝ in (-R)..R, dslope H 0 (b + y * I)) -
        I * (∫ y : ℝ in (-R)..R, dslope H 0 (a + y * I))) +
      H 0 * ((∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℝ) * I)⁻¹) -
        (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℝ) * I)⁻¹) +
        I * (∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I)⁻¹) -
        I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹)) := by ring
    _ = 0 + H 0 * (2 * Real.pi * I) := by rw [hzero, hinv]
    _ = 2 * Real.pi * I * H 0 := by ring

/-! ### Part 3: Rectangular Newman Analytic Theorem -/

/-- The truncated Laplace transform `g_T(z) = ∫ t in 0..T, f(t) * exp(-z * t)` is entire! -/
private lemma hasDerivAt_truncLaplace {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    (T : ℝ) (hT : 0 ≤ T) (z : ℂ) :
    HasDerivAt (fun w : ℂ => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-w * t))
      (∫ t in (0 : ℝ)..T, (f t : ℂ) * (-(t : ℂ)) * Complex.exp (-z * t)) z := by
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (Metric.ball_mem_nhds z zero_lt_one)
    (F := fun w t => (f t : ℂ) * Complex.exp (-w * t))
    (F' := fun w t => (f t : ℂ) * (-(t : ℂ)) * Complex.exp (-w * t))
    (bound := fun _ => B * T * Real.exp ((‖z‖ + 1) * T))
    (a := 0) (b := T)
  have hfC_meas : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas
  apply (h ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun w =>
      (hfC_meas.mono_measure Measure.restrict_le_self).mul
        (Continuous.aestronglyMeasurable (by fun_prop))
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
    refine Integrable.mono' (integrableOn_const (C := B * Real.exp (‖z‖ * T)) (hs := measure_Ioc_lt_top.ne))
      ((hfC_meas.mono_measure Measure.restrict_le_self).mul
        (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re ≤ ‖z‖ * T := by
      have : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [this]
      calc -z.re * t ≤ |z.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs _) ht.1.le
        _ ≤ ‖z‖ * T := mul_le_mul (Complex.abs_re_le_norm z) ht.2 ht.1.le (norm_nonneg _)
    exact mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hB
  · exact ((hfC_meas.mono_measure Measure.restrict_le_self).mul
      (Continuous.aestronglyMeasurable (by fun_prop))).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with t ht
    rw [Set.uIoc_of_le hT] at ht
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_sub_norm_le w z; linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg ht.1.le, Complex.norm_exp]
    have hre : (-w * (t : ℂ)).re ≤ (‖z‖ + 1) * T := by
      have : (-w * (t : ℂ)).re = -w.re * t := by simp
      rw [this]
      calc -w.re * t ≤ |w.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs _) ht.1.le
        _ ≤ ‖w‖ * T := mul_le_mul (Complex.abs_re_le_norm w) ht.2 ht.1.le (norm_nonneg _)
        _ ≤ (‖z‖ + 1) * T := mul_le_mul_of_nonneg_right hw_norm hT
    exact mul_le_mul (mul_le_mul (hf_bdd t ht.1.le) ht.2 ht.1.le hB)
      (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
  · exact intervalIntegrable_const
  · filter_upwards with t _
    intro w _
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg).mul_const (t : ℂ)
    have h2 := (Complex.hasDerivAt_exp (-w * (t : ℂ))).comp w h1
    have h3 := h2.const_mul (f t : ℂ)
    exact h3.congr_deriv (by ring)

/-- Rectangular Newman Tauberian Theorem: if `f : ℝ → ℝ` is bounded and measurable on `[0, ∞)`
and its Laplace transform `g(z) = ∫ t in Ioi 0, f(t) * exp(-z * t)` extends holomorphically
to an open set `U` containing `{z : ℂ | 0 ≤ z.re}`, then `∫ t in 0..T, f(t) → g(0)` as `T → ∞`. -/
private lemma newman_tauberian {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    {g : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_holo : DifferentiableOn ℂ g U)
    (hg_lap : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t)) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (𝓝 (g 0)) := by
  let gT (T : ℝ) (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * t)
  have hgT_diff : ∀ T ≥ 0, Differentiable ℂ (gT T) := fun T hT z =>
    (hasDerivAt_truncLaplace hB.le hf_meas hf_bdd T hT z).differentiableAt
  have hgT_zero : ∀ T : ℝ, gT T 0 = ∫ t in (0 : ℝ)..T, (f t : ℂ) := fun T => by
    simp [gT]
  -- Bound on |g(z) - g_T(z)| * |exp(z T)| ≤ B / z.re for z.re > 0
  have hright_bdd : ∀ T ≥ 0, ∀ z : ℂ, 0 < z.re →
      ‖(g z - gT T z) * Complex.exp (z * T)‖ ≤ B / z.re := by
    intro T hT z hz
    have hint_all : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * t)) (Set.Ioi 0) volume := by
      refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show -z.re < 0 by linarith) 0).const_mul B)
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mono_measure Measure.restrict_le_self).mul
          (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hf_bdd t ht.le) (Real.exp_pos _).le
    have hsplit : g z - gT T z = ∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t) := by
      rw [hg_lap z hz]
      dsimp [gT]
      rw [intervalIntegral.integral_of_le hT]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT).symm
      rw [hunion, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
          (hint_all.mono_set (Set.Ioc_subset_Ioi_self)) (hint_all.mono_set (Set.Ioi_subset_Ioi hT))]
      ring
    rw [norm_mul, hsplit, Complex.norm_exp]
    have hreT : (z * (T : ℂ)).re = z.re * T := by simp
    rw [hreT]
    have htail : ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖ ≤ B * Real.exp (-z.re * T) / z.re := by
      have hint_exp : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Set.Ioi T) volume :=
        (integrableOn_exp_mul_Ioi (show -z.re < 0 by linarith) T).const_mul B
      have h1 : ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖ ≤
          ∫ t in Set.Ioi T, B * Real.exp (-z.re * t) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ hint_exp ?_)
        · exact Eventually.of_forall fun _ => norm_nonneg _
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hf_bdd t (hT.trans ht.le)) (Real.exp_pos _).le
      have h2 : (∫ t in Set.Ioi T, B * Real.exp (-z.re * t)) = B * Real.exp (-z.re * T) / z.re := by
        rw [integral_const_mul, integral_exp_mul_Ioi (show -z.re < 0 by linarith) T]
        ring
      linarith
    calc ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖ * Real.exp (z.re * T)
        ≤ (B * Real.exp (-z.re * T) / z.re) * Real.exp (z.re * T) :=
          mul_le_mul_of_nonneg_right htail (Real.exp_pos _).le
      _ = B / z.re := by
          rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
          have : -z.re * T + z.re * T = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  -- Bound on |g_T(z) * exp(z T)| ≤ B / (-z.re) for z.re < 0
  have hleft_bdd : ∀ T ≥ 0, ∀ z : ℂ, z.re < 0 →
      ‖gT T z * Complex.exp (z * T)‖ ≤ B / (-z.re) := by
    intro T hT z hz
    rw [norm_mul, Complex.norm_exp]
    have hreT : (z * (T : ℂ)).re = z.re * T := by simp
    rw [hreT]
    have hgT_le : ‖gT T z‖ ≤ B * Real.exp (-z.re * T) / (-z.re) := by
      dsimp [gT]
      have h1 : ‖∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * t)‖ ≤
          ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hT ?_
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul B).intervalIntegrable 0 T)
        filter_upwards with t ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1.le) (Real.exp_pos _).le
      have h2 : (∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t)) =
          B * (Real.exp (-z.re * T) - 1) / (-z.re) := by
        have hderiv : ∀ t ∈ Set.uIcc 0 T,
            HasDerivAt (fun t => B * Real.exp (-z.re * t) / (-z.re)) (B * Real.exp (-z.re * t)) t := by
          intro t _
          have hd1 : HasDerivAt (fun t => -z.re * t) (-z.re) t := by
            simpa using (hasDerivAt_id t).const_mul (-z.re)
          have hd2 := (((Real.hasDerivAt_exp (-z.re * t)).comp t hd1).const_mul B).div_const (-z.re)
          refine hd2.congr_deriv ?_
          have hne : -z.re ≠ 0 := by linarith
          have hne' : z.re ≠ 0 := by linarith
          field_simp [hne, hne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul B).intervalIntegrable 0 T)]
        simp only [mul_zero, Real.exp_zero]; ring
      have h3 : B * (Real.exp (-z.re * T) - 1) / (-z.re) ≤ B * Real.exp (-z.re * T) / (-z.re) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        nlinarith
      linarith
    calc ‖gT T z‖ * Real.exp (z.re * T)
        ≤ (B * Real.exp (-z.re * T) / (-z.re)) * Real.exp (z.re * T) :=
          mul_le_mul_of_nonneg_right hgT_le (Real.exp_pos _).le
      _ = B / (-z.re) := by
          rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
          have : -z.re * T + z.re * T = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  -- Prove convergence via ε-argument using our pure-rectangle contour
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max 1 (24 * B / (Real.pi * ε))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_bound : 24 * B / (2 * Real.pi * R) ≤ ε / 2 := by
    have h1 : 24 * B / (Real.pi * ε) ≤ R := le_max_right _ _
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    nlinarith
  -- By compactness of {0} × [-R, R] ⊆ U (open), find δ ∈ (0, R/2] such that [-δ, R] × [-R, R] ⊆ U
  have hdelta_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ R / 2 ∧ ([[-δ, R]] ×ℂ [[-R, R]]) ⊆ U := by
    have hcompact : IsCompact (({(0 : ℝ)} : Set ℝ) ×ℂ Set.Icc (-R) R) :=
      isCompact_singleton.reProdIm isCompact_Icc
    have hsub_K : (({(0 : ℝ)} : Set ℝ) ×ℂ Set.Icc (-R) R) ⊆ U := fun z hz =>
      hU_sub (by change 0 ≤ z.re; exact (Set.mem_singleton_iff.mp hz.1).symm.le)
    obtain ⟨r, hr, hball⟩ := hcompact.exists_thickening_subset_open hU_open hsub_K
    refine ⟨min (r / 2) (R / 2), lt_min (by linarith) (by linarith), min_le_right _ _, fun z hz => ?_⟩
    rw [uIcc_of_le (by linarith [lt_min (show 0 < r / 2 by linarith) (show 0 < R / 2 by linarith)] :
        -min (r / 2) (R / 2) ≤ R), uIcc_of_le (by linarith : -R ≤ R)] at hz
    by_cases hre : 0 ≤ z.re
    · exact hU_sub hre
    · push Not at hre
      apply hball
      rw [Metric.mem_thickening_iff]
      refine ⟨(z.im : ℂ) * I, ⟨by simp, by simpa using hz.2⟩, ?_⟩
      have hdiff : z - (z.im : ℂ) * I = (z.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
      have h1 : -z.re ≤ min (r / 2) (R / 2) := by linarith [hz.1.1]
      linarith [min_le_left (r / 2) (R / 2)]
  obtain ⟨δ, hδ_pos, hδ_le, hrect_sub⟩ := hdelta_ex
  have hrect_diff : DifferentiableOn ℂ g ([[-δ, R]] ×ℂ [[-R, R]]) := hg_holo.mono hrect_sub
  -- Compactness bound M on ‖g z‖ for z ∈ [-δ, 0] × [-R, R]
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ (Set.Icc (-δ) 0 ×ℂ Set.Icc (-R) R), ‖g z‖ ≤ M := by
    have hcomp : IsCompact (Set.Icc (-δ) 0 ×ℂ Set.Icc (-R) R) :=
      isCompact_Icc.reProdIm isCompact_Icc
    have hsub : (Set.Icc (-δ) 0 ×ℂ Set.Icc (-R) R) ⊆ ([[-δ, R]] ×ℂ [[-R, R]]) := by
      intro z hz
      rw [uIcc_of_le (by linarith : -δ ≤ R), uIcc_of_le (by linarith : -R ≤ R)]
      exact ⟨⟨hz.1.1, hz.1.2.trans hR.le⟩, hz.2⟩
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hrect_diff.continuousOn.mono hsub)
    exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  obtain ⟨M, hM0, hM⟩ := hM_ex
  -- Kernel K_R(z) = 1 + z^2 / R^2 bounds
  let KR (z : ℂ) : ℂ := 1 + z ^ 2 / (R : ℂ) ^ 2
  have hKR_horiz : ∀ x : ℝ, |x| ≤ R → ∀ s : ℝ, |s| = R →
      ‖KR ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I)‖ ≤ 3 * |x| / R ^ 2 := by
    intro x hx s hs
    have hs2 : s ^ 2 = R ^ 2 := by rw [← sq_abs, hs]
    have hnum : KR ((x : ℂ) + (s : ℂ) * I) = (x : ℂ) * ((x : ℂ) + 2 * (s : ℂ) * I) / (R : ℂ) ^ 2 := by
      dsimp [KR]
      have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have hs2C : (s : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hs2
      field_simp [hRne]
      ring_nf; rw [I_sq]; linear_combination -hs2C
    have hnorm_num : ‖(x : ℂ) + 2 * (s : ℂ) * I‖ ≤ 3 * R := by
      calc ‖(x : ℂ) + 2 * (s : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖2 * (s : ℂ) * I‖ := norm_add_le _ _
        _ = |x| + 2 * |s| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ R + 2 * R := by rw [hs]; linarith
        _ = 3 * R := by ring
    have hnorm_den : R ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := by
      have him : ((x : ℂ) + (s : ℂ) * I).im = s := by simp
      calc R = |s| := hs.symm
        _ = |((x : ℂ) + (s : ℂ) * I).im| := by rw [him]
        _ ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := Complex.abs_im_le_norm _
    rw [norm_div, hnum, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
    calc |x| * ‖(x : ℂ) + 2 * (s : ℂ) * I‖ / R ^ 2 / ‖(x : ℂ) + (s : ℂ) * I‖
        ≤ |x| * (3 * R) / R ^ 2 / R := by
          apply div_le_div₀ (by positivity) _ hR hnorm_den
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_num (abs_nonneg x)) (by positivity)
      _ = 3 * |x| / R ^ 2 := by field_simp [hR.ne']
  have hKR_vert : ∀ c y : ℝ, |c| ≤ R → |y| ≤ R → ‖KR ((c : ℂ) + (y : ℂ) * I)‖ ≤ 3 := by
    intro c y hc hy
    dsimp [KR]
    have hnorm_sq : ‖(c : ℂ) + (y : ℂ) * I‖ ^ 2 ≤ 2 * R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      have h1 : c ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg c]) hc
      have h2 : y ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg y]) hy
      nlinarith
    calc ‖(1 : ℂ) + ((c : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖
        ≤ ‖(1 : ℂ)‖ + ‖((c : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖(c : ℂ) + (y : ℂ) * I‖ ^ 2 / R ^ 2 := by
          rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
      _ = 3 := by field_simp [hR.ne']; ring
  -- Main contour bound for any T > 0
  have hmain_bound : ∀ T : ℝ, 0 < T →
      2 * Real.pi * ‖g 0 - gT T 0‖ ≤
        24 * B / R + 6 * M * R / δ * Real.exp (-δ * T) + 6 * M * δ / (R ^ 2 * T) := by
    intro T hT
    let HT (z : ℂ) : ℂ := (g z - gT T z) * Complex.exp (z * T) * KR z
    have hHT_diff : DifferentiableOn ℂ HT ([[-δ, R]] ×ℂ [[-R, R]]) := by
      refine ((hrect_diff.sub ((hgT_diff T hT.le).differentiableOn)).mul ?_).mul ?_
      · exact ((differentiable_id.mul_const (T : ℂ)).cexp).differentiableOn
      · exact ((differentiable_const 1).add ((differentiable_id.pow 2).div_const _)).differentiableOn
    have hHT_zero : HT 0 = g 0 - gT T 0 := by simp [HT, KR]
    have hres := rect_integral_div_eq (neg_lt_zero.mpr hδ_pos) hR hR hHT_diff
    rw [hHT_zero] at hres
    let FT (z : ℂ) : ℂ := HT z / z
    let GT (z : ℂ) : ℂ := g z * Complex.exp (z * T) * KR z / z
    let JT (z : ℂ) : ℂ := gT T z * Complex.exp (z * T) * KR z / z
    have hFT_split : ∀ z : ℂ, FT z = GT z - JT z := fun z => by dsimp [FT, HT, GT, JT]; ring
    -- Apply Cauchy rectangle theorem to JT on [-R, -δ] × [-R, R] (which avoids 0!)
    have hJT_diff : DifferentiableOn ℂ JT ([[-R, -δ]] ×ℂ [[-R, R]]) := by
      refine (((((hgT_diff T hT.le).differentiableOn).mul
        (((differentiable_id.mul_const (T : ℂ)).cexp).differentiableOn)).mul
        (((differentiable_const 1).add ((differentiable_id.pow 2).div_const _)).differentiableOn)).div
        differentiableOn_id) ?_
      intro z hz h0
      dsimp at h0
      rw [uIcc_of_le (by linarith : -R ≤ -δ)] at hz
      have : z.re = 0 := by rw [h0]; simp
      linarith [hz.1.2]
    have hJT_zero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn JT
      ((-R : ℝ) + (-R : ℝ) * I) ((-δ : ℝ) + (R : ℝ) * I) (by
        simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hJT_diff)
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add, smul_eq_mul] at hJT_zero hres
    -- Continuity of FT, GT, JT on the relevant segments
    have hFT_cont : ContinuousOn FT (([[-δ, R]] ×ℂ [[-R, R]]) \ {0}) :=
      (hHT_diff.continuousOn.mono Set.sdiff_subset).div continuousOn_id (fun _ hz => hz.2)
    have hGT_cont : ContinuousOn GT (([[-δ, R]] ×ℂ [[-R, R]]) \ {0}) := by
      refine ((((hrect_diff.continuousOn.mono Set.sdiff_subset).mul
        (Continuous.continuousOn (by fun_prop))).mul
        (Continuous.continuousOn (by fun_prop))).div continuousOn_id) (fun _ hz => hz.2)
    have hJT_cont : ContinuousOn JT (Set.univ \ {0}) := by
      refine (((((hgT_diff T hT.le).continuous.continuousOn.mono Set.sdiff_subset).mul
        (Continuous.continuousOn (by fun_prop))).mul
        (Continuous.continuousOn (by fun_prop))).div continuousOn_id) (fun _ hz => hz.2)
    have hInt_horiz : ∀ {F : ℂ → ℂ} {c d s : ℝ}, s ≠ 0 →
        ContinuousOn F (([[c, d]] ×ℂ [[-|s|, |s|]]) \ {0}) →
        IntervalIntegrable (fun x : ℝ => F (x + (s : ℂ) * I)) volume c d := by
      intro F c d s hs hF
      refine (hF.comp (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨⟨by simpa using hx, ?_⟩, fun h0 => ?_⟩).intervalIntegrable
      · simp [neg_abs_le, le_abs_self]
      · have := congr_arg Complex.im h0; simp at this; exact hs this
    have hInt_vert : ∀ {F : ℂ → ℂ} {c : ℝ}, c ≠ 0 →
        ContinuousOn F (([[c, c]] ×ℂ [[-R, R]]) \ {0}) →
        IntervalIntegrable (fun y : ℝ => F (c + (y : ℂ) * I)) volume (-R) R := by
      intro F c hc hF
      refine (hF.comp (Continuous.continuousOn (by fun_prop)) fun y hy => ⟨⟨by simp, by simpa using hy⟩, fun h0 => ?_⟩).intervalIntegrable
      have := congr_arg Complex.re h0; simp at this; exact hc this
    have hsub_seg : ∀ (c d : ℝ), -δ ≤ c → c ≤ d → d ≤ R → ([[c, d]] ×ℂ [[-|-R|, |-R|]]) \ {0} ⊆ ([[-δ, R]] ×ℂ [[-R, R]]) \ {0} := by
      intro c d hc hcd hd z hz
      refine ⟨⟨?_, ?_⟩, hz.2⟩
      · rw [uIcc_of_le (by linarith : -δ ≤ R)]
        have h1 : z.re ∈ [[c, d]] := hz.1.1
        rw [uIcc_of_le hcd] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · simpa [abs_neg, abs_of_pos hR] using hz.1.2
    -- Split horizontal integrals of FT at 0, and split [-δ, 0] into GT - JT, then combine JT with [-R, -δ]
    have hbot_split : (∫ x : ℝ in (-δ)..R, FT (x + (-R : ℝ) * I)) =
        (∫ x : ℝ in (0 : ℝ)..R, FT (x + (-R : ℝ) * I)) +
        (∫ x : ℝ in (-δ)..0, GT (x + (-R : ℝ) * I)) -
        (∫ x : ℝ in (-δ)..0, JT (x + (-R : ℝ) * I)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hInt_horiz (neg_ne_zero.mpr hR.ne') (hFT_cont.mono (hsub_seg (-δ) 0 le_rfl (by linarith) hR.le)))
        (hInt_horiz (neg_ne_zero.mpr hR.ne') (hFT_cont.mono (hsub_seg 0 R (by linarith) hR.le le_rfl)))
      have h2 : (∫ x : ℝ in (-δ)..0, FT (x + (-R : ℝ) * I)) =
          (∫ x : ℝ in (-δ)..0, GT (x + (-R : ℝ) * I)) - (∫ x : ℝ in (-δ)..0, JT (x + (-R : ℝ) * I)) := by
        simp_rw [hFT_split]
        exact intervalIntegral.integral_sub
          (hInt_horiz (neg_ne_zero.mpr hR.ne') (hGT_cont.mono (hsub_seg (-δ) 0 le_rfl (by linarith) hR.le)))
          (hInt_horiz (neg_ne_zero.mpr hR.ne') (hJT_cont.mono (fun _ hz => ⟨trivial, hz.2⟩)))
      linear_combination -h1 + h2
    have htop_split : (∫ x : ℝ in (-δ)..R, FT (x + (R : ℝ) * I)) =
        (∫ x : ℝ in (0 : ℝ)..R, FT (x + (R : ℝ) * I)) +
        (∫ x : ℝ in (-δ)..0, GT (x + (R : ℝ) * I)) -
        (∫ x : ℝ in (-δ)..0, JT (x + (R : ℝ) * I)) := by
      have hsub_pos : ∀ (c d : ℝ), -δ ≤ c → c ≤ d → d ≤ R → ([[c, d]] ×ℂ [[-|R|, |R|]]) \ {0} ⊆ ([[-δ, R]] ×ℂ [[-R, R]]) \ {0} := by
        intro c d hc hcd hd; simp only [abs_neg] at hsub_seg; exact hsub_seg c d hc hcd hd
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hInt_horiz hR.ne' (hFT_cont.mono (hsub_pos (-δ) 0 le_rfl (by linarith) hR.le)))
        (hInt_horiz hR.ne' (hFT_cont.mono (hsub_pos 0 R (by linarith) hR.le le_rfl)))
      have h2 : (∫ x : ℝ in (-δ)..0, FT (x + (R : ℝ) * I)) =
          (∫ x : ℝ in (-δ)..0, GT (x + (R : ℝ) * I)) - (∫ x : ℝ in (-δ)..0, JT (x + (R : ℝ) * I)) := by
        simp_rw [hFT_split]
        exact intervalIntegral.integral_sub
          (hInt_horiz hR.ne' (hGT_cont.mono (hsub_pos (-δ) 0 le_rfl (by linarith) hR.le)))
          (hInt_horiz hR.ne' (hJT_cont.mono (fun _ hz => ⟨trivial, hz.2⟩)))
      linear_combination -h1 + h2
    have hleft_split : (∫ y : ℝ in (-R)..R, FT ((-δ : ℝ) + y * I)) =
        (∫ y : ℝ in (-R)..R, GT ((-δ : ℝ) + y * I)) - (∫ y : ℝ in (-R)..R, JT ((-δ : ℝ) + y * I)) := by
      simp_rw [hFT_split]
      have hsub_v : (([[-δ, -δ]] ×ℂ [[-R, R]]) \ {0}) ⊆ ([[-δ, R]] ×ℂ [[-R, R]]) \ {0} := by
        intro z hz; refine ⟨⟨?_, hz.1.2⟩, hz.2⟩
        rw [uIcc_of_le (by linarith : -δ ≤ R)]
        have hz1 : z.re = -δ := by simpa using hz.1.1
        exact ⟨by linarith, by linarith⟩
      exact intervalIntegral.integral_sub
        (hInt_vert (neg_ne_zero.mpr hδ_pos.ne') (hGT_cont.mono hsub_v))
        (hInt_vert (neg_ne_zero.mpr hδ_pos.ne') (hJT_cont.mono (fun _ hz => ⟨trivial, hz.2⟩)))
    have hJT_bot_merge : (∫ x : ℝ in (-R)..(-δ), JT (x + (-R : ℝ) * I)) +
        (∫ x : ℝ in (-δ)..0, JT (x + (-R : ℝ) * I)) = ∫ x : ℝ in (-R)..0, JT (x + (-R : ℝ) * I) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hInt_horiz (neg_ne_zero.mpr hR.ne') (hJT_cont.mono (fun _ hz => ⟨trivial, hz.2⟩)))
        (hInt_horiz (neg_ne_zero.mpr hR.ne') (hJT_cont.mono (fun _ hz => ⟨trivial, hz.2⟩)))
    have hJT_top_merge : (∫ x : ℝ in (-R)..(-δ), JT (x + (R : ℝ) * I)) +
        (∫ x : ℝ in (-δ)..0, JT (x + (R : ℝ) * I)) = ∫ x : ℝ in (-R)..0, JT (x + (R : ℝ) * I) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hInt_horiz hR.ne' (hJT_cont.mono (fun _ hz => ⟨trivial, hz.2⟩)))
        (hInt_horiz hR.ne' (hJT_cont.mono (fun _ hz => ⟨trivial, hz.2⟩)))
    -- Exact algebraic identity combining hres and hJT_zero!
    have hcomb : 2 * Real.pi * I * (g 0 - gT T 0) =
        (∫ x : ℝ in (0 : ℝ)..R, FT (x + (-R : ℝ) * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, FT (x + (R : ℝ) * I)) +
        I * (∫ y : ℝ in (-R)..R, FT (R + y * I)) -
        (∫ x : ℝ in (-R)..0, JT (x + (-R : ℝ) * I)) +
        (∫ x : ℝ in (-R)..0, JT (x + (R : ℝ) * I)) +
        I * (∫ y : ℝ in (-R)..R, JT ((-R : ℝ) + y * I)) +
        (∫ x : ℝ in (-δ)..0, GT (x + (-R : ℝ) * I)) -
        (∫ x : ℝ in (-δ)..0, GT (x + (R : ℝ) * I)) -
        I * (∫ y : ℝ in (-R)..R, GT ((-δ : ℝ) + y * I)) := by
      change (∫ x : ℝ in (-δ)..R, FT (x + (-R : ℝ) * I)) -
        (∫ x : ℝ in (-δ)..R, FT (x + (R : ℝ) * I)) +
        I * (∫ y : ℝ in (-R)..R, FT (R + y * I)) -
        I * (∫ y : ℝ in (-R)..R, FT ((-δ : ℝ) + y * I)) = 2 * Real.pi * I * (g 0 - gT T 0) at hres
      linear_combination -hres + hbot_split - htop_split - I * hleft_split + hJT_zero - hJT_bot_merge + hJT_top_merge
    -- Now bound each of the 9 terms!
    have b_FT_horiz : ∀ s : ℝ, |s| = R → ‖∫ x : ℝ in (0 : ℝ)..R, FT (x + (s : ℂ) * I)‖ ≤ 3 * B / R := by
      intro s hs
      have hle : ‖∫ x : ℝ in (0 : ℝ)..R, FT (x + (s : ℂ) * I)‖ ≤ ∫ _x : ℝ in (0 : ℝ)..R, (3 * B / R ^ 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hR.le ?_ intervalIntegrable_const
        filter_upwards with x hx
        have h1 : ‖(g ((x : ℂ) + (s : ℂ) * I) - gT T ((x : ℂ) + (s : ℂ) * I)) *
            Complex.exp (((x : ℂ) + (s : ℂ) * I) * T)‖ ≤ B / x := by
          simpa using hright_bdd T hT.le ((x : ℂ) + (s : ℂ) * I) (by simpa using hx.1)
        have h2 := hKR_horiz x (by rw [abs_of_pos hx.1]; exact hx.2) s hs
        have hFT_eq : FT ((x : ℂ) + (s : ℂ) * I) =
            ((g ((x : ℂ) + (s : ℂ) * I) - gT T ((x : ℂ) + (s : ℂ) * I)) *
              Complex.exp (((x : ℂ) + (s : ℂ) * I) * T)) *
            (KR ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I)) := by dsimp [FT, HT]; ring
        rw [hFT_eq, norm_mul]
        have hxpos : 0 < x := hx.1
        calc _ ≤ (B / x) * (3 * |x| / R ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := by rw [abs_of_pos hxpos]; field_simp [hxpos.ne', hR.ne']
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      calc _ ≤ R * (3 * B / R ^ 2) := hle
        _ = 3 * B / R := by field_simp [hR.ne']
    have b_FT_vert : ‖∫ y : ℝ in (-R)..R, FT (R + y * I)‖ ≤ 6 * B / R := by
      have hle : ‖∫ y : ℝ in (-R)..R, FT (R + y * I)‖ ≤ ∫ _y : ℝ in (-R)..R, (3 * B / R ^ 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ intervalIntegrable_const
        filter_upwards with y hy
        have h1 : ‖(g ((R : ℂ) + (y : ℂ) * I) - gT T ((R : ℂ) + (y : ℂ) * I)) *
            Complex.exp (((R : ℂ) + (y : ℂ) * I) * T)‖ ≤ B / R := by
          simpa using hright_bdd T hT.le ((R : ℂ) + (y : ℂ) * I) (by simpa using hR)
        have h2 := hKR_vert R y (by rw [abs_of_pos hR]) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
        have h3 : R ≤ ‖(R : ℂ) + (y : ℂ) * I‖ := by
          have hre : ((R : ℂ) + (y : ℂ) * I).re = R := by simp
          calc R = |((R : ℂ) + (y : ℂ) * I).re| := by rw [hre, abs_of_pos hR]
            _ ≤ ‖(R : ℂ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _
        have hFT_eq : FT ((R : ℂ) + (y : ℂ) * I) =
            ((g ((R : ℂ) + (y : ℂ) * I) - gT T ((R : ℂ) + (y : ℂ) * I)) *
              Complex.exp (((R : ℂ) + (y : ℂ) * I) * T)) *
            (KR ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I)) := by dsimp [FT, HT]; ring
        rw [hFT_eq, norm_mul, norm_div]
        calc _ ≤ (B / R) * (3 / R) := mul_le_mul h1 (div_le_div₀ (by norm_num) h2 hR h3) (by positivity) (by positivity)
          _ = 3 * B / R ^ 2 := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      calc _ ≤ (R - -R) * (3 * B / R ^ 2) := hle
        _ = 6 * B / R := by field_simp [hR.ne']; ring
    have b_JT_horiz : ∀ s : ℝ, |s| = R → ‖∫ x : ℝ in (-R)..0, JT (x + (s : ℂ) * I)‖ ≤ 3 * B / R := by
      intro s hs
      have hle : ‖∫ x : ℝ in (-R)..0, JT (x + (s : ℂ) * I)‖ ≤ ∫ _x : ℝ in (-R)..0, (3 * B / R ^ 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ intervalIntegrable_const
        have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
        filter_upwards [hne0] with x hx0 hx
        have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
        have h1 : ‖gT T ((x : ℂ) + (s : ℂ) * I) * Complex.exp (((x : ℂ) + (s : ℂ) * I) * T)‖ ≤ B / (-x) := by
          simpa using hleft_bdd T hT.le ((x : ℂ) + (s : ℂ) * I) (by simpa using hx_neg)
        have h2 := hKR_horiz x (by rw [abs_of_neg hx_neg]; linarith [hx.1]) s hs
        have hJT_eq : JT ((x : ℂ) + (s : ℂ) * I) =
            (gT T ((x : ℂ) + (s : ℂ) * I) * Complex.exp (((x : ℂ) + (s : ℂ) * I) * T)) *
            (KR ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I)) := by dsimp [JT]; ring
        rw [hJT_eq, norm_mul]
        have hnxpos : 0 < -x := neg_pos.mpr hx_neg
        calc _ ≤ (B / (-x)) * (3 * |x| / R ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := by rw [abs_of_neg hx_neg]; field_simp [hnxpos.ne', hR.ne']
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      calc _ ≤ (0 - -R) * (3 * B / R ^ 2) := hle
        _ = 3 * B / R := by field_simp [hR.ne']; ring
    have b_JT_vert : ‖∫ y : ℝ in (-R)..R, JT ((-R : ℝ) + y * I)‖ ≤ 6 * B / R := by
      have hle : ‖∫ y : ℝ in (-R)..R, JT ((-R : ℝ) + y * I)‖ ≤ ∫ _y : ℝ in (-R)..R, (3 * B / R ^ 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ intervalIntegrable_const
        filter_upwards with y hy
        have h1 : ‖gT T ((-R : ℝ) + (y : ℂ) * I) * Complex.exp (((-R : ℝ) + (y : ℂ) * I) * T)‖ ≤ B / R := by
          simpa using hleft_bdd T hT.le ((-R : ℝ) + (y : ℂ) * I) (by simpa using neg_lt_zero.mpr hR)
        have h2 := hKR_vert (-R) y (by rw [abs_neg, abs_of_pos hR]) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
        have h3 : R ≤ ‖(-R : ℝ) + (y : ℂ) * I‖ := by
          have hre : ((-R : ℝ) + (y : ℂ) * I).re = -R := by simp
          calc R = |((-R : ℝ) + (y : ℂ) * I).re| := by rw [hre, abs_neg, abs_of_pos hR]
            _ ≤ ‖(-R : ℝ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _
        have hJT_eq : JT ((-R : ℝ) + (y : ℂ) * I) =
            (gT T ((-R : ℝ) + (y : ℂ) * I) * Complex.exp (((-R : ℝ) + (y : ℂ) * I) * T)) *
            (KR ((-R : ℝ) + (y : ℂ) * I) / ((-R : ℝ) + (y : ℂ) * I)) := by dsimp [JT]; ring
        rw [hJT_eq, norm_mul, norm_div]
        calc _ ≤ (B / R) * (3 / R) := mul_le_mul h1 (div_le_div₀ (by norm_num) h2 hR h3) (by positivity) (by positivity)
          _ = 3 * B / R ^ 2 := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      calc _ ≤ (R - -R) * (3 * B / R ^ 2) := hle
        _ = 6 * B / R := by field_simp [hR.ne']; ring
    have b_GT_horiz : ∀ s : ℝ, |s| = R → ‖∫ x : ℝ in (-δ)..0, GT (x + (s : ℂ) * I)‖ ≤ 3 * M * δ / (R ^ 2 * T) := by
      intro s hs
      have hle : ‖∫ x : ℝ in (-δ)..0, GT (x + (s : ℂ) * I)‖ ≤
          ∫ x : ℝ in (-δ)..0, (3 * M * δ / R ^ 2) * Real.exp (x * T) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
          (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).const_mul _).intervalIntegrable (-δ) 0)
        filter_upwards with x hx
        have h1 : ‖g ((x : ℂ) + (s : ℂ) * I)‖ ≤ M :=
          hM _ ⟨⟨by simpa using hx.1.le, by simpa using hx.2⟩, by simp; exact abs_le.mp hs.le⟩
        have hxabs : |x| ≤ δ := by rw [abs_of_nonpos hx.2]; linarith [hx.1]
        have h2 := hKR_horiz x (hxabs.trans (by linarith)) s hs
        have hGT_eq : GT ((x : ℂ) + (s : ℂ) * I) =
            g ((x : ℂ) + (s : ℂ) * I) * Complex.exp (((x : ℂ) + (s : ℂ) * I) * T) *
            (KR ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I)) := by dsimp [GT]; ring
        rw [hGT_eq, norm_mul, norm_mul, Complex.norm_exp]
        have hre : (((x : ℂ) + (s : ℂ) * I) * T).re = x * T := by simp
        rw [hre]
        calc _ ≤ (M * Real.exp (x * T)) * (3 * |x| / R ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h2 (norm_nonneg _) (by positivity)
          _ ≤ (M * Real.exp (x * T)) * (3 * δ / R ^ 2) := by
              gcongr
          _ = (3 * M * δ / R ^ 2) * Real.exp (x * T) := by ring
      have heval : (∫ x : ℝ in (-δ)..0, (3 * M * δ / R ^ 2) * Real.exp (x * T)) =
          (3 * M * δ / (R ^ 2 * T)) * (1 - Real.exp (-δ * T)) := by
        have hderiv : ∀ x ∈ Set.uIcc (-δ) 0,
            HasDerivAt (fun x => (3 * M * δ / (R ^ 2 * T)) * Real.exp (x * T))
              ((3 * M * δ / R ^ 2) * Real.exp (x * T)) x := by
          intro x _
          have hd1 : HasDerivAt (fun x => x * T) T x := by simpa using (hasDerivAt_id x).mul_const T
          have hd2 := ((Real.hasDerivAt_exp (x * T)).comp x hd1).const_mul (3 * M * δ / (R ^ 2 * T))
          refine hd2.congr_deriv ?_
          field_simp [hT.ne', hR.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).const_mul _).intervalIntegrable (-δ) 0)]
        simp only [zero_mul, Real.exp_zero]; ring
      rw [heval] at hle
      have hsub1 : 1 - Real.exp (-δ * T) ≤ 1 := by linarith [Real.exp_pos (-δ * T)]
      calc _ ≤ (3 * M * δ / (R ^ 2 * T)) * (1 - Real.exp (-δ * T)) := hle
        _ ≤ (3 * M * δ / (R ^ 2 * T)) * 1 := mul_le_mul_of_nonneg_left hsub1 (by positivity)
        _ = 3 * M * δ / (R ^ 2 * T) := mul_one _
    have b_GT_vert : ‖∫ y : ℝ in (-R)..R, GT ((-δ : ℝ) + y * I)‖ ≤ 6 * M * R / δ * Real.exp (-δ * T) := by
      have hle : ‖∫ y : ℝ in (-R)..R, GT ((-δ : ℝ) + y * I)‖ ≤
          ∫ _y : ℝ in (-R)..R, (3 * M / δ * Real.exp (-δ * T)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ intervalIntegrable_const
        filter_upwards with y hy
        have h1 : ‖g ((-δ : ℝ) + (y : ℂ) * I)‖ ≤ M :=
          hM _ ⟨⟨by simp, by simp [hδ_pos.le]⟩, by simp; exact ⟨hy.1.le, hy.2⟩⟩
        have h2 := hKR_vert (-δ) y (by rw [abs_neg, abs_of_pos hδ_pos]; linarith) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
        have h3 : δ ≤ ‖(-δ : ℝ) + (y : ℂ) * I‖ := by
          have hre : ((-δ : ℝ) + (y : ℂ) * I).re = -δ := by simp
          calc δ = |((-δ : ℝ) + (y : ℂ) * I).re| := by rw [hre, abs_neg, abs_of_pos hδ_pos]
            _ ≤ ‖(-δ : ℝ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _
        have hGT_eq : GT ((-δ : ℝ) + (y : ℂ) * I) =
            g ((-δ : ℝ) + (y : ℂ) * I) * Complex.exp (((-δ : ℝ) + (y : ℂ) * I) * T) *
            (KR ((-δ : ℝ) + (y : ℂ) * I) / ((-δ : ℝ) + (y : ℂ) * I)) := by dsimp [GT]; ring
        rw [hGT_eq, norm_mul, norm_mul, norm_div, Complex.norm_exp]
        have hre : (((-δ : ℝ) + (y : ℂ) * I) * T).re = -δ * T := by simp
        rw [hre]
        calc _ ≤ (M * Real.exp (-δ * T)) * (3 / δ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
                (div_le_div₀ (by norm_num) h2 hδ_pos h3) (by positivity) (by positivity)
          _ = 3 * M / δ * Real.exp (-δ * T) := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      calc _ ≤ (R - -R) * (3 * M / δ * Real.exp (-δ * T)) := hle
        _ = 6 * M * R / δ * Real.exp (-δ * T) := by ring
    -- Triangle inequality on hcomb!
    have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I * (g 0 - gT T 0)‖ = 2 * Real.pi * ‖g 0 - gT T 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [← hnorm_lhs, hcomb]
    have b1 := b_FT_horiz (-R) (by rw [abs_neg, abs_of_pos hR])
    have b2 := b_FT_horiz R (abs_of_pos hR)
    have b3 := b_JT_horiz (-R) (by rw [abs_neg, abs_of_pos hR])
    have b4 := b_JT_horiz R (abs_of_pos hR)
    have b5 := b_GT_horiz (-R) (by rw [abs_neg, abs_of_pos hR])
    have b6 := b_GT_horiz R (abs_of_pos hR)
    have htri9 : ∀ (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℂ),
        ‖(((((((a₁ - a₂) + a₃) - a₄) + a₅) + a₆) + a₇) - a₈) - a₉‖ ≤
          ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ + ‖a₇‖ + ‖a₈‖ + ‖a₉‖ := by
      intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉
      have h1 := norm_sub_le (((((((a₁ - a₂) + a₃) - a₄) + a₅) + a₆) + a₇) - a₈) a₉
      have h2 := norm_sub_le ((((((a₁ - a₂) + a₃) - a₄) + a₅) + a₆) + a₇) a₈
      have h3 := norm_add_le (((((a₁ - a₂) + a₃) - a₄) + a₅) + a₆) a₇
      have h4 := norm_add_le ((((a₁ - a₂) + a₃) - a₄) + a₅) a₆
      have h5 := norm_add_le (((a₁ - a₂) + a₃) - a₄) a₅
      have h6 := norm_sub_le ((a₁ - a₂) + a₃) a₄
      have h7 := norm_add_le (a₁ - a₂) a₃
      have h8 := norm_sub_le a₁ a₂
      linarith
    refine (htri9 _ _ _ _ _ _ _ _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul]
    have hsum_eq : 3 * B / R + 3 * B / R + 6 * B / R + 3 * B / R + 3 * B / R + 6 * B / R +
        3 * M * δ / (R ^ 2 * T) + 3 * M * δ / (R ^ 2 * T) + 6 * M * R / δ * Real.exp (-δ * T) =
        24 * B / R + 6 * M * R / δ * Real.exp (-δ * T) + 6 * M * δ / (R ^ 2 * T) := by ring
    linarith
  -- Choose T₀ large enough so the tail terms are < π * ε
  have htail_lim : Tendsto (fun T : ℝ =>
      (6 * M * R / δ * Real.exp (-δ * T) + 6 * M * δ / (R ^ 2 * T)) / (2 * Real.pi)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-δ * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) tendsto_id)
    have h2 : Tendsto (fun T : ℝ => 6 * M * δ / (R ^ 2 * T)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (show 0 < R ^ 2 by positivity) tendsto_id)
    simpa using ((h1.const_mul (6 * M * R / δ)).add h2).div_const (2 * Real.pi)
  have hev := (tendsto_order.mp htail_lim).2 (ε / 2) (by linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hT)
  have hT_ge : T₀ ≤ T := le_trans (le_max_left _ _) hT
  rw [dist_eq_norm, ← hgT_zero T, norm_sub_rev]
  have hmb := hmain_bound T hTpos
  have htail_lt := hT₀ T hT_ge
  have hdiv : ‖g 0 - gT T 0‖ ≤
      24 * B / (2 * Real.pi * R) +
      (6 * M * R / δ * Real.exp (-δ * T) + 6 * M * δ / (R ^ 2 * T)) / (2 * Real.pi) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [← le_div_iff₀' h2pi] at hmb
    calc ‖g 0 - gT T 0‖ ≤ (24 * B / R + 6 * M * R / δ * Real.exp (-δ * T) +
          6 * M * δ / (R ^ 2 * T)) / (2 * Real.pi) := hmb
      _ = 24 * B / (2 * Real.pi * R) +
          (6 * M * R / δ * Real.exp (-δ * T) + 6 * M * δ / (R ^ 2 * T)) / (2 * Real.pi) := by
          field_simp [hR.ne', Real.pi_pos.ne']; ring
  linarith

/-! ### Part 4: Analytic Continuation of `-ζ'(z+1)/((z+1)ζ(z+1)) - 1/z` and Laplace Identity -/

/-- The shifted logarithmic derivative `g(z) = -ζ'(z+1) / ((z+1) ζ(z+1)) - 1/z`
(with its removable singularity at `z = 0` filled in) is holomorphic on an open set `U`
containing `{z : ℂ | 0 ≤ z.re}`. -/
private lemma exists_holo_ext_zeta :
    ∃ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧
      DifferentiableOn ℂ g U ∧
      ∀ z : ℂ, 0 < z.re →
        g z = -deriv riemannZeta (z + 1) / ((z + 1) * riemannZeta (z + 1)) - 1 / z := by
  -- Define φ(s) = (s - 1) * ζ(s), updated at s = 1 to 1.
  -- Since (s - 1) * ζ(s) → 1 as s → 1, φ is entire and φ(s) ≠ 0 on {1 ≤ s.re}!
  let φ : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
  have hφ_diff : Differentiable ℂ φ := by
    have hdiff_compl : DifferentiableOn ℂ (fun s => (s - 1) * riemannZeta s) (Set.univ \ {1}) :=
      fun s hs => ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs.2)).differentiableWithinAt
    have hlim : Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one
    have hrem := Complex.differentiableOn_update_limUnder_of_isLittleO (s := Set.univ) Filter.univ_mem hdiff_compl ?_
    · rw [hlim.limUnder_eq] at hrem
      exact differentiableOn_univ.mp hrem
    · rw [Asymptotics.isLittleO_iff]
      intro c hc
      have h1 : ∀ᶠ s in 𝓝[≠] (1 : ℂ), ‖(s - 1) * riemannZeta s‖ ≤ 2 := by
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds 1 zero_lt_one)] with s hs
        rw [dist_eq_norm] at hs
        have := norm_sub_norm_le ((s - 1) * riemannZeta s) 1
        rw [norm_one] at this; linarith
      have h2 : ∀ᶠ s in 𝓝[≠] (1 : ℂ), ‖s - 1‖ ≤ c / 2 := by
        have hmem : Metric.ball (1 : ℂ) (c / 2) ∈ 𝓝 (1 : ℂ) := Metric.ball_mem_nhds 1 (by linarith)
        filter_upwards [nhdsWithin_le_nhds hmem] with s hs
        rw [Metric.mem_ball, dist_eq_norm] at hs; exact hs.le
      filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 hne
      have hpos : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [sub_self, zero_mul, sub_zero, norm_inv]
      calc ‖(s - 1) * riemannZeta s‖ ≤ 2 := hs1
        _ = c * (c / 2)⁻¹ := by field_simp [hc.ne']
        _ ≤ c * ‖s - 1‖⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hpos hs2) hc.le
  have hφ_ne : ∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0 := by
    intro s hs
    by_cases hs1 : s = 1
    · subst hs1; simp [φ]
    · simp only [φ, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs)
  -- Notice: for s ≠ 1, -ζ'(s)/ζ(s) - 1/(s-1) = -φ'(s)/φ(s)!
  -- Because φ(s) = (s - 1) ζ(s) ⇒ φ'(s) = ζ(s) + (s - 1) ζ'(s) ⇒ φ'(s)/φ(s) = 1/(s-1) + ζ'(s)/ζ(s)!
  -- Therefore -ζ'(s)/(s * ζ(s)) - 1/(s - 1) = (-φ'(s)/φ(s) + 1/(s-1))/s - 1/(s-1)
  --   Wait: 1/(s*(s-1)) - 1/(s-1) = (1 - s)/(s*(s-1)) = -1/s!!
  -- So -ζ'(z+1)/((z+1)ζ(z+1)) - 1/z = -φ'(z+1)/((z+1)φ(z+1)) - 1/(z+1)!!
  -- NO POLE AT ALL AT z = 0!! ZERO REMOVABLE SINGULARITY NEEDED FOR g!!
  let g : ℂ → ℂ := fun z => -deriv φ (z + 1) / ((z + 1) * φ (z + 1)) - 1 / (z + 1)
  let U : Set ℂ := {z : ℂ | z + 1 ≠ 0 ∧ φ (z + 1) ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage (continuous_id.add continuous_const)).inter
      (isOpen_ne.preimage (hφ_diff.continuous.comp (continuous_id.add continuous_const)))
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    have hz' : 0 ≤ z.re := hz
    have hre1 : 1 ≤ (z + 1).re := by simp; linarith
    refine ⟨fun h0 => by have := congr_arg Complex.re h0; simp at this; linarith, hφ_ne (z + 1) hre1⟩
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hdφ : Differentiable ℂ (deriv φ) := hφ_diff.deriv
    have h1 : DifferentiableAt ℂ (fun z => -deriv φ (z + 1)) z :=
      ((hdφ (z + 1)).comp z (differentiableAt_id.add_const 1)).neg
    have h2 : DifferentiableAt ℂ (fun z => (z + 1) * φ (z + 1)) z :=
      (differentiableAt_id.add_const 1).mul ((hφ_diff (z + 1)).comp z (differentiableAt_id.add_const 1))
    have h3 : DifferentiableAt ℂ (fun z => (1 : ℂ) / (z + 1)) z :=
      (differentiableAt_const 1).div (differentiableAt_id.add_const 1) hz.1
    exact ((h1.div h2 (mul_ne_zero hz.1 hz.2)).sub h3).differentiableWithinAt
  refine ⟨g, U, hU_open, hU_sub, hg_diff, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hz1_ne : z + 1 ≠ 1 := fun h => hz0 (by linear_combination h)
  have hz1_0 : z + 1 ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
  have hre1 : 1 ≤ (z + 1).re := by simp; linarith
  have hζ_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre1
  have hφ_eq : φ (z + 1) = z * riemannZeta (z + 1) := by
    simp [φ, Function.update_of_ne hz1_ne]
  have hφ_deriv : deriv φ (z + 1) = riemannZeta (z + 1) + z * deriv riemannZeta (z + 1) := by
    have hev : φ =ᶠ[𝓝 (z + 1)] fun s => (s - 1) * riemannZeta s := by
      filter_upwards [isOpen_ne.mem_nhds hz1_ne] with s hs
      simp [φ, Function.update_of_ne hs]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s => (s - 1) * riemannZeta s)
        (1 * riemannZeta (z + 1) + ((z + 1) - 1) * deriv riemannZeta (z + 1)) (z + 1) :=
      ((hasDerivAt_id (z + 1)).sub_const 1).mul (differentiableAt_riemannZeta hz1_ne).hasDerivAt
    simpa using hd.deriv
  dsimp [g]
  rw [hφ_eq, hφ_deriv]
  field_simp [hz0, hz1_0, hζ_ne]
  ring

/-- Laplace transform identity for `ψ(exp t) * exp(-t) - 1` on `0 < z.re`. -/
private lemma laplace_psi_sub_one {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Set.Ioi (0 : ℝ), ((ψ (Real.exp t) * Real.exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-z * t)) =
      -deriv riemannZeta (z + 1) / ((z + 1) * riemannZeta (z + 1)) - 1 / z := by
  set s : ℂ := z + 1
  have hs : 1 < s.re := by simp [s]; linarith
  have hs0 : s ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  -- Part A: ∫_0^∞ exp(-z * t) dt = 1 / z
  have hint_one : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * t)) = 1 / z := by
    have h := integral_exp_mul_complex_Ioi (show (-z).re < 0 by simp; linarith) 0
    rw [h]
    simp [div_eq_mul_inv]
  -- Part B: ∫_0^∞ ψ(exp t) * exp(-s * t) dt = L(Λ, s) / s
  have hint_psi : (∫ t in Set.Ioi (0 : ℝ), (ψ (Real.exp t) : ℂ) * Complex.exp (-s * t)) =
      LSeries (fun n => (Λ n : ℂ)) s / s := by
    obtain ⟨B, hB, hψB⟩ := psi_le_const_mul
    let fN (N : ℕ) (t : ℝ) : ℂ :=
      (∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) else 0) * Complex.exp (-s * t)
    have hfN_meas : ∀ N, AEStronglyMeasurable (fN N) (volume.restrict (Set.Ioi 0)) := by
      intro N
      have hterm : ∀ n : ℕ, Measurable (fun t : ℝ => if (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) else 0) := fun n =>
        Measurable.ite (measurableSet_le measurable_const Real.continuous_exp.measurable)
          measurable_const measurable_const
      exact ((Finset.measurable_sum _ fun n _ => hterm n).mul
        (Continuous.measurable (by fun_prop))).aestronglyMeasurable
    have hbound_int : IntegrableOn (fun t : ℝ => B * Real.exp ((1 - s.re) * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (show 1 - s.re < 0 by linarith) 0).const_mul B
    have hfN_bdd : ∀ N, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        ‖fN N t‖ ≤ B * Real.exp ((1 - s.re) * t) := by
      intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp [fN]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
      rw [hre]
      have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) else 0‖ ≤ ψ (Real.exp t) := by
        have hcast : (∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) else 0) =
            ((∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ Real.exp t then Λ n else 0 : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun n _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl])]
        unfold Chebyshev.psi
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Icc.mp hn'.1).1, Nat.le_floor hn'.2⟩
      calc _ ≤ ψ (Real.exp t) * Real.exp (-s.re * t) := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
        _ ≤ (B * Real.exp t) * Real.exp (-s.re * t) :=
            mul_le_mul_of_nonneg_right (hψB _ (Real.exp_pos t).le) (Real.exp_pos _).le
        _ = B * Real.exp ((1 - s.re) * t) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hfN_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        Tendsto (fun N => fN N t) atTop (𝓝 ((ψ (Real.exp t) : ℂ) * Complex.exp (-s * t))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌊Real.exp t⌋₊] with N hN
      dsimp [fN]; congr 1
      unfold Chebyshev.psi
      push_cast
      rw [← Finset.sum_filter]
      refine (Finset.sum_congr ?_ fun _ _ => rfl).symm
      ext n; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro h
        exact ⟨h.1.1, Nat.le_floor h.2⟩
      · intro h
        exact ⟨⟨h.1, h.2.trans hN⟩, (Nat.le_floor_iff (Real.exp_pos t).le).mp h.2⟩
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t => B * Real.exp ((1 - s.re) * t)) hfN_meas hbound_int hfN_bdd hfN_lim
    -- Evaluate ∫_0^∞ fN N t dt = (∑ n ∈ Icc 1 N, Λ n / n^s) / s
    have hval : ∀ N : ℕ, (∫ t in Set.Ioi (0 : ℝ), fN N t) =
        (∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) / (n : ℂ) ^ s) / s := by
      intro N
      dsimp [fN]
      simp_rw [Finset.sum_mul]
      rw [MeasureTheory.integral_finsetSum]
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
        have hset : (fun t : ℝ => (if (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) else 0) * Complex.exp (-s * t)) =
            Set.indicator (Set.Ici (Real.log (n : ℝ))) (fun t : ℝ => (Λ n : ℂ) * Complex.exp (-s * t)) := by
          ext t; by_cases h : Real.log (n : ℝ) ≤ t
          · rw [Set.indicator_of_mem (show t ∈ Set.Ici (Real.log (n : ℝ)) from h),
                if_pos ((Real.log_le_iff_le_exp hn_pos).mp h)]
          · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (Real.log (n : ℝ)) from h),
                if_neg (fun h' => h ((Real.log_le_iff_le_exp hn_pos).mpr h')), zero_mul]
        rw [hset, MeasureTheory.setIntegral_indicator measurableSet_Ici,
            MeasureTheory.integral_const_mul]
        have hinter : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log (n : ℝ)) : Set ℝ) =ᵐ[volume] Set.Ioi (Real.log (n : ℝ)) := by
          have h1 : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log (n : ℝ)) =
              if n = 1 then Set.Ioi 0 else Set.Ici (Real.log (n : ℝ)) := by
            split_ifs with h1
            · subst h1; simp [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
            · have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
              exact Set.inter_eq_right.mpr fun t ht => hpos.trans_le ht
          rw [h1]
          split_ifs with h1
          · subst h1; simp [Real.log_one]; rfl
          · exact MeasureTheory.Ioi_ae_eq_Ici.symm
        rw [MeasureTheory.setIntegral_congr_set hinter]
        have hint_n := integral_exp_mul_complex_Ioi (show (-s).re < 0 by simp; linarith) (Real.log (n : ℝ))
        rw [hint_n]
        have hcpow : Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'), ← Complex.exp_neg]
          congr 1; rw [Complex.ofReal_log hn_pos.le, Complex.ofReal_natCast]; ring
        rw [hcpow]
        field_simp [hs0]
      · intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show -s.re < 0 by linarith) 0).const_mul (Λ n))
          (((Measurable.ite (measurableSet_le measurable_const Real.continuous_exp.measurable)
            measurable_const measurable_const).mul
            (Continuous.measurable (by fun_prop))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [norm_mul, Complex.norm_exp]
        have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
        rw [hre]
        split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        · rw [norm_zero, zero_mul]; exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
    have hL_lim : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) / (n : ℂ) ^ s) / s)
        atTop (𝓝 (LSeries (fun n => (Λ n : ℂ)) s / s)) := by
      have hsum : HasSum (fun n : ℕ => LSeries.term (fun k => (Λ k : ℂ)) s n) (LSeries (fun k => (Λ k : ℂ)) s) :=
        (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum
      have htend := (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).div_const s
      refine htend.congr fun N => ?_
      dsimp [Function.comp]
      congr 1
      have h0 : LSeries.term (fun k => (Λ k : ℂ)) s 0 = 0 := by simp [LSeries.term]
      have hrg : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by ext k; simp; omega
      rw [hrg, Finset.sum_insert (by simp), h0, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [LSeries.term, hn0]
    exact tendsto_nhds_unique (hdom.congr hval) hL_lim
  -- Combine Part A and Part B with LSeries_vonMangoldt_eq_deriv_riemannZeta_div!
  have hcomb : (fun t : ℝ => ((ψ (Real.exp t) * Real.exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-z * t)) =
      fun t : ℝ => (ψ (Real.exp t) : ℂ) * Complex.exp (-s * t) - Complex.exp (-z * t) := by
    ext t; push_cast
    rw [sub_mul, one_mul, mul_assoc, ← Complex.exp_add]
    congr 2; dsimp [s]; ring
  rw [hcomb, MeasureTheory.integral_sub]
  · rw [hint_psi, hint_one, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    dsimp [s]; rw [div_div, mul_comm (riemannZeta (z + 1))]
  · obtain ⟨B, hB, hψB⟩ := psi_le_const_mul
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show 1 - s.re < 0 by linarith) 0).const_mul B)
      (((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.comp Real.exp_monotone).measurable).mul
        (Continuous.measurable (by fun_prop))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg _), Complex.norm_exp]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [hre]
    calc ψ (Real.exp t) * Real.exp (-s.re * t) ≤ (B * Real.exp t) * Real.exp (-s.re * t) :=
          mul_le_mul_of_nonneg_right (hψB _ (Real.exp_pos t).le) (Real.exp_pos _).le
      _ = B * Real.exp ((1 - s.re) * t) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  · refine Integrable.mono' (integrableOn_exp_mul_Ioi (show -z.re < 0 by linarith) 0)
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_exp]; simp

theorem main : OMA.R_erdos_796_R1.H4 := by
  obtain ⟨B, hB, hψB⟩ := psi_le_const_mul
  obtain ⟨g, U, hU_open, hU_sub, hg_holo, hg_eq⟩ := exists_holo_ext_zeta
  let f : ℝ → ℝ := fun t => ψ (Real.exp t) * Real.exp (-t) - 1
  have hf_meas : AEStronglyMeasurable f volume :=
    (((Chebyshev.psi_mono.comp Real.exp_monotone).measurable.mul
      (Real.continuous_exp.comp continuous_neg).measurable).sub measurable_const).aestronglyMeasurable
  have hf_bdd : ∀ t ≥ 0, |f t| ≤ B + 1 := by
    intro t _
    dsimp [f]
    have h0 : 0 ≤ ψ (Real.exp t) * Real.exp (-t) :=
      mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos _).le
    have h1 : ψ (Real.exp t) * Real.exp (-t) ≤ B := by
      calc ψ (Real.exp t) * Real.exp (-t) ≤ (B * Real.exp t) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (hψB _ (Real.exp_pos t).le) (Real.exp_pos _).le
        _ = B := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [abs_le]; constructor <;> linarith
  have hg_lap : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t) :=
    fun z hz => (hg_eq z hz).trans (laplace_psi_sub_one hz).symm
  have hconv := newman_tauberian (by linarith : 0 < B + 1) hf_meas hf_bdd hU_open hU_sub hg_holo hg_lap
  have hreal : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0).re) := by
    have h := (Complex.continuous_re.tendsto (g 0)).comp hconv
    refine h.congr fun T => ?_
    dsimp [Function.comp]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  exact pnt_of_psi_tendsto (psi_tendsto_of_integral_converges hreal)

end OMA.P_erdos_796_R1_H4

theorem OMA.solution : OMA.R_erdos_796_R1.H4 :=
  OMA.P_erdos_796_R1_H4.main
