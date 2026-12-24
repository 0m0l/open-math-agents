import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Four-part decomposition of the Cahen-Mellin contour-shift bound
`R2.H2.R2.H1.R1.H2.R1.H2.R1.H1`.

Write `T = 2^k`, `Y = T^(1/2)`, `X = 2 T^(1/100)`, `M(s) = sum_{d <= X} mu(d) d^(-s)` and
`a_n = sum_{d | n, d <= X} mu(d)`, so that `zeta(s) M(s) = sum a_n n^(-s)`.
For a zeta zero `z = sigma + i gamma` with `1/2 < sigma <= 1`, Cahen-Mellin inversion
`exp(-x) = (1/2 pi i) int_(2) Gamma(w) x^(-w) dw` and a contour shift to `Re(w) = 1/2 - sigma`
(crossing the pole `w = 0` with residue `zeta(z) M(z) = 0` and the pole `w = 1 - z` with residue
`M(1) Gamma(1 - z) Y^(1 - z)`) give the exact identity `H1`:

  `sum_{n <= N} + sum_{n > N} = M(1) Gamma(1-z) Y^(1-z) + (1/2 pi) int_{|u| <= 2T} + (1/2 pi) int_{|u| > 2T}`.

`H2`, `H3`, `H4` bound the truncation tail, the residue at `w = 1 - z`, and the far integral
tail by `1/30` each for large `k`. In `main`, `|Y^(1/2 - sigma + iu)| = T^((1/2)(1/2 - sigma))`
is at most `T^((1/2)(1/2 - q))`, which gives the target with `C = 1`.
A numeric check of the identity (mpmath, sigma = 0.7, gamma = 9, Y = 3, X = 3, generic `z`
with the extra residue `zeta(z) M(z)`) matched to `3e-21`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

/-- Exact Cahen-Mellin contour-shift identity at a zeta zero, split at `N` and at `|u| = 2T`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ z : ℂ, riemannZeta z = 0 → 1 / 2 < z.re → z.re ≤ 1 → 0 < z.im →
    let T : ℝ := (2 : ℝ) ^ k
    let Y : ℝ := T ^ (1 / 2 : ℝ)
    let N : ℕ := 2 ^ (Nat.log 2 ⌊Y * (Real.log T) ^ 2⌋₊ + 1)
    let a : ℕ → ℂ := fun n =>
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
        (ArithmeticFunction.moebius d : ℂ)) * (Real.exp (-(n : ℝ) / Y) : ℂ)
    let M : ℂ → ℂ := fun s => ∑ d ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊,
      (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)
    let f : ℝ → ℂ := fun u =>
      (riemannZeta ((1 / 2 : ℂ) + Complex.I * ((z.im + u : ℝ) : ℂ)) *
        M ((1 / 2 : ℂ) + Complex.I * ((z.im + u : ℝ) : ℂ))) *
      Complex.Gamma ((1 / 2 : ℂ) - (z.re : ℂ) + Complex.I * (u : ℂ)) *
      (Y : ℂ) ^ ((1 / 2 : ℂ) - (z.re : ℂ) + Complex.I * (u : ℂ))
    (∑ n ∈ Finset.Icc (1 : ℕ) N, a n * (n : ℂ) ^ (-z)) +
      (∑' n : ℕ, if N < n then a n * (n : ℂ) ^ (-z) else 0) =
    M 1 * Complex.Gamma (1 - z) * (Y : ℂ) ^ (1 - z) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ u in (-2 * T)..(2 * T), f u) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ u in Set.Iic (-2 * T), f u) + ∫ u in Set.Ioi (2 * T), f u)

/-- The truncation tail `sum_{n > N} a_n exp(-n/Y) n^(-z)` is at most `1/30` for large `k`. -/
def H2 : Prop :=
  ∀ q : ℚ, 1 / 2 < q → q ≤ 7 / 10 → ∃ K : ℕ, ∀ k ≥ K, ∀ z : ℂ,
    (q : ℝ) ≤ z.re → z.re ≤ 1 → (2 : ℝ) ^ k < z.im → z.im ≤ (2 : ℝ) ^ (k + 1) →
    ‖∑' n : ℕ,
      if 2 ^ (Nat.log 2 ⌊((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ k)) ^ 2⌋₊ + 1) < n then
        ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)),
          (ArithmeticFunction.moebius d : ℂ)) *
          (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) : ℂ)) *
        (n : ℂ) ^ (-z)
      else 0‖ ≤ 1 / 30

/-- The residue `M(1) Gamma(1 - z) Y^(1 - z)` at the zeta pole is at most `1/30` for large `k`. -/
def H3 : Prop :=
  ∀ q : ℚ, 1 / 2 < q → q ≤ 7 / 10 → ∃ K : ℕ, ∀ k ≥ K, ∀ z : ℂ,
    (q : ℝ) ≤ z.re → z.re ≤ 1 → (2 : ℝ) ^ k < z.im → z.im ≤ (2 : ℝ) ^ (k + 1) →
    ‖(∑ d ∈ Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)⌋₊,
        (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 : ℂ))) *
      Complex.Gamma (1 - z) * ((((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ (1 - z)‖ ≤ 1 / 30

/-- The far tail `(1/2 pi) int_{|u| > 2T}` of the shifted contour integral is at most `1/30`
for large `k`. -/
def H4 : Prop :=
  ∀ q : ℚ, 1 / 2 < q → q ≤ 7 / 10 → ∃ K : ℕ, ∀ k ≥ K, ∀ z : ℂ,
    (q : ℝ) ≤ z.re → z.re ≤ 1 → (2 : ℝ) ^ k < z.im → z.im ≤ (2 : ℝ) ^ (k + 1) →
    let T : ℝ := (2 : ℝ) ^ k
    let Y : ℝ := T ^ (1 / 2 : ℝ)
    let M : ℂ → ℂ := fun s => ∑ d ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊,
      (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)
    let f : ℝ → ℂ := fun u =>
      (riemannZeta ((1 / 2 : ℂ) + Complex.I * ((z.im + u : ℝ) : ℂ)) *
        M ((1 / 2 : ℂ) + Complex.I * ((z.im + u : ℝ) : ℂ))) *
      Complex.Gamma ((1 / 2 : ℂ) - (z.re : ℂ) + Complex.I * (u : ℂ)) *
      (Y : ℂ) ^ ((1 / 2 : ℂ) - (z.re : ℂ) + Complex.I * (u : ℂ))
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ((∫ u in Set.Iic (-2 * T), f u) + ∫ u in Set.Ioi (2 * T), f u)‖ ≤ 1 / 30

theorem combine {S tl R I E : ℂ} {B : ℝ} (hid : S + tl = R + I + E)
    (htl : ‖tl‖ ≤ 1 / 30) (hR : ‖R‖ ≤ 1 / 30) (hE : ‖E‖ ≤ 1 / 30) (hI : ‖I‖ ≤ B) :
    ‖S‖ ≤ 1 / 10 + B := by
  have hS : S = R + I + E - tl := eq_sub_of_add_eq hid
  rw [hS]
  have h1 := norm_sub_le (R + I + E) tl
  have h2 := norm_add_le (R + I) E
  have h3 := norm_add_le R I
  linarith

theorem main_bound (k : ℕ) (σ q : ℝ) (hqσ : q ≤ σ) (g Gm : ℝ → ℂ) :
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ u in (-2 * (2 : ℝ) ^ k)..(2 * (2 : ℝ) ^ k),
        g u * Gm u *
          ((((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖ ≤
      1 * ((2 : ℝ) ^ k) ^ ((1 / 2 : ℝ) * (1 / 2 - q)) *
        ∫ u in (-2 * (2 : ℝ) ^ k)..(2 * (2 : ℝ) ^ k), ‖g u‖ * ‖Gm u‖ := by
  have hT : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hT1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hY : (0 : ℝ) < ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT _
  have hab : -2 * (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ k := by linarith
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hpt : ∀ u : ℝ, ‖g u * Gm u *
      ((((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖ =
      (((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) ^ (1 / 2 - σ) * (‖g u‖ * ‖Gm u‖) := by
    intro u
    have hre : ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ)).re = 1 / 2 - σ := by simp
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hre]
    ring
  have hint := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
    (f := fun u : ℝ => g u * Gm u *
      ((((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))) hab
  simp only [hpt] at hint
  rw [intervalIntegral.integral_const_mul] at hint
  have hI0 : 0 ≤ ∫ u in (-2 * (2 : ℝ) ^ k)..(2 * (2 : ℝ) ^ k), ‖g u‖ * ‖Gm u‖ :=
    intervalIntegral.integral_nonneg hab (fun u _ => by positivity)
  have hYT : (((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) ^ (1 / 2 - σ) ≤
      ((2 : ℝ) ^ k) ^ ((1 / 2 : ℝ) * (1 / 2 - q)) := by
    rw [← Real.rpow_mul hT.le]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  rw [norm_mul]
  calc ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ * ‖∫ u in (-2 * (2 : ℝ) ^ k)..(2 * (2 : ℝ) ^ k),
        g u * Gm u *
          ((((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖
      ≤ 1 * ‖∫ u in (-2 * (2 : ℝ) ^ k)..(2 * (2 : ℝ) ^ k),
        g u * Gm u *
          ((((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ 1 * ((((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) ^ (1 / 2 - σ) *
          ∫ u in (-2 * (2 : ℝ) ^ k)..(2 * (2 : ℝ) ^ k), ‖g u‖ * ‖Gm u‖) :=
        mul_le_mul_of_nonneg_left hint zero_le_one
    _ ≤ _ := by
        rw [one_mul, one_mul]
        exact mul_le_mul_of_nonneg_right hYT hI0

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 q hq hq7
  obtain ⟨K2, hK2⟩ := h2 q hq hq7
  obtain ⟨K3, hK3⟩ := h3 q hq hq7
  obtain ⟨K4, hK4⟩ := h4 q hq hq7
  refine ⟨1, one_pos, max K2 (max K3 K4), ?_⟩
  intro k hk z hz hqz hz1 hlo hhi
  have hk2 : K2 ≤ k := le_trans (le_max_left _ _) hk
  have hk3 : K3 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk4 : K4 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hqR : (1 / 2 : ℝ) < (q : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hq
    push_cast at this
    linarith
  have hre : (1 / 2 : ℝ) < z.re := lt_of_lt_of_le hqR hqz
  have him : 0 < z.im := lt_trans (by positivity) hlo
  exact combine (h1 k z hz hre hz1 him) (hK2 k hk2 z hqz hz1 hlo hhi)
    (hK3 k hk3 z hqz hz1 hlo hhi) (hK4 k hk4 z hqz hz1 hlo hhi)
    (main_bound k z.re (q : ℝ) hqz _ _)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
