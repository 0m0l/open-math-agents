import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Landau bound with one zero term for -Re L'/L, without the Hadamard product.
H1: Landau's lemma with zero terms (Jensen + Borel-Caratheodory), for any
holomorphic function on a closed disc: if |f| ≤ M |f s₀| on the disc of radius
3/2 and every zero in the disc of radius 5/4 lies to the left of z, then for
|z - s₀| ≤ 1 and each zero ρ in the disc of radius 5/4,
-Re f'/f (z) ≤ A log M + A - Re 1/(z - ρ).
(The full lemma gives f'/f (z) = sum over the zeros of 1/(z - ρ) + O(log M);
every term has positive real part, so one term may be kept.)
H2: growth bound |L(w, χ)| ≤ B d (|Im w| + 2) for 1/2 ≤ Re w ≤ 4.
H3: the lower bound |L(2 + i t, χ)| ≥ c.
The main theorem applies H1 with s₀ = 2 + i γ, z = σ + i γ and the zero ρ.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Real Complex
open scoped Topology BigOperators

-- Landau's lemma with one zero term, on a fixed configuration of discs.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M →
      DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
      (∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖) →
      ∀ z ∈ Metric.closedBall s₀ 1,
        (∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re) →
        ∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 →
          -(logDeriv f z).re ≤ A * Real.log M + A - (1 / (z - ρ)).re

-- Polynomial growth of nonprincipal L-functions in 1/2 ≤ Re w ≤ 4.
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 →
        ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|w.im| + 2))

-- Uniform lower bound on the line Re s = 2.
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
      c ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

lemma re_im_of_mem {t r : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r) :
    |w.re - 2| ≤ r ∧ |w.im - t| ≤ r := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 := Complex.abs_re_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  have h2 := Complex.abs_im_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A, hA, hL⟩ ⟨B, hB, hG⟩ ⟨c, hc, hlow⟩
  set K : ℝ := 2 * B / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * B / c := by positivity
    linarith
  refine ⟨A * (Real.log K + 2), by
    have := Real.log_nonneg hK1
    positivity, ?_⟩
  intro d _ hd χ hχ ρ hβ1 hβ2 hρ σ hσ1 hσ2
  set t : ℝ := ρ.im with ht
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  set Lg : ℝ := Real.log ((d : ℝ) * (|t| + 2)) with hLg
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℝ := K * ((d : ℝ) * (|t| + 2)) with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hdiff : DifferentiableOn ℂ χ.LFunction (Metric.closedBall s₀ (3 / 2)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hc0 : c ≤ ‖χ.LFunction s₀‖ := hlow d χ t
  have hs₀ne : χ.LFunction s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    linarith
  have hbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖χ.LFunction w‖ ≤ M * ‖χ.LFunction s₀‖ := by
    intro w hw
    obtain ⟨hre, him⟩ := re_im_of_mem hw
    rw [abs_le] at hre him
    have hwre1 : 1 / 2 ≤ w.re := by linarith
    have hwre2 : w.re ≤ 4 := by linarith
    have hg := hG d hd χ hχ w hwre1 hwre2
    have hwim : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + 3 / 2 := by
        rw [abs_le]
        constructor <;> cases abs_cases t <;> linarith
      linarith [abs_nonneg t]
    have hstep : B * ((d : ℝ) * (|w.im| + 2)) ≤ 2 * B * ((d : ℝ) * (|t| + 2)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hwim (mul_nonneg hB.le hd0)
      linarith [h]
    have hKc : 2 * B ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hN0 : 0 ≤ (d : ℝ) * (|t| + 2) := by linarith
    have hM' : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ M * ‖χ.LFunction s₀‖ := by
      rw [hM]
      have h1 : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ K * c * ((d : ℝ) * (|t| + 2)) :=
        mul_le_mul_of_nonneg_right hKc hN0
      have h2 : K * c * ((d : ℝ) * (|t| + 2)) ≤ K * ((d : ℝ) * (|t| + 2)) * ‖χ.LFunction s₀‖ := by
        have hKN : 0 ≤ K * ((d : ℝ) * (|t| + 2)) := by positivity
        nlinarith
      linarith
    linarith
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzre : z.re = σ := by rw [hz]; simp
  have hzeros : ∀ ρ ∈ Metric.closedBall s₀ (5 / 4), χ.LFunction ρ = 0 → ρ.re < z.re := by
    intro ρ _ hρ
    rw [hzre]
    by_contra hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by linarith [not_lt.mp hge]) hρ
  have hρeq : ρ = ((ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    rw [ht]; exact (Complex.re_add_im ρ).symm
  have hρmem : ρ ∈ Metric.closedBall s₀ (5 / 4) := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : ρ - s₀ = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [hs₀]
      conv_lhs => rw [hρeq]
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzρ : z - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hz]
    conv_lhs => rw [hρeq]
    push_cast; ring
  have hinv : (1 / (z - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hzρ, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have key := hL χ.LFunction s₀ M hM1 hdiff hs₀ne hbound z hzmem hzeros ρ hρmem hρ
  rw [hinv] at key
  have hlogM : Real.log M = Real.log K + Lg := by
    rw [hM, Real.log_mul (by linarith) (by linarith)]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hmain : A * Real.log M + A ≤ A * (Real.log K + 2) * Lg := by
    rw [hlogM]
    have : 0 ≤ A * (Real.log K + 1) := by positivity
    nlinarith
  linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
