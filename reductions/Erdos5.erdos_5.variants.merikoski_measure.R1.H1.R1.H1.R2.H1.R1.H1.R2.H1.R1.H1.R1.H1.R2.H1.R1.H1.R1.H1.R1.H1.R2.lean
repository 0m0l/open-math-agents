import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the Landau bound for the log derivative of a nonprincipal
L-function to three ingredients (Montgomery-Vaughan, Lemma 6.3 route).
H1: Landau lemma. If f is entire, f z0 is not 0 and the ratio of f to f z0 is
at most M on the closed disk of radius r about z0, then at each point z of the
disk of radius r/4 whose real part exceeds the real part of every zero of f in
the disk of radius r/2, the bound -Re f'/f (z) is at most A0 log M / r.
H2: polynomial growth of L(z, chi) on the disk of radius 4 about 2 + i t.
H3: the lower bound 1/4 for the absolute value of L(2 + i t, chi), from the
Dirichlet series (2 - pi^2/6 is more than 1/4).
The zeros of L(s, chi) have real part less than 1 (Mathlib), so the Landau lemma
applies with z0 = 2 + i t and r = 4 at s = sigma + i t, 1 < sigma <= 2.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2

open Filter Real Finset
open scoped Topology BigOperators

-- Landau lemma (Borel-Caratheodory argument), with an absolute constant A0.
def H1 : Prop :=
  ∃ A0 : ℝ, 0 < A0 ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ (z0 : ℂ) (r M : ℝ), 0 < r → f z0 ≠ 0 →
      (∀ z ∈ Metric.closedBall z0 r, ‖f z‖ ≤ M * ‖f z0‖) →
      ∀ z ∈ Metric.closedBall z0 (r / 4),
        (∀ ρ ∈ Metric.closedBall z0 (r / 2), f ρ = 0 → ρ.re < z.re) →
        -(logDeriv f z).re ≤ A0 * Real.log M / r

-- Polynomial growth of a nonprincipal L-function near the line Re s = 2.
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ t : ℝ, ∀ z ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 4,
        ‖χ.LFunction z‖ ≤ A * ((d : ℝ) * (|t| + 2)) ^ A

-- Lower bound on the line Re s = 2.
def H3 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
    1 / 4 ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A0, hA0, hland⟩ ⟨A, hA, hgrow⟩ hcen
  have hK0 : 0 ≤ |Real.log (4 * A)| + A := by
    have := abs_nonneg (Real.log (4 * A))
    linarith
  have hCpos : 0 ≤ A0 / 4 * (|Real.log (4 * A)| + A) :=
    mul_nonneg (by linarith) hK0
  refine ⟨A0 / 4 * (|Real.log (4 * A)| + A) + 1, by linarith, ?_⟩
  intro d _ hd χ hχ σ t hσ hσ2
  have hc := hcen d χ t
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht0 := abs_nonneg t
  have hX4 : (4 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by nlinarith
  have hXpos : (0 : ℝ) < (d : ℝ) * (|t| + 2) := by linarith
  have hlogX : 1 ≤ Real.log ((d : ℝ) * (|t| + 2)) := by
    rw [Real.le_log_iff_exp_le hXpos]
    have := Real.exp_one_lt_d9
    linarith
  have hz0ne : χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    linarith
  have hXA : 0 < ((d : ℝ) * (|t| + 2)) ^ A := Real.rpow_pos_of_pos hXpos A
  have hAX : 0 < A * ((d : ℝ) * (|t| + 2)) ^ A := mul_pos hA hXA
  have hbound : ∀ z ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 4,
      ‖χ.LFunction z‖ ≤ (4 * A * ((d : ℝ) * (|t| + 2)) ^ A) *
        ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro z hz
    have h1 := hgrow d hd χ hχ t z hz
    have h2 := mul_le_mul_of_nonneg_left hc
      (by linarith : (0 : ℝ) ≤ 4 * A * ((d : ℝ) * (|t| + 2)) ^ A)
    linarith
  have hsball : (σ : ℂ) + (t : ℂ) * Complex.I ∈
      Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) (4 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : (σ : ℂ) + (t : ℂ) * Complex.I - ((2 : ℂ) + (t : ℂ) * Complex.I) =
        ((σ - 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have hzero : ∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) (4 / 2),
      χ.LFunction ρ = 0 → ρ.re < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    intro ρ _ hρ
    rw [hsre]
    by_contra hcon
    push_neg at hcon
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by linarith) hρ
  have hL := hland χ.LFunction (DirichletCharacter.differentiable_LFunction hχ)
    ((2 : ℂ) + (t : ℂ) * Complex.I) 4 (4 * A * ((d : ℝ) * (|t| + 2)) ^ A) (by norm_num)
    hz0ne hbound _ hsball hzero
  have hlogM : Real.log (4 * A * ((d : ℝ) * (|t| + 2)) ^ A) =
      Real.log (4 * A) + A * Real.log ((d : ℝ) * (|t| + 2)) := by
    rw [Real.log_mul (mul_pos (by norm_num) hA).ne' hXA.ne', Real.log_rpow hXpos]
  have hlogM' : Real.log (4 * A * ((d : ℝ) * (|t| + 2)) ^ A) ≤
      (|Real.log (4 * A)| + A) * Real.log ((d : ℝ) * (|t| + 2)) := by
    rw [hlogM]
    have h1 := le_abs_self (Real.log (4 * A))
    have h2 := abs_nonneg (Real.log (4 * A))
    have h3 : |Real.log (4 * A)| ≤ |Real.log (4 * A)| * Real.log ((d : ℝ) * (|t| + 2)) := by
      nlinarith
    nlinarith
  have hfin := mul_le_mul_of_nonneg_left hlogM' hA0.le
  have hlx : 0 ≤ Real.log ((d : ℝ) * (|t| + 2)) := by linarith
  nlinarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2
