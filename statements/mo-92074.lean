import Mathlib

/-!
# Logarithmic convexity for the Volterra relaxation equation

Source: https://mathoverflow.net/questions/92074

The kernel may be signed or have an integrable singularity at the origin.
The test uses only iterated integrals of the kernel, with no solution supplied
as input. A geometric tail bound controls the truncation error on each
compact time interval. The example shows that complete monotonicity is not
necessary even for smooth, positive, integrable kernels.
-/

noncomputable section

namespace OMA.S_mo_92074

open Set MeasureTheory

/-- Local integrability on the nonnegative half-line, including at zero. -/
def LocalKernel (a : ℝ → ℝ) : Prop :=
  ∀ T ≥ 0, IntegrableOn a (Ioc 0 T)

/-- Causal convolution, in the integration variable for the kernel. -/
def causal (a f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioc 0 t, a s * f (t - s)

/-- Signed iterated kernel integrals, beginning with the constant term. -/
def coeff (a : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun t => -causal a (coeff a n) t

/-- Sum of the iterated kernel integrals. -/
def kernelSum (a : ℝ → ℝ) (t : ℝ) : ℝ := ∑' n, coeff a n t

/-- The kernel-only test: positivity and a two-time quadratic inequality. -/
def Passes (a : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 < kernelSum a t) ∧
  ∀ u ≥ 0, ∀ v ≥ 0, kernelSum a ((u + v) / 2) ^ 2 ≤ kernelSum a u * kernelSum a v

/-- The Volterra equation in the original integration variable. -/
def Solves (a x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t ≥ 0, x t = 1 - ∫ s in 0..t, a (t - s) * x s

/-- Positive log-convexity, including at the endpoint. -/
def LogConvex (x : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 < x t) ∧ ConvexOn ℝ (Ici 0) (Real.log ∘ x)

theorem main :
    (∀ a, LocalKernel a →
      Solves a (kernelSum a) ∧
      (∀ x, Solves a x → EqOn x (kernelSum a) (Ici 0)) ∧
      ((∃ x, Solves a x ∧ LogConvex x) ↔ Passes a) ∧
      (∀ T ≥ 0, ∃ c ≥ 0,
        (∫ s in Ioc 0 T, ‖a s‖ * Real.exp (-s*c)) ≤ 1/2 ∧
        ∀ (N : ℕ) t, t ∈ Icc 0 T →
          ‖kernelSum a t - ∑ n ∈ Finset.range N, coeff a n t‖ ≤
            2 * (1/2 : ℝ)^N * Real.exp (T*c))) ∧
    (∃ a x, Continuous a ∧ IntegrableOn a (Ici 0) ∧
      (∀ t ≥ 0, 0 < a t) ∧ (∃ t > 0, deriv (deriv a) t < 0) ∧
      Solves a x ∧ LogConvex x) := by
  sorry

end OMA.S_mo_92074
