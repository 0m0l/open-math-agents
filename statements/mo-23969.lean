import Mathlib

/-!
# Initial condition of a diffusion approximation

Source: https://mathoverflow.net/questions/23969

The question's martingale rephrasing asks whether convergence in law of the initial
values and convergence in law of the centered martingales to Brownian motion
force a joint limit with an independent initial value and Brownian motion.

The counterexample below starts with the Brownian motion presupposed in the question.
On a product space it constructs discrete real martingales with initial value (B_1).
The centered step paths on the grid (k/(n+1)) converge almost surely uniformly on
each bounded time interval to the Brownian coordinate of that same product space.
Thus their joint limit with the initial value is the pair ((B_1,B)). Independence
already fails at time one. The uncentered value at time one also fails to converge
to the Gaussian law of variance two that an independent Brownian shift would have.
Almost sure local uniform convergence to a continuous path implies the weak path
convergence asked for. The premise about an invariance principle is used in its
explicit marginal convergence sense in the question.
-/

namespace OMA.S_mo_23969

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

/-- The auxiliary natural number is independent of the Brownian sample. -/
noncomputable def auxiliary : Measure ℕ :=
  geometricMeasure ⟨1 / 2, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure auxiliary := by
  unfold auxiliary
  infer_instance

/-- The time step is (1/(n+1)). -/
noncomputable def stepIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊

theorem main :
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ),
      (∀ t, Measurable (B t)) → IsBrownianReal B P →
      ∃ (F : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (Ω × ℕ)))
        (M : ℕ → ℕ → Ω × ℕ → ℝ),
        (∀ n, Martingale (M n) (F n) (P.prod auxiliary)) ∧
        (∀ n ω, M n 0 ω = B 1 ω.1) ∧
        (∀ᵐ ω ∂P.prod auxiliary, ∀ T : ℝ≥0,
          TendstoUniformlyOn
            (fun n t => M n (stepIndex n t) ω - M n 0 ω)
            (fun t => B t ω.1) atTop (Iic T)) ∧
        (¬ IndepFun (fun ω : Ω × ℕ => B 1 ω.1) (fun ω : Ω × ℕ => B 1 ω.1)
          (P.prod auxiliary)) ∧
        ¬ TendstoInDistribution (fun n => M n (n + 1)) atTop (id : ℝ → ℝ)
          (fun _ => P.prod auxiliary) (gaussianReal 0 2) := by
  sorry

end OMA.S_mo_23969
