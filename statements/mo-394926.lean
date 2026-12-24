import Mathlib

/-!
# Cyclic vectors for translation on continuous functions

Source: https://mathoverflow.net/questions/394926

Both tests use one universal probe, the Gaussian. For each window and tolerance
one fixes a column budget `N`, which also bounds the absolute value of each
coefficient. For each refinement level `m`, the test is a finite convex
feasibility problem with matrix entries `f (s * (j / d) + t n)`. The coefficients
may change at each refinement, but the budget must not. In the fixed-step
case the samples on each denominator grid have Hankel form
`f (b * ((j + d * n) / d))`.

The criterion involves only values of `f`, not measures, arbitrary target
functions, or growth conditions at infinity. The proof uses the special
identity expressing consecutive translates of the Gaussian as a Gaussian
weight times powers of a single injective real exponential.

The final conjunct shows that a nonvanishing Fourier transform is not
necessary for either kind of cyclicity: the integrable example has integral
zero, hence its Fourier transform vanishes at frequency zero.
-/

namespace OMA.S_mo_394926

open MeasureTheory FourierTransform

/-- Translation by the displacement `t`. -/
noncomputable def shifted (f : C(ℝ, ℂ)) (t : ℝ) : C(ℝ, ℂ) :=
  f.comp ⟨fun x => x + t, continuous_id.add continuous_const⟩

/-- The fixed probe used for both translation families. -/
noncomputable def gaussian : C(ℝ, ℂ) :=
  ⟨fun x => (Real.exp (-(x ^ 2)) : ℂ), by fun_prop⟩

/-- A fixed enumeration of rational displacements, allowing repetitions. -/
noncomputable def rationalShift (n : ℕ) : ℝ :=
  ((Encodable.decode (α := ℚ) n).getD 0 : ℚ)

/-- Feasibility of the finite sample matrix in every refinement at fixed budget. -/
def matrixTest (f : C(ℝ, ℂ)) (s : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ m : ℕ,
    ∃ c : Fin N → ℂ, (∀ n, ‖c n‖ ≤ (N : ℝ)) ∧
      ∀ (d : ℕ) (j : ℤ), 0 < d → d ≤ m → |j| ≤ (r : ℤ) * d →
        let x := s * ((j : ℝ) / (d : ℝ))
        ‖(∑ n, c n * f (x + t n.val)) - gaussian x‖ ≤ ε

/-- Finite sample criteria for both translation families, and a cyclic example of zero mean. -/
theorem main :
    (∀ f : C(ℝ, ℂ),
      (∀ b : ℝ, b ≠ 0 →
        (Dense (Submodule.span ℂ (Set.range fun n : ℕ => shifted f ((n : ℝ) * b)) :
          Set C(ℝ, ℂ)) ↔ matrixTest f b (fun n => (n : ℝ) * b))) ∧
      (Dense (Submodule.span ℂ (Set.range fun t : ℝ => shifted f t) :
        Set C(ℝ, ℂ)) ↔ matrixTest f 1 rationalShift)) ∧
    (∀ b : ℝ, b ≠ 0 → ∃ f : C(ℝ, ℂ),
      Integrable (f : ℝ → ℂ) ∧ 𝓕 (f : ℝ → ℂ) 0 = 0 ∧
      Dense (Submodule.span ℂ (Set.range fun n : ℕ => shifted f ((n : ℝ) * b)) :
        Set C(ℝ, ℂ)) ∧
      Dense (Submodule.span ℂ (Set.range fun t : ℝ => shifted f t) : Set C(ℝ, ℂ))) := by
  sorry

end OMA.S_mo_394926
