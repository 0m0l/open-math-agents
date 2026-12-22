import Mathlib

/-!
# Cutoffs in fractional Sobolev spaces below the trace threshold

Source: Guy Fsone, https://mathoverflow.net/questions/337435
Reference: Pierre Grisvard, Elliptic Problems in Nonsmooth Domains, 1.4.2.4.
Formalization: @momiji555, assisted by codex (gpt-6.1-sol).

This states the explicit cutoff question in the quoted proof: approximate a
smooth, compactly supported function on the closure by multiplying it by
smooth cutoffs compactly supported in the open set. The convention for
C_c^infinity of the closure is restrictions of global compactly supported
smooth functions. No boundedness or convexity assumption is imposed on Omega.
The usual finite-exponent range is 1 <= p < infinity and 0 <= s < 1/p.
For s > 0 the energy is precisely the p-th power of the stated Slobodeckij
norm. For s = 0, W^(0,p) means L^p, so the double-integral term is omitted.
Convergence takes place in the extended nonnegative reals, without applying
toReal to a possibly infinite integral. For fixed finite p > 0 this is
equivalent to convergence of the corresponding norm to zero.

Lipschitz boundary has its local-graph meaning: after translation and an
orthogonal linear change of coordinates, the domain lies strictly above a
Lipschitz graph near each boundary point. Dimension d+1 covers every positive
ambient dimension. The cutoffs equal one eventually on each compact subset.
-/

namespace OMA.S_mo_337435

open Filter Function MeasureTheory Set
open scoped NNReal ENNReal ContDiff

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def horizontal {d : ℕ} (x : Space (d + 1)) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => x i.castSucc)

def HasLipschitzBoundary {d : ℕ} (Ω : Set (Space (d + 1))) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ frontier Ω,
    ∃ r : ℝ, 0 < r ∧ ∃ R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1),
      ∃ φ : Space d → ℝ, ∃ L : ℝ≥0,
        LipschitzWith L φ ∧ φ 0 = 0 ∧
        ∀ y ∈ Metric.ball x r,
          (y ∈ Ω ↔ φ (horizontal (R (y - x))) < R (y - x) (Fin.last d))

noncomputable def energy {d : ℕ} (s p : ℝ) (Ω : Set (Space (d + 1)))
    (u : Space (d + 1) → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ p)) +
    if s = 0 then 0 else
      ∫⁻ x in Ω, ∫⁻ y in Ω,
        ENNReal.ofReal (|u x - u y| ^ p /
          ‖x - y‖ ^ ((d + 1 : ℕ) + s * p))

theorem main :
    ∀ (d : ℕ) (s p : ℝ) (Ω : Set (Space (d + 1))),
      HasLipschitzBoundary Ω → 1 ≤ p → 0 ≤ s → s < 1 / p →
      ∀ u : Space (d + 1) → ℝ,
        ContDiff ℝ ∞ u → HasCompactSupport u →
        ∃ q : ℕ → Space (d + 1) → ℝ,
          (∀ j, ContDiff ℝ ∞ (q j) ∧ HasCompactSupport (q j) ∧
            tsupport (q j) ⊆ Ω ∧ ∀ x, 0 ≤ q j x ∧ q j x ≤ 1) ∧
          (∀ K : Set (Space (d + 1)), IsCompact K → K ⊆ Ω →
            ∀ᶠ j in atTop, ∀ x ∈ K, q j x = 1) ∧
          Tendsto (fun j => energy s p Ω (fun x => u x - q j x * u x))
            atTop (nhds 0) := by
  sorry

end OMA.S_mo_337435

