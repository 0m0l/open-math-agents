import Mathlib

/-!
# Properties of a Sobolev bound

Source: https://mathoverflow.net/questions/233872

Consider on $\mathbb{R}^3$ the fractional Sobolev infimum
$$A := \inf_{f \in H^{1/2}(\mathbb{R}^3) \setminus \{0\}}
  \frac{\|K^{1/4} f\|_2^2}{\|f\|_{5/2}^2}, \qquad K := -\Delta + 1,$$
where $\|K^{1/4} f\|_2^2 = \int_{\mathbb{R}^3} \sqrt{4\pi^2 \|\xi\|^2 + 1}\,|\hat{f}(\xi)|^2\,d\xi$
is defined via the unitary $L^2$-Plancherel Fourier transform on $L^2(\mathbb{R}^3, \mathbb{C})$.
The MathOverflow question asks whether the infimum $A$ is attained by a smooth, radially symmetric,
strictly positive, radially non-increasing real-valued function $f_c$ (note that the Rayleigh
quotient is invariant under translations and nonzero scalar multiples, so we ask for the existence
of a minimizer $f_c$ with these four properties).
-/

namespace OMA.S_mo_233872

open MeasureTheory FourierTransform

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Complex-valued square-integrable functions $L^2(\mathbb{R}^3, \mathbb{C})$. -/
abbrev L2 : Type := Lp (α := R3) ℂ 2 volume

/-- Membership in the fractional Sobolev space $H^{1/2}(\mathbb{R}^3, \mathbb{C}) = D(K^{1/4})$
where $K = -\Delta + 1$, characterized via the $L^2$-Plancherel Fourier transform. -/
def MemHHalf (f : L2) : Prop :=
  Integrable (fun ξ : R3 =>
    Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1) * ‖((𝓕 f : L2) : R3 → ℂ) ξ‖ ^ 2) volume

/-- The squared $H^{1/2}$-norm $\|K^{1/4} f\|_2^2 = \int_{\mathbb{R}^3} \sqrt{4\pi^2 \|\xi\|^2 + 1}
\, |\hat{f}(\xi)|^2 \, d\xi$. -/
noncomputable def hHalfEnergy (f : L2) : ℝ :=
  ∫ ξ : R3, Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1) * ‖((𝓕 f : L2) : R3 → ℂ) ξ‖ ^ 2

/-- The squared $L^{5/2}(\mathbb{R}^3)$-norm $\|f\|_{5/2}^2$. -/
noncomputable def lp52NormSq (f : L2) : ℝ :=
  (eLpNorm (f : R3 → ℂ) (ENNReal.ofReal ((5 : ℝ) / 2)) volume).toReal ^ 2

/-- The sharp Sobolev infimum $A := \inf_{f \in H^{1/2}(\mathbb{R}^3) \setminus \{0\}}
\|K^{1/4} f\|_2^2 / \|f\|_{5/2}^2$. -/
noncomputable def sobolevInf : ℝ :=
  sInf { q : ℝ | ∃ f : L2, MemHHalf f ∧ f ≠ 0 ∧ q = hHalfEnergy f / lp52NormSq f }

/-- There exists a real-valued minimizer $f_c \in C^\infty(\mathbb{R}^3)$ saturating the Sobolev
infimum $A > 0$ that is radially symmetric, strictly positive, and radially non-increasing. -/
theorem main :
    ∃ (fc : R3 → ℝ) (fcRad : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) fc ∧
      (∀ x : R3, fc x = fcRad ‖x‖) ∧
      (∀ r : ℝ, 0 ≤ r → 0 < fcRad r) ∧
      (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → fcRad r₂ ≤ fcRad r₁) ∧
      ∃ (h2 : MemLp (fun x : R3 => (fc x : ℂ)) 2 volume),
        let fLp : L2 := h2.toLp (fun x : R3 => (fc x : ℂ))
        MemHHalf fLp ∧
        fLp ≠ 0 ∧
        0 < sobolevInf ∧
        hHalfEnergy fLp / lp52NormSq fLp = sobolevInf := by
  sorry

end OMA.S_mo_233872
