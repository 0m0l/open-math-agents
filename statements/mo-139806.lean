import Mathlib

/-!
# Is there an appropriate weighted Sobolev space to include exponential map and projection map?

Source: https://mathoverflow.net/questions/139806
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

Formalization notes.
* `ℝ²` is `ℝ × ℝ` with Lebesgue measure `volume`; a point is `z = (x, y) = (z.1, z.2)`.
* A weight is any function `ω : ℝ² → [0, ∞)` (as in the question: a non negative function).
* The weighted Sobolev space `W^{k,p}(ℝ², ω)` is modelled in the standard way (Kufner,
  *Weighted Sobolev spaces*): locally integrable `f` all of whose weak (distributional) partial
  derivatives `∂_x^i ∂_y^j f`, `i + j ≤ k`, are locally integrable functions with
  `∫ |∂_x^i ∂_y^j f|^p ω < ∞`; its norm is `(∑_{i+j ≤ k} ∫ |∂_x^i ∂_y^j f|^p ω)^{1/p}`.
  For continuous positive weights such as `e^{-(x²+y²)}` this is the completion of the
  `k` times differentiable functions with finite weighted Sobolev norm used in the question.
* `T v = ∂v/∂x` is the weak `x`-derivative: `T v = g` means `HasWeakDeriv 1 0 v g`.
* `k, p, q` are integers with `k ≥ 1` (so that `W^{k-1,q}` makes sense) and `p, q ≥ 1`.
-/

namespace OMA.S_mo_139806

open MeasureTheory

/-- The classical partial derivative `∂φ/∂x` of a function on `ℝ² = ℝ × ℝ`. -/
noncomputable def pdx (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun z => fderiv ℝ φ z (1, 0)

/-- The classical partial derivative `∂φ/∂y` of a function on `ℝ² = ℝ × ℝ`. -/
noncomputable def pdy (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun z => fderiv ℝ φ z (0, 1)

/-- The classical partial derivative `∂_x^i ∂_y^j φ`. -/
noncomputable def mixedDeriv (i j : ℕ) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := pdx^[i] (pdy^[j] φ)

/-- Test functions: smooth compactly supported functions on `ℝ²`. -/
def IsTestFunction (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- `g` is the weak (distributional) partial derivative `∂_x^i ∂_y^j f` of `f`. -/
def HasWeakDeriv (i j : ℕ) (f g : ℝ × ℝ → ℝ) : Prop :=
  LocallyIntegrable f ∧ LocallyIntegrable g ∧
    ∀ φ : ℝ × ℝ → ℝ, IsTestFunction φ →
      ∫ z, f z * mixedDeriv i j φ z = (-1) ^ (i + j) * ∫ z, g z * φ z

/-- The weighted integral `∫ |f|^p ω dμ` (in `[0, ∞]`). -/
noncomputable def weightedInt (p : ℕ) (ω f : ℝ × ℝ → ℝ) : ENNReal :=
  ∫⁻ z, ENNReal.ofReal (|f z| ^ p * ω z)

/-- `f ∈ W^{k,p}(ℝ², ω)`: every weak derivative `∂_x^i ∂_y^j f` with `i + j ≤ k` exists and
lies in the weighted space `L^p(ℝ², ω)`. -/
def MemW (k p : ℕ) (ω f : ℝ × ℝ → ℝ) : Prop :=
  ∀ i j : ℕ, i + j ≤ k → ∃ g : ℝ × ℝ → ℝ, HasWeakDeriv i j f g ∧ weightedInt p ω g < ⊤

/-- The weighted Sobolev norm `(∑_{i+j ≤ k} ∫ |∂_x^i ∂_y^j f|^p ω)^{1/p}` (weak derivatives
are unique almost everywhere, so the infimum is the value at any representative). -/
noncomputable def sobolevNorm (k p : ℕ) (ω f : ℝ × ℝ → ℝ) : ENNReal :=
  (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
    ⨅ (g : ℝ × ℝ → ℝ) (_ : HasWeakDeriv i j f g), weightedInt p ω g) ^ (1 / (p : ℝ))

/-- There are a weight `ω ≥ 0` and integers `k ≥ 1`, `p, q ≥ 1` such that
1) `x, e^x, y, e^y ∈ W^{k,p}(ℝ², ω)` and `T = ∂/∂x` maps `W^{k,p}(ℝ², ω)` into
   `W^{k-1,q}(ℝ², ω)`;
2) `T` is bounded;
3) `T` is surjective. -/
theorem main :
    ∃ (ω : ℝ × ℝ → ℝ) (k p q : ℕ), (∀ z, 0 ≤ ω z) ∧ 1 ≤ k ∧ 1 ≤ p ∧ 1 ≤ q ∧
      (MemW k p ω (fun z => z.1) ∧ MemW k p ω (fun z => Real.exp z.1) ∧
        MemW k p ω (fun z => z.2) ∧ MemW k p ω (fun z => Real.exp z.2) ∧
        ∀ v g : ℝ × ℝ → ℝ, MemW k p ω v → HasWeakDeriv 1 0 v g → MemW (k - 1) q ω g) ∧
      (∃ C : NNReal, ∀ v g : ℝ × ℝ → ℝ, MemW k p ω v → HasWeakDeriv 1 0 v g →
        sobolevNorm (k - 1) q ω g ≤ (C : ENNReal) * sobolevNorm k p ω v) ∧
      (∀ g : ℝ × ℝ → ℝ, MemW (k - 1) q ω g →
        ∃ v : ℝ × ℝ → ℝ, MemW k p ω v ∧ HasWeakDeriv 1 0 v g) := by
  sorry

end OMA.S_mo_139806
