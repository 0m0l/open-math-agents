import Mathlib

/-!
# On isolated points of the approximate point spectrum of a bounded operator

Source: https://mathoverflow.net/questions/204283 (Qingping Zeng, 29 April 2015).
Credit: @Andyi955

Let `X` be a complex Banach space and `T : X →L[ℂ] X` a bounded linear operator.
For the full spectrum `σ(T)`, it is classical (via Riesz spectral projections) that
`λ ∈ σ(T)` is isolated in `σ(T)` if and only if `T - λ I` decomposes as a direct sum of a
quasinilpotent operator and an invertible operator.

The question asks whether the analogous characterization holds for the approximate point
spectrum `σ_ap(T)`: for `λ ∈ σ_ap(T)`, is `λ` isolated in `σ_ap(T)` if and only if
`T - λ I` decomposes as a direct sum of a quasinilpotent operator and a bounded below
operator (meaning an injective bounded operator with closed range)?

Conventions:
* An operator `S : X →L[ℂ] X` is bounded below if it is injective and has closed range.
* The approximate point spectrum `approxPointSpectrum T` is the set of `λ ∈ ℂ` for which
  `T - λ I` is not bounded below (on a Banach space, equivalent to the existence of unit
  vectors `x_n` with `‖(T - λ I) x_n‖ → 0`).
* An operator `S` is quasinilpotent if its spectral radius is `0`, i.e.,
  `‖S^n‖^(1/n) → 0` as `n → ∞`.
* A direct sum decomposition of `S` consists of closed `S`-invariant complementary subspaces
  `X₁, X₂ ≤ X` (`IsCompl X₁ X₂`) such that `S|_{X₁}` is quasinilpotent and `S|_{X₂}` is
  bounded below.
-/

namespace OMA.S_mo_204283

/-- A bounded linear operator is bounded below if it is injective and its range is closed. -/
def IsBoundedBelow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : X →L[ℂ] X) : Prop :=
  Function.Injective S ∧ IsClosed (Set.range S)

/-- The approximate point spectrum of a bounded linear operator `T` on `X`:
the set of `lam ∈ ℂ` such that `T - lam • id` is not bounded below. -/
def approxPointSpectrum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : Set ℂ :=
  {lam : ℂ | ¬ IsBoundedBelow (T - lam • ContinuousLinearMap.id ℂ X)}

/-- A point `lam` is isolated in a set `A ⊆ ℂ` if `lam ∈ A` and some open ball around `lam`
meets `A` only at `lam`. -/
def IsIsolatedIn (lam : ℂ) (A : Set ℂ) : Prop :=
  lam ∈ A ∧ ∃ r : ℝ, 0 < r ∧ ∀ μ ∈ A, ‖μ - lam‖ < r → μ = lam

/-- A bounded linear operator `S` is quasinilpotent if `‖S ^ n‖ ^ (1 / n) → 0` as `n → ∞`. -/
def IsQuasinilpotent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : X →L[ℂ] X) : Prop :=
  Filter.Tendsto (fun n : ℕ => ‖S ^ n‖ ^ (1 / (n : ℝ))) Filter.atTop (nhds 0)

/-- The restriction of a bounded linear operator `S` to an `S`-invariant subspace `M`. -/
def restrict {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : X →L[ℂ] X) (M : Submodule ℂ X) (hM : ∀ x ∈ M, S x ∈ M) : M →L[ℂ] M :=
  ContinuousLinearMap.codRestrict (S.comp M.subtypeL) M (fun x => hM x x.2)

/-- `S` decomposes as a direct sum of a quasinilpotent operator and a bounded below operator. -/
def HasDecomp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : X →L[ℂ] X) : Prop :=
  ∃ (X₁ X₂ : Submodule ℂ X),
    IsClosed (X₁ : Set X) ∧ IsClosed (X₂ : Set X) ∧ IsCompl X₁ X₂ ∧
    ∃ (h₁ : ∀ x ∈ X₁, S x ∈ X₁) (h₂ : ∀ x ∈ X₂, S x ∈ X₂),
      IsQuasinilpotent (restrict S X₁ h₁) ∧ IsBoundedBelow (restrict S X₂ h₂)

/-- For every bounded linear operator `T` on a complex Banach space `X` and every `lam ∈ σ_ap(T)`,
`lam` is isolated in `σ_ap(T)` if and only if `T - lam • I` decomposes as a direct sum of a
quasinilpotent operator and a bounded below operator. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (T : X →L[ℂ] X) (lam : ℂ),
      lam ∈ approxPointSpectrum T →
        (IsIsolatedIn lam (approxPointSpectrum T) ↔
          HasDecomp (T - lam • ContinuousLinearMap.id ℂ X)) := by
  sorry

end OMA.S_mo_204283
