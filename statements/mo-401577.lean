import Mathlib

/-!
# Hausdorff dimension of the critical set of a p-harmonic function

Source: https://mathoverflow.net/questions/401577 (cork_twist, 2021-08-12; CC BY-SA).
Credit: @Toolbloxindex

Let $\Omega\subset\mathbb{R}^n$ be a smooth domain and let $u\in W^{1,p}(\Omega)$ be a
non-constant $p$-harmonic function for some $1<p<n$. Its critical set is
$\Sigma(u)=\{x\in\Omega\mid\nabla u(x)=0\}$. The question asks, “For example, can the dimension be bounded above by $n-2$?”

Conventions: The ambient space is `EuclideanSpace ℝ (Fin n)` for `n : ℕ`, and `p` is real.
A smooth domain is a nonempty connected open set locally given at each boundary point by the
negative side of a smooth real defining function with nonzero differential. Write `u` for the
locally $C^1$ representative of the weak solution, as supplied by the regularity recalled in the
question. The function and its classical gradient are both `MemLp` for Lebesgue volume restricted
to the domain, expressing $W^{1,p}$ for that representative. The $p$-Laplace equation is the
weak integral identity against smooth real test functions with compact support in the domain.
The flux is defined to be zero at zero gradient. Nonconstancy means that two points of the domain
have different values. Mathlib's `gradient` defines the pointwise critical set and `dimH` gives its
Hausdorff dimension in the ambient Euclidean metric, with dimension zero for the empty set.
The real number $n-2$ is viewed in the extended nonnegative reals. The range $1<p<n$ ensures $n\ge2$.

Not stated here: The general request for the dimension and references, the regularity results,
the known planar and linear cases as separate claims, and the lower-bound observation in the edit.
-/

namespace OMA.S_mo_401577

open MeasureTheory Set

/-- A nonempty connected open set locally cut out by a smooth regular defining function. -/
def IsSmoothDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧
    ∀ x ∈ frontier Ω,
      ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (↑(⊤ : ENat)) ρ U ∧
        ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧ Ω ∩ U = {y ∈ U | ρ y < 0}

/-- The flux in the weak p-Laplace equation, continuously extended at zero for p > 1. -/
noncomputable def pFlux {n : ℕ} (p : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if v = 0 then 0 else Real.rpow ‖v‖ (p - 2) • v

/-- A global W^{1,p} weak solution on the domain, in its locally C¹ representative. -/
def IsPHarmonicOn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧
    MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
    MemLp (gradient u) (ENNReal.ofReal p) (volume.restrict Ω) ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      (ContDiff ℝ (↑(⊤ : ENat)) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        let integrand := fun x => inner ℝ (pFlux p (gradient u x)) (gradient φ x)
        IntegrableOn integrand Ω ∧ (∫ x in Ω, integrand x) = 0)

/-- The points of the domain at which the pointwise gradient vanishes. -/
def criticalSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | gradient u x = 0}

theorem main :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (_ : IsSmoothDomain Ω)
      (u : EuclideanSpace ℝ (Fin n) → ℝ),
      ((∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) →
        ((∃ p : ℝ, 1 < p ∧ p < (n : ℝ) ∧ IsPHarmonicOn Ω p u) →
          dimH (criticalSet Ω u) ≤ ENNReal.ofReal ((n : ℝ) - 2))) := by
  sorry

end OMA.S_mo_401577
