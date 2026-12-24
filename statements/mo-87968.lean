import Mathlib

/-!
# $\partial \bar{\partial}$ on a complex manifold

Source: https://mathoverflow.net/questions/87968
Credit: @qadmium
Conventions: n ≥ 1. Read the complex Monge-Ampère operator in its real normalization, as in the author’s use of dd^c at https://mathoverflow.net/questions/89163#comment-229463. Use dd^c = (i/2)∂∂̄ and densities relative to (dd^c |z|²)^n, so the coefficient is det(f_{i j̄}). See arXiv:1209.2203, §1. Values of f outside U play no role.
-/

namespace OMA.S_mo_87968

open scoped Manifold ContDiff ComplexOrder

abbrev Cn (n : ℕ) := Fin n → ℂ

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M]

def TotallyReal (n : ℕ) [ChartedSpace (Cn n) M] (R : Set M) : Prop :=
  ∀ p : R, ∃ e ∈ atlas (Cn n) M, ∃ g : OpenPartialHomeomorph R (Fin n → ℝ),
    p ∈ g.source ∧ (∀ q ∈ g.source, q.val ∈ e.source) ∧
    let r := fun t => e (g.symm t).val
    ContDiffOn ℝ ∞ r g.target ∧
      ∀ t ∈ g.target, LinearIndependent ℂ
        (fun j : Fin n => fderiv ℝ r t (Pi.single j 1))

def NonnegativeForm (a : OpenPartialHomeomorph M (Cn n) → Cn n → ℝ) : Prop :=
  ∀ e ∈ atlas (Cn n) M, ContDiffOn ℝ ∞ (a e) e.target ∧
    ∀ z ∈ e.target, 0 ≤ a e z ∧
      ∀ d ∈ atlas (Cn n) M, e.symm z ∈ d.source →
        a e z = a d (d (e.symm z)) *
          Complex.normSq (LinearMap.det (fderiv ℂ (d ∘ e.symm) z).toLinearMap)

noncomputable def levi (u : Cn n → ℝ) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  let h := fderiv ℝ (fderiv ℝ u) z
  let x := fun j => (Pi.single j 1 : Cn n)
  let y := fun j => (Pi.single j Complex.I : Cn n)
  Matrix.of fun i j =>
    ((h (x i) (x j) + h (y i) (y j) : ℝ) +
      Complex.I * (h (x i) (y j) - h (y i) (x j) : ℝ)) / 4

def SolvesOn (a : OpenPartialHomeomorph M (Cn n) → Cn n → ℝ)
    (U : Set M) (f : M → ℝ) : Prop :=
  ∀ e ∈ atlas (Cn n) M,
    let V := e.target ∩ e.symm ⁻¹' U
    let u := f ∘ e.symm
    ContDiffOn ℝ ∞ u V ∧
      ∀ z ∈ V, (levi u z).PosSemidef ∧ (levi u z).det = (a e z : ℂ)

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Cn n) M] [IsManifold 𝓘(ℂ, Cn n) ω M],
    ∀ R : Set M, IsCompact R → TotallyReal n R →
    ∀ a : OpenPartialHomeomorph M (Cn n) → Cn n → ℝ, NonnegativeForm a →
      ∃ U : Set M, IsOpen U ∧ R ⊆ U ∧ ∃ f : M → ℝ, SolvesOn a U f := by
  sorry

end OMA.S_mo_87968
