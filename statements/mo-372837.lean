import Mathlib

/-! # Singularity of L^1-solutions to elliptic PDEs on the puntured ball
Source: MathOverflow question 372837
On the open unit ball in positive-dimensional Euclidean space, let D be a real scalar linear
elliptic operator of order N with smooth coefficients, and let u be Lebesgue integrable.
If D(u) vanishes distributionally on the punctured ball, then D(u) has order strictly below N.
The pairing defining D(u) uses the formal transpose of D on compactly supported smooth tests.
Order at most m means continuous extension to C^m test functions, and zero has order minus infinity.
The general claim includes polynomial coefficients and N equal to the dimension plus two. -/

namespace OMA.S_mo_372837

theorem main :
    ∀ (n N : ℕ), 0 < n →
    let E := EuclideanSpace ℝ (Fin n)
    let B : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let μ : MeasureTheory.Measure E := MeasureTheory.volume.restrict (B : Set E)
    ∀ (a : (k : Fin (N + 1)) → (Fin k.val → Fin n) → E → ℝ)
      (u : E → ℝ),
      (∀ k i, ContDiffOn ℝ (↑(⊤ : ENat)) (a k i) (B : Set E)) →
      (∀ x ∈ (B : Set E), ∀ ξ : E, ξ ≠ 0 →
        Finset.sum (Finset.univ : Finset (Fin N → Fin n)) (fun i =>
          a (Fin.last N) i x *
            Finset.prod (Finset.univ : Finset (Fin N))
              (fun j => WithLp.ofLp ξ (i j))) ≠ 0) →
      MeasureTheory.Integrable u μ →
      let Du (φ : TestFunction B ℝ ⊤) : ℝ :=
        MeasureTheory.integral μ (fun x =>
          u x * Finset.sum (Finset.univ : Finset (Fin (N + 1))) (fun k =>
            Finset.sum (Finset.univ : Finset (Fin k.val → Fin n)) (fun i =>
              (-1 : ℝ) ^ k.val *
                iteratedFDerivWithin ℝ k.val (fun y => a k i y * φ y)
                  (B : Set E) x (fun j => EuclideanSpace.single (i j) 1))))
      Distribution.IsVanishingOn Du ((B : Set E) \ ({0} : Set E)) →
      (∀ φ : TestFunction B ℝ ⊤, Du φ = 0) ∨
        ∃ m : ℕ, m < N ∧
          ∃ T : Distribution B ℝ (m : ENat),
            ∀ φ : TestFunction B ℝ ⊤,
              T (TestFunction.monoCLM ℝ φ : TestFunction B ℝ (m : ENat)) = Du φ := by
  sorry

end OMA.S_mo_372837