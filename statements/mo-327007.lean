import Mathlib

/-!
# Boundary behavior of H^2_0(Ω) functions

Question: If `u ∈ H^2_0(Ω)`, is it true that `u(x) ≤ C * dist(x, ∂Ω)^2` as `x` goes to the
boundary `∂Ω`?

Formalization notes:
- `Ω` ranges over nonempty bounded open convex domains in `ℝ^n` (`n ≥ 1`), avoiding degenerate
  domains (empty, unbounded, disconnected, or irregular boundary).
- `u` is required to be continuous on `ℝ^n`, so pointwise boundary evaluation `u(x)` is canonical
  and does not depend on null-set modifications.
- `InH20 Ω u` encodes the standard Sobolev space `H^2_0(Ω)` as the closure of `C_c^∞(Ω)` in the
  `H^2(Ω) = W^{2,2}(Ω)` norm: there exist `L^2(Ω)` weak first and second derivatives `u₁`, `u₂`
  and a sequence `φ k ∈ C_c^∞(Ω)` such that `(φ k, D(φ k), D^2(φ k)) → (u, u₁, u₂)` in `L^2(Ω)`.

Source: https://mathoverflow.net/questions/327007
Credit: @Andyi955
-/

namespace OMA.S_mo_327007

/-- Membership in the Sobolev space `H^2_0(Ω)`, defined as the closure of `C_c^∞(Ω)` in
`W^{2,2}(Ω)` with respect to Lebesgue measure restricted to `Ω`. -/
def InH20 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (u₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (u₂ : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
    MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict Ω) ∧
    MeasureTheory.MemLp u₁ 2 (MeasureTheory.volume.restrict Ω) ∧
    MeasureTheory.MemLp u₂ 2 (MeasureTheory.volume.restrict Ω) ∧
    (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ k)) ∧
    (∀ k, HasCompactSupport (φ k)) ∧
    (∀ k, tsupport (φ k) ⊆ Ω) ∧
    Filter.Tendsto
      (fun k => MeasureTheory.eLpNorm (fun x => φ k x - u x) 2
        (MeasureTheory.volume.restrict Ω))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k => MeasureTheory.eLpNorm (fun x => fderiv ℝ (φ k) x - u₁ x) 2
        (MeasureTheory.volume.restrict Ω))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k => MeasureTheory.eLpNorm
        (fun x => fderiv ℝ (fderiv ℝ (φ k)) x - u₂ x) 2
        (MeasureTheory.volume.restrict Ω))
      Filter.atTop (nhds 0)

/-- If `Ω ⊆ ℝ^n` (`n ≥ 1`) is a nonempty bounded open convex domain and `u ∈ H^2_0(Ω)` is
continuous, is it true that `u(x) ≤ C * dist(x, ∂Ω)^2` for all `x ∈ Ω` sufficiently close
to `∂Ω`? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω → Ω.Nonempty →
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
      Continuous u → InH20 Ω u →
      ∃ (C : ℝ) (δ : ℝ), 0 < δ ∧
        ∀ x ∈ Ω, Metric.infDist x (frontier Ω) < δ →
          u x ≤ C * (Metric.infDist x (frontier Ω)) ^ 2 := by
  sorry

end OMA.S_mo_327007
