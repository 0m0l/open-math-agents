import Mathlib

/-!
# Wrinkling smooth functions

Source: https://mathoverflow.net/questions/269607/wrinkling-smooth-functions

For every smooth family of Morse functions on a smooth manifold `M`, with parameter in the
closed disk `D^k`, does the fibered map `(x, b) ↦ (f (x, b), b)` always admit a covering
epimorphism of vertical tangent bundles? We state the proposed universal existence claim.

The vertical tangent bundles of the products are `TM × D^k` and `Tℝ × D^k`. We use the
canonical trivialization of `Tℝ`. Thus a covering epimorphism is determined by its continuous
real-valued fiber coordinate, which must be a surjective linear functional at each base point.
The family is represented by a function on the ambient product that is smooth on `M × D^k`.
Only its values on that subset enter the claim. The question's existence clause specifies no
relative subset and no lower bound on the dimensions of `M` or the parameter disk.
-/

namespace OMA.S_mo_269607

open scoped Manifold ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Disk (k : ℕ) := Metric.closedBall (0 : E k) 1

/-- At each critical point, the Hessian in a smooth chart has zero kernel. -/
def HasNondegenerateCriticalPoints (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] (f : M → ℝ) : Prop :=
  ∀ x : M,
    let e := chartAt (E n) x
    let g : E n → ℝ := f ∘ e.symm
    fderiv ℝ g (e x) = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ g) (e x))

/-- A fiberwise surjective bundle map over `(x,b) ↦ (f(x,b),b)`, in the target
trivialization. The omitted base coordinates are fixed by the map it covers. -/
def HasCoveringEpimorphism (n k : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] : Prop :=
  ∃ L : (x : M) → Disk k → TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ,
    (Continuous fun p : TangentBundle 𝓘(ℝ, E n) M × Disk k =>
      L p.1.proj p.2 p.1.2) ∧
    ∀ x b, Function.Surjective (L x b)

theorem main :
    ∀ (n k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
      (f : M × E k → ℝ),
      ContMDiffOn ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E k)) 𝓘(ℝ, ℝ) ∞ f (Set.univ ×ˢ Disk k) →
      (∀ b : Disk k, HasNondegenerateCriticalPoints n (fun x => f (x, b.val))) →
      HasCoveringEpimorphism n k (M := M) := by
  sorry

end OMA.S_mo_269607
