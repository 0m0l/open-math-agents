import Mathlib

/-!
# Parallelizability of Lie monoids

Source: https://mathoverflow.net/questions/435410

Do non-parallelizable Lie monoids exist? Here a Lie monoid is a monoid
with a finite-dimensional real smooth manifold structure, possibly with
boundary, whose multiplication is smooth. Parallelizability means that
the tangent bundle admits a smooth global frame.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_435410

def Parallelizable (n : ℕ) {H M : Type} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    [IsManifold I ∞ M] : Prop :=
  ∃ frame : Fin n → ContMDiffSection I (EuclideanSpace ℝ (Fin n)) ∞
      (TangentSpace I : M → Type),
    ∀ x : M, ∃ basis : Module.Basis (Fin n) ℝ (TangentSpace I x),
      ∀ i, frame i x = basis i

def HasExample (n : ℕ) {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : SecondCountableTopology M) (_ : ChartedSpace H M)
    (_ : IsManifold I ∞ M) (_ : Monoid M),
    ContMDiff (I.prod I) I ∞ (fun p : M × M => p.1 * p.2) ∧
      ¬ Parallelizable n I (M := M)

theorem main :
    (∃ n : ℕ, HasExample n (𝓡 n)) ∨
      (∃ (n : ℕ) (_ : NeZero n), HasExample n (𝓡∂ n)) := by
  sorry

end OMA.S_mo_435410
