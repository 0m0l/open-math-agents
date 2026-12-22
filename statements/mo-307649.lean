import Mathlib

/-!
# Metrizability of relatively weakly compact Sobolev subsets
Source: https://mathoverflow.net/questions/307649

The asker asks whether a relatively weakly compact subset of W^{1,1}(Ω)
is weakly metrizable. Yes. The model is the graph of the distributional
first derivatives in a finite product of real L¹ spaces. The identities
against smooth tests with compact support in Ω define exactly this graph.
Its weak topology is the subspace topology from the weak topology of the
ambient product, by Hahn–Banach and equivalence of the finite-product norms.

The proof uses a countable separating family of continuous linear
functionals on the separable ambient product. This is an instance of the
classical fact that weakly compact subsets of a separable Banach space
are weakly metrizable. The smooth-boundary
assumption can be omitted. The supplied page has no answer.
-/

namespace OMA.S_mo_307649

open MeasureTheory
open scoped ContDiff

abbrev Domain (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev L1 {n : ℕ} (Ω : Set (Domain n)) := Lp ℝ 1 (volume.restrict Ω)

noncomputable abbrev GraphData {n : ℕ} (Ω : Set (Domain n)) := L1 Ω × (Fin n → L1 Ω)

def HasWeakDerivatives {n : ℕ} {Ω : Set (Domain n)} (w : GraphData Ω) : Prop :=
  ∀ (i : Fin n) (φ : Domain n → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, w.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1) ∂(volume.restrict Ω)) =
      -(∫ x, w.2 i x * φ x ∂(volume.restrict Ω))

noncomputable abbrev WeakSobolev {n : ℕ} (Ω : Set (Domain n)) :=
  {w : WeakSpace ℝ (GraphData Ω) // HasWeakDerivatives ((toWeakSpace ℝ (GraphData Ω)).symm w)}

theorem main :
    ∀ (n : ℕ) (Ω : Set (Domain n)), IsOpen Ω →
      ∀ S : Set (WeakSobolev Ω), IsCompact (closure S) → TopologicalSpace.MetrizableSpace S := by
  sorry

end OMA.S_mo_307649
