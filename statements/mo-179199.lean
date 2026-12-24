import Mathlib

/-!
# Rayless complexes from linear quotients

Source https://mathoverflow.net/questions/179199

The question asks, in particular, whether noncompact rayless polyhedra
occur naturally. We give a class coming from linear algebra and classify
the rayless members. We use the characterization explicitly stated in
the question, that a simplicial complex is rayless if and only if its
one-skeleton contains no infinite simple path.

For a vector space V and a subspace W take the nonempty finite sets
whose images in V/W span at most one dimension. Equivalently the whole
face lies in W + K v for some v. For W = 0 these are the sets of rank
at most one in the vector matroid. No choice of a basis is involved.

We also determine all vertices with infinitely many neighbors and
exhibit a connected infinite example. The noncompactness assertion
uses barycentric coordinates, even with their product topology. Its
open cover by positive-coordinate sets is also open in the usual
weak topology on the geometric realization.
-/

namespace OMA.S_mo_179199

variable {V : Type}

def skeleton (C : AbstractSimplicialComplex V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ s ∈ C.faces, x ∈ s ∧ y ∈ s
  symm := ⟨by
    rintro x y ⟨hne, s, hs, hx, hy⟩
    exact ⟨hne.symm, s, hs, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Rayless (C : AbstractSimplicialComplex V) : Prop :=
  ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, (skeleton C).Adj (f n) (f (n+1))

def realization (C : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  {f | ∃ s ∈ C.faces, (∀ i, 0 ≤ f i) ∧ (∀ i ∉ s, f i = 0) ∧ ∑ i ∈ s, f i = 1}

variable {K : Type} [Field K] [AddCommGroup V] [Module K V]

def flat (W : Submodule K V) (v : V) : Set V :=
  {x | ∃ a : K, x - a • v ∈ W}

def rankOne (W : Submodule K V) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ v, ∀ x ∈ s, x ∈ flat W v}
  isRelLowerSet_faces := by
    rintro s ⟨hs, v, hv⟩
    exact ⟨hs, fun t ht hne => ⟨hne, v, fun x hx => hv x (ht hx)⟩⟩
  singleton_mem := by
    intro x
    refine ⟨Finset.singleton_nonempty _, x, ?_⟩
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact ⟨1, by simp⟩

theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
        (W : Submodule K V),
      (skeleton (rankOne W)).Connected ∧
      (Rayless (rankOne W) ↔ Finite K ∧ Finite W) ∧
      (∀ x, ((skeleton (rankOne W)).neighborSet x).Infinite ↔
        Infinite V ∧ (x ∈ W ∨ Infinite K ∨ Infinite W)) ∧
      (Infinite V → ¬ IsCompact (realization (rankOne W)))) ∧
    ∃ (X : Type) (C : AbstractSimplicialComplex X), Infinite X ∧
      (skeleton C).Connected ∧ Rayless C ∧
      (∃ x, ((skeleton C).neighborSet x).Infinite) ∧ ¬ IsCompact (realization C) := by
  sorry

end OMA.S_mo_179199
