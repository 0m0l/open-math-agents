import Mathlib

/-!
# Fibering a certain hyperplane arrangement complement over a fiber-type arrangement complement

Source: https://mathoverflow.net/questions/449388
Credit: @bufoproover

Let M = ℂ ∖ {1, -1} and N = ℂ ∖ {0, 1}. For each positive integer n,
does Mⁿ with all the hyperplanes zᵢ = zⱼ and zᵢ = -zⱼ for i ≠ j removed
admit a locally trivial fiber bundle projection? The proposed base is Nⁿ⁻¹
with all the diagonals wᵢ = wⱼ for i ≠ j removed. Any fiber-type hyperplane
arrangement complement in ℂⁿ⁻¹ is also allowed as the base.

Coordinates are ordered. The source indices 1 through n and 1 through n - 1
are represented by Fin n and Fin (n - 1), respectively. Zero is allowed as
a coordinate in M. When n = 1, the proposed base is a point, the empty product.
All complements carry the subspace topology from the corresponding finite
power of ℂ.

A solution is a continuous surjection onto an allowed base with local product
trivializations over an open neighborhood of each base point, all using one
model fiber and commuting with the projection. No particular formula or model
fiber is required; the two Brieskorn maps in the source are motivation.

For the alternative bases, an arrangement is a finite collection of complex
affine hyperplanes. Fiber type means that the complement sits atop a tower of
arrangement complements down to the point in dimension zero. Each step is the
restriction of a surjective complex-linear projection dropping one dimension
and is a locally trivial bundle with fiber ℂ minus a finite set of points.
-/

namespace OMA.S_mo_449388

open Bundle

abbrev SignedComplement (n : ℕ) : Type :=
  {z : Fin n → ℂ //
    (∀ i, z i ≠ 1 ∧ z i ≠ -1) ∧
    (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -(z j))}

def proposedBase (d : ℕ) : Set (Fin d → ℂ) :=
  {w | (∀ i, w i ≠ 0 ∧ w i ≠ 1) ∧
    (∀ i j, i ≠ j → w i ≠ w j)}

def IsBundleProjection {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (F : Type) [TopologicalSpace F] (p : E → B) : Prop :=
  Continuous p ∧ Function.Surjective p ∧
    ∀ b : B, ∃ e : Trivialization F p, b ∈ e.baseSet

def IsArrangementComplement (d : ℕ) (U : Set (Fin d → ℂ)) : Prop :=
  ∃ A : Finset (((Fin d → ℂ) →ₗ[ℂ] ℂ) × ℂ),
    (∀ a ∈ A, a.1 ≠ 0) ∧
    U = {x | ∀ a ∈ A, a.1 x ≠ a.2}

def IsFiberTypeComplement : (d : ℕ) → Set (Fin d → ℂ) → Prop
  | 0, U => U = Set.univ
  | d + 1, U =>
      IsArrangementComplement (d + 1) U ∧
        ∃ (V : Set (Fin d → ℂ))
          (L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ))
          (p : ↥U → ↥V) (A : Finset ℂ),
          IsFiberTypeComplement d V ∧
          Function.Surjective L ∧
          (∀ x : ↥U, (p x).1 = L x.1) ∧
          IsBundleProjection {z : ℂ // z ∉ A} p

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ S : Set (Fin (n - 1) → ℂ),
        (S = proposedBase (n - 1) ∨ IsFiberTypeComplement (n - 1) S) ∧
        ∃ (p : SignedComplement n → ↥S) (F : Type) (tF : TopologicalSpace F),
          @IsBundleProjection (SignedComplement n) (↥S) _ _ F tF p := by
  sorry

end OMA.S_mo_449388
