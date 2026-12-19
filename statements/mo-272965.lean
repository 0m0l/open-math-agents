import Mathlib

/-!
# Maximal tensor product commutes with inductive limits

Sabrina Gemsa, https://mathoverflow.net/questions/272965
Credit: @evnsnclr

For an inductive sequence of C⋆-algebras and any C⋆-algebra B, the canonical
map from the limit of the stagewise maximal tensor products with B to the
maximal tensor product of the original limit with B is injective. This is
the main question in the final paragraph.

The notation Aₙ, φₙ and the reference to the sequence in (2) give successive
maps indexed by the naturals. The successor maps are numbered from zero in
Lean. The first paragraph allows arbitrary B, the discussion explicitly
allows noninjective connecting maps, and the discussion of the universal
property considers both unital and nonunital algebras. All algebras are
complex and the maps are ⋆-homomorphisms with no unit-preservation condition.
An inductive limit is specified by its compatible structure maps, dense
union of their images, and the usual limit formula for the norm of a stage
element. The tensor products in the displayed formula are specified as
dense completions for the maximal C⋆-norm on the algebraic tensor product.
The commuting diagram from (2) specifies the canonical map on elementary
tensors.

Not stated here: The kernel identity involving the original limit map and
the proposed description by a union of kernels are auxiliary approaches.
Surjectivity is outside the injectivity question in the final paragraph.

The general case is addressed in the linked follow-up
https://mathoverflow.net/a/382395 and the edit to question 381936.

Controls: For finite coordinate algebras with the supremum norm and B = ℂ²,
checked 2401 elementary tensor images and compared 2401 stage tensor norms
in the two limits for each of three sequences. These were the identity
sequence, a coordinate projection followed by identity maps, and a
sequence with every two-step map zero. The sampled comparison maps were
injective on the respective sets of 2401, 49, and 1 distinct limit images.
-/

namespace OMA.S_mo_272965

open scoped TensorProduct Topology

universe u

/-- The composite of the next k connecting maps starting at stage n. -/
def advance {A : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (A n)]
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)) (n : ℕ) :
    (k : ℕ) → A n →⋆ₙₐ[ℂ] A (n + k)
  | 0 => NonUnitalStarAlgHom.id ℂ (A n)
  | k + 1 => (φ (n + k)).comp (advance φ n k)

/-- Concrete characterization of a sequential C⋆-inductive limit. -/
structure IsInductiveLimit {A : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (A n)]
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)) {L : Type u} [NonUnitalCStarAlgebra L]
    (ι : ∀ n, A n →⋆ₙₐ[ℂ] L) : Prop where
  compatible : ∀ n x, ι (n + 1) (φ n x) = ι n x
  dense : Dense (⋃ n, Set.range (ι n))
  norm_limit : ∀ n (x : A n),
    Filter.Tendsto (fun k => ‖advance φ n k x‖) Filter.atTop (𝓝 ‖ι n x‖)

/-- A realization of the maximal C⋆-tensor product, with its algebraic inclusion.
The maximal norm dominates the seminorm pulled back by every algebraic
⋆-homomorphism into a C⋆-algebra. -/
structure MaxTensorProduct (A B T : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra T] where
  includeTensor : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] T
  injective : Function.Injective includeTensor
  dense : DenseRange includeTensor
  cross_norm : ∀ a b, ‖includeTensor (a ⊗ₜ[ℂ] b)‖ = ‖a‖ * ‖b‖
  maximal : ∀ (C : Type u) [NonUnitalCStarAlgebra C]
    (f : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] C) (z : A ⊗[ℂ] B), ‖f z‖ ≤ ‖includeTensor z‖

/-- Injectivity of the canonical map in Gemsa's question. -/
theorem main : ∀ {A T : ℕ → Type u} {B L U V : Type u}
    [∀ n, NonUnitalCStarAlgebra (A n)] [∀ n, NonUnitalCStarAlgebra (T n)]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra L]
    [NonUnitalCStarAlgebra U] [NonUnitalCStarAlgebra V]
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)) (ι : ∀ n, A n →⋆ₙₐ[ℂ] L)
    (hL : IsInductiveLimit φ ι)
    (stageTensor : ∀ n, MaxTensorProduct (A n) B (T n))
    (limitTensor : MaxTensorProduct L B U)
    (ψ : ∀ n, T n →⋆ₙₐ[ℂ] T (n + 1))
    (hψ : ∀ n a b, ψ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) =
      (stageTensor (n + 1)).includeTensor (φ n a ⊗ₜ[ℂ] b))
    (κ : ∀ n, T n →⋆ₙₐ[ℂ] V) (hV : IsInductiveLimit ψ κ)
    (comparison : V →⋆ₙₐ[ℂ] U)
    (hComparison : ∀ n a b, comparison (κ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b))) =
      limitTensor.includeTensor (ι n a ⊗ₜ[ℂ] b)),
    Function.Injective comparison := by
  sorry

end OMA.S_mo_272965
