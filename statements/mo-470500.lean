import Mathlib

/-!
# SL_2 -> A^2 is an effective epimorphism in affine schemes (but not surjective on points)

Source: https://mathoverflow.net/questions/470500 (first comment by Jon Pridham
and the follow-up comments noting that the morphism `SL_2 -> A^2` sending a
matrix to its first row is an effective epimorphism in affine schemes, while
missing the origin so it is not surjective on points and hence not an effective
epimorphism in schemes or stacks).

Over any commutative ring `k`, let `A2 k := MvPolynomial (Fin 2) k` be the
coordinate ring `k[x, y]` of `A^2_k`, and let
`SL2 k := MvPolynomial (Fin 4) k ⧸ Ideal.span {X 0 * X 3 - X 1 * X 2 - 1}`
be the coordinate ring `k[a, b, c, d] / (ad - bc - 1)` of `SL_{2,k}`.
The morphism `SL_{2,k} -> A^2_k` sending a matrix to its first row corresponds
to the `k`-algebra homomorphism `firstRow k : A2 k →ₐ[k] SL2 k` sending
`x ↦ a` and `y ↦ b`, equipping `SL2 k` with an `A2 k`-algebra structure.

In the opposite category of affine `k`-schemes, `SL_{2,k} -> A^2_k` is an
effective epimorphism iff `firstRow k` is the equalizer of its cokernel pair
`SL2 k ⇉ SL2 k ⊗_{A2 k} SL2 k` (i.e. `Algebra.TensorProduct.includeLeft` and
`includeRight`, which represent the fiber product `SL_2 ×_{A^2} SL_2`).
We state:
1. `firstRow k` is injective and realizes `A2 k` as the equalizer of
   `includeLeft` and `includeRight` in `k`-algebras: for every commutative
   `k`-algebra `C` and `h : C →ₐ[k] SL2 k` equalizing `includeLeft` and
   `includeRight`, there is a unique `g : C →ₐ[k] A2 k` with
   `(firstRow k).comp g = h`.
2. Whenever `k` is nontrivial, `PrimeSpectrum.comap (firstRow k).toRingHom` is
   not surjective (no prime of `SL2 k` contains both `a` and `b`, whereas
   `A2 k` has a prime containing both `x` and `y`).

What is not stated: the derived scheme / derived C^∞-manifold questions in the
body of the post, and the statement that the coequalizer in schemes is
`A^2 \ {0}`.

Credit: @yhay81
-/

namespace OMA.S_mo_470500

open scoped TensorProduct

abbrev A2 (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k

abbrev SL2 (k : Type*) [CommRing k] :=
  MvPolynomial (Fin 4) k ⧸
    Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1 :
      MvPolynomial (Fin 4) k)}

noncomputable def firstRow (k : Type*) [CommRing k] : A2 k →ₐ[k] SL2 k :=
  MvPolynomial.aeval fun i : Fin 2 =>
    Ideal.Quotient.mk _ (MvPolynomial.X ⟨i.1, by omega⟩)

theorem main :
    ∀ (k : Type*) [CommRing k] [Algebra (A2 k) (SL2 k)],
      algebraMap (A2 k) (SL2 k) = (firstRow k).toRingHom →
      Function.Injective (firstRow k) ∧
      (∀ (C : Type*) [CommRing C] [Algebra k C] (h : C →ₐ[k] SL2 k),
        (∀ c : C, h c ⊗ₜ[A2 k] (1 : SL2 k) = (1 : SL2 k) ⊗ₜ[A2 k] h c) →
        ∃! g : C →ₐ[k] A2 k, (firstRow k).comp g = h) ∧
      (Nontrivial k → ¬ Function.Surjective (PrimeSpectrum.comap (firstRow k).toRingHom)) := by
  sorry

end OMA.S_mo_470500
