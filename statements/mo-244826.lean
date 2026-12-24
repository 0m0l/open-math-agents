import Mathlib

/-!
# A counterexample to the proposed Hilbert 90 with completed coefficients
Source: https://mathoverflow.net/questions/244826

The question asks whether the first Galois cohomology of the indicated general
linear group is always trivial. The answer is no, already for rank one at p = 3.
The completed coefficient ring is represented as the tensor product over
`E = 𝔽₃((u))` of its separable closure and `R((u))`. At every finite stage
this agrees with the completed tensor product: completion on the integral
lattice commutes with finite free base change, after which one inverts u.

The theorem exhibits a continuous cocycle of the absolute Galois group of E
in the units of this ring that is not a coboundary. Its coefficients have the
discrete topology, as in the page's discussion. The counterexample uses the
norm-one torus of the quadratic constant field extension. After splitting the
torus, its coordinate t is sent to its inverse by the nontrivial automorphism.
The cocycle determined by t cannot be a coboundary, by taking the leading
Laurent-series coefficient and the Laurent-polynomial exponent. The comments
give the descent interpretation of the question, but no counterexample.
-/

namespace OMA.S_mo_244826

open scoped TensorProduct

abbrev Base := LaurentSeries (ZMod 3)

noncomputable def mapSeries {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

noncomputable abbrev seriesAlgebra (R : Type) [CommRing R] [Algebra (ZMod 3) R] :
    Algebra Base (LaurentSeries R) :=
  (mapSeries (algebraMap (ZMod 3) R)).toAlgebra

abbrev Closure := SeparableClosure Base

abbrev Galois := Closure ≃ₐ[Base] Closure

noncomputable def act {A : Type} [CommRing A] [Algebra Base A] (σ : Galois) :
    (Closure ⊗[Base] A)ˣ →* (Closure ⊗[Base] A)ˣ :=
  Units.map (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id Base A)).toRingHom.toMonoidHom

theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra (ZMod 3) R),
      letI : Algebra Base (LaurentSeries R) := seriesAlgebra R
      letI : TopologicalSpace (Closure ⊗[Base] LaurentSeries R)ˣ := ⊥
      IsNoetherianRing R ∧
      ∃ c : Galois → (Closure ⊗[Base] LaurentSeries R)ˣ,
        Continuous c ∧ (∀ σ τ, c (σ * τ) = c σ * act σ (c τ)) ∧
        ¬ ∃ b : (Closure ⊗[Base] LaurentSeries R)ˣ, ∀ σ, c σ = b⁻¹ * act σ b := by
  sorry

end OMA.S_mo_244826
