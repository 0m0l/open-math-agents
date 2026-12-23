import Mathlib

/-!
# Does a lower bound for models of finite group schemes exist?

Source: https://mathoverflow.net/questions/79710
Credit: @bufoproover

Let `R` be a discrete valuation ring and let `K = Frac(R)`. Let `G_K` be a
finite `K`-group scheme, and let `G₁` and `G₂` be affine, flat `R`-group
schemes of finite type whose generic fibres are isomorphic to `G_K`.
The models need not be finite over `R`. Must there exist an affine, flat
`R`-group scheme `M` of finite type and `R`-group scheme homomorphisms
`i₁ : G₁ → M` and `i₂ : G₂ → M` that both become isomorphisms over `K`?

The source notes that an upper bound is obtained by taking the schematic
closure of the generic diagonal in `G₁ ×[R] G₂`. For commutative models it
suggests dualizing this construction in the finite case, as in Raynaud's
Proposition 2.2.2, and working with the finite parts when the models are
not finite and `R` is Henselian. The question here is the general case.

The statement uses coordinate Hopf algebras: `H` represents `G_K`, `A₁`
and `A₂` represent the two models, and `B` represents `M`. The rings are
commutative, but their comultiplications need not be cocommutative.
Finiteness of `G_K` means that `H` is finite as a `K`-module. Flatness is
module flatness over `R`, and finite type means finite generation as an
`R`-algebra. Generic fibres are formed by tensoring on the left with `K`
over `R`. Bialgebra maps between Hopf algebras preserve the antipode, so
bialgebra equivalences express the generic-fibre identifications. The two
maps out of `B` are the coordinate maps of `i₁` and `i₂`; each must be
bijective after tensoring with `K`. No particular generic-fibre
identifications are prescribed. The witness `B` can be taken in the maximum
of the universes of `R`, `A₁`, and `A₂`, since flatness and a generic
isomorphism let it be realized as a subring of the generic fibre of `A₁`.
-/

namespace OMA.S_mo_79710

def HasCommonLowerBound.{u, w, x}
    (R : Type u) [CommRing R] [IsDomain R]
    (A₁ : Type w) [CommRing A₁] [HopfAlgebra R A₁]
    (A₂ : Type x) [CommRing A₂] [HopfAlgebra R A₂] : Prop :=
  ∃ (B : Type (max u (max w x))) (rB : CommRing B),
    letI : CommRing B := rB
    ∃ hB : HopfAlgebra R B,
      letI : HopfAlgebra R B := hB
      Module.Flat R B ∧ Algebra.FiniteType R B ∧
        ∃ (f₁ : BialgHom R B A₁) (f₂ : BialgHom R B A₂),
          Function.Bijective
              (LinearMap.lTensor (FractionRing R) f₁.toCoalgHom.toLinearMap) ∧
            Function.Bijective
              (LinearMap.lTensor (FractionRing R) f₂.toCoalgHom.toLinearMap)

theorem main :
    ∀ (R : Type _) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
    ∀ (H : Type _) [CommRing H] [HopfAlgebra (FractionRing R) H]
      [Module.Finite (FractionRing R) H],
    ∀ (A₁ : Type _) [CommRing A₁] [HopfAlgebra R A₁]
      [Module.Flat R A₁] [Algebra.FiniteType R A₁],
    ∀ (A₂ : Type _) [CommRing A₂] [HopfAlgebra R A₂]
      [Module.Flat R A₂] [Algebra.FiniteType R A₂],
    Nonempty (BialgEquiv (FractionRing R) (TensorProduct R (FractionRing R) A₁) H) →
    Nonempty (BialgEquiv (FractionRing R) (TensorProduct R (FractionRing R) A₂) H) →
    HasCommonLowerBound R A₁ A₂ := by
  sorry

end OMA.S_mo_79710
