import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Locally free stable sheaves form an open locus (MO 212092)

Use the stable Quot atlas q : T → M of the question with its tautological
family, and let p : Y → T be the base-changed projective family. Only
properness of p and the fppf properties of q matter. A moduli point is in
the requested locus if it has a lift whose fibre sheaf is locally free of
rank two. This existential description is intrinsic: geometric lifts of
the same stable point have isomorphic sheaves after common field extension,
and local freeness of fixed rank descends along field extensions. There
is no need for an untwisted universal sheaf on M.

We spell out the affine presentation data used from coherence. R y and F y
are the local ring and module of the fibre at y, not the total stalk.
The generic rank two hypothesis supplies an injection of a free pair
into each such stalk (choose two elements independent over the fraction
field for integral fibres). For a smooth fibre the local ring is regular.
A chart i consists of an affine open in Y and two local sections. All
pairs of fibre germs lift to such charts by taking representatives in the
total stalk and shrinking. The two sections give g. N is the finite
cokernel over the affine coordinate ring A. The comparison of residue
cokernels is just right exactness of tensor product: taking the fibre
and then the residue field gives the same vector space as taking the
residue field directly on Y.

We use Nakayama to detect generation, the Orzech property to upgrade
surjective pairs to bases, and the annihilator description of support
to construct the open locus. No closed nonfree locus is assumed.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OMA.S_mo_212092

abbrev PairMap (R F : Type) [CommRing R] [AddCommGroup F] [Module R F] :=
  (Fin 2 → R) →ₗ[R] F

theorem main : ∀ (Y T M : Scheme.{0}) (p : Y ⟶ T) (q : T ⟶ M)
    [IsProper p] [Flat q] [LocallyOfFinitePresentation q] [Surjective q]
    (R F : Y → Type) [∀ y, CommRing (R y)] [∀ y, IsLocalRing (R y)]
    [∀ y, IsNoetherianRing (R y)] [∀ y, AddCommGroup (F y)]
    [∀ y, Module (R y) (F y)] [∀ y, Module.Finite (R y) (F y)]
    (I : Type) (U : I → Y.Opens) (A N : I → Type)
    [∀ i, CommRing (A i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module (A i) (N i)] [∀ i, Module.Finite (A i) (N i)]
    (ρ : ∀ i, U i → PrimeSpectrum (A i))
    (g : ∀ i (y : U i), PairMap (R y.val) (F y.val)),
    (∀ y, ∃ b : PairMap (R y) (F y), Function.Injective b) →
    (∀ i, Continuous (ρ i)) →
    (∀ y (b : PairMap (R y) (F y)), ∃ i, ∃ h : y ∈ U i, g i ⟨y,h⟩ = b) →
    (∀ i (y : U i), Nonempty
      (((ρ i y).asIdeal.ResidueField ⊗[A i] N i) ≃
        (IsLocalRing.ResidueField (R y.val) ⊗[R y.val]
          (F y.val ⧸ LinearMap.range (g i y))))) →
    let free : Set Y := {y | Nonempty ((Fin 2 → R y) ≃ₗ[R y] F y)}
    let good : Set T := {t | ∀ y, p y = t → y ∈ free}
    IsOpen free ∧ IsOpen good ∧ ∃ V : M.Opens,
      ∀ m : M, m ∈ V ↔ ∃ t : T, q t = m ∧ t ∈ good := by
  sorry

end OMA.S_mo_212092
