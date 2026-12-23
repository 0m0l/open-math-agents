import Mathlib

/-!
# Equivariant sheaves over affine schemes

Source: https://mathoverflow.net/questions/241754, asked by gustav101.
Credit: @evnsnclr

For a fixed module over a commutative algebra with an action of a linear algebraic
group, compatible rational module structures correspond to equivariant structures
on the associated quasi-coherent sheaf.

The opening sentence supplies a field, a linear algebraic group and a commutative
algebra with an action. We use the smooth affine finite-type convention for linear
algebraic groups and write the group as the spectrum of its commutative coordinate
Hopf algebra. The action on the algebra is written as the pullback of a left action
on its spectrum. Accordingly the coactions have the coordinate Hopf algebra on
the left. Evaluating these coactions at the inverse group element gives the
corresponding left representations.

Condition 1 uses the underlying vector space of the given module via restriction
of scalars along the structure map. Rationality is expressed by a counital
coassociative coaction. Condition 2 uses the tensor product over the base field
with its diagonal action and says that scalar multiplication is equivariant.
The last paragraph fixes the module and its associated sheaf. The sheaf structure
uses the pullback isomorphism and cocycle from the linked definition at
https://en.wikipedia.org/wiki/Equivariant_sheaf.
The products with the group are written as spectra of tensor products.
On global sections, the correspondence pulls a section back along the action
and applies the linearization, as in the linked definition.
The resulting section of the projection pullback corresponds to its coaction in
the canonical identification with the tensor product.

Krishna and Ravi prove the affine correspondence in Proposition 3.6 of
Equivariant vector bundles, their derived category and K-theory on affine schemes.
https://msp.org/akt/2017/2-2/akt-v2-n2-p04-s.pdf#page=10

Numerical controls used the constant group S₃ permuting the three factors of
`A = M = F₅³`, with `M` free of rank one over `A`. For the
linearization given by the ratio of weights at the translated and original
point, with weights 1, 2 and 3, we compared the global-section formula,
scalar compatibility, the inverse and both cocycle laws on all six elements,
36 ordered pairs and 125 module vectors and scalars. For the multiplicative
group over the field with two elements, we used the polynomial algebra in
one variable of coaction weight 1 and a free generator of coaction weight -2.
We compared the Laurent monomials in the coaction, pullback, counit, cocycle
and inverse through degree 6, and checked scalar compatibility on 49 products.
-/

namespace OMA.S_mo_241754

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

section Coordinates

/-- The coordinate map of group multiplication times the identity on the scheme. -/
abbrev mulTimesId (k H A : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] :
    H ⊗[k] A →ₐ[k] H ⊗[k] (H ⊗[k] A) :=
  (Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A))

/-- Pullback along a left action on the affine scheme, with its unit and associativity laws. -/
structure AlgebraAction (k H A : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] where
  coact : A →ₐ[k] H ⊗[k] A
  counit : (Algebra.TensorProduct.lid k A).toAlgHom.comp
    ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k A)).comp coact)
    = AlgHom.id k A
  coassoc : (Algebra.TensorProduct.map (AlgHom.id k H) coact).comp coact
    = (mulTimesId k H A).comp coact

variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

/-- The action of the coordinate ring of the product on the projected module.
On simple tensors this sends (h ⊗ a) ⊗ (h' ⊗ m) to hh' ⊗ am. -/
abbrev tensorScalar :
    (H ⊗[k] A) ⊗[k] (H ⊗[k] M) →ₗ[k] H ⊗[k] M :=
  (TensorProduct.map (LinearMap.mul' k H)
    (TensorProduct.lift (Algebra.lsmul k k M : A →ₐ[k] Module.End k M).toLinearMap)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k H A H M).toLinearMap

/-- The rational representations on the given module for which its multiplication is equivariant. -/
structure RationalModuleStructure (action : AlgebraAction k H A) (M : Type u)
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] where
  coact : M →ₗ[k] H ⊗[k] M
  counit : ∀ m,
    TensorProduct.lid k M (TensorProduct.map (Coalgebra.counit (R := k) (A := H))
      (LinearMap.id : M →ₗ[k] M) (coact m)) = m
  coassoc : ∀ m,
    TensorProduct.map (LinearMap.id : H →ₗ[k] H) coact (coact m) =
      TensorProduct.assoc k H H M
        (TensorProduct.map (Coalgebra.comul (R := k) (A := H))
          (LinearMap.id : M →ₗ[k] M) (coact m))
  compatible : ∀ a m, coact (a • m) = tensorScalar (action.coact a ⊗ₜ[k] coact m)

end Coordinates

section Sheaves

open Scheme.Modules

noncomputable abbrev affineSpec (B : Type u) [CommRing B] : Scheme.{u} :=
  Spec (CommRingCat.of B)

noncomputable abbrev mapSpec {B C : Type u} [CommRing B] [CommRing C] (f : B →+* C) :
    affineSpec C ⟶ affineSpec B :=
  Spec.map (CommRingCat.ofHom f)

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A]

variable (action : AlgebraAction k H A)

noncomputable abbrev act : affineSpec (H ⊗[k] A) ⟶ affineSpec A :=
  mapSpec action.coact.toRingHom

noncomputable abbrev proj (k H A : Type u) [Field k] [CommRing H] [Algebra k H]
    [CommRing A] [Algebra k A] : affineSpec (H ⊗[k] A) ⟶ affineSpec A :=
  mapSpec (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := A)).toRingHom

noncomputable abbrev idTimesAct : affineSpec (H ⊗[k] (H ⊗[k] A)) ⟶ affineSpec (H ⊗[k] A) :=
  mapSpec (Algebra.TensorProduct.map (AlgHom.id k H) action.coact).toRingHom

/-- Project from the triple product onto its last two factors. -/
noncomputable abbrev proj23 (k H A : Type u) [Field k] [CommRing H] [Algebra k H]
    [CommRing A] [Algebra k A] :
    affineSpec (H ⊗[k] (H ⊗[k] A)) ⟶ affineSpec (H ⊗[k] A) :=
  proj k H (H ⊗[k] A)

noncomputable abbrev mulTimesIdSpec (k H A : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] :
    affineSpec (H ⊗[k] (H ⊗[k] A)) ⟶ affineSpec (H ⊗[k] A) :=
  mapSpec (mulTimesId k H A).toRingHom

abbrev actAssoc : idTimesAct action ≫ act action = mulTimesIdSpec k H A ≫ act action := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : A →ₐ[k] H ⊗[k] (H ⊗[k] A) => mapSpec f.toRingHom) action.coassoc

abbrev projAct : idTimesAct action ≫ proj k H A = proj23 k H A ≫ act action := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

abbrev projMul : proj23 k H A ≫ proj k H A = mulTimesIdSpec k H A ≫ proj k H A := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  simp [mulTimesId, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.one_def]

noncomputable def pullIsoAlong {W X Y : Scheme.{u}} {g h : X ⟶ W}
    {F : W.Modules} (f : Y ⟶ X) (i : (pullback g).obj F ≅ (pullback h).obj F) :
    (pullback (f ≫ g)).obj F ≅ (pullback (f ≫ h)).obj F :=
  (pullbackComp f g).symm.app F ≪≫ (pullback f).mapIso i ≪≫ (pullbackComp f h).app F

/-- An isomorphism from the action pullback to the projection pullback, with its cocycle. -/
structure EquivariantSheafStructure (F : (affineSpec A).Modules) where
  linearization : (pullback (act action)).obj F ≅ (pullback (proj k H A)).obj F
  cocycle :
    (pullIsoAlong (idTimesAct action) linearization).hom ≫
      (pullbackCongr (projAct action)).hom.app F ≫
      (pullIsoAlong (proj23 k H A) linearization).hom ≫
      (pullbackCongr (projMul (k := k) (H := H) (A := A))).hom.app F =
    (pullbackCongr (actAssoc action)).hom.app F ≫
      (pullIsoAlong (mulTimesIdSpec k H A) linearization).hom

/-- Pullback on global sections, given by the unit of the pullback adjunction. -/
noncomputable def pullGlobal {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) :
    Γ(F, ⊤) → Γ((pullback f).obj F, ⊤) :=
  ((pullbackPushforwardAdjunction f).unit.app F).app ⊤

variable {M : Type u} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

/-- The section of the associated sheaf defined by an element of the module. -/
noncomputable def tildeGlobal (m : M) :
    Γ(tilde (R := CommRingCat.of A) (ModuleCat.of A M), ⊤) := by
  change ↑((modulesSpecToSheaf.obj
    (tilde (R := CommRingCat.of A) (ModuleCat.of A M))).presheaf.obj (.op ⊤))
  exact tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A M) ⊤ m

noncomputable def scaleGlobal {B : Type u} [CommRing B] {F : (affineSpec B).Modules}
    (b : B) (s : Γ(F, ⊤)) : Γ(F, ⊤) :=
  (F.smul ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b)).hom s

/-- The global-section formula for the correspondence, expressed on a sum of simple tensors. -/
def MatchesCoaction (r : RationalModuleStructure action M)
    (e : EquivariantSheafStructure action (tilde (ModuleCat.of A M))) : Prop :=
  let F := tilde (ModuleCat.of A M)
  ∀ (m : M) (n : ℕ) (h : Fin n → H) (v : Fin n → M),
    r.coact m = ∑ i, h i ⊗ₜ[k] v i →
    e.linearization.hom.app ⊤ (pullGlobal (act action) F (tildeGlobal (A := A) m)) =
      ∑ i, scaleGlobal (F := (pullback (proj k H A)).obj F) (h i ⊗ₜ[k] (1 : A))
        (pullGlobal (proj k H A) F (tildeGlobal (A := A) (v i)))

end Sheaves

theorem main :
    ∀ (k H A M : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
      [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M],
    Smooth (mapSpec (algebraMap k H)) →
    ∀ action : AlgebraAction k H A,
      letI : Module k M := Module.compHom M (algebraMap k A)
      letI : IsScalarTower k A M := IsScalarTower.of_compHom k A M
      ∃ correspondence : RationalModuleStructure action M ≃
          EquivariantSheafStructure action (tilde (ModuleCat.of A M)),
        ∀ r, MatchesCoaction action r (correspondence r) := by
  sorry

end OMA.S_mo_241754
