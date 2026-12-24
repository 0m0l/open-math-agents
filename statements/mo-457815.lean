import Mathlib

/-!
# Statement for `mo-457815`: Can `Rep(G)` tell us whether `G` is discrete?

Source: https://mathoverflow.net/questions/457815
Posed by André Henriques.

Given a locally compact Hausdorff topological group `G`, let `Rep(G)` be its symmetric monoidal
`†`-category of strongly continuous unitary representations of `G` on complex Hilbert spaces,
with `G`-equivariant bounded linear maps as morphisms, Hilbert space tensor product as monoidal
product, and Hilbert space adjoint as `†`-operation.

The question asks: is there a property `P` of symmetric monoidal `†`-categories (invariant under
symmetric monoidal `†`-equivalence) such that `P (Rep G) ↔ DiscreteTopology G` for every locally
compact Hausdorff topological group `G`?
-/

open scoped TensorProduct

namespace OMA.S_mo_457815

/-! ### 1. Symmetric monoidal `†`-categories and their equivalences -/

/-- A `†`-category. -/
structure DaggerCat : Type 2 where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  dagger : ∀ {X Y : Obj}, Hom X Y → Hom Y X
  dagger_id : ∀ X : Obj, dagger (id X) = id X
  dagger_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    dagger (comp g f) = comp (dagger f) (dagger g)
  dagger_dagger : ∀ {X Y : Obj} (f : Hom X Y), dagger (dagger f) = f

/-- A `†`-category equipped with a `†`-bifunctor tensor product and unitary left/right unitors. -/
structure TensorDaggerCat : Type 2 extends DaggerCat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ X₂ Y₁ Y₂ : Obj},
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensorHom_id : ∀ (X Y : Obj), tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensorHom_comp : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (g₂ : Hom Y₂ Z₂) (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  dagger_tensorHom : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    dagger (tensorHom f g) = tensorHom (dagger f) (dagger g)
  unit : Obj
  leftUnitor : ∀ (X : Obj), Hom (tensorObj unit X) X
  leftUnitor_unitary_left : ∀ (X : Obj),
    comp (dagger (leftUnitor X)) (leftUnitor X) = id _
  leftUnitor_unitary_right : ∀ (X : Obj),
    comp (leftUnitor X) (dagger (leftUnitor X)) = id _
  leftUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (leftUnitor Y) (tensorHom (id unit) f) = comp f (leftUnitor X)
  rightUnitor : ∀ (X : Obj), Hom (tensorObj X unit) X
  rightUnitor_unitary_left : ∀ (X : Obj),
    comp (dagger (rightUnitor X)) (rightUnitor X) = id _
  rightUnitor_unitary_right : ∀ (X : Obj),
    comp (rightUnitor X) (dagger (rightUnitor X)) = id _
  rightUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (rightUnitor Y) (tensorHom f (id unit)) = comp f (rightUnitor X)

/-- A monoidal `†`-category (with unitary associator and unitors). -/
structure MonoidalDaggerCat : Type 2 extends TensorDaggerCat where
  associator : ∀ (X Y Z : Obj),
    Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  associator_unitary_left : ∀ (X Y Z : Obj),
    comp (dagger (associator X Y Z)) (associator X Y Z) = id _
  associator_unitary_right : ∀ (X Y Z : Obj),
    comp (associator X Y Z) (dagger (associator X Y Z)) = id _
  associator_natural : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Obj}
    (f : Hom X₁ X₂) (g : Hom Y₁ Y₂) (h : Hom Z₁ Z₂),
    comp (associator X₂ Y₂ Z₂) (tensorHom (tensorHom f g) h) =
      comp (tensorHom f (tensorHom g h)) (associator X₁ Y₁ Z₁)
  pentagon : ∀ (W X Y Z : Obj),
    comp (associator W X (tensorObj Y Z)) (associator (tensorObj W X) Y Z) =
      comp (tensorHom (id W) (associator X Y Z))
        (comp (associator W (tensorObj X Y) Z)
          (tensorHom (associator W X Y) (id Z)))
  triangle : ∀ (X Y : Obj),
    comp (tensorHom (id X) (leftUnitor Y)) (associator X unit Y) =
      tensorHom (rightUnitor X) (id Y)

/-- A symmetric monoidal `†`-category (with unitary structural isomorphisms). -/
structure SymMonDaggerCat : Type 2 extends MonoidalDaggerCat where
  braiding : ∀ (X Y : Obj), Hom (tensorObj X Y) (tensorObj Y X)
  braiding_unitary_left : ∀ (X Y : Obj),
    comp (dagger (braiding X Y)) (braiding X Y) = id _
  braiding_unitary_right : ∀ (X Y : Obj),
    comp (braiding X Y) (dagger (braiding X Y)) = id _
  braiding_natural : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    comp (braiding X₂ Y₂) (tensorHom f g) = comp (tensorHom g f) (braiding X₁ Y₁)
  braiding_symm : ∀ (X Y : Obj),
    comp (braiding Y X) (braiding X Y) = id (tensorObj X Y)
  hexagon : ∀ (X Y Z : Obj),
    comp (associator Y Z X) (comp (braiding X (tensorObj Y Z)) (associator X Y Z)) =
      comp (tensorHom (id Y) (braiding X Z))
        (comp (associator Y X Z) (tensorHom (braiding X Y) (id Z)))

/-- A symmetric monoidal `†`-functor between symmetric monoidal `†`-categories. -/
structure SymMonDaggerFunctor (C D : SymMonDaggerCat) : Type 1 where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  map_dagger : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    map (C.dagger f) = D.dagger (map f)
  ε : D.Hom D.unit (obj C.unit)
  ε_unitary_left : D.comp (D.dagger ε) ε = D.id D.unit
  ε_unitary_right : D.comp ε (D.dagger ε) = D.id (obj C.unit)
  μ : ∀ (X Y : C.Obj), D.Hom (D.tensorObj (obj X) (obj Y)) (obj (C.tensorObj X Y))
  μ_unitary_left : ∀ (X Y : C.Obj),
    D.comp (D.dagger (μ X Y)) (μ X Y) = D.id (D.tensorObj (obj X) (obj Y))
  μ_unitary_right : ∀ (X Y : C.Obj),
    D.comp (μ X Y) (D.dagger (μ X Y)) = D.id (obj (C.tensorObj X Y))
  μ_natural : ∀ {X₁ X₂ Y₁ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂),
    D.comp (map (C.tensorHom f g)) (μ X₁ X₂) =
      D.comp (μ Y₁ Y₂) (D.tensorHom (map f) (map g))
  associativity : ∀ (X Y Z : C.Obj),
    D.comp (map (C.associator X Y Z))
      (D.comp (μ (C.tensorObj X Y) Z) (D.tensorHom (μ X Y) (D.id (obj Z)))) =
    D.comp (μ X (C.tensorObj Y Z))
      (D.comp (D.tensorHom (D.id (obj X)) (μ Y Z)) (D.associator (obj X) (obj Y) (obj Z)))
  left_unitality : ∀ (X : C.Obj),
    D.comp (map (C.leftUnitor X)) (D.comp (μ C.unit X) (D.tensorHom ε (D.id (obj X)))) =
      D.leftUnitor (obj X)
  right_unitality : ∀ (X : C.Obj),
    D.comp (map (C.rightUnitor X)) (D.comp (μ X C.unit) (D.tensorHom (D.id (obj X)) ε)) =
      D.rightUnitor (obj X)
  braiding_compat : ∀ (X Y : C.Obj),
    D.comp (map (C.braiding X Y)) (μ X Y) =
      D.comp (μ Y X) (D.braiding (obj X) (obj Y))

/-- A symmetric monoidal `†`-equivalence: a fully faithful and unitarily essentially surjective
symmetric monoidal `†`-functor. -/
structure SymMonDaggerEquiv (C D : SymMonDaggerCat) : Type 1 where
  functor : SymMonDaggerFunctor C D
  fully_faithful : ∀ (X Y : C.Obj), Function.Bijective (@functor.map X Y)
  ess_surj_unitary : ∀ Y : D.Obj,
    ∃ (X : C.Obj) (u : D.Hom (functor.obj X) Y),
      D.comp (D.dagger u) u = D.id (functor.obj X) ∧
      D.comp u (D.dagger u) = D.id Y

/-! ### 2. Canonical Hilbert space tensor product -/

section HilbTensorDef

/-- The completed Hilbert space tensor product of two complex inner product spaces, defined as the
metric completion of the algebraic tensor product `H₁ ⊗[ℂ] H₂` with inner product
`⟪x₁ ⊗ y₁, x₂ ⊗ y₂⟫ = ⟪x₁, x₂⟫ * ⟪y₁, y₂⟫`. -/
def HilbTensor (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] : Type _ :=
  UniformSpace.Completion (H₁ ⊗[ℂ] H₂)

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

noncomputable instance instNormedAddCommGroupHilbTensor : NormedAddCommGroup (HilbTensor H₁ H₂) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)))

noncomputable instance instInnerProductSpaceHilbTensor : InnerProductSpace ℂ (HilbTensor H₁ H₂) :=
  inferInstanceAs (InnerProductSpace ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)))

instance instCompleteSpaceHilbTensor : CompleteSpace (HilbTensor H₁ H₂) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)))

/-- Canonical linear isometric embedding of `H₁ ⊗[ℂ] H₂` into `HilbTensor H₁ H₂`. -/
noncomputable def toHilbTensorₗᵢ : (H₁ ⊗[ℂ] H₂) →ₗᵢ[ℂ] HilbTensor H₁ H₂ :=
  UniformSpace.Completion.toComplₗᵢ

/-- Canonical continuous linear embedding of `H₁ ⊗[ℂ] H₂` into `HilbTensor H₁ H₂`. -/
noncomputable def toHilbTensorL : (H₁ ⊗[ℂ] H₂) →L[ℂ] HilbTensor H₁ H₂ :=
  toHilbTensorₗᵢ.toContinuousLinearMap

end HilbTensorDef

section HilbTensorBasic

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Pure tensor `x ⊗ y` inside the completed Hilbert space tensor product `HilbTensor H₁ H₂`. -/
noncomputable def pureTensor (x : H₁) (y : H₂) : HilbTensor H₁ H₂ :=
  toHilbTensorL (x ⊗ₜ[ℂ] y)

/-- Continuous bilinear map `(x, y) ↦ pureTensor x y`. -/
noncomputable def pureTensorL : H₁ →L[ℂ] H₂ →L[ℂ] HilbTensor H₁ H₂ :=
  (toHilbTensorL.compL ℂ H₂ (H₁ ⊗[ℂ] H₂) (HilbTensor H₁ H₂)).comp
    (TensorProduct.mkL ℂ H₁ H₂)

/-- Inverse left unitor `H₁ → ℂ ⊗̂ H₁`. -/
noncomputable def hilbLeftUnitorInv : H₁ →L[ℂ] HilbTensor ℂ H₁ :=
  pureTensorL (1 : ℂ)

/-- Inverse right unitor `H₁ → H₁ ⊗̂ ℂ`. -/
noncomputable def hilbRightUnitorInv : H₁ →L[ℂ] HilbTensor H₁ ℂ :=
  pureTensorL.flip (1 : ℂ)

end HilbTensorBasic

section HilbTensorOps

variable {H₁ H₂ H₃ H₁' H₂' : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁']
  [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂']

/-- Bounded tensor product of continuous linear maps on completed Hilbert space tensor products. -/
noncomputable def hilbTensorMap (f : H₁ →L[ℂ] H₁') (g : H₂ →L[ℂ] H₂') :
    HilbTensor H₁ H₂ →L[ℂ] HilbTensor H₁' H₂' :=
  (toHilbTensorL.comp (TensorProduct.mapL f g)).extend toHilbTensorL

/-- Linear isometry embedding `(H₁ ⊗ H₂) ⊗ H₃ → HilbTensor (HilbTensor H₁ H₂) H₃`. -/
noncomputable def embTripleL :
    (H₁ ⊗[ℂ] H₂) ⊗[ℂ] H₃ →ₗᵢ[ℂ] HilbTensor (HilbTensor H₁ H₂) H₃ :=
  toHilbTensorₗᵢ.comp (TensorProduct.mapIsometry toHilbTensorₗᵢ LinearIsometry.id)

/-- Linear isometry embedding `H₁ ⊗ (H₂ ⊗ H₃) → HilbTensor H₁ (HilbTensor H₂ H₃)`. -/
noncomputable def embTripleR :
    H₁ ⊗[ℂ] (H₂ ⊗[ℂ] H₃) →ₗᵢ[ℂ] HilbTensor H₁ (HilbTensor H₂ H₃) :=
  toHilbTensorₗᵢ.comp (TensorProduct.mapIsometry LinearIsometry.id toHilbTensorₗᵢ)

/-- Unitary associator `(H₁ ⊗̂ H₂) ⊗̂ H₃ → H₁ ⊗̂ (H₂ ⊗̂ H₃)`. -/
noncomputable def hilbAssoc :
    HilbTensor (HilbTensor H₁ H₂) H₃ →L[ℂ] HilbTensor H₁ (HilbTensor H₂ H₃) :=
  ((embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap.comp
    (TensorProduct.assocIsometry ℂ H₁ H₂ H₃).toLinearIsometry.toContinuousLinearMap).extend
    (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap

/-- Inverse unitary associator `H₁ ⊗̂ (H₂ ⊗̂ H₃) → (H₁ ⊗̂ H₂) ⊗̂ H₃`. -/
noncomputable def hilbAssocInv :
    HilbTensor H₁ (HilbTensor H₂ H₃) →L[ℂ] HilbTensor (HilbTensor H₁ H₂) H₃ :=
  ((embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap.comp
    (TensorProduct.assocIsometry ℂ H₁ H₂ H₃).symm.toLinearIsometry.toContinuousLinearMap).extend
    (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap

/-- Unitary braiding `H₁ ⊗̂ H₂ → H₂ ⊗̂ H₁`. -/
noncomputable def hilbBraid : HilbTensor H₁ H₂ →L[ℂ] HilbTensor H₂ H₁ :=
  (toHilbTensorL.comp
    (TensorProduct.commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap).extend
    toHilbTensorL

/-- Unitary left unitor `ℂ ⊗̂ H₁ → H₁`. -/
noncomputable def hilbLeftUnitor [CompleteSpace H₁] : HilbTensor ℂ H₁ →L[ℂ] H₁ :=
  (TensorProduct.lidIsometry ℂ H₁).toLinearIsometry.toContinuousLinearMap.extend
    toHilbTensorL

/-- Unitary right unitor `H₁ ⊗̂ ℂ → H₁`. -/
noncomputable def hilbRightUnitor [CompleteSpace H₁] : HilbTensor H₁ ℂ →L[ℂ] H₁ :=
  (TensorProduct.ridIsometry ℂ H₁).toLinearIsometry.toContinuousLinearMap.extend
    toHilbTensorL

/-- Tensor product of two linear isometry equivalences on completed Hilbert space tensor products. -/
noncomputable def hilbTensorIso (u₁ : H₁ ≃ₗᵢ[ℂ] H₁') (u₂ : H₂ ≃ₗᵢ[ℂ] H₂') :
    HilbTensor H₁ H₂ ≃ₗᵢ[ℂ] HilbTensor H₁' H₂' :=
  have hind₁ : ∀ {p : HilbTensor H₁ H₂ → Prop} (z : HilbTensor H₁ H₂),
      IsClosed {a : HilbTensor H₁ H₂ | p a} →
      (∀ t : H₁ ⊗[ℂ] H₂, p (toHilbTensorL t)) → p z :=
    fun z hp ih => UniformSpace.Completion.induction_on z hp ih
  have hind₂ : ∀ {p : HilbTensor H₁' H₂' → Prop} (z : HilbTensor H₁' H₂'),
      IsClosed {a : HilbTensor H₁' H₂' | p a} →
      (∀ t : H₁' ⊗[ℂ] H₂', p (toHilbTensorL t)) → p z :=
    fun z hp ih => UniformSpace.Completion.induction_on z hp ih
  have hdense₁ : DenseRange (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
    UniformSpace.Completion.denseRange_coe
  have hui₁ : IsUniformInducing (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
    toHilbTensorₗᵢ.isometry.isUniformInducing
  have hdense₂ : DenseRange (toHilbTensorL (H₁ := H₁') (H₂ := H₂')) :=
    UniformSpace.Completion.denseRange_coe
  have hui₂ : IsUniformInducing (toHilbTensorL (H₁ := H₁') (H₂ := H₂')) :=
    toHilbTensorₗᵢ.isometry.isUniformInducing
  have hext₁ : ∀ {f g : HilbTensor H₁ H₂ →L[ℂ] HilbTensor H₁ H₂},
      (∀ (x : H₁) (y : H₂), f (pureTensor x y) = g (pureTensor x y)) → f = g := by
    intro f g h
    ext w
    refine hind₁ w (isClosed_eq f.continuous g.continuous) fun t => ?_
    refine TensorProduct.induction_on t (by simp only [map_zero]) h fun t₁ t₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂]
  have hext₂ : ∀ {f g : HilbTensor H₁' H₂' →L[ℂ] HilbTensor H₁' H₂'},
      (∀ (x : H₁') (y : H₂'), f (pureTensor x y) = g (pureTensor x y)) → f = g := by
    intro f g h
    ext w
    refine hind₂ w (isClosed_eq f.continuous g.continuous) fun t => ?_
    refine TensorProduct.induction_on t (by simp only [map_zero]) h fun t₁ t₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂]
  LinearIsometryEquiv.ofBounds
    { toLinearMap :=
        (hilbTensorMap u₁.toLinearIsometry.toContinuousLinearMap
          u₂.toLinearIsometry.toContinuousLinearMap).toLinearMap
      invFun :=
        hilbTensorMap u₁.symm.toLinearIsometry.toContinuousLinearMap
          u₂.symm.toLinearIsometry.toContinuousLinearMap
      left_inv := fun z => by
        have h : (hilbTensorMap u₁.symm.toLinearIsometry.toContinuousLinearMap
              u₂.symm.toLinearIsometry.toContinuousLinearMap).comp
            (hilbTensorMap u₁.toLinearIsometry.toContinuousLinearMap
              u₂.toLinearIsometry.toContinuousLinearMap) =
            ContinuousLinearMap.id ℂ _ := hext₁ fun x y => by
          have hm1 : hilbTensorMap u₁.toLinearIsometry.toContinuousLinearMap
              u₂.toLinearIsometry.toContinuousLinearMap (pureTensor x y) =
              pureTensor (u₁ x) (u₂ y) := by
            simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
              ContinuousLinearMap.extend_eq
                (toHilbTensorL.comp (TensorProduct.mapL u₁.toLinearIsometry.toContinuousLinearMap
                  u₂.toLinearIsometry.toContinuousLinearMap))
                hdense₁ hui₁ (x ⊗ₜ[ℂ] y)
          have hm2 : hilbTensorMap u₁.symm.toLinearIsometry.toContinuousLinearMap
              u₂.symm.toLinearIsometry.toContinuousLinearMap (pureTensor (u₁ x) (u₂ y)) =
              pureTensor x y := by
            simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
              ContinuousLinearMap.extend_eq
                (toHilbTensorL.comp (TensorProduct.mapL u₁.symm.toLinearIsometry.toContinuousLinearMap
                  u₂.symm.toLinearIsometry.toContinuousLinearMap))
                hdense₂ hui₂ (u₁ x ⊗ₜ[ℂ] u₂ y)
          change hilbTensorMap u₁.symm.toLinearIsometry.toContinuousLinearMap
            u₂.symm.toLinearIsometry.toContinuousLinearMap
            (hilbTensorMap u₁.toLinearIsometry.toContinuousLinearMap
              u₂.toLinearIsometry.toContinuousLinearMap (pureTensor x y)) =
            pureTensor x y
          rw [hm1, hm2]
        exact DFunLike.congr_fun h z
      right_inv := fun z => by
        have h : (hilbTensorMap u₁.toLinearIsometry.toContinuousLinearMap
              u₂.toLinearIsometry.toContinuousLinearMap).comp
            (hilbTensorMap u₁.symm.toLinearIsometry.toContinuousLinearMap
              u₂.symm.toLinearIsometry.toContinuousLinearMap) =
            ContinuousLinearMap.id ℂ _ := hext₂ fun x y => by
          have hm1 : hilbTensorMap u₁.symm.toLinearIsometry.toContinuousLinearMap
              u₂.symm.toLinearIsometry.toContinuousLinearMap (pureTensor x y) =
              pureTensor (u₁.symm x) (u₂.symm y) := by
            simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
              ContinuousLinearMap.extend_eq
                (toHilbTensorL.comp (TensorProduct.mapL u₁.symm.toLinearIsometry.toContinuousLinearMap
                  u₂.symm.toLinearIsometry.toContinuousLinearMap))
                hdense₂ hui₂ (x ⊗ₜ[ℂ] y)
          have hm2 : hilbTensorMap u₁.toLinearIsometry.toContinuousLinearMap
              u₂.toLinearIsometry.toContinuousLinearMap
              (pureTensor (u₁.symm x) (u₂.symm y)) =
              pureTensor x y := by
            simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
              ContinuousLinearMap.extend_eq
                (toHilbTensorL.comp (TensorProduct.mapL u₁.toLinearIsometry.toContinuousLinearMap
                  u₂.toLinearIsometry.toContinuousLinearMap))
                hdense₁ hui₁ (u₁.symm x ⊗ₜ[ℂ] u₂.symm y)
          change hilbTensorMap u₁.toLinearIsometry.toContinuousLinearMap
            u₂.toLinearIsometry.toContinuousLinearMap
            (hilbTensorMap u₁.symm.toLinearIsometry.toContinuousLinearMap
              u₂.symm.toLinearIsometry.toContinuousLinearMap (pureTensor x y)) =
            pureTensor x y
          rw [hm1, hm2]
        exact DFunLike.congr_fun h z }
    (fun z => le_of_eq <| by
      refine hind₁ z
        (isClosed_eq (continuous_norm.comp (hilbTensorMap _ _).continuous) continuous_norm)
        fun t => ?_
      dsimp only [Function.comp_apply]
      have hm : hilbTensorMap u₁.toLinearIsometry.toContinuousLinearMap
          u₂.toLinearIsometry.toContinuousLinearMap (toHilbTensorL t) =
          toHilbTensorL (TensorProduct.mapL u₁.toLinearIsometry.toContinuousLinearMap
            u₂.toLinearIsometry.toContinuousLinearMap t) :=
        ContinuousLinearMap.extend_eq _ hdense₁ hui₁ t
      rw [hm, show ‖toHilbTensorL (TensorProduct.mapL u₁.toLinearIsometry.toContinuousLinearMap
        u₂.toLinearIsometry.toContinuousLinearMap t)‖ =
        ‖TensorProduct.mapL u₁.toLinearIsometry.toContinuousLinearMap
          u₂.toLinearIsometry.toContinuousLinearMap t‖ from toHilbTensorₗᵢ.norm_map _,
        show ‖toHilbTensorL t‖ = ‖t‖ from toHilbTensorₗᵢ.norm_map t]
      have heq : TensorProduct.mapL u₁.toLinearIsometry.toContinuousLinearMap
          u₂.toLinearIsometry.toContinuousLinearMap t =
          TensorProduct.mapIsometry u₁.toLinearIsometry u₂.toLinearIsometry t := by
        simp [TensorProduct.mapL_apply, TensorProduct.mapIsometry_apply]
      rw [heq, (TensorProduct.mapIsometry u₁.toLinearIsometry u₂.toLinearIsometry).norm_map])
    (fun z => le_of_eq <| by
      refine hind₂ z
        (isClosed_eq (continuous_norm.comp (hilbTensorMap _ _).continuous) continuous_norm)
        fun t => ?_
      dsimp only [Function.comp_apply]
      have hm : hilbTensorMap u₁.symm.toLinearIsometry.toContinuousLinearMap
          u₂.symm.toLinearIsometry.toContinuousLinearMap (toHilbTensorL t) =
          toHilbTensorL (TensorProduct.mapL u₁.symm.toLinearIsometry.toContinuousLinearMap
            u₂.symm.toLinearIsometry.toContinuousLinearMap t) :=
        ContinuousLinearMap.extend_eq _ hdense₂ hui₂ t
      rw [hm, show ‖toHilbTensorL (TensorProduct.mapL u₁.symm.toLinearIsometry.toContinuousLinearMap
        u₂.symm.toLinearIsometry.toContinuousLinearMap t)‖ =
        ‖TensorProduct.mapL u₁.symm.toLinearIsometry.toContinuousLinearMap
          u₂.symm.toLinearIsometry.toContinuousLinearMap t‖ from toHilbTensorₗᵢ.norm_map _,
        show ‖toHilbTensorL t‖ = ‖t‖ from toHilbTensorₗᵢ.norm_map t]
      have heq : TensorProduct.mapL u₁.symm.toLinearIsometry.toContinuousLinearMap
          u₂.symm.toLinearIsometry.toContinuousLinearMap t =
          TensorProduct.mapIsometry u₁.symm.toLinearIsometry u₂.symm.toLinearIsometry t := by
        simp [TensorProduct.mapL_apply, TensorProduct.mapIsometry_apply]
      rw [heq, (TensorProduct.mapIsometry u₁.symm.toLinearIsometry u₂.symm.toLinearIsometry).norm_map])

/-- Unitary associator equivalence `(H₁ ⊗̂ H₂) ⊗̂ H₃ ≃ₗᵢ[ℂ] H₁ ⊗̂ (H₂ ⊗̂ H₃)`. -/
noncomputable def hilbAssocEquiv :
    HilbTensor (HilbTensor H₁ H₂) H₃ ≃ₗᵢ[ℂ] HilbTensor H₁ (HilbTensor H₂ H₃) where
  toLinearEquiv :=
    { toLinearMap := (hilbAssoc (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toLinearMap
      invFun := hilbAssocInv (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)
      left_inv := fun z => by
        have hindL : ∀ {p : HilbTensor (HilbTensor H₁ H₂) H₃ → Prop}
            (w : HilbTensor (HilbTensor H₁ H₂) H₃),
            IsClosed {a : HilbTensor (HilbTensor H₁ H₂) H₃ | p a} →
            (∀ t : (HilbTensor H₁ H₂) ⊗[ℂ] H₃, p (toHilbTensorL t)) → p w :=
          fun w hp ih => UniformSpace.Completion.induction_on w hp ih
        have hind12 : ∀ {p : HilbTensor H₁ H₂ → Prop} (w : HilbTensor H₁ H₂),
            IsClosed {a : HilbTensor H₁ H₂ | p a} →
            (∀ t : H₁ ⊗[ℂ] H₂, p (toHilbTensorL t)) → p w :=
          fun w hp ih => UniformSpace.Completion.induction_on w hp ih
        have hindR : ∀ {p : HilbTensor H₁ (HilbTensor H₂ H₃) → Prop}
            (w : HilbTensor H₁ (HilbTensor H₂ H₃)),
            IsClosed {a : HilbTensor H₁ (HilbTensor H₂ H₃) | p a} →
            (∀ t : H₁ ⊗[ℂ] (HilbTensor H₂ H₃), p (toHilbTensorL t)) → p w :=
          fun w hp ih => UniformSpace.Completion.induction_on w hp ih
        have hind23 : ∀ {p : HilbTensor H₂ H₃ → Prop} (w : HilbTensor H₂ H₃),
            IsClosed {a : HilbTensor H₂ H₃ | p a} →
            (∀ t : H₂ ⊗[ℂ] H₃, p (toHilbTensorL t)) → p w :=
          fun w hp ih => UniformSpace.Completion.induction_on w hp ih
        have hdenseL : DenseRange (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap := by
          rw [denseRange_iff_closure_range]
          set R₀ : Submodule ℂ (HilbTensor (HilbTensor H₁ H₂) H₃) :=
            LinearMap.range (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toLinearMap
          have hS_eq : (R₀.topologicalClosure : Set (HilbTensor (HilbTensor H₁ H₂) H₃)) =
              closure (Set.range (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap) := rfl
          rw [← hS_eq]; ext v; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
          refine hindL v R₀.isClosed_topologicalClosure fun w => ?_
          refine TensorProduct.induction_on w (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
            (fun u s => ?_) (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
          change pureTensor u s ∈ R₀.topologicalClosure
          refine hind12 u (R₀.isClosed_topologicalClosure.preimage (pureTensorL.flip s).continuous) fun t => ?_
          refine TensorProduct.induction_on t
            (by change pureTensor (toHilbTensorL (0 : H₁ ⊗[ℂ] H₂)) s ∈ R₀.topologicalClosure
                rw [map_zero, pureTensor, TensorProduct.zero_tmul, map_zero]
                exact R₀.topologicalClosure.zero_mem)
            (fun x y => subset_closure ⟨(x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] s, rfl⟩)
            (fun t₁ t₂ h₁ h₂ => by
              change pureTensor (toHilbTensorL (t₁ + t₂)) s ∈ R₀.topologicalClosure
              rw [map_add, pureTensor, TensorProduct.add_tmul, map_add]
              exact R₀.topologicalClosure.add_mem h₁ h₂)
        have hdenseR : DenseRange (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap := by
          rw [denseRange_iff_closure_range]
          set R₀ : Submodule ℂ (HilbTensor H₁ (HilbTensor H₂ H₃)) :=
            LinearMap.range (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toLinearMap
          have hS_eq : (R₀.topologicalClosure : Set (HilbTensor H₁ (HilbTensor H₂ H₃))) =
              closure (Set.range (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap) := rfl
          rw [← hS_eq]; ext v; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
          refine hindR v R₀.isClosed_topologicalClosure fun w => ?_
          refine TensorProduct.induction_on w (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
            (fun x u => ?_) (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
          change pureTensor x u ∈ R₀.topologicalClosure
          refine hind23 u (R₀.isClosed_topologicalClosure.preimage (pureTensorL x).continuous) fun t => ?_
          refine TensorProduct.induction_on t
            (by change pureTensor x (toHilbTensorL (0 : H₂ ⊗[ℂ] H₃)) ∈ R₀.topologicalClosure
                rw [map_zero, pureTensor, TensorProduct.tmul_zero, map_zero]
                exact R₀.topologicalClosure.zero_mem)
            (fun y s => subset_closure ⟨x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] s), rfl⟩)
            (fun t₁ t₂ h₁ h₂ => by
              change pureTensor x (toHilbTensorL (t₁ + t₂)) ∈ R₀.topologicalClosure
              rw [map_add, pureTensor, TensorProduct.tmul_add, map_add]
              exact R₀.topologicalClosure.add_mem h₁ h₂)
        have huiL : IsUniformInducing (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap :=
          embTripleL.isometry.isUniformInducing
        have huiR : IsUniformInducing (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap :=
          embTripleR.isometry.isUniformInducing
        have hfwd : ∀ t : (H₁ ⊗[ℂ] H₂) ⊗[ℂ] H₃,
            hilbAssoc (embTripleL t) = embTripleR (TensorProduct.assocIsometry ℂ H₁ H₂ H₃ t) :=
          fun t => ContinuousLinearMap.extend_eq _ hdenseL huiL t
        have hbwd : ∀ t : H₁ ⊗[ℂ] (H₂ ⊗[ℂ] H₃),
            hilbAssocInv (embTripleR t) = embTripleL ((TensorProduct.assocIsometry ℂ H₁ H₂ H₃).symm t) :=
          fun t => ContinuousLinearMap.extend_eq _ hdenseR huiR t
        exact hdenseL.induction_on (p := fun a => hilbAssocInv (hilbAssoc a) = a) z
          (isClosed_eq (hilbAssocInv.continuous.comp hilbAssoc.continuous) continuous_id) fun t => by
            change hilbAssocInv (hilbAssoc (embTripleL t)) = embTripleL t
            rw [hfwd t, hbwd, LinearIsometryEquiv.symm_apply_apply]
      right_inv := fun z => by
        have hindL : ∀ {p : HilbTensor (HilbTensor H₁ H₂) H₃ → Prop}
            (w : HilbTensor (HilbTensor H₁ H₂) H₃),
            IsClosed {a : HilbTensor (HilbTensor H₁ H₂) H₃ | p a} →
            (∀ t : (HilbTensor H₁ H₂) ⊗[ℂ] H₃, p (toHilbTensorL t)) → p w :=
          fun w hp ih => UniformSpace.Completion.induction_on w hp ih
        have hind12 : ∀ {p : HilbTensor H₁ H₂ → Prop} (w : HilbTensor H₁ H₂),
            IsClosed {a : HilbTensor H₁ H₂ | p a} →
            (∀ t : H₁ ⊗[ℂ] H₂, p (toHilbTensorL t)) → p w :=
          fun w hp ih => UniformSpace.Completion.induction_on w hp ih
        have hindR : ∀ {p : HilbTensor H₁ (HilbTensor H₂ H₃) → Prop}
            (w : HilbTensor H₁ (HilbTensor H₂ H₃)),
            IsClosed {a : HilbTensor H₁ (HilbTensor H₂ H₃) | p a} →
            (∀ t : H₁ ⊗[ℂ] (HilbTensor H₂ H₃), p (toHilbTensorL t)) → p w :=
          fun w hp ih => UniformSpace.Completion.induction_on w hp ih
        have hind23 : ∀ {p : HilbTensor H₂ H₃ → Prop} (w : HilbTensor H₂ H₃),
            IsClosed {a : HilbTensor H₂ H₃ | p a} →
            (∀ t : H₂ ⊗[ℂ] H₃, p (toHilbTensorL t)) → p w :=
          fun w hp ih => UniformSpace.Completion.induction_on w hp ih
        have hdenseL : DenseRange (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap := by
          rw [denseRange_iff_closure_range]
          set R₀ : Submodule ℂ (HilbTensor (HilbTensor H₁ H₂) H₃) :=
            LinearMap.range (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toLinearMap
          have hS_eq : (R₀.topologicalClosure : Set (HilbTensor (HilbTensor H₁ H₂) H₃)) =
              closure (Set.range (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap) := rfl
          rw [← hS_eq]; ext v; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
          refine hindL v R₀.isClosed_topologicalClosure fun w => ?_
          refine TensorProduct.induction_on w (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
            (fun u s => ?_) (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
          change pureTensor u s ∈ R₀.topologicalClosure
          refine hind12 u (R₀.isClosed_topologicalClosure.preimage (pureTensorL.flip s).continuous) fun t => ?_
          refine TensorProduct.induction_on t
            (by change pureTensor (toHilbTensorL (0 : H₁ ⊗[ℂ] H₂)) s ∈ R₀.topologicalClosure
                rw [map_zero, pureTensor, TensorProduct.zero_tmul, map_zero]
                exact R₀.topologicalClosure.zero_mem)
            (fun x y => subset_closure ⟨(x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] s, rfl⟩)
            (fun t₁ t₂ h₁ h₂ => by
              change pureTensor (toHilbTensorL (t₁ + t₂)) s ∈ R₀.topologicalClosure
              rw [map_add, pureTensor, TensorProduct.add_tmul, map_add]
              exact R₀.topologicalClosure.add_mem h₁ h₂)
        have hdenseR : DenseRange (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap := by
          rw [denseRange_iff_closure_range]
          set R₀ : Submodule ℂ (HilbTensor H₁ (HilbTensor H₂ H₃)) :=
            LinearMap.range (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toLinearMap
          have hS_eq : (R₀.topologicalClosure : Set (HilbTensor H₁ (HilbTensor H₂ H₃))) =
              closure (Set.range (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap) := rfl
          rw [← hS_eq]; ext v; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
          refine hindR v R₀.isClosed_topologicalClosure fun w => ?_
          refine TensorProduct.induction_on w (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
            (fun x u => ?_) (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
          change pureTensor x u ∈ R₀.topologicalClosure
          refine hind23 u (R₀.isClosed_topologicalClosure.preimage (pureTensorL x).continuous) fun t => ?_
          refine TensorProduct.induction_on t
            (by change pureTensor x (toHilbTensorL (0 : H₂ ⊗[ℂ] H₃)) ∈ R₀.topologicalClosure
                rw [map_zero, pureTensor, TensorProduct.tmul_zero, map_zero]
                exact R₀.topologicalClosure.zero_mem)
            (fun y s => subset_closure ⟨x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] s), rfl⟩)
            (fun t₁ t₂ h₁ h₂ => by
              change pureTensor x (toHilbTensorL (t₁ + t₂)) ∈ R₀.topologicalClosure
              rw [map_add, pureTensor, TensorProduct.tmul_add, map_add]
              exact R₀.topologicalClosure.add_mem h₁ h₂)
        have huiL : IsUniformInducing (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap :=
          embTripleL.isometry.isUniformInducing
        have huiR : IsUniformInducing (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap :=
          embTripleR.isometry.isUniformInducing
        have hfwd : ∀ t : (H₁ ⊗[ℂ] H₂) ⊗[ℂ] H₃,
            hilbAssoc (embTripleL t) = embTripleR (TensorProduct.assocIsometry ℂ H₁ H₂ H₃ t) :=
          fun t => ContinuousLinearMap.extend_eq _ hdenseL huiL t
        have hbwd : ∀ t : H₁ ⊗[ℂ] (H₂ ⊗[ℂ] H₃),
            hilbAssocInv (embTripleR t) = embTripleL ((TensorProduct.assocIsometry ℂ H₁ H₂ H₃).symm t) :=
          fun t => ContinuousLinearMap.extend_eq _ hdenseR huiR t
        exact hdenseR.induction_on (p := fun a => hilbAssoc (hilbAssocInv a) = a) z
          (isClosed_eq (hilbAssoc.continuous.comp hilbAssocInv.continuous) continuous_id) fun t => by
            change hilbAssoc (hilbAssocInv (embTripleR t)) = embTripleR t
            rw [hbwd t, hfwd, LinearIsometryEquiv.apply_symm_apply] }
  norm_map' := fun z => by
    have hindL : ∀ {p : HilbTensor (HilbTensor H₁ H₂) H₃ → Prop}
        (w : HilbTensor (HilbTensor H₁ H₂) H₃),
        IsClosed {a : HilbTensor (HilbTensor H₁ H₂) H₃ | p a} →
        (∀ t : (HilbTensor H₁ H₂) ⊗[ℂ] H₃, p (toHilbTensorL t)) → p w :=
      fun w hp ih => UniformSpace.Completion.induction_on w hp ih
    have hind12 : ∀ {p : HilbTensor H₁ H₂ → Prop} (w : HilbTensor H₁ H₂),
        IsClosed {a : HilbTensor H₁ H₂ | p a} →
        (∀ t : H₁ ⊗[ℂ] H₂, p (toHilbTensorL t)) → p w :=
      fun w hp ih => UniformSpace.Completion.induction_on w hp ih
    have hdenseL : DenseRange (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap := by
      rw [denseRange_iff_closure_range]
      set R₀ : Submodule ℂ (HilbTensor (HilbTensor H₁ H₂) H₃) :=
        LinearMap.range (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toLinearMap
      have hS_eq : (R₀.topologicalClosure : Set (HilbTensor (HilbTensor H₁ H₂) H₃)) =
          closure (Set.range (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap) := rfl
      rw [← hS_eq]; ext v; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
      refine hindL v R₀.isClosed_topologicalClosure fun w => ?_
      refine TensorProduct.induction_on w (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
        (fun u s => ?_) (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
      change pureTensor u s ∈ R₀.topologicalClosure
      refine hind12 u (R₀.isClosed_topologicalClosure.preimage (pureTensorL.flip s).continuous) fun t => ?_
      refine TensorProduct.induction_on t
        (by change pureTensor (toHilbTensorL (0 : H₁ ⊗[ℂ] H₂)) s ∈ R₀.topologicalClosure
            rw [map_zero, pureTensor, TensorProduct.zero_tmul, map_zero]
            exact R₀.topologicalClosure.zero_mem)
        (fun x y => subset_closure ⟨(x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] s, rfl⟩)
        (fun t₁ t₂ h₁ h₂ => by
          change pureTensor (toHilbTensorL (t₁ + t₂)) s ∈ R₀.topologicalClosure
          rw [map_add, pureTensor, TensorProduct.add_tmul, map_add]
          exact R₀.topologicalClosure.add_mem h₁ h₂)
    have huiL : IsUniformInducing (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap :=
      embTripleL.isometry.isUniformInducing
    have hfwd : ∀ t : (H₁ ⊗[ℂ] H₂) ⊗[ℂ] H₃,
        hilbAssoc (embTripleL t) = embTripleR (TensorProduct.assocIsometry ℂ H₁ H₂ H₃ t) :=
      fun t => ContinuousLinearMap.extend_eq _ hdenseL huiL t
    exact hdenseL.induction_on (p := fun a => ‖hilbAssoc a‖ = ‖a‖) z
      (isClosed_eq (continuous_norm.comp hilbAssoc.continuous) continuous_norm) fun t => by
        change ‖hilbAssoc (embTripleL t)‖ = ‖embTripleL t‖
        rw [hfwd t, embTripleR.norm_map, embTripleL.norm_map,
          (TensorProduct.assocIsometry ℂ H₁ H₂ H₃).norm_map]

/-- Unitary braiding equivalence `H₁ ⊗̂ H₂ ≃ₗᵢ[ℂ] H₂ ⊗̂ H₁`. -/
noncomputable def hilbBraidEquiv : HilbTensor H₁ H₂ ≃ₗᵢ[ℂ] HilbTensor H₂ H₁ where
  toLinearEquiv :=
    { toLinearMap := (hilbBraid (H₁ := H₁) (H₂ := H₂)).toLinearMap
      invFun := hilbBraid (H₁ := H₂) (H₂ := H₁)
      left_inv := fun z => by
        have hd12 : DenseRange (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
          UniformSpace.Completion.denseRange_coe
        have hu12 : IsUniformInducing (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have hd21 : DenseRange (toHilbTensorL (H₁ := H₂) (H₂ := H₁)) :=
          UniformSpace.Completion.denseRange_coe
        have hu21 : IsUniformInducing (toHilbTensorL (H₁ := H₂) (H₂ := H₁)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have h12 : ∀ t : H₁ ⊗[ℂ] H₂,
            hilbBraid (toHilbTensorL t) = toHilbTensorL (TensorProduct.commIsometry ℂ H₁ H₂ t) :=
          fun t => ContinuousLinearMap.extend_eq _ hd12 hu12 t
        have h21 : ∀ t : H₂ ⊗[ℂ] H₁,
            hilbBraid (toHilbTensorL t) = toHilbTensorL (TensorProduct.commIsometry ℂ H₂ H₁ t) :=
          fun t => ContinuousLinearMap.extend_eq _ hd21 hu21 t
        exact hd12.induction_on (p := fun a => hilbBraid (hilbBraid a) = a) z
          (isClosed_eq (hilbBraid.continuous.comp hilbBraid.continuous) continuous_id) fun t => by
            rw [h12 t, h21]
            exact congrArg toHilbTensorL (TensorProduct.induction_on t (by simp) (fun x y => by simp)
              (fun a b ha hb => by simp only [map_add, ha, hb]))
      right_inv := fun z => by
        have hd12 : DenseRange (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
          UniformSpace.Completion.denseRange_coe
        have hu12 : IsUniformInducing (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have hd21 : DenseRange (toHilbTensorL (H₁ := H₂) (H₂ := H₁)) :=
          UniformSpace.Completion.denseRange_coe
        have hu21 : IsUniformInducing (toHilbTensorL (H₁ := H₂) (H₂ := H₁)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have h12 : ∀ t : H₁ ⊗[ℂ] H₂,
            hilbBraid (toHilbTensorL t) = toHilbTensorL (TensorProduct.commIsometry ℂ H₁ H₂ t) :=
          fun t => ContinuousLinearMap.extend_eq _ hd12 hu12 t
        have h21 : ∀ t : H₂ ⊗[ℂ] H₁,
            hilbBraid (toHilbTensorL t) = toHilbTensorL (TensorProduct.commIsometry ℂ H₂ H₁ t) :=
          fun t => ContinuousLinearMap.extend_eq _ hd21 hu21 t
        exact hd21.induction_on (p := fun a => hilbBraid (hilbBraid a) = a) z
          (isClosed_eq (hilbBraid.continuous.comp hilbBraid.continuous) continuous_id) fun t => by
            rw [h21 t, h12]
            exact congrArg toHilbTensorL (TensorProduct.induction_on t (by simp) (fun x y => by simp)
              (fun a b ha hb => by simp only [map_add, ha, hb])) }
  norm_map' := fun z => by
    have hd12 : DenseRange (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
      UniformSpace.Completion.denseRange_coe
    have hu12 : IsUniformInducing (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
      toHilbTensorₗᵢ.isometry.isUniformInducing
    have h12 : ∀ t : H₁ ⊗[ℂ] H₂,
        hilbBraid (toHilbTensorL t) = toHilbTensorL (TensorProduct.commIsometry ℂ H₁ H₂ t) :=
      fun t => ContinuousLinearMap.extend_eq _ hd12 hu12 t
    have hnorm12 : ∀ t : H₁ ⊗[ℂ] H₂, ‖toHilbTensorL t‖ = ‖t‖ := toHilbTensorₗᵢ.norm_map
    have hnorm21 : ∀ t : H₂ ⊗[ℂ] H₁, ‖toHilbTensorL t‖ = ‖t‖ := toHilbTensorₗᵢ.norm_map
    exact hd12.induction_on (p := fun a => ‖hilbBraid a‖ = ‖a‖) z
      (isClosed_eq (continuous_norm.comp hilbBraid.continuous) continuous_norm) fun t => by
        rw [h12 t, hnorm21, hnorm12, (TensorProduct.commIsometry ℂ H₁ H₂).norm_map]

/-- Unitary left unitor equivalence `ℂ ⊗̂ H₁ ≃ₗᵢ[ℂ] H₁`. -/
noncomputable def hilbLeftUnitorEquiv [CompleteSpace H₁] : HilbTensor ℂ H₁ ≃ₗᵢ[ℂ] H₁ where
  toLinearEquiv :=
    { toLinearMap := (hilbLeftUnitor (H₁ := H₁)).toLinearMap
      invFun := hilbLeftUnitorInv (H₁ := H₁)
      left_inv := fun z => by
        have hd : DenseRange (toHilbTensorL (H₁ := ℂ) (H₂ := H₁)) :=
          UniformSpace.Completion.denseRange_coe
        have hu : IsUniformInducing (toHilbTensorL (H₁ := ℂ) (H₂ := H₁)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have hfwd : ∀ t : ℂ ⊗[ℂ] H₁,
            hilbLeftUnitor (toHilbTensorL t) = TensorProduct.lidIsometry ℂ H₁ t :=
          fun t => ContinuousLinearMap.extend_eq _ hd hu t
        exact hd.induction_on (p := fun a => hilbLeftUnitorInv (hilbLeftUnitor a) = a) z
          (isClosed_eq (hilbLeftUnitorInv.continuous.comp hilbLeftUnitor.continuous) continuous_id)
          fun t => by
            rw [hfwd t]
            refine TensorProduct.induction_on t (by simp) (fun c x => ?_) (fun a b ha hb => by
              simp only [map_add, ha, hb])
            change pureTensor (1 : ℂ) (c • x) = toHilbTensorL (c ⊗ₜ[ℂ] x)
            rw [pureTensor, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul,
              mul_one]
      right_inv := fun x => by
        have hd : DenseRange (toHilbTensorL (H₁ := ℂ) (H₂ := H₁)) :=
          UniformSpace.Completion.denseRange_coe
        have hu : IsUniformInducing (toHilbTensorL (H₁ := ℂ) (H₂ := H₁)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have hfwd : ∀ t : ℂ ⊗[ℂ] H₁,
            hilbLeftUnitor (toHilbTensorL t) = TensorProduct.lidIsometry ℂ H₁ t :=
          fun t => ContinuousLinearMap.extend_eq _ hd hu t
        change hilbLeftUnitor (toHilbTensorL ((1 : ℂ) ⊗ₜ[ℂ] x)) = x
        rw [hfwd]; simp }
  norm_map' := fun z => by
    have hd : DenseRange (toHilbTensorL (H₁ := ℂ) (H₂ := H₁)) :=
      UniformSpace.Completion.denseRange_coe
    have hu : IsUniformInducing (toHilbTensorL (H₁ := ℂ) (H₂ := H₁)) :=
      toHilbTensorₗᵢ.isometry.isUniformInducing
    have hfwd : ∀ t : ℂ ⊗[ℂ] H₁,
        hilbLeftUnitor (toHilbTensorL t) = TensorProduct.lidIsometry ℂ H₁ t :=
      fun t => ContinuousLinearMap.extend_eq _ hd hu t
    exact hd.induction_on (p := fun a => ‖hilbLeftUnitor a‖ = ‖a‖) z
      (isClosed_eq (continuous_norm.comp hilbLeftUnitor.continuous) continuous_norm) fun t => by
        rw [hfwd t, (TensorProduct.lidIsometry ℂ H₁).norm_map]
        exact (toHilbTensorₗᵢ.norm_map t).symm

/-- Unitary right unitor equivalence `H₁ ⊗̂ ℂ ≃ₗᵢ[ℂ] H₁`. -/
noncomputable def hilbRightUnitorEquiv [CompleteSpace H₁] : HilbTensor H₁ ℂ ≃ₗᵢ[ℂ] H₁ where
  toLinearEquiv :=
    { toLinearMap := (hilbRightUnitor (H₁ := H₁)).toLinearMap
      invFun := hilbRightUnitorInv (H₁ := H₁)
      left_inv := fun z => by
        have hd : DenseRange (toHilbTensorL (H₁ := H₁) (H₂ := ℂ)) :=
          UniformSpace.Completion.denseRange_coe
        have hu : IsUniformInducing (toHilbTensorL (H₁ := H₁) (H₂ := ℂ)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have hfwd : ∀ t : H₁ ⊗[ℂ] ℂ,
            hilbRightUnitor (toHilbTensorL t) = TensorProduct.ridIsometry ℂ H₁ t :=
          fun t => ContinuousLinearMap.extend_eq _ hd hu t
        exact hd.induction_on (p := fun a => hilbRightUnitorInv (hilbRightUnitor a) = a) z
          (isClosed_eq (hilbRightUnitorInv.continuous.comp hilbRightUnitor.continuous) continuous_id)
          fun t => by
            rw [hfwd t]
            refine TensorProduct.induction_on t (by simp) (fun x c => ?_) (fun a b ha hb => by
              simp only [map_add, ha, hb])
            change pureTensor (c • x) (1 : ℂ) = toHilbTensorL (x ⊗ₜ[ℂ] c)
            rw [pureTensor, ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, smul_eq_mul,
              mul_one]
      right_inv := fun x => by
        have hd : DenseRange (toHilbTensorL (H₁ := H₁) (H₂ := ℂ)) :=
          UniformSpace.Completion.denseRange_coe
        have hu : IsUniformInducing (toHilbTensorL (H₁ := H₁) (H₂ := ℂ)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have hfwd : ∀ t : H₁ ⊗[ℂ] ℂ,
            hilbRightUnitor (toHilbTensorL t) = TensorProduct.ridIsometry ℂ H₁ t :=
          fun t => ContinuousLinearMap.extend_eq _ hd hu t
        change hilbRightUnitor (toHilbTensorL (x ⊗ₜ[ℂ] (1 : ℂ))) = x
        rw [hfwd]; simp }
  norm_map' := fun z => by
    have hd : DenseRange (toHilbTensorL (H₁ := H₁) (H₂ := ℂ)) :=
      UniformSpace.Completion.denseRange_coe
    have hu : IsUniformInducing (toHilbTensorL (H₁ := H₁) (H₂ := ℂ)) :=
      toHilbTensorₗᵢ.isometry.isUniformInducing
    have hfwd : ∀ t : H₁ ⊗[ℂ] ℂ,
        hilbRightUnitor (toHilbTensorL t) = TensorProduct.ridIsometry ℂ H₁ t :=
      fun t => ContinuousLinearMap.extend_eq _ hd hu t
    exact hd.induction_on (p := fun a => ‖hilbRightUnitor a‖ = ‖a‖) z
      (isClosed_eq (continuous_norm.comp hilbRightUnitor.continuous) continuous_norm) fun t => by
        rw [hfwd t, (TensorProduct.ridIsometry ℂ H₁).norm_map]
        exact (toHilbTensorₗᵢ.norm_map t).symm

end HilbTensorOps

/-! ### 3. The symmetric monoidal `†`-category `Rep(G)` -/

section RepCategory

variable (G : Type) [Group G] [TopologicalSpace G]

/-- A strongly continuous unitary representation of a topological group `G` on a complex Hilbert
space. -/
structure UnitaryRep : Type 1 where
  H : Type
  normedAddCommGroup : NormedAddCommGroup H
  innerProductSpace : InnerProductSpace ℂ H
  completeSpace : CompleteSpace H
  ρ : G →* (H ≃ₗᵢ[ℂ] H)
  strongly_continuous : ∀ v : H, Continuous (fun g : G => ρ g v)

instance instNormedAddCommGroupUnitaryRep (X : UnitaryRep G) : NormedAddCommGroup X.H :=
  X.normedAddCommGroup

instance instInnerProductSpaceUnitaryRep (X : UnitaryRep G) : InnerProductSpace ℂ X.H :=
  X.innerProductSpace

instance instCompleteSpaceUnitaryRep (X : UnitaryRep G) : CompleteSpace X.H :=
  X.completeSpace

/-- A `G`-equivariant bounded linear map between unitary representations. -/
structure RepHom (X Y : UnitaryRep G) : Type where
  toCLM : X.H →L[ℂ] Y.H
  equivariant : ∀ (g : G) (v : X.H), toCLM (X.ρ g v) = Y.ρ g (toCLM v)

/-- Trivial one-dimensional unitary representation of `G` on `ℂ`. -/
noncomputable def trivialRep : UnitaryRep G where
  H := ℂ
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance
  ρ := 1
  strongly_continuous := fun _ => continuous_const

/-- Tensor product of two strongly continuous unitary representations of `G`. -/
noncomputable def tensorRep (X Y : UnitaryRep G) : UnitaryRep G where
  H := HilbTensor X.H Y.H
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance
  ρ :=
    { toFun := fun g => hilbTensorIso (X.ρ g) (Y.ρ g)
      map_one' := by
        have hind : ∀ {p : HilbTensor X.H Y.H → Prop} (z : HilbTensor X.H Y.H),
            IsClosed {a : HilbTensor X.H Y.H | p a} →
            (∀ t : X.H ⊗[ℂ] Y.H, p (toHilbTensorL t)) → p z :=
          fun z hp ih => UniformSpace.Completion.induction_on z hp ih
        have hdense : DenseRange (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
          UniformSpace.Completion.denseRange_coe
        have hui : IsUniformInducing (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have hext : ∀ {f g : HilbTensor X.H Y.H →L[ℂ] HilbTensor X.H Y.H},
            (∀ (x : X.H) (y : Y.H), f (pureTensor x y) = g (pureTensor x y)) → f = g := by
          intro f g h; ext w
          refine hind w (isClosed_eq f.continuous g.continuous) fun t => ?_
          refine TensorProduct.induction_on t (by simp only [map_zero]) h fun t₁ t₂ h₁ h₂ => by
            simp only [map_add, h₁, h₂]
        have hmp : ∀ (g : G) (a : X.H) (b : Y.H),
            hilbTensorMap (X.ρ g).toLinearIsometry.toContinuousLinearMap
              (Y.ρ g).toLinearIsometry.toContinuousLinearMap (pureTensor a b) =
              pureTensor (X.ρ g a) (Y.ρ g b) := fun g a b => by
          simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
            ContinuousLinearMap.extend_eq
              (toHilbTensorL.comp (TensorProduct.mapL (X.ρ g).toLinearIsometry.toContinuousLinearMap
                (Y.ρ g).toLinearIsometry.toContinuousLinearMap))
              hdense hui (a ⊗ₜ[ℂ] b)
        ext z
        have h : hilbTensorMap (X.ρ 1).toLinearIsometry.toContinuousLinearMap
            (Y.ρ 1).toLinearIsometry.toContinuousLinearMap =
            ContinuousLinearMap.id ℂ (HilbTensor X.H Y.H) := hext fun x y => by
          change hilbTensorMap (X.ρ 1).toLinearIsometry.toContinuousLinearMap
            (Y.ρ 1).toLinearIsometry.toContinuousLinearMap (pureTensor x y) = pureTensor x y
          rw [hmp, map_one, map_one]; rfl
        exact DFunLike.congr_fun h z
      map_mul' := fun g₁ g₂ => by
        have hind : ∀ {p : HilbTensor X.H Y.H → Prop} (z : HilbTensor X.H Y.H),
            IsClosed {a : HilbTensor X.H Y.H | p a} →
            (∀ t : X.H ⊗[ℂ] Y.H, p (toHilbTensorL t)) → p z :=
          fun z hp ih => UniformSpace.Completion.induction_on z hp ih
        have hdense : DenseRange (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
          UniformSpace.Completion.denseRange_coe
        have hui : IsUniformInducing (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
          toHilbTensorₗᵢ.isometry.isUniformInducing
        have hext : ∀ {f g : HilbTensor X.H Y.H →L[ℂ] HilbTensor X.H Y.H},
            (∀ (x : X.H) (y : Y.H), f (pureTensor x y) = g (pureTensor x y)) → f = g := by
          intro f g h; ext w
          refine hind w (isClosed_eq f.continuous g.continuous) fun t => ?_
          refine TensorProduct.induction_on t (by simp only [map_zero]) h fun t₁ t₂ h₁ h₂ => by
            simp only [map_add, h₁, h₂]
        have hmp : ∀ (g : G) (a : X.H) (b : Y.H),
            hilbTensorMap (X.ρ g).toLinearIsometry.toContinuousLinearMap
              (Y.ρ g).toLinearIsometry.toContinuousLinearMap (pureTensor a b) =
              pureTensor (X.ρ g a) (Y.ρ g b) := fun g a b => by
          simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
            ContinuousLinearMap.extend_eq
              (toHilbTensorL.comp (TensorProduct.mapL (X.ρ g).toLinearIsometry.toContinuousLinearMap
                (Y.ρ g).toLinearIsometry.toContinuousLinearMap))
              hdense hui (a ⊗ₜ[ℂ] b)
        ext z
        have h : hilbTensorMap (X.ρ (g₁ * g₂)).toLinearIsometry.toContinuousLinearMap
            (Y.ρ (g₁ * g₂)).toLinearIsometry.toContinuousLinearMap =
            (hilbTensorMap (X.ρ g₁).toLinearIsometry.toContinuousLinearMap
              (Y.ρ g₁).toLinearIsometry.toContinuousLinearMap).comp
              (hilbTensorMap (X.ρ g₂).toLinearIsometry.toContinuousLinearMap
                (Y.ρ g₂).toLinearIsometry.toContinuousLinearMap) := hext fun x y => by
          change hilbTensorMap (X.ρ (g₁ * g₂)).toLinearIsometry.toContinuousLinearMap
            (Y.ρ (g₁ * g₂)).toLinearIsometry.toContinuousLinearMap (pureTensor x y) =
            hilbTensorMap (X.ρ g₁).toLinearIsometry.toContinuousLinearMap
              (Y.ρ g₁).toLinearIsometry.toContinuousLinearMap
              (hilbTensorMap (X.ρ g₂).toLinearIsometry.toContinuousLinearMap
                (Y.ρ g₂).toLinearIsometry.toContinuousLinearMap (pureTensor x y))
          rw [hmp, hmp, hmp, map_mul, map_mul]; rfl
        exact DFunLike.congr_fun h z }
  strongly_continuous := fun v => by
    have hdense : DenseRange (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
      UniformSpace.Completion.denseRange_coe
    have hui : IsUniformInducing (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
      toHilbTensorₗᵢ.isometry.isUniformInducing
    have hmp : ∀ (g : G) (a : X.H) (b : Y.H),
        hilbTensorMap (X.ρ g).toLinearIsometry.toContinuousLinearMap
          (Y.ρ g).toLinearIsometry.toContinuousLinearMap (pureTensor a b) =
          pureTensor (X.ρ g a) (Y.ρ g b) := fun g a b => by
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp (TensorProduct.mapL (X.ρ g).toLinearIsometry.toContinuousLinearMap
            (Y.ρ g).toLinearIsometry.toContinuousLinearMap))
          hdense hui (a ⊗ₜ[ℂ] b)
    have hcont_alg : ∀ t : X.H ⊗[ℂ] Y.H,
        Continuous (fun g : G => hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL t)) := by
      intro t
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · have h0 : (fun g : G => hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL (0 : X.H ⊗[ℂ] Y.H))) =
            fun _ => 0 := by ext g; rw [map_zero, map_zero]
        rw [h0]; exact continuous_const
      · intro x y
        have heq : (fun g : G => hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL (x ⊗ₜ[ℂ] y))) =
            fun g => pureTensorL (X.ρ g x) (Y.ρ g y) := by
          ext g; exact hmp g x y
        rw [heq]
        exact (pureTensorL.continuous.comp (X.strongly_continuous x)).clm_apply
          (Y.strongly_continuous y)
      · intro t₁ t₂ h₁ h₂
        have hadd : (fun g : G => hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL (t₁ + t₂))) =
            fun g => hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL t₁) +
              hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL t₂) := by
          ext g; rw [map_add, map_add]
        rw [hadd]; exact h₁.add h₂
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Metric.mem_closure_iff.mp (hdense v) (ε / 3) (by positivity)
    have hnear := (Metric.tendsto_nhds.mp ((hcont_alg t).continuousAt (x := g₀)))
      (ε / 3) (by positivity)
    filter_upwards [hnear] with g hg
    have h1 : dist (hilbTensorIso (X.ρ g) (Y.ρ g) v)
        (hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL t)) < ε / 3 := by
      rw [(hilbTensorIso (X.ρ g) (Y.ρ g)).dist_map]; exact ht
    have h2 : dist (hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL t))
        (hilbTensorIso (X.ρ g₀) (Y.ρ g₀) (toHilbTensorL t)) < ε / 3 := hg
    have h3 : dist (hilbTensorIso (X.ρ g₀) (Y.ρ g₀) (toHilbTensorL t))
        (hilbTensorIso (X.ρ g₀) (Y.ρ g₀) v) < ε / 3 := by
      rw [dist_comm, (hilbTensorIso (X.ρ g₀) (Y.ρ g₀)).dist_map]; exact ht
    calc dist (hilbTensorIso (X.ρ g) (Y.ρ g) v) (hilbTensorIso (X.ρ g₀) (Y.ρ g₀) v)
        ≤ dist (hilbTensorIso (X.ρ g) (Y.ρ g) v)
            (hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL t)) +
          dist (hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL t))
            (hilbTensorIso (X.ρ g₀) (Y.ρ g₀) v) := dist_triangle _ _ _
      _ ≤ dist (hilbTensorIso (X.ρ g) (Y.ρ g) v)
            (hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL t)) +
          (dist (hilbTensorIso (X.ρ g) (Y.ρ g) (toHilbTensorL t))
            (hilbTensorIso (X.ρ g₀) (Y.ρ g₀) (toHilbTensorL t)) +
           dist (hilbTensorIso (X.ρ g₀) (Y.ρ g₀) (toHilbTensorL t))
            (hilbTensorIso (X.ρ g₀) (Y.ρ g₀) v)) := by
          gcongr; exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring

/-- Adjoint of a `G`-equivariant bounded linear map. -/
noncomputable def RepHom.adjoint {X Y : UnitaryRep G} (f : RepHom G X Y) : RepHom G Y X where
  toCLM := f.toCLM.adjoint
  equivariant := fun g y => by
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hY : inner ℂ (f.toCLM x) (Y.ρ g y) = inner ℂ (Y.ρ g⁻¹ (f.toCLM x)) y := by
      rw [← (Y.ρ g).inner_map_map (Y.ρ g⁻¹ (f.toCLM x)) y]
      have hmul : Y.ρ g (Y.ρ g⁻¹ (f.toCLM x)) = f.toCLM x := by
        change (Y.ρ g * Y.ρ g⁻¹) (f.toCLM x) = f.toCLM x
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hmul]
    have hX : inner ℂ x (X.ρ g (f.toCLM.adjoint y)) = inner ℂ (X.ρ g⁻¹ x) (f.toCLM.adjoint y) := by
      rw [← (X.ρ g).inner_map_map (X.ρ g⁻¹ x) (f.toCLM.adjoint y)]
      have hmul : X.ρ g (X.ρ g⁻¹ x) = x := by
        change (X.ρ g * X.ρ g⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hmul]
    rw [hY, hX, ← f.equivariant g⁻¹ x, ContinuousLinearMap.adjoint_inner_right]

/-- Tensor product of morphisms in `Rep(G)`. -/
noncomputable def RepHom.tensor {X₁ X₂ Y₁ Y₂ : UnitaryRep G}
    (f : RepHom G X₁ Y₁) (g : RepHom G X₂ Y₂) :
    RepHom G (tensorRep G X₁ X₂) (tensorRep G Y₁ Y₂) where
  toCLM := hilbTensorMap f.toCLM g.toCLM
  equivariant := fun s v => by
    have hind : ∀ {p : HilbTensor X₁.H X₂.H → Prop} (z : HilbTensor X₁.H X₂.H),
        IsClosed {a : HilbTensor X₁.H X₂.H | p a} →
        (∀ t : X₁.H ⊗[ℂ] X₂.H, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hmap : ∀ {A B A' B' : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
        [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
        (p : A →L[ℂ] A') (q : B →L[ℂ] B') (x : A) (y : B),
        hilbTensorMap p q (pureTensor x y) = pureTensor (p x) (q y) := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL p q)) hd hu
          (x ⊗ₜ[ℂ] y)
    have hext : ∀ {p q : HilbTensor X₁.H X₂.H →L[ℂ] HilbTensor Y₁.H Y₂.H},
        (∀ (x : X₁.H) (y : X₂.H), p (pureTensor x y) = q (pureTensor x y)) → p = q := by
      intro p q hpq; ext w
      refine hind w (isClosed_eq p.continuous q.continuous) fun t => ?_
      refine TensorProduct.induction_on t (by simp only [map_zero]) hpq fun t₁ t₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have h : (hilbTensorMap f.toCLM g.toCLM).comp
        (hilbTensorMap (X₁.ρ s).toLinearIsometry.toContinuousLinearMap
          (X₂.ρ s).toLinearIsometry.toContinuousLinearMap) =
        (hilbTensorMap (Y₁.ρ s).toLinearIsometry.toContinuousLinearMap
          (Y₂.ρ s).toLinearIsometry.toContinuousLinearMap).comp
          (hilbTensorMap f.toCLM g.toCLM) := hext fun x y => by
      change hilbTensorMap f.toCLM g.toCLM
          (hilbTensorMap (X₁.ρ s).toLinearIsometry.toContinuousLinearMap
            (X₂.ρ s).toLinearIsometry.toContinuousLinearMap (pureTensor x y)) =
        hilbTensorMap (Y₁.ρ s).toLinearIsometry.toContinuousLinearMap
          (Y₂.ρ s).toLinearIsometry.toContinuousLinearMap
          (hilbTensorMap f.toCLM g.toCLM (pureTensor x y))
      rw [hmap, hmap, hmap, hmap]
      exact congrArg₂ pureTensor (f.equivariant s x) (g.equivariant s y)
    exact DFunLike.congr_fun h v

/-- Left unitor morphism in `Rep(G)`. -/
noncomputable def RepHom.leftUnitor (X : UnitaryRep G) :
    RepHom G (tensorRep G (trivialRep G) X) X where
  toCLM := hilbLeftUnitor
  equivariant := fun s v => by
    have hind : ∀ {p : HilbTensor ℂ X.H → Prop} (z : HilbTensor ℂ X.H),
        IsClosed {a : HilbTensor ℂ X.H | p a} →
        (∀ t : ℂ ⊗[ℂ] X.H, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hd : DenseRange (toHilbTensorL (H₁ := ℂ) (H₂ := X.H)) :=
      UniformSpace.Completion.denseRange_coe
    have hu : IsUniformInducing (toHilbTensorL (H₁ := ℂ) (H₂ := X.H)) :=
      toHilbTensorₗᵢ.isometry.isUniformInducing
    have hl : ∀ (c : ℂ) (x : X.H), hilbLeftUnitor (pureTensor c x) = c • x := fun c x => by
      simpa [hilbLeftUnitor, pureTensor] using
        ContinuousLinearMap.extend_eq
          (TensorProduct.lidIsometry ℂ X.H).toLinearIsometry.toContinuousLinearMap hd hu (c ⊗ₜ[ℂ] x)
    have hmap : ∀ (c : ℂ) (x : X.H),
        hilbTensorMap (ContinuousLinearMap.id ℂ ℂ)
          (X.ρ s).toLinearIsometry.toContinuousLinearMap (pureTensor c x) =
          pureTensor c (X.ρ s x) := fun c x => by
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp (TensorProduct.mapL (ContinuousLinearMap.id ℂ ℂ)
            (X.ρ s).toLinearIsometry.toContinuousLinearMap)) hd hu (c ⊗ₜ[ℂ] x)
    have hext : ∀ {p q : HilbTensor ℂ X.H →L[ℂ] X.H},
        (∀ (c : ℂ) (x : X.H), p (pureTensor c x) = q (pureTensor c x)) → p = q := by
      intro p q hpq; ext w
      refine hind w (isClosed_eq p.continuous q.continuous) fun t => ?_
      refine TensorProduct.induction_on t (by simp only [map_zero]) hpq fun t₁ t₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have h : (hilbLeftUnitor (H₁ := X.H)).comp
        (hilbTensorMap (ContinuousLinearMap.id ℂ ℂ)
          (X.ρ s).toLinearIsometry.toContinuousLinearMap) =
        (X.ρ s).toLinearIsometry.toContinuousLinearMap.comp hilbLeftUnitor := hext fun c x => by
      change hilbLeftUnitor (hilbTensorMap (ContinuousLinearMap.id ℂ ℂ)
        (X.ρ s).toLinearIsometry.toContinuousLinearMap (pureTensor c x)) =
        X.ρ s (hilbLeftUnitor (pureTensor c x))
      rw [hmap, hl, hl, map_smul]
    exact DFunLike.congr_fun h v

/-- Right unitor morphism in `Rep(G)`. -/
noncomputable def RepHom.rightUnitor (X : UnitaryRep G) :
    RepHom G (tensorRep G X (trivialRep G)) X where
  toCLM := hilbRightUnitor
  equivariant := fun s v => by
    have hind : ∀ {p : HilbTensor X.H ℂ → Prop} (z : HilbTensor X.H ℂ),
        IsClosed {a : HilbTensor X.H ℂ | p a} →
        (∀ t : X.H ⊗[ℂ] ℂ, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hd : DenseRange (toHilbTensorL (H₁ := X.H) (H₂ := ℂ)) :=
      UniformSpace.Completion.denseRange_coe
    have hu : IsUniformInducing (toHilbTensorL (H₁ := X.H) (H₂ := ℂ)) :=
      toHilbTensorₗᵢ.isometry.isUniformInducing
    have hr : ∀ (x : X.H) (c : ℂ), hilbRightUnitor (pureTensor x c) = c • x := fun x c => by
      simpa [hilbRightUnitor, pureTensor] using
        ContinuousLinearMap.extend_eq
          (TensorProduct.ridIsometry ℂ X.H).toLinearIsometry.toContinuousLinearMap hd hu (x ⊗ₜ[ℂ] c)
    have hmap : ∀ (x : X.H) (c : ℂ),
        hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
          (ContinuousLinearMap.id ℂ ℂ) (pureTensor x c) =
          pureTensor (X.ρ s x) c := fun x c => by
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp (TensorProduct.mapL (X.ρ s).toLinearIsometry.toContinuousLinearMap
            (ContinuousLinearMap.id ℂ ℂ))) hd hu (x ⊗ₜ[ℂ] c)
    have hext : ∀ {p q : HilbTensor X.H ℂ →L[ℂ] X.H},
        (∀ (x : X.H) (c : ℂ), p (pureTensor x c) = q (pureTensor x c)) → p = q := by
      intro p q hpq; ext w
      refine hind w (isClosed_eq p.continuous q.continuous) fun t => ?_
      refine TensorProduct.induction_on t (by simp only [map_zero]) hpq fun t₁ t₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have h : (hilbRightUnitor (H₁ := X.H)).comp
        (hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
          (ContinuousLinearMap.id ℂ ℂ)) =
        (X.ρ s).toLinearIsometry.toContinuousLinearMap.comp hilbRightUnitor := hext fun x c => by
      change hilbRightUnitor (hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
        (ContinuousLinearMap.id ℂ ℂ) (pureTensor x c)) =
        X.ρ s (hilbRightUnitor (pureTensor x c))
      rw [hmap, hr, hr, map_smul]
    exact DFunLike.congr_fun h v

/-- Braiding morphism in `Rep(G)`. -/
noncomputable def RepHom.braid (X Y : UnitaryRep G) :
    RepHom G (tensorRep G X Y) (tensorRep G Y X) where
  toCLM := hilbBraid
  equivariant := fun s v => by
    have hind : ∀ {p : HilbTensor X.H Y.H → Prop} (z : HilbTensor X.H Y.H),
        IsClosed {a : HilbTensor X.H Y.H | p a} →
        (∀ t : X.H ⊗[ℂ] Y.H, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hdXY : DenseRange (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
      UniformSpace.Completion.denseRange_coe
    have huXY : IsUniformInducing (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
      toHilbTensorₗᵢ.isometry.isUniformInducing
    have hdYX : DenseRange (toHilbTensorL (H₁ := Y.H) (H₂ := X.H)) :=
      UniformSpace.Completion.denseRange_coe
    have huYX : IsUniformInducing (toHilbTensorL (H₁ := Y.H) (H₂ := X.H)) :=
      toHilbTensorₗᵢ.isometry.isUniformInducing
    have hb : ∀ (x : X.H) (y : Y.H), hilbBraid (pureTensor x y) = pureTensor y x := fun x y => by
      simpa [hilbBraid, pureTensor] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp (TensorProduct.commIsometry ℂ X.H Y.H).toLinearIsometry.toContinuousLinearMap)
          hdXY huXY (x ⊗ₜ[ℂ] y)
    have hmapXY : ∀ (x : X.H) (y : Y.H),
        hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
          (Y.ρ s).toLinearIsometry.toContinuousLinearMap (pureTensor x y) =
          pureTensor (X.ρ s x) (Y.ρ s y) := fun x y => by
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp (TensorProduct.mapL (X.ρ s).toLinearIsometry.toContinuousLinearMap
            (Y.ρ s).toLinearIsometry.toContinuousLinearMap)) hdXY huXY (x ⊗ₜ[ℂ] y)
    have hmapYX : ∀ (y : Y.H) (x : X.H),
        hilbTensorMap (Y.ρ s).toLinearIsometry.toContinuousLinearMap
          (X.ρ s).toLinearIsometry.toContinuousLinearMap (pureTensor y x) =
          pureTensor (Y.ρ s y) (X.ρ s x) := fun y x => by
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp (TensorProduct.mapL (Y.ρ s).toLinearIsometry.toContinuousLinearMap
            (X.ρ s).toLinearIsometry.toContinuousLinearMap)) hdYX huYX (y ⊗ₜ[ℂ] x)
    have hext : ∀ {p q : HilbTensor X.H Y.H →L[ℂ] HilbTensor Y.H X.H},
        (∀ (x : X.H) (y : Y.H), p (pureTensor x y) = q (pureTensor x y)) → p = q := by
      intro p q hpq; ext w
      refine hind w (isClosed_eq p.continuous q.continuous) fun t => ?_
      refine TensorProduct.induction_on t (by simp only [map_zero]) hpq fun t₁ t₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have h : (hilbBraid (H₁ := X.H) (H₂ := Y.H)).comp
        (hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
          (Y.ρ s).toLinearIsometry.toContinuousLinearMap) =
        (hilbTensorMap (Y.ρ s).toLinearIsometry.toContinuousLinearMap
          (X.ρ s).toLinearIsometry.toContinuousLinearMap).comp hilbBraid := hext fun x y => by
      change hilbBraid (hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
          (Y.ρ s).toLinearIsometry.toContinuousLinearMap (pureTensor x y)) =
        hilbTensorMap (Y.ρ s).toLinearIsometry.toContinuousLinearMap
          (X.ρ s).toLinearIsometry.toContinuousLinearMap (hilbBraid (pureTensor x y))
      rw [hmapXY, hb, hb, hmapYX]
    exact DFunLike.congr_fun h v

/-- Associator morphism in `Rep(G)`. -/
noncomputable def RepHom.assoc (X Y Z : UnitaryRep G) :
    RepHom G (tensorRep G (tensorRep G X Y) Z) (tensorRep G X (tensorRep G Y Z)) where
  toCLM := hilbAssoc
  equivariant := fun s v => by
    have hind : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        {p : HilbTensor A B → Prop} (z : HilbTensor A B),
        IsClosed {a : HilbTensor A B | p a} →
        (∀ t : A ⊗[ℂ] B, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hext_pure : ∀ {A B F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor A B →L[ℂ] F},
        (∀ (x : A) (y : B), p (pureTensor x y) = q (pureTensor x y)) → p = q := by
      intro A B F _ _ _ _ _ _ p q h; ext w
      refine hind w (isClosed_eq p.continuous q.continuous) fun u => ?_
      refine TensorProduct.induction_on u (by simp only [map_zero]) h fun u₁ u₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have hmap : ∀ {A B A' B' : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
        [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
        (p : A →L[ℂ] A') (q : B →L[ℂ] B') (x : A) (y : B),
        hilbTensorMap p q (pureTensor x y) = pureTensor (p x) (q y) := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL p q)) hd hu
          (x ⊗ₜ[ℂ] y)
    have hdenseL : DenseRange (embTripleL (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).toContinuousLinearMap := by
      rw [denseRange_iff_closure_range]
      set R₀ : Submodule ℂ (HilbTensor (HilbTensor X.H Y.H) Z.H) :=
        LinearMap.range (embTripleL (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).toLinearMap
      have hS_eq : (R₀.topologicalClosure : Set (HilbTensor (HilbTensor X.H Y.H) Z.H)) =
          closure (Set.range (embTripleL (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).toContinuousLinearMap) := rfl
      rw [← hS_eq]; ext w; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
      refine hind w R₀.isClosed_topologicalClosure fun u => ?_
      refine TensorProduct.induction_on u (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
        (fun a z => ?_) (fun u₁ u₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
      change pureTensor a z ∈ R₀.topologicalClosure
      refine hind a (R₀.isClosed_topologicalClosure.preimage (pureTensorL.flip z).continuous) fun t => ?_
      refine TensorProduct.induction_on t
        (by change pureTensor (toHilbTensorL (0 : X.H ⊗[ℂ] Y.H)) z ∈ R₀.topologicalClosure
            rw [map_zero, pureTensor, TensorProduct.zero_tmul, map_zero]
            exact R₀.topologicalClosure.zero_mem)
        (fun x y => subset_closure ⟨(x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z, rfl⟩)
        (fun t₁ t₂ h₁ h₂ => by
          change pureTensor (toHilbTensorL (t₁ + t₂)) z ∈ R₀.topologicalClosure
          rw [map_add, pureTensor, TensorProduct.add_tmul, map_add]
          exact R₀.topologicalClosure.add_mem h₁ h₂)
    have huiL : IsUniformInducing (embTripleL (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).toContinuousLinearMap :=
      embTripleL.isometry.isUniformInducing
    have hassoc : ∀ (x : X.H) (y : Y.H) (z : Z.H),
        hilbAssoc (pureTensor (pureTensor x y) z) = pureTensor x (pureTensor y z) := fun x y z => by
      have h := ContinuousLinearMap.extend_eq
        ((embTripleR (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).toContinuousLinearMap.comp
          (TensorProduct.assocIsometry ℂ X.H Y.H Z.H).toLinearIsometry.toContinuousLinearMap)
        hdenseL huiL ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
      change hilbAssoc (embTripleL ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) = embTripleR (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))
      simpa [hilbAssoc] using h
    have heq : (hilbAssoc (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).comp
        (hilbTensorMap (hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
          (Y.ρ s).toLinearIsometry.toContinuousLinearMap)
          (Z.ρ s).toLinearIsometry.toContinuousLinearMap) =
        (hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
          (hilbTensorMap (Y.ρ s).toLinearIsometry.toContinuousLinearMap
            (Z.ρ s).toLinearIsometry.toContinuousLinearMap)).comp hilbAssoc := by
      refine hext_pure fun u z => ?_
      exact DFunLike.congr_fun (hext_pure (p := ((hilbAssoc (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).comp
          (hilbTensorMap (hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
            (Y.ρ s).toLinearIsometry.toContinuousLinearMap)
            (Z.ρ s).toLinearIsometry.toContinuousLinearMap)).comp (pureTensorL.flip z))
        (q := ((hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
          (hilbTensorMap (Y.ρ s).toLinearIsometry.toContinuousLinearMap
            (Z.ρ s).toLinearIsometry.toContinuousLinearMap)).comp hilbAssoc).comp (pureTensorL.flip z))
        fun x y => by
          change hilbAssoc (hilbTensorMap (hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
            (Y.ρ s).toLinearIsometry.toContinuousLinearMap)
            (Z.ρ s).toLinearIsometry.toContinuousLinearMap (pureTensor (pureTensor x y) z)) =
            hilbTensorMap (X.ρ s).toLinearIsometry.toContinuousLinearMap
              (hilbTensorMap (Y.ρ s).toLinearIsometry.toContinuousLinearMap
                (Z.ρ s).toLinearIsometry.toContinuousLinearMap)
              (hilbAssoc (pureTensor (pureTensor x y) z))
          rw [hmap, hmap, hassoc, hassoc, hmap, hmap]) u
    exact DFunLike.congr_fun heq v

/-- The `†`-category `Rep(G)` of strongly continuous unitary representations of `G`. -/
noncomputable def RepDaggerCat : DaggerCat where
  Obj := UnitaryRep G
  Hom := RepHom G
  id := fun X => ⟨ContinuousLinearMap.id ℂ X.H, fun _ _ => rfl⟩
  comp := fun g f => ⟨g.toCLM.comp f.toCLM, fun s v => by
    simp only [ContinuousLinearMap.comp_apply, f.equivariant, g.equivariant]⟩
  id_comp := fun {X Y} f => by
    have hext : ∀ {a b : RepHom G X Y}, a.toCLM = b.toCLM → a = b := by
      intro a b h; cases a; cases b; cases h; rfl
    exact hext (ContinuousLinearMap.id_comp f.toCLM)
  comp_id := fun {X Y} f => by
    have hext : ∀ {a b : RepHom G X Y}, a.toCLM = b.toCLM → a = b := by
      intro a b h; cases a; cases b; cases h; rfl
    exact hext (ContinuousLinearMap.comp_id f.toCLM)
  comp_assoc := fun {W X Y Z} h g f => by
    have hext : ∀ {a b : RepHom G W Z}, a.toCLM = b.toCLM → a = b := by
      intro a b e; cases a; cases b; cases e; rfl
    exact hext (ContinuousLinearMap.comp_assoc h.toCLM g.toCLM f.toCLM)
  dagger := fun f => RepHom.adjoint G f
  dagger_id := fun X => by
    have hext : ∀ {a b : RepHom G X X}, a.toCLM = b.toCLM → a = b := by
      intro a b e; cases a; cases b; cases e; rfl
    exact hext ContinuousLinearMap.adjoint_id
  dagger_comp := fun {X Y Z} g f => by
    have hext : ∀ {a b : RepHom G Z X}, a.toCLM = b.toCLM → a = b := by
      intro a b e; cases a; cases b; cases e; rfl
    exact hext (ContinuousLinearMap.adjoint_comp g.toCLM f.toCLM)
  dagger_dagger := fun {X Y} f => by
    have hext : ∀ {a b : RepHom G X Y}, a.toCLM = b.toCLM → a = b := by
      intro a b e; cases a; cases b; cases e; rfl
    exact hext (ContinuousLinearMap.adjoint_adjoint f.toCLM)

/-- Tensor product and unitor `†`-structure on `Rep(G)`. -/
noncomputable def RepTensorDaggerCat [IsTopologicalGroup G] : TensorDaggerCat where
  toDaggerCat := RepDaggerCat G
  tensorObj := tensorRep G
  tensorHom := fun {X₁ X₂ Y₁ Y₂ : UnitaryRep G} (f : RepHom G X₁ Y₁) (g : RepHom G X₂ Y₂) =>
    RepHom.tensor G f g
  tensorHom_id := fun (X Y : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {f g : RepHom G A B}, f.toCLM = g.toCLM → f = g := by
      intro A B f g h; cases f; cases g; cases h; rfl
    refine repHom_ext ?_
    have hind : ∀ {p : HilbTensor X.H Y.H → Prop} (z : HilbTensor X.H Y.H),
        IsClosed {a : HilbTensor X.H Y.H | p a} →
        (∀ t : X.H ⊗[ℂ] Y.H, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hd : DenseRange (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
      UniformSpace.Completion.denseRange_coe
    have hu : IsUniformInducing (toHilbTensorL (H₁ := X.H) (H₂ := Y.H)) :=
      toHilbTensorₗᵢ.isometry.isUniformInducing
    change hilbTensorMap (ContinuousLinearMap.id ℂ X.H) (ContinuousLinearMap.id ℂ Y.H) =
      ContinuousLinearMap.id ℂ (HilbTensor X.H Y.H)
    ext z
    refine hind (p := fun a =>
      hilbTensorMap (ContinuousLinearMap.id ℂ X.H) (ContinuousLinearMap.id ℂ Y.H) a = a) z
      (isClosed_eq
        (hilbTensorMap (ContinuousLinearMap.id ℂ X.H) (ContinuousLinearMap.id ℂ Y.H)).continuous
        continuous_id) fun u => ?_
    refine TensorProduct.induction_on u (by simp only [map_zero]) (fun x y => ?_)
      (fun u₁ u₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
    simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
      ContinuousLinearMap.extend_eq (toHilbTensorL.comp
        (TensorProduct.mapL (ContinuousLinearMap.id ℂ X.H) (ContinuousLinearMap.id ℂ Y.H)))
        hd hu (x ⊗ₜ[ℂ] y)
  tensorHom_comp := fun {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : UnitaryRep G}
      (g₁ : RepHom G Y₁ Z₁) (g₂ : RepHom G Y₂ Z₂)
      (f₁ : RepHom G X₁ Y₁) (f₂ : RepHom G X₂ Y₂) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {f g : RepHom G A B}, f.toCLM = g.toCLM → f = g := by
      intro A B f g h; cases f; cases g; cases h; rfl
    refine repHom_ext ?_
    have hind : ∀ {p : HilbTensor X₁.H X₂.H → Prop} (z : HilbTensor X₁.H X₂.H),
        IsClosed {a : HilbTensor X₁.H X₂.H | p a} →
        (∀ t : X₁.H ⊗[ℂ] X₂.H, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hmap : ∀ {A B A' B' : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
        [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
        (p : A →L[ℂ] A') (q : B →L[ℂ] B') (x : A) (y : B),
        hilbTensorMap p q (pureTensor x y) = pureTensor (p x) (q y) := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL p q)) hd hu
          (x ⊗ₜ[ℂ] y)
    change hilbTensorMap (g₁.toCLM.comp f₁.toCLM) (g₂.toCLM.comp f₂.toCLM) =
      (hilbTensorMap g₁.toCLM g₂.toCLM).comp (hilbTensorMap f₁.toCLM f₂.toCLM)
    ext z
    refine hind z (isClosed_eq
      (hilbTensorMap (g₁.toCLM.comp f₁.toCLM) (g₂.toCLM.comp f₂.toCLM)).continuous
      ((hilbTensorMap g₁.toCLM g₂.toCLM).comp (hilbTensorMap f₁.toCLM f₂.toCLM)).continuous)
      fun u => ?_
    refine TensorProduct.induction_on u (by simp only [map_zero]) (fun x y => ?_)
      (fun u₁ u₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
    change hilbTensorMap (g₁.toCLM.comp f₁.toCLM) (g₂.toCLM.comp f₂.toCLM) (pureTensor x y) =
      hilbTensorMap g₁.toCLM g₂.toCLM (hilbTensorMap f₁.toCLM f₂.toCLM (pureTensor x y))
    simp only [hmap, ContinuousLinearMap.comp_apply]
  dagger_tensorHom := fun {X₁ X₂ Y₁ Y₂ : UnitaryRep G}
      (f : RepHom G X₁ Y₁) (g : RepHom G X₂ Y₂) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    have hind : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        {p : HilbTensor A B → Prop} (z : HilbTensor A B),
        IsClosed {a : HilbTensor A B | p a} →
        (∀ t : A ⊗[ℂ] B, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hext : ∀ {A B F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor A B →L[ℂ] F},
        (∀ (x : A) (y : B), p (pureTensor x y) = q (pureTensor x y)) → p = q := by
      intro A B F _ _ _ _ _ _ p q h; ext z
      refine hind z (isClosed_eq p.continuous q.continuous) fun u => ?_
      refine TensorProduct.induction_on u (by simp only [map_zero]) h fun u₁ u₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have hmap : ∀ {A B A' B' : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
        [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
        (p : A →L[ℂ] A') (q : B →L[ℂ] B') (x : A) (y : B),
        hilbTensorMap p q (pureTensor x y) = pureTensor (p x) (q y) := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL p q)) hd hu
          (x ⊗ₜ[ℂ] y)
    have hinner : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] (x₁ x₂ : A) (y₁ y₂ : B),
        inner ℂ (pureTensor x₁ y₁) (pureTensor x₂ y₂) = inner ℂ x₁ x₂ * inner ℂ y₁ y₂ :=
      fun x₁ x₂ y₁ y₂ => by
        rw [pureTensor, pureTensor]
        exact (UniformSpace.Completion.inner_coe (x₁ ⊗ₜ[ℂ] y₁) (x₂ ⊗ₜ[ℂ] y₂)).trans
          (by rw [TensorProduct.inner_tmul])
    change (hilbTensorMap f.toCLM g.toCLM).adjoint =
      hilbTensorMap f.toCLM.adjoint g.toCLM.adjoint
    refine hext fun x' y' => ext_inner_left ℂ fun u => ?_
    have hlin : (innerSL ℂ (pureTensor x' y')).comp (hilbTensorMap f.toCLM g.toCLM) =
        innerSL ℂ (hilbTensorMap f.toCLM.adjoint g.toCLM.adjoint (pureTensor x' y')) :=
      hext fun x y => by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          hmap, hinner, ContinuousLinearMap.adjoint_inner_left]
    have h := congrArg (starRingEnd ℂ) (DFunLike.congr_fun hlin u)
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_conj_symm,
      ContinuousLinearMap.adjoint_inner_right] using h
  unit := trivialRep G
  leftUnitor := RepHom.leftUnitor G
  leftUnitor_unitary_left := fun (X : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    let u := hilbLeftUnitorEquiv (H₁ := X.H)
    have h1 : hilbLeftUnitor (H₁ := X.H) = u.toLinearIsometry.toContinuousLinearMap := by ext x; rfl
    have hadj : u.toLinearIsometry.toContinuousLinearMap.adjoint =
        u.symm.toLinearIsometry.toContinuousLinearMap := by
      ext b; refine ext_inner_left ℂ fun a => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ (u a) b = inner ℂ a (u.symm b)
      rw [← u.inner_map_map a (u.symm b), u.apply_symm_apply]
    change (hilbLeftUnitor (H₁ := X.H)).adjoint.comp (hilbLeftUnitor (H₁ := X.H)) =
      ContinuousLinearMap.id ℂ (HilbTensor ℂ X.H)
    rw [h1, hadj]; ext x; exact u.symm_apply_apply x
  leftUnitor_unitary_right := fun (X : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    let u := hilbLeftUnitorEquiv (H₁ := X.H)
    have h1 : hilbLeftUnitor (H₁ := X.H) = u.toLinearIsometry.toContinuousLinearMap := by ext x; rfl
    have hadj : u.toLinearIsometry.toContinuousLinearMap.adjoint =
        u.symm.toLinearIsometry.toContinuousLinearMap := by
      ext b; refine ext_inner_left ℂ fun a => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ (u a) b = inner ℂ a (u.symm b)
      rw [← u.inner_map_map a (u.symm b), u.apply_symm_apply]
    change (hilbLeftUnitor (H₁ := X.H)).comp (hilbLeftUnitor (H₁ := X.H)).adjoint =
      ContinuousLinearMap.id ℂ X.H
    rw [h1, hadj]; ext x; exact u.apply_symm_apply x
  leftUnitor_natural := fun {X Y : UnitaryRep G} (f : RepHom G X Y) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    have hind : ∀ {p : HilbTensor ℂ X.H → Prop} (z : HilbTensor ℂ X.H),
        IsClosed {a : HilbTensor ℂ X.H | p a} →
        (∀ t : ℂ ⊗[ℂ] X.H, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hl : ∀ {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
        (c : ℂ) (x : A), hilbLeftUnitor (pureTensor c x) = c • x := by
      intro A _ _ _ c x
      have hd : DenseRange (toHilbTensorL (H₁ := ℂ) (H₂ := A)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := ℂ) (H₂ := A)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbLeftUnitor, pureTensor] using
        ContinuousLinearMap.extend_eq
          (TensorProduct.lidIsometry ℂ A).toLinearIsometry.toContinuousLinearMap hd hu (c ⊗ₜ[ℂ] x)
    have hmap : ∀ (c : ℂ) (x : X.H),
        hilbTensorMap (ContinuousLinearMap.id ℂ ℂ) f.toCLM (pureTensor c x) =
          pureTensor c (f.toCLM x) := fun c x => by
      have hd : DenseRange (toHilbTensorL (H₁ := ℂ) (H₂ := X.H)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := ℂ) (H₂ := X.H)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp (TensorProduct.mapL (ContinuousLinearMap.id ℂ ℂ) f.toCLM))
          hd hu (c ⊗ₜ[ℂ] x)
    change (hilbLeftUnitor (H₁ := Y.H)).comp
        (hilbTensorMap (ContinuousLinearMap.id ℂ ℂ) f.toCLM) =
      f.toCLM.comp (hilbLeftUnitor (H₁ := X.H))
    ext z
    refine hind z (isClosed_eq
      ((hilbLeftUnitor (H₁ := Y.H)).comp (hilbTensorMap (ContinuousLinearMap.id ℂ ℂ) f.toCLM)).continuous
      (f.toCLM.comp (hilbLeftUnitor (H₁ := X.H))).continuous) fun u => ?_
    refine TensorProduct.induction_on u (by simp only [map_zero]) (fun c x => by
      change hilbLeftUnitor (hilbTensorMap (ContinuousLinearMap.id ℂ ℂ) f.toCLM (pureTensor c x)) =
        f.toCLM (hilbLeftUnitor (pureTensor c x))
      rw [hmap, hl, hl, map_smul]) (fun u₁ u₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
  rightUnitor := RepHom.rightUnitor G
  rightUnitor_unitary_left := fun (X : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    let u := hilbRightUnitorEquiv (H₁ := X.H)
    have h1 : hilbRightUnitor (H₁ := X.H) = u.toLinearIsometry.toContinuousLinearMap := by ext x; rfl
    have hadj : u.toLinearIsometry.toContinuousLinearMap.adjoint =
        u.symm.toLinearIsometry.toContinuousLinearMap := by
      ext b; refine ext_inner_left ℂ fun a => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ (u a) b = inner ℂ a (u.symm b)
      rw [← u.inner_map_map a (u.symm b), u.apply_symm_apply]
    change (hilbRightUnitor (H₁ := X.H)).adjoint.comp (hilbRightUnitor (H₁ := X.H)) =
      ContinuousLinearMap.id ℂ (HilbTensor X.H ℂ)
    rw [h1, hadj]; ext x; exact u.symm_apply_apply x
  rightUnitor_unitary_right := fun (X : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    let u := hilbRightUnitorEquiv (H₁ := X.H)
    have h1 : hilbRightUnitor (H₁ := X.H) = u.toLinearIsometry.toContinuousLinearMap := by ext x; rfl
    have hadj : u.toLinearIsometry.toContinuousLinearMap.adjoint =
        u.symm.toLinearIsometry.toContinuousLinearMap := by
      ext b; refine ext_inner_left ℂ fun a => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ (u a) b = inner ℂ a (u.symm b)
      rw [← u.inner_map_map a (u.symm b), u.apply_symm_apply]
    change (hilbRightUnitor (H₁ := X.H)).comp (hilbRightUnitor (H₁ := X.H)).adjoint =
      ContinuousLinearMap.id ℂ X.H
    rw [h1, hadj]; ext x; exact u.apply_symm_apply x
  rightUnitor_natural := fun {X Y : UnitaryRep G} (f : RepHom G X Y) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    have hind : ∀ {p : HilbTensor X.H ℂ → Prop} (z : HilbTensor X.H ℂ),
        IsClosed {a : HilbTensor X.H ℂ | p a} →
        (∀ t : X.H ⊗[ℂ] ℂ, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hr : ∀ {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
        (x : A) (c : ℂ), hilbRightUnitor (pureTensor x c) = c • x := by
      intro A _ _ _ x c
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := ℂ)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := ℂ)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbRightUnitor, pureTensor] using
        ContinuousLinearMap.extend_eq
          (TensorProduct.ridIsometry ℂ A).toLinearIsometry.toContinuousLinearMap hd hu (x ⊗ₜ[ℂ] c)
    have hmap : ∀ (x : X.H) (c : ℂ),
        hilbTensorMap f.toCLM (ContinuousLinearMap.id ℂ ℂ) (pureTensor x c) =
          pureTensor (f.toCLM x) c := fun x c => by
      have hd : DenseRange (toHilbTensorL (H₁ := X.H) (H₂ := ℂ)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := X.H) (H₂ := ℂ)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp (TensorProduct.mapL f.toCLM (ContinuousLinearMap.id ℂ ℂ)))
          hd hu (x ⊗ₜ[ℂ] c)
    change (hilbRightUnitor (H₁ := Y.H)).comp
        (hilbTensorMap f.toCLM (ContinuousLinearMap.id ℂ ℂ)) =
      f.toCLM.comp (hilbRightUnitor (H₁ := X.H))
    ext z
    refine hind z (isClosed_eq
      ((hilbRightUnitor (H₁ := Y.H)).comp (hilbTensorMap f.toCLM (ContinuousLinearMap.id ℂ ℂ))).continuous
      (f.toCLM.comp (hilbRightUnitor (H₁ := X.H))).continuous) fun u => ?_
    refine TensorProduct.induction_on u (by simp only [map_zero]) (fun x c => by
      change hilbRightUnitor (hilbTensorMap f.toCLM (ContinuousLinearMap.id ℂ ℂ) (pureTensor x c)) =
        f.toCLM (hilbRightUnitor (pureTensor x c))
      rw [hmap, hr, hr, map_smul]) (fun u₁ u₂ h₁ h₂ => by simp only [map_add, h₁, h₂])

/-- The monoidal `†`-category `Rep(G)` with unitary associator and coherence laws. -/
noncomputable def RepMonoidalDaggerCat [IsTopologicalGroup G] : MonoidalDaggerCat where
  toTensorDaggerCat := RepTensorDaggerCat G
  associator := RepHom.assoc G
  associator_unitary_left := fun (X Y Z : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    let u := hilbAssocEquiv (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)
    have h1 : hilbAssoc (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H) =
        u.toLinearIsometry.toContinuousLinearMap := by ext x; rfl
    have hadj : u.toLinearIsometry.toContinuousLinearMap.adjoint =
        u.symm.toLinearIsometry.toContinuousLinearMap := by
      ext b; refine ext_inner_left ℂ fun a => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ (u a) b = inner ℂ a (u.symm b)
      rw [← u.inner_map_map a (u.symm b), u.apply_symm_apply]
    change (hilbAssoc (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).adjoint.comp
        (hilbAssoc (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)) =
      ContinuousLinearMap.id ℂ (HilbTensor (HilbTensor X.H Y.H) Z.H)
    rw [h1, hadj]; ext x; exact u.symm_apply_apply x
  associator_unitary_right := fun (X Y Z : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    let u := hilbAssocEquiv (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)
    have h1 : hilbAssoc (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H) =
        u.toLinearIsometry.toContinuousLinearMap := by ext x; rfl
    have hadj : u.toLinearIsometry.toContinuousLinearMap.adjoint =
        u.symm.toLinearIsometry.toContinuousLinearMap := by
      ext b; refine ext_inner_left ℂ fun a => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ (u a) b = inner ℂ a (u.symm b)
      rw [← u.inner_map_map a (u.symm b), u.apply_symm_apply]
    change (hilbAssoc (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).comp
        (hilbAssoc (H₁ := X.H) (H₂ := Y.H) (H₃ := Z.H)).adjoint =
      ContinuousLinearMap.id ℂ (HilbTensor X.H (HilbTensor Y.H Z.H))
    rw [h1, hadj]; ext x; exact u.apply_symm_apply x
  associator_natural := fun {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : UnitaryRep G}
      (f : RepHom G X₁ X₂) (g : RepHom G Y₁ Y₂) (h : RepHom G Z₁ Z₂) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b e; cases a; cases b; cases e; rfl
    refine repHom_ext ?_
    have hind : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        {p : HilbTensor A B → Prop} (z : HilbTensor A B),
        IsClosed {a : HilbTensor A B | p a} →
        (∀ t : A ⊗[ℂ] B, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hext_pure : ∀ {A B F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor A B →L[ℂ] F},
        (∀ (x : A) (y : B), p (pureTensor x y) = q (pureTensor x y)) → p = q := by
      intro A B F _ _ _ _ _ _ p q e; ext z
      refine hind z (isClosed_eq p.continuous q.continuous) fun u => ?_
      refine TensorProduct.induction_on u (by simp only [map_zero]) e fun u₁ u₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have hext_tripleL : ∀ {A B C F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
        [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor (HilbTensor A B) C →L[ℂ] F},
        (∀ (x : A) (y : B) (z : C),
          p (pureTensor (pureTensor x y) z) = q (pureTensor (pureTensor x y) z)) → p = q := by
      intro A B C F _ _ _ _ _ _ _ _ p q e
      refine hext_pure fun u z => ?_
      exact DFunLike.congr_fun (hext_pure (p := p.comp (pureTensorL.flip z))
        (q := q.comp (pureTensorL.flip z)) fun x y => e x y z) u
    have hmap_pure : ∀ {A B A' B' : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
        [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
        (p : A →L[ℂ] A') (q : B →L[ℂ] B') (x : A) (y : B),
        hilbTensorMap p q (pureTensor x y) = pureTensor (p x) (q y) := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL p q)) hd hu (x ⊗ₜ[ℂ] y)
    have hassoc_pure : ∀ {A B C : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
        (x : A) (y : B) (z : C),
        hilbAssoc (pureTensor (pureTensor x y) z) = pureTensor x (pureTensor y z) := by
      intro A B C _ _ _ _ _ _ x y z
      have hdenseL : DenseRange (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap := by
        rw [denseRange_iff_closure_range]
        set R₀ : Submodule ℂ (HilbTensor (HilbTensor A B) C) :=
          LinearMap.range (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toLinearMap
        have hS_eq : (R₀.topologicalClosure : Set (HilbTensor (HilbTensor A B) C)) =
            closure (Set.range (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap) := rfl
        rw [← hS_eq]; ext v; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
        refine hind v R₀.isClosed_topologicalClosure fun w => ?_
        refine TensorProduct.induction_on w (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
          (fun u s => ?_) (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
        change pureTensor u s ∈ R₀.topologicalClosure
        refine hind u (R₀.isClosed_topologicalClosure.preimage (pureTensorL.flip s).continuous) fun t => ?_
        refine TensorProduct.induction_on t
          (by change pureTensor (toHilbTensorL (0 : A ⊗[ℂ] B)) s ∈ R₀.topologicalClosure
              rw [map_zero, pureTensor, TensorProduct.zero_tmul, map_zero]
              exact R₀.topologicalClosure.zero_mem)
          (fun a b => subset_closure ⟨(a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] s, rfl⟩)
          (fun t₁ t₂ h₁ h₂ => by
            change pureTensor (toHilbTensorL (t₁ + t₂)) s ∈ R₀.topologicalClosure
            rw [map_add, pureTensor, TensorProduct.add_tmul, map_add]
            exact R₀.topologicalClosure.add_mem h₁ h₂)
      have huiL : IsUniformInducing (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap :=
        embTripleL.isometry.isUniformInducing
      have he := ContinuousLinearMap.extend_eq
        ((embTripleR (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap.comp
          (TensorProduct.assocIsometry ℂ A B C).toLinearIsometry.toContinuousLinearMap)
        hdenseL huiL ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
      change hilbAssoc (embTripleL ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) = embTripleR (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))
      simpa [hilbAssoc] using he
    refine hext_tripleL (A := X₁.H) (B := Y₁.H) (C := Z₁.H)
      (F := HilbTensor X₂.H (HilbTensor Y₂.H Z₂.H)) fun x y z => ?_
    dsimp only [RepDaggerCat, RepTensorDaggerCat, RepHom.assoc, RepHom.tensor, tensorRep,
      instNormedAddCommGroupUnitaryRep, instInnerProductSpaceUnitaryRep, instCompleteSpaceUnitaryRep,
      ContinuousLinearMap.comp_apply]
    simp only [hassoc_pure, hmap_pure]
  pentagon := fun (W X Y Z : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b e; cases a; cases b; cases e; rfl
    refine repHom_ext ?_
    have hind : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        {p : HilbTensor A B → Prop} (z : HilbTensor A B),
        IsClosed {a : HilbTensor A B | p a} →
        (∀ t : A ⊗[ℂ] B, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hext_pure : ∀ {A B F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor A B →L[ℂ] F},
        (∀ (x : A) (y : B), p (pureTensor x y) = q (pureTensor x y)) → p = q := by
      intro A B F _ _ _ _ _ _ p q e; ext z
      refine hind z (isClosed_eq p.continuous q.continuous) fun u => ?_
      refine TensorProduct.induction_on u (by simp only [map_zero]) e fun u₁ u₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have hext_tripleL : ∀ {A B C F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
        [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor (HilbTensor A B) C →L[ℂ] F},
        (∀ (x : A) (y : B) (z : C),
          p (pureTensor (pureTensor x y) z) = q (pureTensor (pureTensor x y) z)) → p = q := by
      intro A B C F _ _ _ _ _ _ _ _ p q e
      refine hext_pure fun u z => ?_
      exact DFunLike.congr_fun (hext_pure (p := p.comp (pureTensorL.flip z))
        (q := q.comp (pureTensorL.flip z)) fun x y => e x y z) u
    have hext_quadLL : ∀ {A B C D F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
        [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor (HilbTensor (HilbTensor A B) C) D →L[ℂ] F},
        (∀ (w : A) (x : B) (y : C) (z : D),
          p (pureTensor (pureTensor (pureTensor w x) y) z) =
            q (pureTensor (pureTensor (pureTensor w x) y) z)) → p = q := by
      intro A B C D F _ _ _ _ _ _ _ _ _ _ p q e
      refine hext_pure fun u z => ?_
      exact DFunLike.congr_fun (hext_tripleL (p := p.comp (pureTensorL.flip z))
        (q := q.comp (pureTensorL.flip z)) fun w x y => e w x y z) u
    have hmap_pure : ∀ {A B A' B' : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
        [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
        (p : A →L[ℂ] A') (q : B →L[ℂ] B') (x : A) (y : B),
        hilbTensorMap p q (pureTensor x y) = pureTensor (p x) (q y) := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL p q)) hd hu (x ⊗ₜ[ℂ] y)
    have hassoc_pure : ∀ {A B C : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
        (x : A) (y : B) (z : C),
        hilbAssoc (pureTensor (pureTensor x y) z) = pureTensor x (pureTensor y z) := by
      intro A B C _ _ _ _ _ _ x y z
      have hdenseL : DenseRange (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap := by
        rw [denseRange_iff_closure_range]
        set R₀ : Submodule ℂ (HilbTensor (HilbTensor A B) C) :=
          LinearMap.range (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toLinearMap
        have hS_eq : (R₀.topologicalClosure : Set (HilbTensor (HilbTensor A B) C)) =
            closure (Set.range (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap) := rfl
        rw [← hS_eq]; ext v; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
        refine hind v R₀.isClosed_topologicalClosure fun w => ?_
        refine TensorProduct.induction_on w (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
          (fun u s => ?_) (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
        change pureTensor u s ∈ R₀.topologicalClosure
        refine hind u (R₀.isClosed_topologicalClosure.preimage (pureTensorL.flip s).continuous) fun t => ?_
        refine TensorProduct.induction_on t
          (by change pureTensor (toHilbTensorL (0 : A ⊗[ℂ] B)) s ∈ R₀.topologicalClosure
              rw [map_zero, pureTensor, TensorProduct.zero_tmul, map_zero]
              exact R₀.topologicalClosure.zero_mem)
          (fun a b => subset_closure ⟨(a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] s, rfl⟩)
          (fun t₁ t₂ h₁ h₂ => by
            change pureTensor (toHilbTensorL (t₁ + t₂)) s ∈ R₀.topologicalClosure
            rw [map_add, pureTensor, TensorProduct.add_tmul, map_add]
            exact R₀.topologicalClosure.add_mem h₁ h₂)
      have huiL : IsUniformInducing (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap :=
        embTripleL.isometry.isUniformInducing
      have he := ContinuousLinearMap.extend_eq
        ((embTripleR (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap.comp
          (TensorProduct.assocIsometry ℂ A B C).toLinearIsometry.toContinuousLinearMap)
        hdenseL huiL ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
      change hilbAssoc (embTripleL ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) = embTripleR (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))
      simpa [hilbAssoc] using he
    refine hext_quadLL (A := W.H) (B := X.H) (C := Y.H) (D := Z.H)
      (F := HilbTensor W.H (HilbTensor X.H (HilbTensor Y.H Z.H))) fun w x y z => ?_
    dsimp only [RepDaggerCat, RepTensorDaggerCat, RepHom.assoc, RepHom.tensor, tensorRep,
      instNormedAddCommGroupUnitaryRep, instInnerProductSpaceUnitaryRep, instCompleteSpaceUnitaryRep,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    simp only [hassoc_pure, hmap_pure, ContinuousLinearMap.id_apply]
  triangle := fun (X Y : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b e; cases a; cases b; cases e; rfl
    refine repHom_ext ?_
    have hind : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        {p : HilbTensor A B → Prop} (z : HilbTensor A B),
        IsClosed {a : HilbTensor A B | p a} →
        (∀ t : A ⊗[ℂ] B, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hext_pure : ∀ {A B F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor A B →L[ℂ] F},
        (∀ (x : A) (y : B), p (pureTensor x y) = q (pureTensor x y)) → p = q := by
      intro A B F _ _ _ _ _ _ p q e; ext z
      refine hind z (isClosed_eq p.continuous q.continuous) fun u => ?_
      refine TensorProduct.induction_on u (by simp only [map_zero]) e fun u₁ u₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have hext_tripleL : ∀ {A B C F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
        [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor (HilbTensor A B) C →L[ℂ] F},
        (∀ (x : A) (y : B) (z : C),
          p (pureTensor (pureTensor x y) z) = q (pureTensor (pureTensor x y) z)) → p = q := by
      intro A B C F _ _ _ _ _ _ _ _ p q e
      refine hext_pure fun u z => ?_
      exact DFunLike.congr_fun (hext_pure (p := p.comp (pureTensorL.flip z))
        (q := q.comp (pureTensorL.flip z)) fun x y => e x y z) u
    have hmap_pure : ∀ {A B A' B' : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
        [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
        (p : A →L[ℂ] A') (q : B →L[ℂ] B') (x : A) (y : B),
        hilbTensorMap p q (pureTensor x y) = pureTensor (p x) (q y) := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL p q)) hd hu (x ⊗ₜ[ℂ] y)
    have hassoc_pure : ∀ (x : X.H) (c : ℂ) (y : Y.H),
        hilbAssoc (pureTensor (pureTensor x c) y) = pureTensor x (pureTensor c y) := by
      intro x c y
      have hdenseL : DenseRange (embTripleL (H₁ := X.H) (H₂ := ℂ) (H₃ := Y.H)).toContinuousLinearMap := by
        rw [denseRange_iff_closure_range]
        set R₀ : Submodule ℂ (HilbTensor (HilbTensor X.H ℂ) Y.H) :=
          LinearMap.range (embTripleL (H₁ := X.H) (H₂ := ℂ) (H₃ := Y.H)).toLinearMap
        have hS_eq : (R₀.topologicalClosure : Set (HilbTensor (HilbTensor X.H ℂ) Y.H)) =
            closure (Set.range (embTripleL (H₁ := X.H) (H₂ := ℂ) (H₃ := Y.H)).toContinuousLinearMap) := rfl
        rw [← hS_eq]; ext v; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
        refine hind v R₀.isClosed_topologicalClosure fun w => ?_
        refine TensorProduct.induction_on w (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
          (fun u s => ?_) (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
        change pureTensor u s ∈ R₀.topologicalClosure
        refine hind u (R₀.isClosed_topologicalClosure.preimage (pureTensorL.flip s).continuous) fun t => ?_
        refine TensorProduct.induction_on t
          (by change pureTensor (toHilbTensorL (0 : X.H ⊗[ℂ] ℂ)) s ∈ R₀.topologicalClosure
              rw [map_zero, pureTensor, TensorProduct.zero_tmul, map_zero]
              exact R₀.topologicalClosure.zero_mem)
          (fun a b => subset_closure ⟨(a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] s, rfl⟩)
          (fun t₁ t₂ h₁ h₂ => by
            change pureTensor (toHilbTensorL (t₁ + t₂)) s ∈ R₀.topologicalClosure
            rw [map_add, pureTensor, TensorProduct.add_tmul, map_add]
            exact R₀.topologicalClosure.add_mem h₁ h₂)
      have huiL : IsUniformInducing (embTripleL (H₁ := X.H) (H₂ := ℂ) (H₃ := Y.H)).toContinuousLinearMap :=
        embTripleL.isometry.isUniformInducing
      have he := ContinuousLinearMap.extend_eq
        ((embTripleR (H₁ := X.H) (H₂ := ℂ) (H₃ := Y.H)).toContinuousLinearMap.comp
          (TensorProduct.assocIsometry ℂ X.H ℂ Y.H).toLinearIsometry.toContinuousLinearMap)
        hdenseL huiL ((x ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] y)
      change hilbAssoc (embTripleL ((x ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] y)) = embTripleR (x ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] y))
      simpa [hilbAssoc] using he
    have hl : ∀ (c : ℂ) (y : Y.H), hilbLeftUnitor (pureTensor c y) = c • y := fun c y => by
      have hd : DenseRange (toHilbTensorL (H₁ := ℂ) (H₂ := Y.H)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := ℂ) (H₂ := Y.H)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbLeftUnitor, pureTensor] using
        ContinuousLinearMap.extend_eq
          (TensorProduct.lidIsometry ℂ Y.H).toLinearIsometry.toContinuousLinearMap hd hu (c ⊗ₜ[ℂ] y)
    have hr : ∀ (x : X.H) (c : ℂ), hilbRightUnitor (pureTensor x c) = c • x := fun x c => by
      have hd : DenseRange (toHilbTensorL (H₁ := X.H) (H₂ := ℂ)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := X.H) (H₂ := ℂ)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbRightUnitor, pureTensor] using
        ContinuousLinearMap.extend_eq
          (TensorProduct.ridIsometry ℂ X.H).toLinearIsometry.toContinuousLinearMap hd hu (x ⊗ₜ[ℂ] c)
    have hsmul_l : ∀ (c : ℂ) (x : X.H) (y : Y.H), pureTensor (c • x) y = c • pureTensor x y :=
      fun c x y => by rw [pureTensor, ← TensorProduct.smul_tmul', map_smul]; rfl
    have hsmul_r : ∀ (c : ℂ) (x : X.H) (y : Y.H), pureTensor x (c • y) = c • pureTensor x y :=
      fun c x y => by rw [pureTensor, TensorProduct.tmul_smul, map_smul]; rfl
    refine hext_tripleL (A := X.H) (B := ℂ) (C := Y.H) (F := HilbTensor X.H Y.H) fun x c y => ?_
    dsimp only [RepDaggerCat, RepTensorDaggerCat, RepHom.assoc, RepHom.tensor, RepHom.leftUnitor,
      RepHom.rightUnitor, tensorRep, trivialRep, instNormedAddCommGroupUnitaryRep,
      instInnerProductSpaceUnitaryRep, instCompleteSpaceUnitaryRep,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    simp only [hassoc_pure, hl, hr, hmap_pure, ContinuousLinearMap.id_apply, hsmul_l, hsmul_r]

/-- The symmetric monoidal `†`-category `Rep(G)` of strongly continuous unitary representations
of a topological group `G`. -/
noncomputable def Rep [IsTopologicalGroup G] : SymMonDaggerCat where
  toMonoidalDaggerCat := RepMonoidalDaggerCat G
  braiding := RepHom.braid G
  braiding_unitary_left := fun (X Y : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    let u := hilbBraidEquiv (H₁ := X.H) (H₂ := Y.H)
    have h1 : hilbBraid (H₁ := X.H) (H₂ := Y.H) = u.toLinearIsometry.toContinuousLinearMap := by
      ext x; rfl
    have hadj : u.toLinearIsometry.toContinuousLinearMap.adjoint =
        u.symm.toLinearIsometry.toContinuousLinearMap := by
      ext b; refine ext_inner_left ℂ fun a => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ (u a) b = inner ℂ a (u.symm b)
      rw [← u.inner_map_map a (u.symm b), u.apply_symm_apply]
    change (hilbBraid (H₁ := X.H) (H₂ := Y.H)).adjoint.comp (hilbBraid (H₁ := X.H) (H₂ := Y.H)) =
      ContinuousLinearMap.id ℂ (HilbTensor X.H Y.H)
    rw [h1, hadj]; ext x; exact u.symm_apply_apply x
  braiding_unitary_right := fun (X Y : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    let u := hilbBraidEquiv (H₁ := X.H) (H₂ := Y.H)
    have h1 : hilbBraid (H₁ := X.H) (H₂ := Y.H) = u.toLinearIsometry.toContinuousLinearMap := by
      ext x; rfl
    have hadj : u.toLinearIsometry.toContinuousLinearMap.adjoint =
        u.symm.toLinearIsometry.toContinuousLinearMap := by
      ext b; refine ext_inner_left ℂ fun a => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ (u a) b = inner ℂ a (u.symm b)
      rw [← u.inner_map_map a (u.symm b), u.apply_symm_apply]
    change (hilbBraid (H₁ := X.H) (H₂ := Y.H)).comp (hilbBraid (H₁ := X.H) (H₂ := Y.H)).adjoint =
      ContinuousLinearMap.id ℂ (HilbTensor Y.H X.H)
    rw [h1, hadj]; ext x; exact u.apply_symm_apply x
  braiding_natural := fun {X₁ X₂ Y₁ Y₂ : UnitaryRep G}
      (f : RepHom G X₁ X₂) (g : RepHom G Y₁ Y₂) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    have hind : ∀ {p : HilbTensor X₁.H Y₁.H → Prop} (z : HilbTensor X₁.H Y₁.H),
        IsClosed {a : HilbTensor X₁.H Y₁.H | p a} →
        (∀ t : X₁.H ⊗[ℂ] Y₁.H, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hbraid : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] (x : A) (y : B),
        hilbBraid (pureTensor x y) = pureTensor y x := by
      intro A B _ _ _ _ x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbBraid, pureTensor] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp
            (TensorProduct.commIsometry ℂ A B).toLinearIsometry.toContinuousLinearMap)
          hd hu (x ⊗ₜ[ℂ] y)
    have hmap : ∀ {A B A' B' : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
        [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
        (p : A →L[ℂ] A') (q : B →L[ℂ] B') (x : A) (y : B),
        hilbTensorMap p q (pureTensor x y) = pureTensor (p x) (q y) := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL p q)) hd hu (x ⊗ₜ[ℂ] y)
    change (hilbBraid (H₁ := X₂.H) (H₂ := Y₂.H)).comp (hilbTensorMap f.toCLM g.toCLM) =
      (hilbTensorMap g.toCLM f.toCLM).comp (hilbBraid (H₁ := X₁.H) (H₂ := Y₁.H))
    ext z
    refine hind z (isClosed_eq
      ((hilbBraid (H₁ := X₂.H) (H₂ := Y₂.H)).comp (hilbTensorMap f.toCLM g.toCLM)).continuous
      ((hilbTensorMap g.toCLM f.toCLM).comp (hilbBraid (H₁ := X₁.H) (H₂ := Y₁.H))).continuous)
      fun u => ?_
    refine TensorProduct.induction_on u (by simp only [map_zero]) (fun x y => ?_)
      (fun u₁ u₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
    change hilbBraid (hilbTensorMap f.toCLM g.toCLM (pureTensor x y)) =
      hilbTensorMap g.toCLM f.toCLM (hilbBraid (pureTensor x y))
    simp only [hbraid, hmap]
  braiding_symm := fun (X Y : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    have hind : ∀ {p : HilbTensor X.H Y.H → Prop} (z : HilbTensor X.H Y.H),
        IsClosed {a : HilbTensor X.H Y.H | p a} →
        (∀ t : X.H ⊗[ℂ] Y.H, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hbraid : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] (x : A) (y : B),
        hilbBraid (pureTensor x y) = pureTensor y x := by
      intro A B _ _ _ _ x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbBraid, pureTensor] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp
            (TensorProduct.commIsometry ℂ A B).toLinearIsometry.toContinuousLinearMap)
          hd hu (x ⊗ₜ[ℂ] y)
    change (hilbBraid (H₁ := Y.H) (H₂ := X.H)).comp (hilbBraid (H₁ := X.H) (H₂ := Y.H)) =
      ContinuousLinearMap.id ℂ (HilbTensor X.H Y.H)
    ext z
    refine hind (p := fun a =>
      ((hilbBraid (H₁ := Y.H) (H₂ := X.H)).comp (hilbBraid (H₁ := X.H) (H₂ := Y.H))) a = a) z
      (isClosed_eq
        ((hilbBraid (H₁ := Y.H) (H₂ := X.H)).comp (hilbBraid (H₁ := X.H) (H₂ := Y.H))).continuous
        continuous_id) fun u => ?_
    refine TensorProduct.induction_on u (by simp only [map_zero]) (fun x y => ?_)
      (fun u₁ u₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
    change hilbBraid (hilbBraid (pureTensor x y)) = pureTensor x y
    simp only [hbraid]
  hexagon := fun (X Y Z : UnitaryRep G) => by
    have repHom_ext : ∀ {A B : UnitaryRep G} {a b : RepHom G A B}, a.toCLM = b.toCLM → a = b := by
      intro A B a b h; cases a; cases b; cases h; rfl
    refine repHom_ext ?_
    have hind : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        {p : HilbTensor A B → Prop} (z : HilbTensor A B),
        IsClosed {a : HilbTensor A B | p a} →
        (∀ t : A ⊗[ℂ] B, p (toHilbTensorL t)) → p z :=
      fun z hp ih => UniformSpace.Completion.induction_on z hp ih
    have hext_pure : ∀ {A B F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor A B →L[ℂ] F},
        (∀ (x : A) (y : B), p (pureTensor x y) = q (pureTensor x y)) → p = q := by
      intro A B F _ _ _ _ _ _ p q e; ext z
      refine hind z (isClosed_eq p.continuous q.continuous) fun u => ?_
      refine TensorProduct.induction_on u (by simp only [map_zero]) e fun u₁ u₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
    have hext_tripleL : ∀ {A B C F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
        [NormedAddCommGroup F] [NormedSpace ℂ F]
        {p q : HilbTensor (HilbTensor A B) C →L[ℂ] F},
        (∀ (x : A) (y : B) (z : C),
          p (pureTensor (pureTensor x y) z) = q (pureTensor (pureTensor x y) z)) → p = q := by
      intro A B C F _ _ _ _ _ _ _ _ p q e
      refine hext_pure fun u z => ?_
      exact DFunLike.congr_fun (hext_pure (p := p.comp (pureTensorL.flip z))
        (q := q.comp (pureTensorL.flip z)) fun x y => e x y z) u
    have hmap_pure : ∀ {A B A' B' : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
        [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
        (p : A →L[ℂ] A') (q : B →L[ℂ] B') (x : A) (y : B),
        hilbTensorMap p q (pureTensor x y) = pureTensor (p x) (q y) := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbTensorMap, pureTensor, TensorProduct.mapL_tmul] using
        ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL p q)) hd hu (x ⊗ₜ[ℂ] y)
    have hbraid_pure : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] (x : A) (y : B),
        hilbBraid (pureTensor x y) = pureTensor y x := by
      intro A B _ _ _ _ x y
      have hd : DenseRange (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        UniformSpace.Completion.denseRange_coe
      have hu : IsUniformInducing (toHilbTensorL (H₁ := A) (H₂ := B)) :=
        toHilbTensorₗᵢ.isometry.isUniformInducing
      simpa [hilbBraid, pureTensor] using
        ContinuousLinearMap.extend_eq
          (toHilbTensorL.comp
            (TensorProduct.commIsometry ℂ A B).toLinearIsometry.toContinuousLinearMap)
          hd hu (x ⊗ₜ[ℂ] y)
    have hassoc_pure : ∀ {A B C : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
        [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
        (x : A) (y : B) (z : C),
        hilbAssoc (pureTensor (pureTensor x y) z) = pureTensor x (pureTensor y z) := by
      intro A B C _ _ _ _ _ _ x y z
      have hdenseL : DenseRange (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap := by
        rw [denseRange_iff_closure_range]
        set R₀ : Submodule ℂ (HilbTensor (HilbTensor A B) C) :=
          LinearMap.range (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toLinearMap
        have hS_eq : (R₀.topologicalClosure : Set (HilbTensor (HilbTensor A B) C)) =
            closure (Set.range (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap) := rfl
        rw [← hS_eq]; ext v; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
        refine hind v R₀.isClosed_topologicalClosure fun w => ?_
        refine TensorProduct.induction_on w (by rw [map_zero]; exact R₀.topologicalClosure.zero_mem)
          (fun u s => ?_) (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂)
        change pureTensor u s ∈ R₀.topologicalClosure
        refine hind u (R₀.isClosed_topologicalClosure.preimage (pureTensorL.flip s).continuous) fun t => ?_
        refine TensorProduct.induction_on t
          (by change pureTensor (toHilbTensorL (0 : A ⊗[ℂ] B)) s ∈ R₀.topologicalClosure
              rw [map_zero, pureTensor, TensorProduct.zero_tmul, map_zero]
              exact R₀.topologicalClosure.zero_mem)
          (fun a b => subset_closure ⟨(a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] s, rfl⟩)
          (fun t₁ t₂ h₁ h₂ => by
            change pureTensor (toHilbTensorL (t₁ + t₂)) s ∈ R₀.topologicalClosure
            rw [map_add, pureTensor, TensorProduct.add_tmul, map_add]
            exact R₀.topologicalClosure.add_mem h₁ h₂)
      have huiL : IsUniformInducing (embTripleL (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap :=
        embTripleL.isometry.isUniformInducing
      have he := ContinuousLinearMap.extend_eq
        ((embTripleR (H₁ := A) (H₂ := B) (H₃ := C)).toContinuousLinearMap.comp
          (TensorProduct.assocIsometry ℂ A B C).toLinearIsometry.toContinuousLinearMap)
        hdenseL huiL ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
      change hilbAssoc (embTripleL ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) = embTripleR (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))
      simpa [hilbAssoc] using he
    refine hext_tripleL (A := X.H) (B := Y.H) (C := Z.H)
      (F := HilbTensor Y.H (HilbTensor Z.H X.H)) fun x y z => ?_
    dsimp only [RepDaggerCat, RepTensorDaggerCat, RepMonoidalDaggerCat, RepHom.assoc, RepHom.braid,
      RepHom.tensor, tensorRep, instNormedAddCommGroupUnitaryRep, instInnerProductSpaceUnitaryRep,
      instCompleteSpaceUnitaryRep, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    simp only [hassoc_pure, hbraid_pure, hmap_pure, ContinuousLinearMap.id_apply]

end RepCategory

/-! ### 4. Main problem statement -/

/-- Does there exist a property `P` of symmetric monoidal `†`-categories (invariant under
symmetric monoidal `†`-equivalence) which characterizes discreteness of any locally compact
Hausdorff topological group `G` via `Rep(G)`? -/
theorem main :
    ∃ P : SymMonDaggerCat → Prop,
      (∀ C D : SymMonDaggerCat, Nonempty (SymMonDaggerEquiv C D) → (P C ↔ P D)) ∧
      (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
         [LocallyCompactSpace G] [T2Space G],
         P (Rep G) ↔ DiscreteTopology G) := by
  sorry

end OMA.S_mo_457815
