import Mathlib

/-!
# Cohomological dimension of functors from fields to vector spaces

Source: https://mathoverflow.net/questions/466134

Let `K` be an algebraically closed field and `d : ℕ`. Denote by `FieldExt K d` the category
of field extensions `K → F` of transcendence degree `d`, where morphisms are finite
`K`-algebra homomorphisms `ψ : F₁ →ₐ[K] F₂`. Consider the abelian category of covariant
functors `FieldExt K d ⥤ ModuleCat.{0} ℚ` and the multiplicative-group functor
`multQFunctor K d` sending `F` to `(Fˣ) ⊗_ℤ ℚ`.

The main statement formalizes the question: does all higher cohomology
`Ext^n(const ℚ, multQFunctor K d)` (`n ≥ 1`) of this functor vanish?
-/

namespace OMA.S_mo_466134

open CategoryTheory TensorProduct

/-- Objects of the category `ℱ_d`: field extensions `F / K` of transcendence degree `d`. -/
structure FieldExt (K : Type) [Field K] (d : ℕ) : Type 1 where
  carrier : Type
  [field : Field carrier]
  [algebra : Algebra K carrier]
  trdeg_eq : Algebra.trdeg K carrier = (d : Cardinal)

instance fieldExtField {K : Type} [Field K] {d : ℕ} (F : FieldExt K d) :
    Field F.carrier := F.field

instance fieldExtAlgebra {K : Type} [Field K] {d : ℕ} (F : FieldExt K d) :
    Algebra K F.carrier := F.algebra

/-- Morphisms in `ℱ_d`: finite `K`-algebra homomorphisms `ψ : F₁ →ₐ[K] F₂`. -/
structure FieldExt.Hom {K : Type} [Field K] {d : ℕ} (F₁ F₂ : FieldExt K d) : Type where
  hom : F₁.carrier →ₐ[K] F₂.carrier
  finite : hom.Finite

instance fieldExtCategory (K : Type) [Field K] (d : ℕ) : Category.{0} (FieldExt K d) where
  Hom := FieldExt.Hom
  id F :=
    { hom := AlgHom.id K F.carrier
      finite := RingHom.Finite.id F.carrier }
  comp ψ φ :=
    { hom := φ.hom.comp ψ.hom
      finite := RingHom.Finite.comp φ.finite ψ.finite }
  id_comp {X Y} f :=
    (fun (a b : FieldExt.Hom X Y) (e : a.hom = b.hom) =>
      match a, b, e with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)
      { hom := f.hom.comp (AlgHom.id K X.carrier)
        finite := RingHom.Finite.comp f.finite (RingHom.Finite.id X.carrier) }
      f
      (AlgHom.comp_id f.hom)
  comp_id {X Y} f :=
    (fun (a b : FieldExt.Hom X Y) (e : a.hom = b.hom) =>
      match a, b, e with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)
      { hom := (AlgHom.id K Y.carrier).comp f.hom
        finite := RingHom.Finite.comp (RingHom.Finite.id Y.carrier) f.finite }
      f
      (AlgHom.id_comp f.hom)
  assoc {W _ _ Z} f g h :=
    (fun (a b : FieldExt.Hom W Z) (e : a.hom = b.hom) =>
      match a, b, e with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)
      { hom := h.hom.comp (g.hom.comp f.hom)
        finite := RingHom.Finite.comp h.finite (RingHom.Finite.comp g.finite f.finite) }
      { hom := (h.hom.comp g.hom).comp f.hom
        finite := RingHom.Finite.comp (RingHom.Finite.comp h.finite g.finite) f.finite }
      (AlgHom.comp_assoc h.hom g.hom f.hom).symm

/-- The covariant functor `F ↦ (Fˣ) ⊗_ℤ ℚ` from `ℱ_d` to `ℚ`-vector spaces. -/
noncomputable def multQFunctor (K : Type) [Field K] (d : ℕ) :
    FieldExt K d ⥤ ModuleCat.{0} ℚ where
  obj F := ModuleCat.of ℚ (ℚ ⊗[ℤ] Additive F.carrierˣ)
  map ψ := ModuleCat.ofHom
    ((MonoidHom.toAdditive (Units.map ψ.hom.toMonoidHom)).toIntLinearMap.baseChange ℚ)
  map_id F :=
    let f := (MonoidHom.toAdditive (Units.map (AlgHom.id K F.carrier).toMonoidHom)).toIntLinearMap
    ModuleCat.hom_ext
      (LinearMap.restrictScalars_injective ℤ
        (TensorProduct.ext' fun q u =>
          (LinearMap.baseChange_tmul (A := ℚ) f q u).trans
            (congrArg (q ⊗ₜ[ℤ] ·) (congrArg Additive.ofMul (Units.ext rfl)))))
  map_comp ψ φ :=
    let f₁ := (MonoidHom.toAdditive (Units.map ψ.hom.toMonoidHom)).toIntLinearMap
    let f₂ := (MonoidHom.toAdditive (Units.map φ.hom.toMonoidHom)).toIntLinearMap
    let f₁₂ := (MonoidHom.toAdditive (Units.map (ψ ≫ φ).hom.toMonoidHom)).toIntLinearMap
    ModuleCat.hom_ext
      (LinearMap.restrictScalars_injective ℤ
        (TensorProduct.ext' fun q u =>
          (LinearMap.baseChange_tmul (A := ℚ) f₁₂ q u).trans
            ((congrArg (q ⊗ₜ[ℤ] ·) (congrArg Additive.ofMul (Units.ext rfl))).trans
              ((LinearMap.baseChange_tmul (A := ℚ) f₂ q (f₁ u)).symm.trans
                (congrArg (f₂.baseChange ℚ)
                  (LinearMap.baseChange_tmul (A := ℚ) f₁ q u).symm)))))

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (d : ℕ) (n : ℕ), 1 ≤ n →
      Subsingleton (@CategoryTheory.Abelian.Ext
        (FieldExt K d ⥤ ModuleCat.{0} ℚ) _ _
        (CategoryTheory.HasExt.standard (FieldExt K d ⥤ ModuleCat.{0} ℚ))
        ((CategoryTheory.Functor.const (FieldExt K d)).obj (ModuleCat.of ℚ ℚ))
        (multQFunctor K d) n) := by
  sorry

end OMA.S_mo_466134
