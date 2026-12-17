import Mathlib

/-!
# Selfinjective algebras with loops (MathOverflow 338135)

Given a selfinjective finite-dimensional algebra A over an algebraically closed field k
with a finitely generated indecomposable uniserial module M satisfying Ext_A^1(M, M) != 0,
must A be derived equivalent to a finite-dimensional k-algebra B whose Gabriel quiver has
a loop (equivalently, admitting a simple module S with Ext_B^1(S, S) != 0)?

By Rickard's Morita theory for derived categories, two finite-dimensional k-algebras A and B
are derived equivalent if and only if their bounded homotopy categories of finitely generated
projective modules K^b(proj A) and K^b(proj B) are equivalent as k-linear triangulated
categories.
-/

namespace OMA.S_mo_338135

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

/-- The property of objects in the homotopy category of left A-modules whose underlying
cochain complex is bounded and consists of finitely generated projective A-modules. -/
def boundedProjProp (A : Type) [Ring A] :
    ObjectProperty (HomotopyCategory (ModuleCat.{0} A) (ComplexShape.up ℤ)) :=
  fun K =>
    (∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → IsZero (K.as.X n)) ∧
    (∀ n : ℤ, Projective (K.as.X n) ∧ Module.Finite A (K.as.X n))

instance (A : Type) [Ring A] : (boundedProjProp A).ContainsZero where
  exists_zero :=
    ⟨(HomotopyCategory.quotient _ _).obj 0, Functor.map_isZero _ (isZero_zero _),
      ⟨⟨0, 0, fun n _ => (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)⟩,
       fun n =>
        let h0 : IsZero (((HomotopyCategory.quotient (ModuleCat.{0} A) (ComplexShape.up ℤ)).obj 0).as.X n) :=
          (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)
        let e : ((HomotopyCategory.quotient (ModuleCat.{0} A) (ComplexShape.up ℤ)).obj 0).as.X n ≅
            ModuleCat.of A PUnit :=
          h0.iso (ModuleCat.isZero_of_subsingleton _)
        ⟨Projective.of_iso h0.isoZero.symm inferInstance,
         Module.Finite.equiv e.symm.toLinearEquiv⟩⟩⟩

instance (A : Type) [Ring A] : (boundedProjProp A).IsStableUnderShift ℤ where
  isStableUnderShiftBy m :=
    { le_shift := fun K hK => by
        obtain ⟨K : CochainComplex (ModuleCat.{0} A) ℤ, rfl⟩ := K.quotient_obj_surjective
        obtain ⟨⟨a, b, hab⟩, hpf⟩ := hK
        rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj]
        refine ⟨⟨a - m, b - m, fun n hn => ?_⟩, fun n => ?_⟩
        · exact IsZero.of_iso (hab (n + m) (by omega))
            (K.shiftFunctorObjXIso m n (n + m) rfl)
        · change Projective (((shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) m).obj K).X n) ∧
            Module.Finite A (((shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) m).obj K).X n)
          have e : ((shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) m).obj K).X n ≅
              K.X (n + m) := K.shiftFunctorObjXIso m n (n + m) rfl
          have : Projective (K.X (n + m)) := (hpf (n + m)).1
          have : Module.Finite A (K.X (n + m)) := (hpf (n + m)).2
          exact ⟨Projective.of_iso e.symm inferInstance, Module.Finite.equiv e.symm.toLinearEquiv⟩ }

instance (A : Type) [Ring A] : (boundedProjProp A).IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    rcases T with ⟨obj₁, obj₂, obj₃, mor₁, mor₂, mor₃⟩
    obtain ⟨K₁ : CochainComplex (ModuleCat.{0} A) ℤ, rfl⟩ := obj₁.quotient_obj_surjective
    obtain ⟨K₂ : CochainComplex (ModuleCat.{0} A) ℤ, rfl⟩ := obj₂.quotient_obj_surjective
    obtain ⟨⟨a₁, b₁, hab₁⟩, hpf₁⟩ := h₁
    obtain ⟨⟨a₂, b₂, hab₂⟩, hpf₂⟩ := h₂
    obtain ⟨f : K₁ ⟶ K₂, hf⟩ := (HomotopyCategory.quotient _ _).map_surjective mor₁
    refine ⟨(HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone f), ?_,
      ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hT
        (HomotopyCategory.mappingCone_triangleh_distinguished f)
        (Iso.refl _) (Iso.refl _) (by
          change mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ (HomotopyCategory.quotient _ _).map f
          rw [Category.comp_id, Category.id_comp, hf]))⟩⟩
    refine ⟨⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂, fun n hn => ?_⟩, fun n => ?_⟩
    · change IsZero ((CochainComplex.mappingCone f).X n)
      rw [CochainComplex.mappingCone.isZero_X_iff]
      refine ⟨hab₁ (n + 1) ?_, hab₂ n ?_⟩ <;> omega
    · change Projective ((CochainComplex.mappingCone f).X n) ∧
        Module.Finite A ((CochainComplex.mappingCone f).X n)
      have : Projective (K₁.X (n + 1)) := (hpf₁ (n + 1)).1
      have : Projective (K₂.X n) := (hpf₂ n).1
      have : Module.Finite A (K₁.X (n + 1)) := (hpf₁ (n + 1)).2
      have : Module.Finite A (K₂.X n) := (hpf₂ n).2
      have e : (CochainComplex.mappingCone f).X n ≅ K₁.X (n + 1) ⊞ K₂.X n :=
        HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl
      refine ⟨Projective.of_iso e.symm inferInstance, ?_⟩
      have eProd : (K₁.X (n + 1) ⊞ K₂.X n : ModuleCat.{0} A) ≃ₗ[A]
          (K₁.X (n + 1) × K₂.X n) :=
        (ModuleCat.biprodIsoProd _ _).toLinearEquiv
      exact Module.Finite.equiv (eProd.symm.trans e.symm.toLinearEquiv)

instance (A : Type) [Ring A] : (boundedProjProp A).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

/-- The bounded homotopy category K^b(proj A) of finitely generated projective A-modules. -/
abbrev BoundedProj (A : Type) [Ring A] := (boundedProjProp A).FullSubcategory

/-- Two finite-dimensional k-algebras A and B are derived equivalent if their bounded
homotopy categories of finitely generated projective modules are equivalent as k-linear
triangulated categories. -/
def DerivedEquivalent (k : Type) [Field k]
    (A : Type) [Ring A] [Algebra k A]
    (B : Type) [Ring B] [Algebra k B] : Prop :=
  ∃ (e : BoundedProj A ≌ BoundedProj B) (_ : e.functor.CommShift ℤ),
    e.functor.IsTriangulated ∧ e.functor.Linear k

/-- A ring A is connected (indecomposable) if it is nontrivial and has no central idempotents
other than 0 and 1. -/
def IsConnected (A : Type) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, e * e = e → (∀ a : A, e * a = a * e) → e = 0 ∨ e = 1

/-- A ring A is (left) selfinjective if the regular left A-module is injective. -/
def IsSelfinjective (A : Type) [Ring A] : Prop :=
  Injective (ModuleCat.of A A)

/-- A module M is indecomposable if it is nontrivial and cannot be written as an internal
direct sum of two nonzero submodules. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ U V : Submodule A M, IsCompl U V → U = ⊥ ∨ V = ⊥

/-- A module M is uniserial if its lattice of submodules is totally ordered. -/
def IsUniserial (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∀ U V : Submodule A M, U ≤ V ∨ V ≤ U

/-- A left A-module M has nontrivial first self-extension group Ext_A^1(M, M) != 0. -/
def HasNontrivialSelfExt (A : Type) [Ring A] (M : ModuleCat.{0} A) : Prop :=
  haveI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives (ModuleCat.{0} A)
  Nontrivial (CategoryTheory.Abelian.Ext.{0} M M 1)

/-- A finite-dimensional algebra B over an algebraically closed field has a loop in its
Gabriel quiver if and only if there is a simple left B-module S with Ext_B^1(S, S) != 0. -/
def HasQuiverLoop (B : Type) [Ring B] : Prop :=
  ∃ (S : Type) (_ : AddCommGroup S) (_ : Module B S),
    IsSimpleModule B S ∧ HasNontrivialSelfExt B (ModuleCat.of B S)

/-- MathOverflow 338135: Given a connected selfinjective finite-dimensional algebra A over
an algebraically closed field k admitting a finitely generated indecomposable uniserial
module M with Ext_A^1(M, M) != 0, must A be derived equivalent to a finite-dimensional
k-algebra B whose Gabriel quiver has a loop? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (A : Type) [Ring A] [Algebra k A] [Module.Finite k A],
      IsConnected A →
      IsSelfinjective A →
      (∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M),
        Module.Finite A M ∧
        IsIndecomposable A M ∧
        IsUniserial A M ∧
        HasNontrivialSelfExt A (ModuleCat.of A M)) →
      ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (_ : Module.Finite k B),
        DerivedEquivalent k A B ∧ HasQuiverLoop B := by
  sorry

end OMA.S_mo_338135
