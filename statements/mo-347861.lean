import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Prod

/-!
# Monoidal predicates and linear implication

Source: https://mathoverflow.net/questions/347861 (Neuromath)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

Use the monoidal refinement systems viewpoint (see Zeilberger's OPLSS
notes, section 3.3, and the work of Mellies and Zeilberger). Take arrow
diagrams with pointwise tensor. The constant diagram is the truth section,
and monic diagrams over an object present its actual subobjects. A proof
over a specified base map is a square. We give the exact closure condition
for this tensor to stay among monomorphisms. Bare monoidal structure does
not supply all the optional connectives.

For vector spaces, including the finite dimensional Hilbert example, use
algebraic tensor, direct sum, dual and linear hom. Prove the span, pairing,
annihilator and tensor-hom rules. No identification of algebraic tensors
with completed Hilbert tensors in infinite dimension is intended.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.ComposableArrows

noncomputable section
namespace OMA.S_mo_347861
universe v u

def Categorical : Prop :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C],
    let F : C ⥤ ComposableArrows C 1 := Functor.const (Fin 2)
    Nonempty F.Monoidal ∧
    (∀ (X Y : C) (φ : F.obj X ⟶ F.obj Y), ∃! f : X ⟶ Y, F.map f = φ) ∧
    (∀ (A B X : C) (s : A ⟶ X) (t : B ⟶ X) [Mono s] [Mono t],
      Subobject.mk s ≤ Subobject.mk t ↔
      ∃! φ : mk₁ s ⟶ mk₁ t, φ.app 1 = 𝟙 X) ∧
    (∀ (A B X Y : C) (s : A ⟶ X) (t : B ⟶ Y),
      (mk₁ s ⊗ mk₁ t).map' 0 1 = s ⊗ₘ t) ∧
    ((∀ P Q : ComposableArrows C 1, Mono (P.map' 0 1) → Mono (Q.map' 0 1) →
        Mono ((P ⊗ Q).map' 0 1)) ↔
      ∀ (A B X Y : C) (s : A ⟶ X) (t : B ⟶ Y),
        Mono s → Mono t → Mono (s ⊗ₘ t))

open scoped TensorProduct
variable {K : Type u} [Field K] {A B : Type u} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B]

def tensorPred (S : Submodule K A) (T : Submodule K B) : Submodule K (A ⊗[K] B) :=
  Submodule.span K {z | ∃ x ∈ S, ∃ y ∈ T, x ⊗ₜ[K] y = z}

def imp (S : Submodule K A) (T : Submodule K B) : Submodule K (A →ₗ[K] B) where
  carrier := {f | ∀ x ∈ S, f x ∈ T}
  zero_mem' := fun _ _ => T.zero_mem
  add_mem' hf hg x hx := T.add_mem (hf x hx) (hg x hx)
  smul_mem' r _ hf x hx := T.smul_mem r (hf x hx)

def LinearRules : Prop :=
  ∀ (K A B D : Type u) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommGroup D] [Module K D]
    (S : Submodule K A) (T : Submodule K B) (U : Submodule K D),
    Function.Injective (TensorProduct.map S.subtype T.subtype) ∧
    (LinearMap.range (TensorProduct.map S.subtype T.subtype) = tensorPred S T) ∧
    (∀ (f : A ⊗[K] B →ₗ[K] D), (tensorPred S T).map f ≤ U ↔
      S.map (TensorProduct.curry f) ≤ imp T U) ∧
    (∀ (f : D →ₗ[K] A) (g : D →ₗ[K] B), U.map (f.prod g) ≤ S.prod T ↔
      U.map f ≤ S ∧ U.map g ≤ T) ∧
    imp S (⊥ : Submodule K K) = S.dualAnnihilator

theorem main : Categorical.{v,u} ∧ LinearRules.{u} := by
  sorry

end OMA.S_mo_347861
