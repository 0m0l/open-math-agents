import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Groupoid
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_117075

/-- A `T`-valued point of `Isom(p₁* E, p₂* E)` over `X × X`: a morphism `pair : T ⟶ X ⨯ X`
together with an isomorphism `pair* (p₁* E) ≅ pair* (p₂* E)` in `T.Modules`. -/
structure IsomPoint {X : Scheme.{0}} (E : X.Modules) (T : Scheme.{0}) where
  pair : T ⟶ X ⨯ X
  iso : (Scheme.Modules.pullback pair).obj ((Scheme.Modules.pullback prod.fst).obj E) ≅
        (Scheme.Modules.pullback pair).obj ((Scheme.Modules.pullback prod.snd).obj E)

/-- The source map `Isom(p₁* E, p₂* E)(T) → X(T)` given by composition with `p₁ : X × X → X`. -/
noncomputable def IsomPoint.src {X : Scheme.{0}} {E : X.Modules} {T : Scheme.{0}}
    (α : IsomPoint E T) : T ⟶ X :=
  α.pair ≫ prod.fst

/-- The target map `Isom(p₁* E, p₂* E)(T) → X(T)` given by composition with `p₂ : X × X → X`. -/
noncomputable def IsomPoint.tgt {X : Scheme.{0}} {E : X.Modules} {T : Scheme.{0}}
    (α : IsomPoint E T) : T ⟶ X :=
  α.pair ≫ prod.snd

/-- The fiber of `(src, tgt) : Isom(p₁* E, p₂* E)(T) → X(T) × X(T)` over `(x₁, x₂)`. -/
def IsomFiber {X : Scheme.{0}} (E : X.Modules) {T : Scheme.{0}} (x₁ x₂ : T ⟶ X) : Type :=
  { α : IsomPoint E T // α.src = x₁ ∧ α.tgt = x₂ }

/-- The free rank-`n` sheaf of `𝒪_X`-modules `𝒪_X^⊕n` on a scheme `X`. -/
noncomputable def freeRank (X : Scheme.{0}) (n : ℕ) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (Fin n)

theorem main :
    (∀ (X : Scheme.{0}) (E : X.Modules),
      (∀ (T : Scheme.{0}),
        ∃ (G : Groupoid.{0} (T ⟶ X)),
          ∀ (x₁ x₂ : T ⟶ X),
            Nonempty ((@Quiver.Hom (T ⟶ X) G.toQuiver x₁ x₂) ≃ IsomFiber E x₁ x₂) ∧
            Nonempty ((@Quiver.Hom (T ⟶ X) G.toQuiver x₁ x₂) ≃
              ((Scheme.Modules.pullback x₁).obj E ≅ (Scheme.Modules.pullback x₂).obj E))) ∧
      (∀ (T : Scheme.{0}) (x : T ⟶ X),
        Nonempty (IsomFiber E x x ≃ Aut ((Scheme.Modules.pullback x).obj E)))) ∧
    (∀ (k : Type) [Field k] (n : ℕ),
      let X : Scheme.{0} := Scheme.Spec.obj (Opposite.op (CommRingCat.of (k × k)))
      let T : Scheme.{0} := Scheme.Spec.obj (Opposite.op (CommRingCat.of k))
      ∃ (α : IsomPoint (freeRank X n) T), α.src ≠ α.tgt) ∧
    (∀ (X T : Scheme.{0}) (E : X.Modules) (n : ℕ) (x₁ x₂ : T ⟶ X),
      Nonempty ((Scheme.Modules.pullback x₁).obj E ≅ freeRank T n) →
      Nonempty ((Scheme.Modules.pullback x₂).obj E ≅ freeRank T n) →
      ∃ (act : Matrix.GeneralLinearGroup (Fin n) Γ(T, ⊤) → IsomFiber E x₁ x₂ → IsomFiber E x₁ x₂),
        (∀ α, act 1 α = α) ∧
        (∀ g h α, act (g * h) α = act g (act h α)) ∧
        (∀ α β, ∃! g, act g α = β)) ∧
    (∀ (k : Type) [Field k] (n : ℕ),
      let X : Scheme.{0} := Scheme.Spec.obj (Opposite.op (CommRingCat.of k))
      Nonempty (Aut (freeRank X n) ≃* Matrix.GeneralLinearGroup (Fin n) k) ∧
      Nonempty (IsomFiber (freeRank X n) (𝟙 X) (𝟙 X) ≃ Matrix.GeneralLinearGroup (Fin n) k)) := by
  sorry

end OMA.S_mo_117075
