import Mathlib

/-!
# A categorical zeta product counterexample
Source: https://mathoverflow.net/questions/480048

The asker proposes a product of the Noguchi zeta functions of finite localizations
at finite simple objects. The based singleton and the based two-point set form
a finite category with one simple object of norm two. The prescribed localization
inverts only the identity of the singleton, and an arbitrarily chosen finite
representative has a Noguchi zeta function bounded near zero, unlike the one
Euler factor. The theorem supplies a positive real input for each such representative.
The comments discuss notation and give no answer.

The morphisms to invert are those with neither endpoint the removed simple object.
As a set of morphisms this is well-defined even if removal leaves a missing identity.
Restoring that identity would not affect the localization in this example.
-/

namespace OMA.S_mo_480048

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

inductive Obj where
  | singleton
  | pair
  deriving DecidableEq

instance : Fintype Obj where
  elems := {Obj.singleton, Obj.pair}
  complete x := by cases x <;> simp

def points : Obj → ℕ
  | .singleton => 1
  | .pair => 2

abbrev Fiber (X : Obj) := Fin (points X)

instance (X : Obj) : NeZero (points X) := ⟨by cases X <;> decide⟩

def BasedHom (X Y : Obj) := { f : Fiber X → Fiber Y // f 0 = 0 }

instance : Category Obj where
  Hom := BasedHom
  id _ := ⟨id, rfl⟩
  comp f g := ⟨g.val ∘ f.val, by change g.val (f.val 0) = 0; rw [f.property, g.property]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance (X Y : Obj) : Fintype (X ⟶ Y) :=
  inferInstanceAs (Fintype { f : Fiber X → Fiber Y // f 0 = 0 })

instance : HasZeroMorphisms Obj where
  zero X Y := ⟨⟨fun _ => 0, rfl⟩⟩
  comp_zero _ _ := rfl
  zero_comp := by
    intro X Y Z f
    apply Subtype.ext
    funext t
    exact f.property

/-- Morphisms outside the simple object, for the localization proposed in the question. -/
def awayFromPair : MorphismProperty Obj := fun {X Y} _ => X ≠ .pair ∧ Y ≠ .pair

/-- Count composable chains by first choosing their object string. -/
def chainCount (D : Type) [Category D] [Fintype D]
    [∀ X Y : D, Fintype (X ⟶ Y)] (m : ℕ) : ℕ :=
  ∑ X : Fin (m + 1) → D, ∏ j : Fin m, Fintype.card (X j.castSucc ⟶ X j.succ)

noncomputable def noguchiTerms (D : Type) [Category D] [Fintype D]
    [∀ X Y : D, Fintype (X ⟶ Y)] (s : ℝ) (m : ℕ) : ℝ :=
  (chainCount D (m + 1) : ℝ) / (m + 1 : ℕ) * s ^ (m + 1)

noncomputable def noguchi (D : Type) [Category D] [Fintype D]
    [∀ X Y : D, Fintype (X ⟶ Y)] (s : ℝ) : ℝ :=
  Real.exp (∑' m, noguchiTerms D s m)

/-- The single Euler factor once the unique finite simple object is established. -/
noncomputable def eulerFactor (s : ℝ) : ℝ :=
  (1 - (Fintype.card ((Obj.pair : Obj) ⟶ Obj.pair) : ℝ) ^ (-s))⁻¹

theorem main :
    IsZero Obj.singleton ∧
    (∀ X : Obj, Simple X ↔ X = Obj.pair) ∧
    Fintype.card ((Obj.pair : Obj) ⟶ Obj.pair) = 2 ∧
    (𝟭 Obj).IsLocalization awayFromPair ∧
    (∀ (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)],
      ∃ s : ℝ, 0 < s ∧ Summable (noguchiTerms D s) ∧ eulerFactor s ≠ noguchi D s) := by
  sorry

end OMA.S_mo_480048
