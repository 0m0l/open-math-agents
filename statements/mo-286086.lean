import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# (Middling) good morphisms of triangles

Source: https://mathoverflow.net/questions/286086

Following Neeman, a morphism `φ : T₁ ⟶ T₂` of distinguished triangles
`X → Y → Z → X[1]` and `X' → Y' → Z' → X'[1]` in a triangulated category is called middling good
if it can be completed to a `3 × 3` diagram of objects (written as a `4 × 4` shifted grid) whose
rows and columns are distinguished triangles and whose squares all commute except for the
bottom-right square, which anti-commutes.

The third (and sole yes/no) question of the post asks for the following weaker completion property
in the derived category `DerivedCategory C` of an abelian category `C`: given any morphism
`φ : T₁ ⟶ T₂` of distinguished triangles in `DerivedCategory C`, is it always possible to complete
`φ` to a `3 × 3` diagram with distinguished columns (with all squares commuting except the
anti-commuting bottom-right square) whose third row `X'' → Y'' → Z'' → X''[1]` is not required to
be distinguished, yet still induces a long exact sequence in cohomology
`⋯ → H^i(X'') → H^i(Y'') → H^i(Z'') → H^{i+1}(X'') → ⋯`?

Here cohomology in degree `i : ℤ` on the cochain derived category `DerivedCategory C` is Mathlib's
`DerivedCategory.homologyFunctor C i`, and the connecting morphism `H^i(Z'') ⟶ H^{i+1}(X'')` of a
general (not necessarily distinguished) triangle `T₃` is `DerivedCategory.HomologySequence.δ`.
-/

namespace OMA.S_mo_286086

open CategoryTheory Pretriangulated

universe u

/-- Two composable morphisms `p : A ⟶ B` and `q : B ⟶ D` in an abelian category form an exact
pair at `B` when their composite vanishes and the resulting short complex is exact. -/
def IsExactPair {C : Type (u + 1)} [Category.{u} C] [Abelian C]
    {A B D : C} (p : A ⟶ B) (q : B ⟶ D) : Prop :=
  ∃ h : p ≫ q = 0, (ShortComplex.mk p q h).Exact

/-- A triangle `T` (not required to be distinguished) in `DerivedCategory C` induces a long exact
sequence in cohomology `⋯ → H^i(X) → H^i(Y) → H^i(Z) → H^{i+1}(X) → ⋯`. -/
def InducesCohomologyLES (C : Type (u + 1)) [Category.{u} C] [Abelian C]
    [HasDerivedCategory.{u + 1} C] (T : Triangle (DerivedCategory C)) : Prop :=
  ∀ i : ℤ,
    IsExactPair ((DerivedCategory.homologyFunctor C i).map T.mor₁)
      ((DerivedCategory.homologyFunctor C i).map T.mor₂) ∧
    IsExactPair ((DerivedCategory.homologyFunctor C i).map T.mor₂)
      (DerivedCategory.HomologySequence.δ T i (i + 1) rfl) ∧
    IsExactPair (DerivedCategory.HomologySequence.δ T i (i + 1) rfl)
      ((DerivedCategory.homologyFunctor C (i + 1)).map T.mor₁)

/-- A morphism `φ : T₁ ⟶ T₂` of triangles in `DerivedCategory C` completes to a `3 × 3` diagram
whose three columns are distinguished triangles, whose squares commute except for the bottom-right
square which anti-commutes, and whose third row `T₃` (not required to be distinguished) induces a
long exact sequence in cohomology. -/
def HasCohomologicallyExactCompletion (C : Type (u + 1)) [Category.{u} C] [Abelian C]
    [HasDerivedCategory.{u + 1} C] {T₁ T₂ : Triangle (DerivedCategory C)}
    (φ : T₁ ⟶ T₂) : Prop :=
  ∃ (T₃ : Triangle (DerivedCategory C))
    (f' : T₂.obj₁ ⟶ T₃.obj₁) (f'' : T₃.obj₁ ⟶ T₁.obj₁⟦(1 : ℤ)⟧)
    (g' : T₂.obj₂ ⟶ T₃.obj₂) (g'' : T₃.obj₂ ⟶ T₁.obj₂⟦(1 : ℤ)⟧)
    (h' : T₂.obj₃ ⟶ T₃.obj₃) (h'' : T₃.obj₃ ⟶ T₁.obj₃⟦(1 : ℤ)⟧),
    Triangle.mk φ.hom₁ f' f'' ∈ distTriang (DerivedCategory C) ∧
    Triangle.mk φ.hom₂ g' g'' ∈ distTriang (DerivedCategory C) ∧
    Triangle.mk φ.hom₃ h' h'' ∈ distTriang (DerivedCategory C) ∧
    f' ≫ T₃.mor₁ = T₂.mor₁ ≫ g' ∧
    g' ≫ T₃.mor₂ = T₂.mor₂ ≫ h' ∧
    h' ≫ T₃.mor₃ = T₂.mor₃ ≫ f'⟦(1 : ℤ)⟧' ∧
    f'' ≫ T₁.mor₁⟦(1 : ℤ)⟧' = T₃.mor₁ ≫ g'' ∧
    g'' ≫ T₁.mor₂⟦(1 : ℤ)⟧' = T₃.mor₂ ≫ h'' ∧
    h'' ≫ T₁.mor₃⟦(1 : ℤ)⟧' + T₃.mor₃ ≫ f''⟦(1 : ℤ)⟧' = 0 ∧
    InducesCohomologyLES C T₃

/-- Every morphism of distinguished triangles in the derived category of an abelian category can
be completed to a `3 × 3` diagram with distinguished columns whose third row induces a long exact
sequence in cohomology. -/
theorem main :
    ∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C] [HasDerivedCategory.{u + 1} C]
      (T₁ T₂ : Triangle (DerivedCategory C)),
      T₁ ∈ distTriang (DerivedCategory C) →
      T₂ ∈ distTriang (DerivedCategory C) →
      ∀ φ : T₁ ⟶ T₂, HasCohomologicallyExactCompletion C φ := by
  sorry

end OMA.S_mo_286086
