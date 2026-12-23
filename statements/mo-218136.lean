import Mathlib

/-!
# Reedy fibrant and cofibrant objects

Source: https://mathoverflow.net/questions/218136 (Cepu, 12 September 2015)
Credit: @sobrien032

Question (MathOverflow 218136, Cepu, 12 September 2015):
"Let $\mathcal{C}$ be a Reedy category, $\mathcal{M}$ be a model category. Then consider
$Fun(\mathcal{C}, \mathcal{M})$, the category of diagrams from $\mathcal{C}$ to $\mathcal{M}$
equipped with the Reedy model structure. ... Let $0,1$ be the initial and terminal object in
$Fun(\mathcal{C}, \mathcal{M})$. It seems to me that for a map $0\to X$ its relative latching map
at $c\in \mathcal{C}$ is isomorphic to the usual latching map $L_{c}X \to X$ at $c\in\mathcal{M}$.
On the other hand the relative matching map $X\to 1$ at $c\in \mathcal{C}$ is isomorphic to the
usual matching map $X\to M_{c}X$. Thus it follows that an object $X$ is Reedy fibrant (cofibrant)
iff its matching (latching) maps are fibant (cofibrant). a) Am I right?"

`main` states the affirmative answer to part (a).

Conventions and definitions:
* A Reedy category is modeled using Mathlib's `HomotopicalAlgebra.ReedyStructure W₁ W₂ α`, where
  `W₁` is the degree-lowering (inverse) subcategory `C₋` and `W₂` is the degree-raising (direct)
  subcategory `C₊`.
* A model category is modeled using Mathlib's `HomotopicalAlgebra.ModelCategory M`, together with
  limits and colimits of the size of the latching and matching categories (`HasLimitsOfSize` and
  `HasColimitsOfSize`), matching the standard textbook assumption (Hovey, *Model Categories*,
  Definition 1.1.4; Hirschhorn, *Model Categories and Their Localizations*, Definition 7.1.3) that
  model categories are complete and cocomplete.
* Because Mathlib defines `ReedyStructure` but does not yet provide latching/matching objects or
  the Reedy model structure on `C ⥤ M`, we define:
  - `LatchingCategory r c` as `(nonId W₂).Over W₂ c`, the full subcategory of `C₊ ↓ c` excluding
    the identity on `c`, and `MatchingCategory r c` as `(nonId W₁).Under W₁ c`, the full
    subcategory of `c ↓ C₋` excluding the identity on `c`;
  - `latchingObj r X c` (`L_c X`), `latchingMap r X c` (`L_c X ⟶ X_c`), `latchingMapHom r φ c`
    (`L_c φ`), and `relLatchingMap r φ c` (`X_c ⨿_{L_c X} L_c Y ⟶ Y_c`);
  - `matchingObj r X c` (`M_c X`), `matchingMap r X c` (`X_c ⟶ M_c X`), `matchingMapHom r φ c`
    (`M_c φ`), and `relMatchingMap r φ c` (`X_c ⟶ Y_c ×_{M_c Y} M_c X`);
  - `reedyCategoryWithCofibrations r M` and `reedyCategoryWithFibrations r M` as the Reedy
    cofibrations (maps whose relative latching maps are cofibrations in `M`) and Reedy fibrations
    (maps whose relative matching maps are fibrations in `M`), and `IsReedyCofibrant` /
    `IsReedyFibrant` via Mathlib's `HomotopicalAlgebra.IsCofibrant` and
    `HomotopicalAlgebra.IsFibrant`.
* Isomorphism of the relative latching map of `0 ⟶ X` with the latching map `L_c X ⟶ X_c` is
  stated in `CategoryTheory.Over (X.obj c)` (isomorphic domains commuting with the maps to `X_c`),
  and dually for the relative matching map of `X ⟶ 1` in `CategoryTheory.Under (X.obj c)`.
* The minor slip "fibant (cofibrant)" for the matching (latching) maps in the question is read as
  "fibrations (cofibrations)" (as in Fernando Muro's comment on the question).
* Omitted parts:
  - The remark in part (a) claiming that Hovey's Definition 5.2.7 (co)simplicial frames are
    Hirschhorn's Definition 16.1.1 (co)simplicial resolutions was struck through (`<del>...</del>`)
    by the author on MathOverflow after Zhen Lin's comment noting technical differences for
    non-(co)fibrant objects, so it is not part of the active question.
  - Part (b) ("Do you know more simpler characterization when `C` is the simplex category and `M`
    is a model category with some conditions (for example cofibrantly generated,...)?") is an
    open-ended soft request for a simpler characterization under unspecified hypotheses and cannot
    be stated as a formal proposition.
-/

namespace OMA.S_mo_218136

open CategoryTheory Limits HomotopicalAlgebra

universe u v w u' v'

/-- Non-identity morphisms belonging to a morphism property `W`. -/
abbrev nonId {C : Type u} [Category.{v} C] (W : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f => W f ∧ ¬ MorphismProperty.identities C f

/-- The latching category `∂(C₊ ↓ c)` at an object `c` of a Reedy category with direct
subcategory `W₂`. -/
abbrev LatchingCategory {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (_r : ReedyStructure W₁ W₂ α) (c : C) : Type (max u v) :=
  (nonId W₂).Over W₂ c

/-- The matching category `∂(c ↓ C₋)` at an object `c` of a Reedy category with inverse
subcategory `W₁`. -/
abbrev MatchingCategory {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (_r : ReedyStructure W₁ W₂ α) (c : C) : Type (max u v) :=
  (nonId W₁).Under W₁ c

/-- The forgetful functor from the latching category at `c` to `C`. -/
def latchingForget {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) (c : C) : LatchingCategory r c ⥤ C :=
  MorphismProperty.Over.forget (nonId W₂) W₂ c ⋙ CategoryTheory.Over.forget c

/-- The forgetful functor from the matching category at `c` to `C`. -/
def matchingForget {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) (c : C) : MatchingCategory r c ⥤ C :=
  MorphismProperty.Under.forget (nonId W₁) W₁ c ⋙ CategoryTheory.Under.forget c

/-- The latching object `L_c X = colim_{∂(C₊ ↓ c)} X` of a diagram `X : C ⥤ M` at `c : C`. -/
noncomputable abbrev latchingObj {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [HasColimitsOfSize.{v, max u v} M] (X : C ⥤ M) (c : C) : M :=
  colimit (latchingForget r c ⋙ X)

/-- The canonical cocone over the latching diagram of `X` at `c` with cocone point `X.obj c`. -/
abbrev latchingCocone {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    (X : C ⥤ M) (c : C) : Cocone (latchingForget r c ⋙ X) where
  pt := X.obj c
  ι :=
    { app := fun d => X.map ((MorphismProperty.Over.forget (nonId W₂) W₂ c).obj d).hom
      naturality := fun d d' f => by
        dsimp [latchingForget]
        rw [Category.comp_id, ← X.map_comp]
        exact congrArg X.map (MorphismProperty.Over.w f) }

/-- The latching map `L_c X ⟶ X_c` of a diagram `X : C ⥤ M` at `c : C`. -/
noncomputable def latchingMap {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [HasColimitsOfSize.{v, max u v} M] (X : C ⥤ M) (c : C) :
    latchingObj r X c ⟶ X.obj c :=
  colimit.desc (latchingForget r c ⋙ X) (latchingCocone r X c)

/-- Functoriality of the latching object on morphisms `φ : X ⟶ Y` in `C ⥤ M`. -/
noncomputable def latchingMapHom {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [HasColimitsOfSize.{v, max u v} M] {X Y : C ⥤ M} (φ : X ⟶ Y) (c : C) :
    latchingObj r X c ⟶ latchingObj r Y c :=
  colimMap (Functor.whiskerLeft (latchingForget r c) φ)

/-- The relative latching map `X_c ⨿_{L_c X} L_c Y ⟶ Y_c` of `φ : X ⟶ Y` at `c : C`. -/
noncomputable def relLatchingMap {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [HasColimitsOfSize.{v, max u v} M] [HasPushouts M]
    {X Y : C ⥤ M} (φ : X ⟶ Y) (c : C) :
    pushout (latchingMap r X c) (latchingMapHom r φ c) ⟶ Y.obj c :=
  pushout.desc (φ.app c) (latchingMap r Y c) (by
    apply colimit.hom_ext
    intro d
    dsimp [latchingMap, latchingMapHom]
    rw [colimit.ι_desc_assoc, ι_colimMap_assoc, colimit.ι_desc]
    dsimp [latchingCocone, latchingForget]
    exact φ.naturality ((MorphismProperty.Over.forget (nonId W₂) W₂ c).obj d).hom)

/-- The matching object `M_c X = lim_{∂(c ↓ C₋)} X` of a diagram `X : C ⥤ M` at `c : C`. -/
noncomputable abbrev matchingObj {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [HasLimitsOfSize.{v, max u v} M] (X : C ⥤ M) (c : C) : M :=
  limit (matchingForget r c ⋙ X)

/-- The canonical cone over the matching diagram of `X` at `c` with cone point `X.obj c`. -/
abbrev matchingCone {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    (X : C ⥤ M) (c : C) : Cone (matchingForget r c ⋙ X) where
  pt := X.obj c
  π :=
    { app := fun d => X.map ((MorphismProperty.Under.forget (nonId W₁) W₁ c).obj d).hom
      naturality := fun d d' f => by
        dsimp [matchingForget]
        rw [Category.id_comp, ← X.map_comp]
        exact congrArg X.map (MorphismProperty.Under.w f).symm }

/-- The matching map `X_c ⟶ M_c X` of a diagram `X : C ⥤ M` at `c : C`. -/
noncomputable def matchingMap {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [HasLimitsOfSize.{v, max u v} M] (X : C ⥤ M) (c : C) :
    X.obj c ⟶ matchingObj r X c :=
  limit.lift (matchingForget r c ⋙ X) (matchingCone r X c)

/-- Functoriality of the matching object on morphisms `φ : X ⟶ Y` in `C ⥤ M`. -/
noncomputable def matchingMapHom {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [HasLimitsOfSize.{v, max u v} M] {X Y : C ⥤ M} (φ : X ⟶ Y) (c : C) :
    matchingObj r X c ⟶ matchingObj r Y c :=
  limMap (Functor.whiskerLeft (matchingForget r c) φ)

/-- The relative matching map `X_c ⟶ Y_c ×_{M_c Y} M_c X` of `φ : X ⟶ Y` at `c : C`. -/
noncomputable def relMatchingMap {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [HasLimitsOfSize.{v, max u v} M] [HasPullbacks M]
    {X Y : C ⥤ M} (φ : X ⟶ Y) (c : C) :
    X.obj c ⟶ pullback (matchingMap r Y c) (matchingMapHom r φ c) :=
  pullback.lift (φ.app c) (matchingMap r X c) (by
    apply limit.hom_ext
    intro d
    dsimp [matchingMap, matchingMapHom]
    rw [Category.assoc, Category.assoc, limit.lift_π, limMap_π, limit.lift_π_assoc]
    dsimp [matchingCone, matchingForget]
    exact (φ.naturality ((MorphismProperty.Under.forget (nonId W₁) W₁ c).obj d).hom).symm)

/-- The Reedy cofibrations on `C ⥤ M`: morphisms whose relative latching maps are cofibrations
at every object `c : C`. -/
abbrev reedyCategoryWithCofibrations {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) (M : Type u') [Category.{v'} M]
    [CategoryWithCofibrations M] [HasColimitsOfSize.{v, max u v} M] [HasPushouts M] :
    CategoryWithCofibrations (C ⥤ M) where
  cofibrations _ _ φ := ∀ c : C, Cofibration (relLatchingMap r φ c)

/-- The Reedy fibrations on `C ⥤ M`: morphisms whose relative matching maps are fibrations
at every object `c : C`. -/
abbrev reedyCategoryWithFibrations {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) (M : Type u') [Category.{v'} M]
    [CategoryWithFibrations M] [HasLimitsOfSize.{v, max u v} M] [HasPullbacks M] :
    CategoryWithFibrations (C ⥤ M) where
  fibrations _ _ φ := ∀ c : C, Fibration (relMatchingMap r φ c)

/-- An object `X : C ⥤ M` is Reedy cofibrant if it is cofibrant with respect to the
Reedy cofibrations on `C ⥤ M`. -/
abbrev IsReedyCofibrant {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [CategoryWithCofibrations M] [HasColimitsOfSize.{v, max u v} M] [HasPushouts M]
    [HasInitial M] (X : C ⥤ M) : Prop :=
  @IsCofibrant (C ⥤ M) _ (reedyCategoryWithCofibrations r M) _ X

/-- An object `X : C ⥤ M` is Reedy fibrant if it is fibrant with respect to the
Reedy fibrations on `C ⥤ M`. -/
abbrev IsReedyFibrant {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M]
    [CategoryWithFibrations M] [HasLimitsOfSize.{v, max u v} M] [HasPullbacks M]
    [HasTerminal M] (X : C ⥤ M) : Prop :=
  @IsFibrant (C ⥤ M) _ (reedyCategoryWithFibrations r M) _ X

/-- For any diagram `X : C ⥤ M` from a Reedy category `C` to a complete and cocomplete model
category `M`:
1. the relative latching map of `0 ⟶ X` at every `c : C` is isomorphic over `X.obj c` to the
   latching map `L_c X ⟶ X.obj c`;
2. the relative matching map of `X ⟶ 1` at every `c : C` is isomorphic under `X.obj c` to the
   matching map `X.obj c ⟶ M_c X`;
3. `X` is Reedy cofibrant iff every latching map `L_c X ⟶ X.obj c` is a cofibration in `M`;
4. `X` is Reedy fibrant iff every matching map `X.obj c ⟶ M_c X` is a fibration in `M`. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C]
      (W₁ W₂ : MorphismProperty C) [W₁.IsMultiplicative] [W₂.IsMultiplicative]
      (α : Type w) [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
      (r : ReedyStructure W₁ W₂ α)
      (M : Type u') [Category.{v'} M] [ModelCategory M]
      [HasLimitsOfSize.{v, max u v} M] [HasColimitsOfSize.{v, max u v} M]
      (X : C ⥤ M),
      (∀ c : C, Nonempty (CategoryTheory.Over.mk (relLatchingMap r (initial.to X) c) ≅
        CategoryTheory.Over.mk (latchingMap r X c))) ∧
      (∀ c : C, Nonempty (CategoryTheory.Under.mk (relMatchingMap r (terminal.from X) c) ≅
        CategoryTheory.Under.mk (matchingMap r X c))) ∧
      (IsReedyCofibrant r X ↔ ∀ c : C, Cofibration (latchingMap r X c)) ∧
      (IsReedyFibrant r X ↔ ∀ c : C, Fibration (matchingMap r X c)) := by
  sorry

end OMA.S_mo_218136
