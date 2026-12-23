import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Flat.Basic

/-!
# Open subfunctor of the Quot functor induced by an open immersion

Source: https://mathoverflow.net/questions/335812
Reference: Nitin Nitsure, "Construction of Hilbert and Quot schemes",
in *Fundamental Algebraic Geometry: Grothendieck's FGA Explained*, p. 130.

Let `f : X ⟶ S` be a proper morphism of Noetherian schemes, `ι : U ⟶ X` an open immersion,
and `E` a sheaf of `𝒪_X`-modules. We formalize the Quot functor `Quot_{E/X/S}` on the category
of locally Noetherian `S`-schemes (parametrizing equivalence classes of finitely presented
`S'`-flat quotients `q : E_{S'} ↠ F` with support proper over `S'`, where two quotients are
equivalent iff they have the same kernel, i.e., are isomorphic under `E_{S'}`).

We state that there exists a natural injective morphism `φ : Quot_{E|_U/U/S} → Quot_{E/X/S}`
admitting restriction along `ι` as a left inverse, and that `φ` is an open subfunctor: for every
locally Noetherian `S`-scheme `V` and every `ξ ∈ Quot_{E/X/S}(V)`, there exists an open subscheme
`V' ⊆ V` such that for every locally Noetherian `S`-scheme `T` and `S`-morphism `h : T ⟶ V`,
the base change of `ξ` along `h` exists and lies in the image of `φ_T` if and only if
`h` factors through `V'` (i.e., `Set.range h.left ⊆ V'`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace OMA.S_mo_335812

/-- The support of a sheaf of `𝒪_Y`-modules `F` is the set of points `y ∈ Y` whose stalk `F_y`
is nontrivial. -/
noncomputable def moduleSupport {Y : Scheme.{u}} (F : Y.Modules) : Set Y :=
  {y : Y | ¬ Subsingleton (F.presheaf.stalk y)}

/-- A sheaf of `𝒪_Y`-modules `F` is flat over `S'` along `g : Y ⟶ S'` if for every affine open
`V ⊆ S'` and every affine open `W ⊆ g ⁻¹ᵁ V`, the module of sections `Γ(F, W)` is flat over
`Γ(S', V)`. -/
def IsFlatOver {Y S' : Scheme.{u}} (g : Y ⟶ S') (F : Y.Modules) : Prop :=
  ∀ (V : S'.Opens) (W : Y.Opens), IsAffineOpen V → IsAffineOpen W → (hWV : W ≤ g ⁻¹ᵁ V) →
    @Module.Flat Γ(S', V) Γ(F, W) _ _ (Module.compHom Γ(F, W) (g.appLE V W hWV).hom)

/-- A sheaf of `𝒪_Y`-modules `F` has proper support over `S'` along `g : Y ⟶ S'` if there exists
a closed immersion `j : Z ⟶ Y` whose image is `moduleSupport F` and whose composite
`j ≫ g : Z ⟶ S'` is proper. -/
def HasProperSupportOver {Y S' : Scheme.{u}} (g : Y ⟶ S') (F : Y.Modules) : Prop :=
  ∃ (Z : Scheme.{u}) (j : Z ⟶ Y),
    IsClosedImmersion j ∧ Set.range j = moduleSupport F ∧ IsProper (j ≫ g)

/-- The canonical base-change morphism `X_T ⟶ X_{S'}` induced by an `S`-morphism `h : T ⟶ S'`. -/
noncomputable def baseChangeMap {X S : Scheme.{u}} (f : X ⟶ S) {T S' : Over S}
    (h : T ⟶ S') : pullback f T.hom ⟶ pullback f S'.hom :=
  pullback.lift (pullback.fst f T.hom) (pullback.snd f T.hom ≫ h.left)
    (by rw [Category.assoc, Over.w h, pullback.condition])

/-- The canonical base-change morphism `U_{S'} ⟶ X_{S'}` induced by `ι : U ⟶ X`. -/
noncomputable def openBaseChange {U X S : Scheme.{u}} (ι : U ⟶ X) (f : X ⟶ S)
    (S' : Over S) : pullback (ι ≫ f) S'.hom ⟶ pullback f S'.hom :=
  pullback.lift (pullback.fst (ι ≫ f) S'.hom ≫ ι) (pullback.snd (ι ≫ f) S'.hom)
    (by rw [Category.assoc, pullback.condition])

/-- Data of a quotient of `E_{S'}` on `X_{S'} = X ×_S S'` parametrizing a point of
`Quot_{E/X/S}(S')`: a finitely presented (hence coherent on locally Noetherian `X_{S'}`)
`S'`-flat `𝒪_{X_{S'}}`-module `F` with support proper over `S'`, together with an epimorphism
`q : E_{S'} ↠ F`. -/
structure QuotRep {X S : Scheme.{u}} (f : X ⟶ S) (E : X.Modules) (S' : Over S) where
  /-- The quotient sheaf of `𝒪_{X_{S'}}`-modules. -/
  module : (pullback f S'.hom).Modules
  /-- The surjective quotient morphism `E_{S'} ↠ F`. -/
  quotMap : (Scheme.Modules.pullback (pullback.fst f S'.hom)).obj E ⟶ module
  /-- Surjectivity of `q`. -/
  epi : Epi quotMap
  /-- Coherence (finite presentation on a locally Noetherian scheme) of `F`. -/
  finitePresentation : module.IsFinitePresentation
  /-- Flatness of `F` over `S'`. -/
  flat : IsFlatOver (pullback.snd f S'.hom) module
  /-- Properness of `Supp(F)` over `S'`. -/
  properSupport : HasProperSupportOver (pullback.snd f S'.hom) module

/-- Two quotients `(F₁, q₁)` and `(F₂, q₂)` of `E_{S'}` are equivalent iff they have the same
kernel, equivalently iff there is an isomorphism `e : F₁ ≅ F₂` intertwining `q₁` and `q₂`. -/
def QuotEquiv {X S : Scheme.{u}} {f : X ⟶ S} {E : X.Modules} {S' : Over S}
    (a b : QuotRep f E S') : Prop :=
  ∃ e : a.module ≅ b.module, a.quotMap ≫ e.hom = b.quotMap

/-- The setoid of quotients of `E_{S'}` modulo equality of kernels. -/
def quotSetoid {X S : Scheme.{u}} (f : X ⟶ S) (E : X.Modules) (S' : Over S) :
    Setoid (QuotRep f E S') where
  r := QuotEquiv
  iseqv :=
    ⟨fun a => ⟨Iso.refl _, Category.comp_id _⟩,
     fun ⟨e, he⟩ => ⟨e.symm, by simp [← he]⟩,
     fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ⟨e₁ ≪≫ e₂, by rw [← h₂, ← h₁, Category.assoc]; rfl⟩⟩

/-- The `S'`-valued points of the Quot functor `Quot_{E/X/S}(S')`. -/
def QuotSet {X S : Scheme.{u}} (f : X ⟶ S) (E : X.Modules) (S' : Over S) : Type (u + 1) :=
  Quotient (quotSetoid f E S')

/-- The canonical identification `E_T ≅ h_X^* E_{S'}` for `h : T ⟶ S'`. -/
noncomputable def pullbackBaseIso {X S : Scheme.{u}} (f : X ⟶ S) (E : X.Modules)
    {T S' : Over S} (h : T ⟶ S') :
    (Scheme.Modules.pullback (pullback.fst f T.hom)).obj E ≅
      (Scheme.Modules.pullback (baseChangeMap f h)).obj
        ((Scheme.Modules.pullback (pullback.fst f S'.hom)).obj E) :=
  (Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _).symm).app E ≪≫
    ((Scheme.Modules.pullbackComp (baseChangeMap f h) (pullback.fst f S'.hom)).app E).symm

/-- `ξT ∈ Quot_{E/X/S}(T)` is the base change (pullback) of `ξS' ∈ Quot_{E/X/S}(S')` along
`h : T ⟶ S'`. -/
def IsQuotPullback {X S : Scheme.{u}} (f : X ⟶ S) (E : X.Modules)
    {T S' : Over S} (h : T ⟶ S') (ξS' : QuotSet f E S') (ξT : QuotSet f E T) : Prop :=
  Quotient.liftOn₂ ξS' ξT
    (fun a b => ∃ e : (Scheme.Modules.pullback (baseChangeMap f h)).obj a.module ≅ b.module,
      (pullbackBaseIso f E h).hom ≫
        (Scheme.Modules.pullback (baseChangeMap f h)).map a.quotMap ≫ e.hom = b.quotMap)
    (fun a₁ b₁ a₂ b₂ ⟨ea, hea⟩ ⟨eb, heb⟩ => propext
      ⟨fun ⟨e, he⟩ =>
        ⟨((Scheme.Modules.pullback (baseChangeMap f h)).mapIso ea).symm ≪≫ e ≪≫ eb, by
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
          rw [← hea, ← Functor.map_comp_assoc, Category.assoc, ea.hom_inv_id, Category.comp_id,
            reassoc_of% he, heb]⟩,
       fun ⟨e, he⟩ =>
        ⟨(Scheme.Modules.pullback (baseChangeMap f h)).mapIso ea ≪≫ e ≪≫ eb.symm, by
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
          rw [← Functor.map_comp_assoc, hea, reassoc_of% he, ← heb, Category.assoc,
            eb.hom_inv_id, Category.comp_id]⟩⟩)

/-- The canonical identification `(E|_U)_{S'} ≅ ι_{S'}^* E_{S'}` for an open immersion
`ι : U ⟶ X`. -/
noncomputable def openRestrictBaseIso {U X S : Scheme.{u}} (ι : U ⟶ X) [IsOpenImmersion ι]
    (f : X ⟶ S) (E : X.Modules) (S' : Over S) :
    (Scheme.Modules.pullback (pullback.fst (ι ≫ f) S'.hom)).obj
        ((Scheme.Modules.restrictFunctor ι).obj E) ≅
      (Scheme.Modules.pullback (openBaseChange ι f S')).obj
        ((Scheme.Modules.pullback (pullback.fst f S'.hom)).obj E) :=
  (Scheme.Modules.pullback (pullback.fst (ι ≫ f) S'.hom)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback ι).app E) ≪≫
    (Scheme.Modules.pullbackComp (pullback.fst (ι ≫ f) S'.hom) ι).app E ≪≫
    (Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _).symm).app E ≪≫
    ((Scheme.Modules.pullbackComp (openBaseChange ι f S') (pullback.fst f S'.hom)).app E).symm

/-- `η ∈ Quot_{E|_U/U/S}(S')` is the restriction of `ξ ∈ Quot_{E/X/S}(S')` along
`ι_{S'} : U_{S'} ⟶ X_{S'}`. -/
def IsQuotRestriction {U X S : Scheme.{u}} (ι : U ⟶ X) [IsOpenImmersion ι]
    (f : X ⟶ S) (E : X.Modules) (S' : Over S)
    (ξ : QuotSet f E S') (η : QuotSet (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S') :
    Prop :=
  Quotient.liftOn₂ ξ η
    (fun a b => ∃ e : (Scheme.Modules.pullback (openBaseChange ι f S')).obj a.module ≅ b.module,
      (openRestrictBaseIso ι f E S').hom ≫
        (Scheme.Modules.pullback (openBaseChange ι f S')).map a.quotMap ≫ e.hom = b.quotMap)
    (fun a₁ b₁ a₂ b₂ ⟨ea, hea⟩ ⟨eb, heb⟩ => propext
      ⟨fun ⟨e, he⟩ =>
        ⟨((Scheme.Modules.pullback (openBaseChange ι f S')).mapIso ea).symm ≪≫ e ≪≫ eb, by
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
          rw [← hea, ← Functor.map_comp_assoc, Category.assoc, ea.hom_inv_id, Category.comp_id,
            reassoc_of% he, heb]⟩,
       fun ⟨e, he⟩ =>
        ⟨(Scheme.Modules.pullback (openBaseChange ι f S')).mapIso ea ≪≫ e ≪≫ eb.symm, by
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
          rw [← Functor.map_comp_assoc, hea, reassoc_of% he, ← heb, Category.assoc,
            eb.hom_inv_id, Category.comp_id]⟩⟩)

/-- **Nitsure's Exercise (FGA Explained, p. 130; MathOverflow 335812)**:
Let `f : X ⟶ S` be a proper morphism of Noetherian schemes, `ι : U ⟶ X` an open immersion,
and `E` a sheaf of `𝒪_X`-modules. Then `Quot_{E|_U/U/S}` is an open subfunctor of `Quot_{E/X/S}`
on the category of locally Noetherian `S`-schemes: there exists a family of maps
`φ_{S'} : Quot_{E|_U/U/S}(S') → Quot_{E/X/S}(S')` that is:
1. injective for every locally Noetherian `S`-scheme `S'`;
2. split on the left by restriction along `ι_{S'}`;
3. natural with respect to base change along any morphism `h : T ⟶ S'` of locally Noetherian
   `S`-schemes; and
4. an open subfunctor: for every locally Noetherian `S`-scheme `V` and every
   `ξ ∈ Quot_{E/X/S}(V)`, there exists an open subscheme `V' : V.left.Opens` such that for
   every locally Noetherian `S`-scheme `T` and every `S`-morphism `h : T ⟶ V`, the base change
   `ξT` of `ξ` along `h` exists and lies in `Set.range (φ T)` if and only if
   `Set.range h.left ⊆ (V' : Set V.left)`. -/
theorem main :
    ∀ {U X S : Scheme.{u}} [IsNoetherian S] [IsNoetherian X]
      (f : X ⟶ S) [IsProper f] (ι : U ⟶ X) [IsOpenImmersion ι] (E : X.Modules),
      ∃ φ : ∀ (S' : Over S) [IsLocallyNoetherian S'.left],
        QuotSet (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S' → QuotSet f E S',
      (∀ (S' : Over S) [IsLocallyNoetherian S'.left], Function.Injective (φ S')) ∧
      (∀ (S' : Over S) [IsLocallyNoetherian S'.left]
        (η : QuotSet (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S'),
        IsQuotRestriction ι f E S' (φ S' η) η) ∧
      (∀ (T S' : Over S) [IsLocallyNoetherian T.left] [IsLocallyNoetherian S'.left]
        (h : T ⟶ S')
        (η : QuotSet (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S')
        (ζ : QuotSet (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) T),
        IsQuotPullback (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) h η ζ →
        IsQuotPullback f E h (φ S' η) (φ T ζ)) ∧
      (∀ (V : Over S) [IsLocallyNoetherian V.left] (ξ : QuotSet f E V),
        ∃ V' : V.left.Opens,
          ∀ (T : Over S) [IsLocallyNoetherian T.left] (h : T ⟶ V),
            ∃ ξT : QuotSet f E T,
              IsQuotPullback f E h ξ ξT ∧
              (ξT ∈ Set.range (φ T) ↔ Set.range h.left ⊆ (V' : Set V.left))) := by
  sorry

end OMA.S_mo_335812
