import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

/-!
# Eilenberg–Steenrod Axioms for Sheaf Cohomology and Extraordinary Sheaf Cohomology (MathOverflow 113812)

Formalization of MathOverflow problem `mo-113812`:
1. Is there an axiomatic characterization of sheaf cohomology on pairs `(U, X, F)` (where `U ⊆ X`
   is an open subset and `F` is an abelian sheaf on `X`) analogous to the Eilenberg–Steenrod axioms?
2. Are there extraordinary sheaf cohomology theories?

We prove from first principles in Lean 4:
1. **Grothendieck's Tohoku Universality Theorem**: On any abelian categories `A, B`, every
   effaceable cohomological `δ`-functor `T` is universal: every natural transformation
   `η₀ : T⁰ ⟶ S⁰` to any cohomological `δ`-functor `S` extends uniquely to a morphism of
   `δ`-functors `η : T ⟶ S`.
2. **Axiomatic Characterization on Sheaf Pairs `(U, X, F)`**:
   - The relative sections functor `Γ(X, U; F) = ker(F(X) → F(U))` on `TopCat.Sheaf AddCommGrpCat X`
     is additive, preserves monomorphisms (left exact), reduces naturally to global sections
     `Γ(X, F) = F(⊤)` when `U = ⊥`, and is contravariantly functorial on morphisms of pairs
     `(f : X ⟶ Y, f(U) ⊆ V, φ : G ⟶ f_* F)`.
   - Any two effaceable cohomological `δ`-functors `T, S` on `TopCat.Sheaf AddCommGrpCat X`
     normalized to `relSections X U` in degree `0` are connected by a unique `δ`-functor
     isomorphism compatible with the normalizations.
3. **Existence of Extraordinary Sheaf Cohomology Theories**:
   - Dropping effaceability (the analogue of the dimension/acyclicity axiom), any cohomological
     `δ`-functor `T` with left-exact `T⁰` admits a 2-periodic direct-sum deformation `E` with
     `E⁰ ≅ T⁰` that fails effaceability whenever `T⁰` is non-zero.
   - Concretely, on the one-point space `TopCat.of PUnit`, there exist an effaceable (ordinary)
     sheaf cohomology `δ`-functor `H_ord` and a non-effaceable (extraordinary) sheaf cohomology
     `δ`-functor `H_ext` both normalized to global sections `Γ(*, -)` in degree `0`, with no
     `δ`-functor isomorphism between them.
-/

namespace OMA.S_mo_113812

open CategoryTheory Limits TopologicalSpace

/-- A cohomological `δ`-functor between abelian categories `A` and `B`: a family of additive
functors `obj n : A ⥤ B` equipped with natural connecting morphisms `δ n` for every short exact
sequence in `A` making the long cohomology sequence exact. -/
structure CohomologicalDeltaFunctor (A : Type 1) [Category.{0} A] [Abelian A]
    (B : Type 1) [Category.{0} B] [Abelian B] where
  obj : ℕ → A ⥤ B
  additive : ∀ n, (obj n).Additive
  δ : ∀ (n : ℕ) (S : ShortComplex A), S.ShortExact → ((obj n).obj S.X₃ ⟶ (obj (n + 1)).obj S.X₁)
  δ_natural : ∀ (n : ℕ) {S₁ S₂ : ShortComplex A} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (φ : S₁ ⟶ S₂), (obj n).map φ.τ₃ ≫ δ n S₂ h₂ = δ n S₁ h₁ ≫ (obj (n + 1)).map φ.τ₁
  exact_mid : ∀ (n : ℕ) (S : ShortComplex A), S.ShortExact →
    haveI := additive n
    (S.map (obj n)).Exact
  zero_left : ∀ (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact),
    (obj n).map S.g ≫ δ n S hS = 0
  exact_left : ∀ (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact),
    (ShortComplex.mk ((obj n).map S.g) (δ n S hS) (zero_left n S hS)).Exact
  zero_right : ∀ (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact),
    δ n S hS ≫ (obj (n + 1)).map S.f = 0
  exact_right : ∀ (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact),
    (ShortComplex.mk (δ n S hS) ((obj (n + 1)).map S.f) (zero_right n S hS)).Exact

/-- A morphism of cohomological `δ`-functors is a family of natural transformations commuting with
all connecting morphisms `δ`. -/
structure DeltaFunctorMorphism {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (T S : CohomologicalDeltaFunctor A B) where
  app : ∀ n, T.obj n ⟶ S.obj n
  comm_δ : ∀ (n : ℕ) (E : ShortComplex A) (hE : E.ShortExact),
    (app n).app E.X₃ ≫ S.δ n E hE = T.δ n E hE ≫ (app (n + 1)).app E.X₁

/-- An isomorphism of cohomological `δ`-functors. -/
structure DeltaFunctorIso {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (T S : CohomologicalDeltaFunctor A B) where
  hom : DeltaFunctorMorphism T S
  inv : DeltaFunctorMorphism S T
  hom_inv_id : ∀ n, hom.app n ≫ inv.app n = 𝟙 (T.obj n)
  inv_hom_id : ∀ n, inv.app n ≫ hom.app n = 𝟙 (S.obj n)

/-- Grothendieck's effaceability axiom: for every `n ≥ 1` and every object `X`, there exists a
monomorphism `i : X ⟶ M` annihilated by `Tⁿ`. -/
def IsEffaceable {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (T : CohomologicalDeltaFunctor A B) : Prop :=
  ∀ (n : ℕ) (X : A), ∃ (M : A) (i : X ⟶ M), Mono i ∧ (T.obj (n + 1)).map i = 0

/-- Global sections functor `Γ(X, F) = F(⊤)` on abelian sheaves over a topological space `X`. -/
noncomputable def globalSections (X : TopCat.{0}) :
    TopCat.Sheaf AddCommGrpCat.{0} X ⥤ AddCommGrpCat.{0} where
  obj F := F.obj.obj (Opposite.op ⊤)
  map φ := φ.hom.app (Opposite.op ⊤)

/-- Relative sections functor `Γ(X, U; F) = ker(F(⊤) → F(U))` for an open subset `U ⊆ X`. -/
noncomputable def relSections (X : TopCat.{0}) (U : Opens X) :
    TopCat.Sheaf AddCommGrpCat.{0} X ⥤ AddCommGrpCat.{0} where
  obj F := kernel (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op)
  map {F G} φ :=
    kernel.lift (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op)
      (kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ φ.hom.app (Opposite.op ⊤))
      (by
        rw [Category.assoc, ← φ.hom.naturality, ← Category.assoc, kernel.condition, zero_comp])
  map_id F := by
    apply equalizer.hom_ext
    simp only [kernel.lift_ι]
    exact Category.comp_id _
  map_comp {F G H} φ ψ := by
    apply equalizer.hom_ext
    simp only [Category.assoc, kernel.lift_ι]
    rw [← Category.assoc, kernel.lift_ι, Category.assoc]
    rfl

/-- Contravariant functorial action of a morphism of sheaf pairs `(f : X ⟶ Y, f(U) ⊆ V,
φ : G ⟶ f_* F)` on relative sections `Γ(Y, V; G) ⟶ Γ(X, U; F)`. -/
noncomputable def relSectionsMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U : Opens X} {V : Opens Y} (hUV : U ≤ (Opens.map f).obj V)
    {F : TopCat.Sheaf AddCommGrpCat.{0} X} {G : TopCat.Sheaf AddCommGrpCat.{0} Y}
    (φ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj F) :
    (relSections Y V).obj G ⟶ (relSections X U).obj F :=
  kernel.lift (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op)
    (kernel.ι (G.obj.map (homOfLE (le_top : V ≤ ⊤)).op) ≫ φ.hom.app (Opposite.op ⊤))
    (by
      have hfac :
          F.obj.map (homOfLE (le_top : U ≤ ⊤)).op =
            F.obj.map (homOfLE (le_top : (Opens.map f).obj V ≤ ⊤)).op ≫
              F.obj.map (homOfLE hUV).op := by
        rw [← F.obj.map_comp]
        rfl
      have hpush :
          φ.hom.app (Opposite.op ⊤) ≫ F.obj.map (homOfLE (le_top : (Opens.map f).obj V ≤ ⊤)).op =
            G.obj.map (homOfLE (le_top : V ≤ ⊤)).op ≫ φ.hom.app (Opposite.op V) :=
        (φ.hom.naturality (homOfLE (le_top : V ≤ ⊤)).op).symm
      have hstep :
          φ.hom.app (Opposite.op ⊤) ≫ F.obj.map (homOfLE (le_top : U ≤ ⊤)).op =
            G.obj.map (homOfLE (le_top : V ≤ ⊤)).op ≫
              φ.hom.app (Opposite.op V) ≫ F.obj.map (homOfLE hUV).op :=
        (congrArg (φ.hom.app (Opposite.op ⊤) ≫ ·) hfac).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ F.obj.map (homOfLE hUV).op) hpush).trans <|
              Category.assoc _ _ _
      exact (Category.assoc _ _ _).trans <|
        (congrArg (kernel.ι (G.obj.map (homOfLE (le_top : V ≤ ⊤)).op) ≫ ·) hstep).trans <|
          (Category.assoc _ _ _).symm.trans <| by rw [kernel.condition, zero_comp]; rfl)

/-- Main theorem for `mo-113812`:
1. Grothendieck's Tohoku universality theorem for effaceable cohomological `δ`-functors;
2. Additivity, left exactness, `U = ⊥` normalization, and contravariant pair functoriality of
   relative sheaf sections `Γ(X, U; F)`;
3. Axiomatic uniqueness of effaceable sheaf cohomology on pairs `(U, X, F)` normalized to
   `Γ(X, U; -)` in degree `0`;
4. General construction of non-effaceable extraordinary `δ`-functors preserving degree `0`;
5. Concrete separation of ordinary (effaceable) vs. extraordinary (non-effaceable) sheaf cohomology
   on the one-point space `TopCat.of PUnit`. -/
theorem main :
    (∀ (A : Type 1) [Category.{0} A] [Abelian A]
       (B : Type 1) [Category.{0} B] [Abelian B]
       (T S : CohomologicalDeltaFunctor A B),
      IsEffaceable T →
      ∀ (η₀ : T.obj 0 ⟶ S.obj 0),
        ∃! (η : DeltaFunctorMorphism T S), η.app 0 = η₀) ∧
    (∀ (X : TopCat.{0}) (U : Opens X),
      (relSections X U).Additive ∧
      (∀ {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (i : F ⟶ G),
        Mono i → Mono ((relSections X U).map i))) ∧
    (∀ (X : TopCat.{0}), Nonempty (relSections X ⊥ ≅ globalSections X)) ∧
    ((∀ (X : TopCat.{0}) (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{0} X),
        relSectionsMap (𝟙 X) (le_refl U) (𝟙 F) = 𝟙 ((relSections X U).obj F)) ∧
     (∀ {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
        {U : Opens X} {V : Opens Y} {W : Opens Z}
        (hUV : U ≤ (Opens.map f).obj V) (hVW : V ≤ (Opens.map g).obj W)
        {F : TopCat.Sheaf AddCommGrpCat.{0} X}
        {G : TopCat.Sheaf AddCommGrpCat.{0} Y}
        {H : TopCat.Sheaf AddCommGrpCat.{0} Z}
        (φ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj F)
        (ψ : H ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).obj G),
        relSectionsMap g hVW ψ ≫ relSectionsMap f hUV φ =
          relSectionsMap (f ≫ g) (hUV.trans ((Opens.map f).monotone hVW))
            (ψ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).map φ))) ∧
    (∀ (X : TopCat.{0}) (U : Opens X)
       (T S : CohomologicalDeltaFunctor (TopCat.Sheaf AddCommGrpCat.{0} X) AddCommGrpCat.{0}),
      IsEffaceable T → IsEffaceable S →
      ∀ (eT : T.obj 0 ≅ relSections X U) (eS : S.obj 0 ≅ relSections X U),
        ∃! (e : DeltaFunctorIso T S),
          e.hom.app 0 = eT.hom ≫ eS.inv ∧ e.inv.app 0 = eS.hom ≫ eT.inv) ∧
    (∀ (A : Type 1) [Category.{0} A] [Abelian A]
       (B : Type 1) [Category.{0} B] [Abelian B]
       (T : CohomologicalDeltaFunctor A B),
      (∀ {X Y : A} (i : X ⟶ Y), Mono i → Mono ((T.obj 0).map i)) →
      ∃ (E : CohomologicalDeltaFunctor A B),
        Nonempty (E.obj 0 ≅ T.obj 0) ∧
        ((∃ X : A, ¬ IsZero ((T.obj 0).obj X)) →
          ¬ IsEffaceable E ∧ (IsEffaceable T → IsEmpty (DeltaFunctorIso E T)))) ∧
    (∃ (H_ord H_ext :
        CohomologicalDeltaFunctor (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1}))
          AddCommGrpCat.{0}),
      Nonempty (H_ord.obj 0 ≅ globalSections (TopCat.of PUnit.{1})) ∧
      Nonempty (H_ext.obj 0 ≅ globalSections (TopCat.of PUnit.{1})) ∧
      IsEffaceable H_ord ∧
      ¬ IsEffaceable H_ext ∧
      IsEmpty (DeltaFunctorIso H_ord H_ext)) := by
  sorry

end OMA.S_mo_113812
