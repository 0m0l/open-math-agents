import Mathlib

/-!
# Does the category of G-spectra know G?

Source: https://mathoverflow.net/questions/236375
Credit: @qadmium
The author's local-systems motivation (comment 585112) gives actions of discrete groups in the ∞-category of spectra. Use the localization of sequential Ω-spectra at level equivalences (Kuhn, arXiv:0802.0510, §2; Barnea–Harpaz–Horel, arXiv:1507.01564, Prop. 2.4.9). E¹-homotopy records natural equivalence. Evaluation is at the single object of BG.
-/

namespace OMA.S_mo_236375

open Topology AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory Simplicial

noncomputable section

def postLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ) (p : GenLoop (Fin n) X x) :
    GenLoop (Fin n) Y (f x) :=
  ⟨f.comp p.val, fun t ht => congrArg f (p.property t ht)⟩

def induced {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ) :
    HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) Y (f x) :=
  Quotient.map (postLoop f x n) fun a b h =>
    ContinuousMap.HomotopicRel.comp_continuousMap
      (show a.val.HomotopicRel b.val (Cube.boundary (Fin n)) from h) f

structure OmegaSpectrum where
  space : ℕ → TopCat.{0}
  compactlyGenerated : ∀ i, CompactlyGeneratedSpace (space i)
  base : ∀ i, space i
  structureMap : ∀ i, C(space i, Path (base (i + 1)) (base (i + 1)))
  based : ∀ i, structureMap i (base i) = Path.refl (base (i + 1))
  weakEquivalence : ∀ i (x : space i) (n : ℕ),
    Function.Bijective (induced (structureMap i) x n)

structure SpectrumMap (X Y : OmegaSpectrum) where
  level : ∀ i, C(X.space i, Y.space i)
  based : ∀ i, level i (X.base i) = Y.base i
  commutes : ∀ i (x : X.space i) (t : unitInterval),
    Y.structureMap i (level i x) t = level (i + 1) (X.structureMap i x t)

instance : Category OmegaSpectrum where
  Hom := SpectrumMap
  id X := ⟨fun i => ContinuousMap.id (X.space i), fun _ => rfl, fun _ _ _ => rfl⟩
  comp f g :=
    { level := fun i => (g.level i).comp (f.level i)
      based := fun i => by rw [ContinuousMap.comp_apply, f.based, g.based]
      commutes := fun i x t => by
        rw [ContinuousMap.comp_apply, g.commutes, f.commutes, ContinuousMap.comp_apply] }
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

def LevelEquivalence {X Y : OmegaSpectrum} (f : X ⟶ Y) : Prop :=
  ∀ i (x : X.space i) (n : ℕ), Function.Bijective (induced (f.level i) x n)

def endpoint {X : SSet.{1}} (i : WalkingIso.{1}) : X ⟶ nerve WalkingIso.{1} :=
  SSet.const (nerveEquiv.symm i)

def EHomotopic {X Z : SSet.{1}} (f g : X ⟶ Z) : Prop :=
  ∃ H : X ⨯ nerve WalkingIso.{1} ⟶ Z,
    prod.lift (𝟙 X) (endpoint WalkingIso.zero) ≫ H = f ∧
    prod.lift (𝟙 X) (endpoint WalkingIso.one) ≫ H = g

def InvertsLevelEquivalences {Z : SSet.{1}} (L : nerve OmegaSpectrum ⟶ Z) : Prop :=
  ∀ {X Y : OmegaSpectrum} (f : X ⟶ Y), LevelEquivalence f →
    ∃ e : nerve WalkingIso.{1} ⟶ Z,
      L.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f) =
        e.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ WalkingIso.iso.hom)

def PresentsSpectra (Sp : SSet.{1}) : Prop :=
  SSet.Quasicategory Sp ∧
    ∃ L : nerve OmegaSpectrum ⟶ Sp, InvertsLevelEquivalences L ∧
      ∀ Z : SSet.{1}, SSet.Quasicategory Z →
        (∀ f : nerve OmegaSpectrum ⟶ Z, InvertsLevelEquivalences f →
          ∃ g : Sp ⟶ Z, EHomotopic (L ≫ g) f) ∧
        (∀ g h : Sp ⟶ Z, EHomotopic (L ≫ g) (L ≫ h) → EHomotopic g h)

abbrev BG (G : Type) [Group G] := nerve (SingleObj (ULift.{1} G))

abbrev Actions (G : Type) [Group G] (Sp : SSet.{1}) := (ihom (BG G)).obj Sp

def forgetAction (G : Type) [Group G] (Sp : SSet.{1}) : Actions G Sp ⟶ Sp :=
  let pt : Actions G Sp ⟶ BG G :=
    SSet.const (nerveEquiv.symm (SingleObj.star (ULift.{1} G)))
  CartesianMonoidalCategory.lift pt (𝟙 _) ≫ (ihom.ev (BG G)).app Sp

def EquivalentOverSpectra (G H : Type) [Group G] [Group H] (Sp : SSet.{1}) : Prop :=
  ∃ (F : Actions G Sp ⟶ Actions H Sp) (R : Actions H Sp ⟶ Actions G Sp),
    EHomotopic (F ≫ R) (𝟙 _) ∧ EHomotopic (R ≫ F) (𝟙 _) ∧
    EHomotopic (F ≫ forgetAction H Sp) (forgetAction G Sp)

theorem main :
    ∀ (G H : Type) [Group G] [Group H] (Sp : SSet.{1}),
      PresentsSpectra Sp → EquivalentOverSpectra G H Sp → Nonempty (G ≃* H) := by
  sorry

end

end OMA.S_mo_236375
