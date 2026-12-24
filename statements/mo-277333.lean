import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sheaves.Abelian

/-!
# Relative openness of non-zero stalks under Verdier duality

Source: https://mathoverflow.net/questions/277333

Let `X` be a complex manifold and `F` a bounded complex of `ℂ_X`-modules with constructible
cohomology. If the set `{x ∈ X | F_x ≠ 0}` is relatively open (open in its closure), is the
same true of `{x ∈ X | (D_X F)_x ≠ 0}`, where `D_X` is the Verdier dual functor?

On a connected complex manifold `X` of complex dimension `n`, the canonical complex orientation
identifies the Verdier dualizing complex `ω_X = a_X^! ℂ` with `ℂ_X[2n]`, so for any injective
resolution `I` of the constant sheaf `ℂ_X` and any bounded complex `F` of `ℂ_X`-modules, the
Verdier dual `D_X F = Rℋom_{ℂ_X}(F, ω_X)` is represented by the internal sheaf-Hom complex
`ℋom^•_{ℂ_X}(F, I[2n])` (independent of `I` up to chain homotopy equivalence).
-/

namespace OMA.S_mo_277333

open CategoryTheory TopologicalSpace Opposite

/-- The category of sheaves of `ℂ`-modules (`ℂ_X`-modules) on a topological space `X`. -/
abbrev CSheaf (X : TopCat.{0}) : Type 1 :=
  TopCat.Sheaf (ModuleCat.{0} ℂ) X

/-- The constant sheaf `M_X` on `X` associated to a `ℂ`-module `M`. -/
noncomputable def constantCSheaf (X : TopCat.{0}) (M : ModuleCat.{0} ℂ) : CSheaf X :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)).obj M

/-- Inverse-image restriction of a `ℂ_X`-module `G` along the subspace inclusion `S ↪ X`. -/
noncomputable def restrictCSheaf {X : TopCat.{0}} (G : CSheaf X) (S : Set X) :
    CSheaf (TopCat.of S) :=
  (TopCat.Sheaf.pullback (ModuleCat.{0} ℂ)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).obj G

/-- A cochain complex `F` of `ℂ_X`-modules is bounded if `F^k` vanishes outside `[a, b]`. -/
def IsBoundedComplex {X : TopCat.{0}} (F : CochainComplex (CSheaf X) ℤ) : Prop :=
  ∃ a b : ℤ, ∀ k : ℤ, (k < a ∨ b < k) → Limits.IsZero (F.X k)

/-- A closed complex-analytic subset of a complex `n`-manifold `X`: a closed subset locally cut
out by finitely many holomorphic functions. -/
def IsClosedAnalyticSubset (n : ℕ) (X : TopCat.{0})
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) X] (Z : Set X) : Prop :=
  IsClosed Z ∧
    ∀ x : X, ∃ (U : Set X) (m : ℕ) (f : Fin m → X → ℂ),
      IsOpen U ∧ x ∈ U ∧
      (∀ j : Fin m,
        MDifferentiableOn (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin n)))
          (modelWithCornersSelf ℂ ℂ) (f j) U) ∧
      Z ∩ U = {y : X | y ∈ U ∧ ∀ j : Fin m, f j y = 0}

/-- A locally finite complex-analytic stratification of a complex `n`-manifold `X` into pairwise
disjoint locally closed strata satisfying the frontier condition and with closed complex-analytic
closures and boundaries. -/
def IsComplexAnalyticStratification (n : ℕ) (X : TopCat.{0})
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) X] {ι : Type} (S : ι → Set X) : Prop :=
  (∀ i j : ι, i ≠ j → Disjoint (S i) (S j)) ∧
    (⋃ i : ι, S i) = Set.univ ∧
    LocallyFinite S ∧
    (∀ i j : ι, (S i ∩ closure (S j)).Nonempty → S i ⊆ closure (S j)) ∧
    ∀ i : ι,
      IsLocallyClosed (S i) ∧
      IsClosedAnalyticSubset n X (closure (S i)) ∧
      IsClosedAnalyticSubset n X (closure (S i) \ S i)

/-- A `ℂ_X`-module `G` is locally constant with finite-dimensional stalks along a subset `T ⊆ X`
if `G|_T` is locally isomorphic to the constant sheaf `(ℂ^d)_V` on an open neighborhood `V` of
each point of `T`. -/
def IsLocallyConstantFiniteDimOn {X : TopCat.{0}} (G : CSheaf X) (T : Set X) : Prop :=
  ∀ t : T, ∃ (V : Opens (TopCat.of T)) (d : ℕ),
    t ∈ V ∧
    Nonempty (restrictCSheaf (restrictCSheaf G T) (V : Set (TopCat.of T)) ≅
      constantCSheaf (TopCat.of (V : Set (TopCat.of T))) (ModuleCat.of ℂ (Fin d → ℂ)))

/-- A cochain complex `F` of `ℂ_X`-modules has `ℂ`-constructible cohomology (Kashiwara-Schapira,
Def. 8.5.6) if `X` admits a complex-analytic stratification along whose strata every cohomology
sheaf `ℋ^k(F)` is locally constant of finite rank. -/
def HasConstructibleCohomology (n : ℕ) {X : TopCat.{0}}
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) X] (F : CochainComplex (CSheaf X) ℤ) : Prop :=
  ∃ (ι : Type) (S : ι → Set X),
    IsComplexAnalyticStratification n X S ∧
    ∀ (k : ℤ) (i : ι), IsLocallyConstantFiniteDimOn (F.homology k) (S i)

/-- Restriction of natural transformations along `Over.map f` as a `ℂ`-linear map. -/
def whiskerOverLinear {X : TopCat.{0}} (A B : CSheaf X) {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) :
    ((Over.forget U.unop).op ⋙ A.obj ⟶ (Over.forget U.unop).op ⋙ B.obj) →ₗ[ℂ]
      ((Over.forget V.unop).op ⋙ A.obj ⟶ (Over.forget V.unop).op ⋙ B.obj) where
  toFun α := Functor.whiskerLeft (Over.map f.unop).op α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The internal sheaf Hom `ℋom_{ℂ_X}(A, B)` of two `ℂ_X`-modules `A` and `B`. -/
def internalCSheafHom {X : TopCat.{0}} (A B : CSheaf X) : CSheaf X where
  obj :=
    { obj := fun U =>
        ModuleCat.of ℂ ((Over.forget U.unop).op ⋙ A.obj ⟶ (Over.forget U.unop).op ⋙ B.obj)
      map := fun f => ModuleCat.ofHom (whiskerOverLinear A B f) }
  property :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} ℂ)) _).mpr
      (Presheaf.IsSheaf.hom A.obj B.obj B.property)

/-- Functoriality `ℋom_{ℂ_X}(A', B) ⟶ ℋom_{ℂ_X}(A, B')` in `f : A ⟶ A'` and `g : B ⟶ B'`. -/
def internalCSheafHomMap {X : TopCat.{0}} {A A' B B' : CSheaf X}
    (f : A ⟶ A') (g : B ⟶ B') :
    internalCSheafHom A' B ⟶ internalCSheafHom A B' :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        { toFun := fun α =>
            Functor.whiskerLeft (Over.forget U.unop).op f.hom ≫ α ≫
              Functor.whiskerLeft (Over.forget U.unop).op g.hom
          map_add' := fun _ _ =>
            (congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
              (Preadditive.comp_add _ _ _ _ _ _)
          map_smul' := fun c _ =>
            (congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ c _ _)).trans
              (Linear.comp_smul _ _ _ _ c _) }
      naturality := fun _ _ _ => rfl }

/-- The dualizing complex `ω_X = ℂ_X[2n]` represented by shifting a `ℤ`-extended injective
resolution `I` of `ℂ_X` by `2n`. -/
noncomputable def dualizingComplex (n : ℕ) {X : TopCat.{0}}
    (I : InjectiveResolution (constantCSheaf X (ModuleCat.of ℂ ℂ))) :
    CochainComplex (CSheaf X) ℤ :=
  (I.cocomplex.extend ComplexShape.embeddingUpNat)⟦(2 : ℤ) * (n : ℤ)⟧

/-- Internal sheaf-Hom object `ℋom^m_{ℂ_X}(F, K) = ∏_p ℋom_{ℂ_X}(F^p, K^{p+m})` in degree `m`. -/
noncomputable def internalHomObj {X : TopCat.{0}}
    (F K : CochainComplex (CSheaf X) ℤ) (m : ℤ) : CSheaf X :=
  Limits.piObj fun p : ℤ => internalCSheafHom (F.X p) (K.X (p + m))

/-- Differential `d^m : ℋom^m_{ℂ_X}(F, K) ⟶ ℋom^{m+1}_{ℂ_X}(F, K)` with components
`(d^m φ)_p = d_K^{p+m} ∘ φ_p - (-1)^m φ_{p+1} ∘ d_F^p`. -/
noncomputable def internalHomNext {X : TopCat.{0}}
    (F K : CochainComplex (CSheaf X) ℤ) (m : ℤ) :
    internalHomObj F K m ⟶ internalHomObj F K (m + 1) :=
  Limits.Pi.lift fun p : ℤ =>
    Limits.Pi.π (fun q : ℤ => internalCSheafHom (F.X q) (K.X (q + m))) p ≫
        internalCSheafHomMap (𝟙 (F.X p)) (K.d (p + m) (p + (m + 1))) -
      (m.negOnePow : ℤ) •
        (Limits.Pi.π (fun q : ℤ => internalCSheafHom (F.X q) (K.X (q + m))) (p + 1) ≫
          internalCSheafHomMap (F.d p (p + 1))
            (eqToHom (congrArg K.X ((add_assoc p 1 m).trans (congrArg (p + ·) (add_comm 1 m))))))

/-- The Verdier dual cochain complex `D_X F = ℋom^•_{ℂ_X}(F, I[2n])` of a bounded complex `F` of
`ℂ_X`-modules on a connected complex `n`-manifold `X`. -/
noncomputable def verdierDual (n : ℕ) {X : TopCat.{0}}
    (F : CochainComplex (CSheaf X) ℤ)
    (I : InjectiveResolution (constantCSheaf X (ModuleCat.of ℂ ℂ))) :
    CochainComplex (CSheaf X) ℤ :=
  let K := dualizingComplex n I
  CochainComplex.of
    (fun m : ℤ => internalHomObj F K m)
    (fun m : ℤ => internalHomNext F K m)
    (fun m : ℤ =>
      Limits.Pi.hom_ext _ _ fun p : ℤ =>
        let hr : internalCSheafHomMap (𝟙 (F.X p)) (K.d (p + m) (p + (m + 1))) ≫
            internalCSheafHomMap (𝟙 (F.X p)) (K.d (p + (m + 1)) (p + (m + 1 + 1))) = 0 :=
          ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
            ModuleCat.hom_ext (LinearMap.ext fun α =>
              NatTrans.ext (funext fun W =>
                (Category.id_comp _).trans <|
                  (Category.id_comp _).trans <|
                    (Category.assoc (α.app W) _ _).trans <|
                      (congrArg (α.app W ≫ ·)
                        (congrArg (fun t : K.X (p + m) ⟶ K.X (p + (m + 1 + 1)) =>
                          t.hom.app (op W.unop.left))
                          (K.d_comp_d (p + m) (p + (m + 1)) (p + (m + 1 + 1))))).trans
                        Limits.comp_zero))))
        let hl : ∀ {B₀ B₁ B₂ : CSheaf X} (e₀ : B₀ ⟶ B₁) (e₁ : B₁ ⟶ B₂),
            internalCSheafHomMap (F.d (p + 1) (p + 1 + 1)) e₀ ≫
              internalCSheafHomMap (F.d p (p + 1)) e₁ = 0 :=
          fun e₀ e₁ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
            ModuleCat.hom_ext (LinearMap.ext fun α =>
              NatTrans.ext (funext fun W =>
                let f₀ := (F.d p (p + 1)).hom.app (op W.unop.left)
                let f₁ := (F.d (p + 1) (p + 1 + 1)).hom.app (op W.unop.left)
                let rest := α.app W ≫ e₀.hom.app (op W.unop.left)
                (congrArg (· ≫ e₁.hom.app (op W.unop.left))
                  ((Category.assoc f₀ f₁ rest).symm.trans <|
                    (congrArg (· ≫ rest)
                      (congrArg (fun t : F.X p ⟶ F.X (p + 1 + 1) =>
                        t.hom.app (op W.unop.left))
                        (F.d_comp_d p (p + 1) (p + 1 + 1)))).trans
                      Limits.zero_comp)).trans
                  Limits.zero_comp))))
        let hc : ∀ {i₀ i₁ j₀ j₁ : ℤ} (h₀ : i₀ = j₀) (h₁ : i₁ = j₁),
            internalCSheafHomMap (F.d p (p + 1)) (eqToHom (congrArg K.X h₀)) ≫
                internalCSheafHomMap (𝟙 (F.X p)) (K.d j₀ j₁) =
              internalCSheafHomMap (𝟙 (F.X (p + 1))) (K.d i₀ i₁) ≫
                internalCSheafHomMap (F.d p (p + 1)) (eqToHom (congrArg K.X h₁)) :=
          fun {i₀ i₁ _ _} h₀ h₁ => match h₀, h₁ with
            | rfl, rfl => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
                ModuleCat.hom_ext (LinearMap.ext fun α =>
                  NatTrans.ext (funext fun W =>
                    let fp := (F.d p (p + 1)).hom.app (op W.unop.left)
                    let kd := (K.d i₀ i₁).hom.app (op W.unop.left)
                    let aW := α.app W
                    (Category.id_comp (fp ≫ (aW ≫ 𝟙 _) ≫ kd)).trans <|
                      (congrArg (fp ≫ ·) (congrArg (· ≫ kd) (Category.comp_id aW))).trans <|
                        (congrArg (fp ≫ ·) (Category.comp_id (aW ≫ kd)).symm).trans <|
                          (congrArg (fp ≫ ·) (Category.id_comp ((aW ≫ kd) ≫ 𝟙 _)).symm).trans
                            (Category.assoc fp (𝟙 _ ≫ aW ≫ kd) (𝟙 _))))))
        (Category.assoc _ _ _).trans <|
          (congrArg (internalHomNext F K m ≫ ·) (Limits.Pi.lift_π _ p)).trans <|
            (Preadditive.comp_sub _ _ _).trans <|
              (congrArg₂ Sub.sub
                ((Category.assoc _ _ _).symm.trans <|
                  (congrArg (· ≫ _) (Limits.Pi.lift_π _ p)).trans <|
                    (Preadditive.sub_comp _ _ _).trans <|
                      (congrArg₂ Sub.sub
                        ((Category.assoc _ _ _).trans <|
                          (congrArg (_ ≫ ·) hr).trans Limits.comp_zero)
                        ((Preadditive.zsmul_comp _ _ _).trans <|
                          congrArg ((m.negOnePow : ℤ) • ·)
                            ((Category.assoc _ _ _).trans
                              (congrArg (_ ≫ ·)
                                (hc ((add_assoc p 1 m).trans (congrArg (p + ·) (add_comm 1 m)))
                                  ((add_assoc p 1 (m + 1)).trans
                                    (congrArg (p + ·) (add_comm 1 (m + 1))))))))).trans
                        (zero_sub _))
                ((Preadditive.comp_zsmul _ _ _).trans <|
                  (congrArg (((m + 1).negOnePow : ℤ) • ·)
                    ((Category.assoc _ _ _).symm.trans <|
                      (congrArg (· ≫ _) (Limits.Pi.lift_π _ (p + 1))).trans <|
                        (Preadditive.sub_comp _ _ _).trans <|
                          (congrArg₂ Sub.sub
                            (Category.assoc _ _ _)
                            ((Preadditive.zsmul_comp _ _ _).trans <|
                              (congrArg ((m.negOnePow : ℤ) • ·)
                                ((Category.assoc _ _ _).trans <|
                                  (congrArg (_ ≫ ·) (hl _ _)).trans Limits.comp_zero)).trans
                                (smul_zero _))).trans
                            (sub_zero _))).trans <|
                    (congrArg (fun k : ℤ => k • _)
                      (congrArg Units.val (Int.negOnePow_succ m))).trans
                      (neg_smul (m.negOnePow : ℤ) _))).trans <|
                (sub_neg_eq_add _ _).trans <|
                  (neg_add_cancel _).trans Limits.zero_comp.symm)

/-- The set `{x ∈ X | F_x ≠ 0}` of points at which the stalk of `F` is non-acyclic. -/
def nonZeroStalkSet {X : TopCat.{0}} (F : CochainComplex (CSheaf X) ℤ) : Set X :=
  {x : X | ∃ k : ℤ,
    ¬ Limits.IsZero ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).obj (F.homology k).obj)}

/-- A subset `S ⊆ X` is relatively open if it is open in its closure `closure S`. -/
def IsRelativelyOpen {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsOpen ((Subtype.val : closure S → X) ⁻¹' S)

theorem main :
    ∀ (n : ℕ) (X : TopCat.{0}) [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℂ (Fin n)) X]
      [IsManifold (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin n))) (⊤ : ℕ∞) X]
      (F : CochainComplex (CSheaf X) ℤ)
      (I : InjectiveResolution (constantCSheaf X (ModuleCat.of ℂ ℂ))),
      IsBoundedComplex F →
      HasConstructibleCohomology n F →
      IsRelativelyOpen (nonZeroStalkSet F) →
      IsRelativelyOpen (nonZeroStalkSet (verdierDual n F I)) := by
  sorry

end OMA.S_mo_277333
