import Mathlib

/-!
# Auslander transpose as a derived functor via Kan extension

Source: https://mathoverflow.net/questions/509802

Let $R$ be a (possibly noncommutative) ring, $\mathcal{A}$ the category of finitely
presentable right $R$-modules, $\mathcal{B}$ the category of left $R$-modules,
$\mathcal{C}$ the category of 2-term chain complexes in $\mathcal{A}$, and $\mathcal{D}$
the localization of $\mathcal{C}$ with respect to morphisms inducing isomorphisms in $H_0$.
Let $T : \mathcal{C}^{\mathrm{op}} \to \mathcal{B}$ be defined by
$T(A_1 \to A_0) = H^1(\mathrm{Hom}_R(A, R)) = \mathrm{coker}(\mathrm{Hom}_R(A_0, R) \to \mathrm{Hom}_R(A_1, R))$.

We formalize the answers to all three questions in the post:
1. Any left Kan extension $\mathbf{R}T : \mathcal{D}^{\mathrm{op}} \to \mathcal{B}$ of $T$ along
   $\mathcal{C}^{\mathrm{op}} \to \mathcal{D}^{\mathrm{op}}$ vanishes identically, and in particular
   fails to compute the Auslander transpose (e.g. for $R = \mathbb{Z}$ and $M = \mathbb{Z}/2\mathbb{Z}$).
2. Consequently, $\mathbf{R}T$ is not an absolute left Kan extension: postcomposing $\mathbf{R}T$
   with the canonical quotient functor $S : \mathcal{B} \to \underline{\mathcal{B}}$ to the stable
   module category does not produce a left Kan extension of $S \circ T$.
3. Replacing $\mathcal{B}$ with the stable module category $\underline{\mathcal{B}}$ makes a
   difference: for every ring $R$, the pointwise left Kan extension of $S \circ T$ along
   $\mathcal{C}^{\mathrm{op}} \to \mathcal{D}^{\mathrm{op}}$ exists and computes the Auslander
   transpose of $M$ in $\underline{\mathcal{B}}$ at every $0 \to M$.
-/

open CategoryTheory Opposite

namespace OMA.S_mo_509802

/-- Finitely presentable right `R`-modules (left `Rᵐᵒᵖ`-modules). -/
structure FPMod (R : Type) [Ring R] where
  toModuleCat : ModuleCat.{0} Rᵐᵒᵖ
  fp : Module.FinitePresentation Rᵐᵒᵖ toModuleCat

instance (R : Type) [Ring R] (M : FPMod R) : Module.FinitePresentation Rᵐᵒᵖ M.toModuleCat :=
  M.fp

instance (R : Type) [Ring R] : Category.{0} (FPMod R) where
  Hom A B := A.toModuleCat ⟶ B.toModuleCat
  id A := 𝟙 A.toModuleCat
  comp f g := f ≫ g

/-- The zero finitely presentable right `R`-module. -/
def FPMod.zero (R : Type) [Ring R] : FPMod R where
  toModuleCat := ModuleCat.of Rᵐᵒᵖ PUnit
  fp := inferInstance

/-- Two-term chain complexes `X₁ → X₀` in `FPMod R`. -/
structure TwoTermComplex (R : Type) [Ring R] where
  X1 : FPMod R
  X0 : FPMod R
  d : X1 ⟶ X0

/-- Morphisms of two-term chain complexes. -/
structure TwoTermComplexHom {R : Type} [Ring R] (A B : TwoTermComplex R) where
  f1 : A.X1 ⟶ B.X1
  f0 : A.X0 ⟶ B.X0
  comm : f1 ≫ B.d = A.d ≫ f0

instance (R : Type) [Ring R] : Category.{0} (TwoTermComplex R) where
  Hom := TwoTermComplexHom
  id A := ⟨𝟙 A.X1, 𝟙 A.X0, by simp⟩
  comp f g := ⟨f.f1 ≫ g.f1, f.f0 ≫ g.f0, by
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩

/-- Inclusion of `M : FPMod R` as the two-term complex `0 → M`. -/
def zeroToMod {R : Type} [Ring R] (M : FPMod R) : TwoTermComplex R where
  X1 := FPMod.zero R
  X0 := M
  d := ModuleCat.ofHom 0

/-- `H₀` of a two-term complex `X₁ → X₀` as a right `R`-module. -/
abbrev h0Obj {R : Type} [Ring R] (A : TwoTermComplex R) : Type :=
  A.X0.toModuleCat ⧸ LinearMap.range A.d.hom

/-- The `H₀` map induced by a morphism of two-term complexes. -/
def h0Map {R : Type} [Ring R] {A B : TwoTermComplex R} (f : A ⟶ B) :
    h0Obj A →ₗ[Rᵐᵒᵖ] h0Obj B :=
  Submodule.mapQ (LinearMap.range A.d.hom) (LinearMap.range B.d.hom) f.f0.hom (by
    rintro x ⟨y, rfl⟩
    refine ⟨f.f1.hom y, ?_⟩
    have h := congrArg (fun φ : A.X1.toModuleCat ⟶ B.X0.toModuleCat => φ.hom y) f.comm
    change B.d.hom (f.f1.hom y) = f.f0.hom (A.d.hom y)
    have h1 : (f.f1 ≫ B.d : A.X1.toModuleCat ⟶ B.X0.toModuleCat).hom y = B.d.hom (f.f1.hom y) := rfl
    have h2 : (A.d ≫ f.f0 : A.X1.toModuleCat ⟶ B.X0.toModuleCat).hom y = f.f0.hom (A.d.hom y) := rfl
    exact h1.symm.trans h |>.trans h2)

/-- Morphisms inducing an isomorphism on `H₀`. -/
def h0IsoMorphisms (R : Type) [Ring R] : MorphismProperty (TwoTermComplex R) :=
  fun {_ _} f => Function.Bijective (h0Map f)

/-- Projective presentation of a finitely presentable right `R`-module `M`. -/
structure ProjectivePresentation {R : Type} [Ring R] (M : FPMod R) where
  complex : TwoTermComplex R
  proj1 : Module.Projective Rᵐᵒᵖ complex.X1.toModuleCat
  proj0 : Module.Projective Rᵐᵒᵖ complex.X0.toModuleCat
  h0Equiv : h0Obj complex ≃ₗ[Rᵐᵒᵖ] M.toModuleCat

/-- Right `R`-linear maps `M →ₗ[Rᵐᵒᵖ] R` as a left `R`-module. -/
abbrev DualLeftMod {R : Type} [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Type :=
  M →ₗ[Rᵐᵒᵖ] R

/-- Contravariant dual map `DualLeftMod B →ₗ[R] DualLeftMod A`. -/
def dualMap {R : Type} [Ring R] {A B : FPMod R} (f : A ⟶ B) :
    DualLeftMod (R := R) B.toModuleCat →ₗ[R] DualLeftMod (R := R) A.toModuleCat where
  toFun φ := φ.comp f.hom
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- The functor `T : Cᵒᵖ ⥤ ModuleCat R`, `T(A₁ → A₀) = coker(Hom_R(A₀, R) → Hom_R(A₁, R))`. -/
def T (R : Type) [Ring R] : (TwoTermComplex R)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj A := ModuleCat.of R
    (DualLeftMod (R := R) A.unop.X1.toModuleCat ⧸ LinearMap.range (dualMap A.unop.d))
  map {A B} f := ModuleCat.ofHom (Submodule.mapQ
    (LinearMap.range (dualMap A.unop.d)) (LinearMap.range (dualMap B.unop.d))
    (dualMap f.unop.f1) (by
      rintro φ ⟨ψ, rfl⟩
      refine ⟨dualMap f.unop.f0 ψ, ?_⟩
      ext x
      have h := congrArg (fun g : B.unop.X1.toModuleCat ⟶ A.unop.X0.toModuleCat => g.hom x)
        f.unop.comm
      have h1 : (f.unop.f1 ≫ A.unop.d : B.unop.X1.toModuleCat ⟶ A.unop.X0.toModuleCat).hom x =
          A.unop.d.hom (f.unop.f1.hom x) := rfl
      have h2 : (B.unop.d ≫ f.unop.f0 : B.unop.X1.toModuleCat ⟶ A.unop.X0.toModuleCat).hom x =
          f.unop.f0.hom (B.unop.d.hom x) := rfl
      exact congrArg ψ (h1.symm.trans h |>.trans h2).symm))
  map_id A := by
    apply ModuleCat.hom_ext
    ext x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- Morphisms in `ModuleCat R` factoring through a projective left `R`-module. -/
def FactorsThroughProjective {R : Type} [Ring R] {X Y : ModuleCat.{0} R} (f : X ⟶ Y) : Prop :=
  ∃ (P : ModuleCat.{0} R) (_ : Module.Projective R P) (g : X ⟶ P) (h : P ⟶ Y), f = g ≫ h

/-- The stable congruence on `ModuleCat R`: `f ~ g` iff `f - g` factors through a projective. -/
def stableHomRel (R : Type) [Ring R] : HomRel (ModuleCat.{0} R) :=
  fun _ _ f g => FactorsThroughProjective (f - g)

/-- The stable congruence relation on `ModuleCat R` forms a categorical `Congruence`. -/
instance (R : Type) [Ring R] : Congruence (stableHomRel R) where
  equivalence := {
    refl := fun f => ⟨ModuleCat.of R PUnit, inferInstance, 0, 0, by simp⟩
    symm := fun ⟨P, hP, g, h, hfg⟩ => ⟨P, hP, g, -h, by
      rw [← neg_sub, hfg]; simp⟩
    trans := fun {a b c} ⟨P₁, hP₁, g₁, h₁, h₁eq⟩ ⟨P₂, hP₂, g₂, h₂, h₂eq⟩ => by
      refine ⟨ModuleCat.of R (P₁ × P₂), inferInstance,
        ModuleCat.ofHom (LinearMap.prod g₁.hom g₂.hom),
        ModuleCat.ofHom (h₁.hom.comp (LinearMap.fst R P₁ P₂) + h₂.hom.comp (LinearMap.snd R P₁ P₂)),
        ?_⟩
      apply ModuleCat.hom_ext
      ext x
      have h1 : a.hom x - b.hom x = h₁.hom (g₁.hom x) := congrArg (fun φ => φ.hom x) h₁eq
      have h2 : b.hom x - c.hom x = h₂.hom (g₂.hom x) := congrArg (fun φ => φ.hom x) h₂eq
      change a.hom x - c.hom x = h₁.hom (g₁.hom x) + h₂.hom (g₂.hom x)
      rw [← h1, ← h2]
      abel
  }
  comp_left := by
    intro X Y Z f g g' ⟨P, hP, u, v, huv⟩
    exact ⟨P, hP, f ≫ u, v, by rw [← Preadditive.comp_sub, huv, Category.assoc]⟩
  comp_right := by
    intro X Y Z f f' g ⟨P, hP, u, v, huv⟩
    exact ⟨P, hP, u, v ≫ g, by rw [← Preadditive.sub_comp, huv, Category.assoc]⟩

/-- The stable module category `Mod(R) / Proj`. -/
abbrev StableModCat (R : Type) [Ring R] :=
  CategoryTheory.Quotient (stableHomRel R)

/-- The canonical quotient functor `S : ModuleCat R ⥤ StableModCat R`. -/
abbrev stableQuotient (R : Type) [Ring R] : ModuleCat.{0} R ⥤ StableModCat R :=
  CategoryTheory.Quotient.functor (stableHomRel R)

/-- Main theorem answering all three questions of MO 509802:
1. Every left Kan extension `RT` of `T` along `Cᵒᵖ ⥤ Dᵒᵖ` is identically zero (`Subsingleton`),
   and fails to compute the Auslander transpose (witnessed by `R = ℤ`, `M = ℤ / 2ℤ`).
2. `RT` fails to be an absolute left Kan extension: postcomposing `RT` with `stableQuotient R`
   does not yield a left Kan extension of `T ⋙ stableQuotient R`.
3. Over `StableModCat R`, for every ring `R` and localization `Q`, a pointwise left Kan extension
   `RTs` of `T ⋙ stableQuotient R` along `Q.op` exists and computes the Auslander transpose of
   every `M : FPMod R` (with respect to every projective presentation of `M`) in `StableModCat R`. -/
theorem main :
    (∀ (R : Type) [Ring R] (D : Type 1) [Category.{0} D]
        (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)],
        (∃ (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT),
          Nonempty ((Functor.LeftExtension.mk RT α).IsPointwiseLeftKanExtension) ∧
          RT.IsLeftKanExtension α) ∧
        ∀ (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT),
          RT.IsLeftKanExtension α → ∀ d : Dᵒᵖ, Subsingleton (RT.obj d)) ∧
    (∃ (R : Type) (_ : Ring R) (M : FPMod R),
        ∀ (D : Type 1) [Category.{0} D]
          (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
          (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT),
          RT.IsLeftKanExtension α →
          (∀ (P : ProjectivePresentation M),
            ¬ Nonempty ((T R).obj (op P.complex) ≅ RT.obj (op (Q.obj (zeroToMod M))))) ∧
          ¬ (RT ⋙ stableQuotient R).IsLeftKanExtension (Functor.whiskerRight α (stableQuotient R))) ∧
    (∀ (R : Type) [Ring R] (D : Type 1) [Category.{0} D]
        (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)],
        ∃ (RTs : Dᵒᵖ ⥤ StableModCat R) (αs : T R ⋙ stableQuotient R ⟶ Q.op ⋙ RTs),
          Nonempty ((Functor.LeftExtension.mk RTs αs).IsPointwiseLeftKanExtension) ∧
          RTs.IsLeftKanExtension αs ∧
          ∀ (M : FPMod R) (P : ProjectivePresentation M),
            Nonempty (RTs.obj (op (Q.obj (zeroToMod M))) ≅
              (stableQuotient R).obj ((T R).obj (op P.complex)))) := by
  sorry

end OMA.S_mo_509802
