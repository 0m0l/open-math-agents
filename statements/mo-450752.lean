import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Ample line bundles and compactificatiions

Source: https://mathoverflow.net/questions/450752

Let `X` be a Noetherian scheme over `ℂ` and `L` an ample line bundle on `X`.
Suppose that for every integer `k`, `dim_ℂ H^0(X, L^k) < ∞`. Then for sufficiently
large integers `n`, there is a well-defined immersion of `X` into the projective
space `ℙ(H^0(X, L^n)*)`. Let `X_n` be the closure of the image of `X` in this
projective space. Is it true that `X_n ≃ X_{n+1} ≃ ⋯`?
-/

namespace OMA.S_mo_450752

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

/-- Total-degree homogeneous grading of `ℂ[Z_0, ..., Z_{d-1}]`. -/
noncomputable abbrev polyGrading (d : ℕ) : ℕ → Submodule ℂ (MvPolynomial (Fin d) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin d) ℂ

/-- Projective space `ℙ^{d-1}_ℂ = Proj ℂ[Z_0, ..., Z_{d-1}]`. -/
noncomputable def projSpace (d : ℕ) : Scheme.{0} :=
  @Proj _ _ _ _ _ (polyGrading d) MvPolynomial.gradedAlgebra

/-- Standard affine open `D_+(Z_i)` of `ℙ^{d-1}_ℂ`. -/
noncomputable def projBasicOpen (d : ℕ) (i : Fin d) : (projSpace d).Opens :=
  @ProjectiveSpectrum.basicOpen _ _ _ _ _ (polyGrading d) MvPolynomial.gradedAlgebra
    (MvPolynomial.X i)

/-- Standard affine chart isomorphism `D_+(Z_i) ≅ Spec (ℂ[Z_0, ..., Z_{d-1}]_{(Z_i)})`. -/
noncomputable def projChartIso (d : ℕ) (i : Fin d) :
    letI : GradedAlgebra (polyGrading d) := MvPolynomial.gradedAlgebra
    (projBasicOpen d i : Scheme.{0}) ≅
      Spec (CommRingCat.of
        (HomogeneousLocalization.Away (polyGrading d) (MvPolynomial.X i))) :=
  letI : GradedAlgebra (polyGrading d) := MvPolynomial.gradedAlgebra
  Proj.basicOpenIsoSpec (polyGrading d) (MvPolynomial.X i)
    ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).mpr
      (MvPolynomial.isHomogeneous_X ℂ i))
    Nat.one_pos

/-- Canonical ring homomorphism `ℂ →+* Γ(X, U)` for a scheme `(X, π)` over `ℂ`. -/
noncomputable def structRingHom {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
    (U : X.Opens) : ℂ →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ π.appTop ≫
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- Regular function on `D_+(Z_i)` associated to a degree-`0` homogeneous fraction. -/
noncomputable def projChartSection (d : ℕ) (i : Fin d) :
    letI : GradedAlgebra (polyGrading d) := MvPolynomial.gradedAlgebra
    HomogeneousLocalization.Away (polyGrading d) (MvPolynomial.X i) →
      Γ(projSpace d, projBasicOpen d i) :=
  letI : GradedAlgebra (polyGrading d) := MvPolynomial.gradedAlgebra
  fun q =>
    ((Scheme.ΓSpecIso (CommRingCat.of
      (HomogeneousLocalization.Away (polyGrading d) (MvPolynomial.X i)))).inv ≫
      (projChartIso d i).hom.appTop ≫ (projBasicOpen d i).topIso.hom) q

/-- The homogeneous coordinate ratio `Z_j / Z_i` as a regular function on `D_+(Z_i)`. -/
noncomputable def projCoordRatio (d : ℕ) (i j : Fin d) :
    Γ(projSpace d, projBasicOpen d i) :=
  letI : GradedAlgebra (polyGrading d) := MvPolynomial.gradedAlgebra
  have hi : (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ∈ polyGrading d 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).mpr
      (MvPolynomial.isHomogeneous_X ℂ i)
  have hj : (MvPolynomial.X j : MvPolynomial (Fin d) ℂ) ∈ polyGrading d (1 • 1) :=
    (one_smul ℕ (1 : ℕ)).symm ▸
      (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).mpr
        (MvPolynomial.isHomogeneous_X ℂ j)
  projChartSection d i
    (HomogeneousLocalization.Away.mk (polyGrading d) hi 1 (MvPolynomial.X j) hj)

/-- Constant section `c ∈ ℂ` as a regular function on `D_+(Z_i)`. -/
noncomputable def projConstSection (d : ℕ) (i : Fin d) (c : ℂ) :
    Γ(projSpace d, projBasicOpen d i) :=
  letI : GradedAlgebra (polyGrading d) := MvPolynomial.gradedAlgebra
  have hi : (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ∈ polyGrading d 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).mpr
      (MvPolynomial.isHomogeneous_X ℂ i)
  have hc : (MvPolynomial.C c : MvPolynomial (Fin d) ℂ) ∈ polyGrading d (0 • 1) :=
    (zero_smul ℕ (1 : ℕ)).symm ▸
      (MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C c)).mpr
        (MvPolynomial.isHomogeneous_C (Fin d) c)
  projChartSection d i
    (HomogeneousLocalization.Away.mk (polyGrading d) hi 0 (MvPolynomial.C c) hc)

/-- Identification `Γ(X, U) →+* X.ringCatSheaf(U)` on an open `U` of `X`. -/
noncomputable def toSheafRing (X : Scheme.{0}) (U : X.Opens) :
    Γ(X, U) →+* X.ringCatSheaf.obj.obj (op U) :=
  RingHom.id Γ(X, U)

/-- Action of a regular function `r ∈ Γ(X, U)` on a section `m ∈ M(U)` of `M : X.Modules`. -/
noncomputable def secSmul {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (m : M.val.obj (op U)) : M.val.obj (op U) :=
  toSheafRing X U r • m

/-- The type of global sections `H^0(X, M)` carrying its canonical `ℂ`-module structure. -/
def GlobalSections {X : Scheme.{0}} (_π : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    Type :=
  M.val.obj (op (⊤ : X.Opens))

noncomputable instance instAddCommGroupGlobalSections {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    AddCommGroup (GlobalSections π M) :=
  (inferInstance : AddCommGroup (M.val.obj (op (⊤ : X.Opens))))

noncomputable instance instModuleGlobalSections {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    Module ℂ (GlobalSections π M) :=
  Module.compHom (M.val.obj (op (⊤ : X.Opens)))
    ((toSheafRing X ⊤).comp (structRingHom π ⊤))

/-- A section `e ∈ M(U)` is a local trivializing frame of `M` on `U`. -/
def IsLocalFrame {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : M.val.obj (op U)) : Prop :=
  ∀ (V : X.Opens) (h : V ≤ U),
    Function.Bijective (fun r : Γ(X, V) => secSmul M V r (M.val.map (homOfLE h).op e))

/-- An `O_X`-module `L` is a line bundle (invertible `O_X`-module). -/
def IsLineBundle {X : Scheme.{0}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (e : L.val.obj (op U)), x ∈ U ∧ IsLocalFrame L U e

/-- `M` represents the `k`-th tensor power `L^⊗k` (`k : ℤ`) of the line bundle `L`. -/
def IsTensorPower {X : Scheme.{0}} (L : X.Modules) (k : ℤ) (M : X.Modules) : Prop :=
  ∃ (ι : Type) (U : ι → X.Opens) (eL : ∀ a, L.val.obj (op (U a)))
    (eM : ∀ a, M.val.obj (op (U a))),
    (∀ x : X, ∃ a : ι, x ∈ U a) ∧
    (∀ a : ι, IsLocalFrame L (U a) (eL a) ∧ IsLocalFrame M (U a) (eM a)) ∧
    ∀ a b : ι, ∃ g : (Γ(X, U a ⊓ U b))ˣ,
      L.val.map (homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).op (eL b) =
        secSmul L (U a ⊓ U b) (g : Γ(X, U a ⊓ U b))
          (L.val.map (homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).op (eL a)) ∧
      M.val.map (homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).op (eM b) =
        secSmul M (U a ⊓ U b) ((g ^ k : (Γ(X, U a ⊓ U b))ˣ) : Γ(X, U a ⊓ U b))
          (M.val.map (homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).op (eM a))

/-- The nonvanishing locus `X_s ⊆ X` of a global section `s ∈ H^0(X, M)`. -/
def nonvanishingSet {X : Scheme.{0}} (M : X.Modules)
    (s : M.val.obj (op (⊤ : X.Opens))) : Set X :=
  {x : X | ∃ (U : X.Opens) (e : M.val.obj (op U)) (f : Γ(X, U)),
    IsLocalFrame M U e ∧
    M.val.map (homOfLE (le_top : U ≤ ⊤)).op s = secSmul M U f e ∧
    x ∈ X.basicOpen f}

/-- An invertible `O_X`-module `L` on `X` is ample (EGA II 4.5.2 / Stacks Tag 01PS). -/
def IsAmple {X : Scheme.{0}} (L : X.Modules) : Prop :=
  IsLineBundle L ∧ CompactSpace X ∧
  ∀ (U : X.Opens) (x : X), x ∈ U →
    ∃ (n : ℕ) (M : X.Modules) (s : M.val.obj (op (⊤ : X.Opens))) (V : X.Opens),
      1 ≤ n ∧ IsTensorPower L (n : ℤ) M ∧
      (V : Set X) = nonvanishingSet M s ∧
      x ∈ V ∧ V ≤ U ∧ IsAffineOpen V

/-- Canonical structure morphism `ℙ^{d-1}_ℂ ⟶ Spec ℂ`. -/
def IsProjStructMap (d : ℕ) (p : projSpace d ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∀ (i : Fin d) (c : ℂ),
    structRingHom p (projBasicOpen d i) c = projConstSection d i c

/-- Canonical `ℂ`-morphism `X → ℙ(H^0(X, M)*)` associated to a `ℂ`-basis `b` of `H^0(X, M)`. -/
def IsCanonicalProjMap {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
    (M : X.Modules) {d : ℕ}
    (b : Module.Basis (Fin d) ℂ (GlobalSections π M))
    (p : projSpace d ⟶ Spec (CommRingCat.of ℂ))
    (φ : X ⟶ projSpace d) : Prop :=
  IsProjStructMap d p ∧ φ ≫ p = π ∧
  (∀ i : Fin d, ((φ ⁻¹ᵁ projBasicOpen d i : X.Opens) : Set X) = nonvanishingSet M (b i)) ∧
  ∀ i j : Fin d,
    M.val.map (homOfLE (le_top : φ ⁻¹ᵁ projBasicOpen d i ≤ ⊤)).op (b j) =
      secSmul M (φ ⁻¹ᵁ projBasicOpen d i) (φ.app (projBasicOpen d i) (projCoordRatio d i j))
        (M.val.map (homOfLE (le_top : φ ⁻¹ᵁ projBasicOpen d i ≤ ⊤)).op (b i))

/-- Are the projective closures `X_n ⊆ ℙ(H^0(X, L^n)*)` pairwise isomorphic over `ℂ` for
all sufficiently large integers `n`? -/
theorem main :
    ∀ (X : Scheme.{0}) [IsNoetherian X] (π : X ⟶ Spec (CommRingCat.of ℂ))
      (L : X.Modules),
      IsAmple L →
      (∀ (k : ℤ) (M : X.Modules), IsTensorPower L k M →
        Module.Finite ℂ (GlobalSections π M)) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (M₁ M₂ : X.Modules) (d₁ d₂ : ℕ)
          (b₁ : Module.Basis (Fin d₁) ℂ (GlobalSections π M₁))
          (b₂ : Module.Basis (Fin d₂) ℂ (GlobalSections π M₂))
          (p₁ : projSpace d₁ ⟶ Spec (CommRingCat.of ℂ))
          (p₂ : projSpace d₂ ⟶ Spec (CommRingCat.of ℂ))
          (φ₁ : X ⟶ projSpace d₁) (φ₂ : X ⟶ projSpace d₂),
          IsTensorPower L (n : ℤ) M₁ →
          IsTensorPower L ((n + 1 : ℕ) : ℤ) M₂ →
          IsCanonicalProjMap π M₁ b₁ p₁ φ₁ →
          IsCanonicalProjMap π M₂ b₂ p₂ φ₂ →
          IsImmersion φ₁ → IsImmersion φ₂ →
          Nonempty (Over.mk (φ₁.imageι ≫ p₁) ≅ Over.mk (φ₂.imageι ≫ p₂)) := by
  sorry

end OMA.S_mo_450752
