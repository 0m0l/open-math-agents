import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# MathOverflow 179838

Are all integer-index finite-depth irreducible subfactors Kac-coideal?
Source: https://mathoverflow.net/questions/179838
Author: Sebastien Palcoux
-/

namespace OMA.S_mo_179838

/-- A spherical rigid `C⋆`-2-category with finite-dimensional complex 2-morphism spaces, simple
0-cell units, orthogonal direct sums, unitary Karoubi projection splitting, unitary monoidal
coherence (pentagon and triangle), and standard Longo-Roberts conjugate 1-morphisms. -/
structure RigidCStar2Cat where
  /-- 0-cells (representing `II₁` factors in a subfactor standard invariant). -/
  Obj : Type
  /-- 1-morphisms between 0-cells (representing finite-index Hilbert bimodules). -/
  Hom1 : Obj → Obj → Type 1
  /-- 2-morphisms between parallel 1-morphisms (representing bounded bimodule intertwiners). -/
  Hom2 : {a b : Obj} → Hom1 a b → Hom1 a b → Type
  /-- Additive group structure on each 2-morphism space. -/
  [instAddCommGroup : ∀ {a b : Obj} (X Y : Hom1 a b), AddCommGroup (Hom2 X Y)]
  /-- Complex vector space structure on each 2-morphism space. -/
  [instModule : ∀ {a b : Obj} (X Y : Hom1 a b), Module ℂ (Hom2 X Y)]
  /-- Finite-dimensionality of each 2-morphism space over `ℂ`. -/
  [instFiniteDimensional : ∀ {a b : Obj} (X Y : Hom1 a b), FiniteDimensional ℂ (Hom2 X Y)]
  /-- Identity 2-morphism on a 1-morphism. -/
  id2 : {a b : Obj} → (X : Hom1 a b) → Hom2 X X
  /-- Diagrammatic vertical composition of 2-morphisms (`vcomp f g : Hom2 X Z`). -/
  vcomp : {a b : Obj} → {X Y Z : Hom1 a b} → Hom2 X Y → Hom2 Y Z → Hom2 X Z
  /-- Associativity of vertical composition. -/
  vcomp_assoc : ∀ {a b : Obj} {W X Y Z : Hom1 a b}
    (f : Hom2 W X) (g : Hom2 X Y) (h : Hom2 Y Z),
    vcomp (vcomp f g) h = vcomp f (vcomp g h)
  /-- Left identity law for vertical composition. -/
  id2_vcomp : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), vcomp (id2 X) f = f
  /-- Right identity law for vertical composition. -/
  vcomp_id2 : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), vcomp f (id2 Y) = f
  /-- Left additivity of vertical composition. -/
  add_vcomp : ∀ {a b : Obj} {X Y Z : Hom1 a b} (f₁ f₂ : Hom2 X Y) (g : Hom2 Y Z),
    vcomp (f₁ + f₂) g = vcomp f₁ g + vcomp f₂ g
  /-- Right additivity of vertical composition. -/
  vcomp_add : ∀ {a b : Obj} {X Y Z : Hom1 a b} (f : Hom2 X Y) (g₁ g₂ : Hom2 Y Z),
    vcomp f (g₁ + g₂) = vcomp f g₁ + vcomp f g₂
  /-- Left complex linearity of vertical composition. -/
  smul_vcomp : ∀ {a b : Obj} {X Y Z : Hom1 a b} (c : ℂ) (f : Hom2 X Y) (g : Hom2 Y Z),
    vcomp (c • f) g = c • vcomp f g
  /-- Right complex linearity of vertical composition. -/
  vcomp_smul : ∀ {a b : Obj} {X Y Z : Hom1 a b} (c : ℂ) (f : Hom2 X Y) (g : Hom2 Y Z),
    vcomp f (c • g) = c • vcomp f g
  /-- Dagger (adjoint) involution on 2-morphisms. -/
  dag : {a b : Obj} → {X Y : Hom1 a b} → Hom2 X Y → Hom2 Y X
  /-- Involutivity of the dagger. -/
  dag_dag : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), dag (dag f) = f
  /-- Contravariance of the dagger under vertical composition. -/
  dag_vcomp : ∀ {a b : Obj} {X Y Z : Hom1 a b} (f : Hom2 X Y) (g : Hom2 Y Z),
    dag (vcomp f g) = vcomp (dag g) (dag f)
  /-- Self-adjointness of identity 2-morphisms. -/
  dag_id2 : ∀ {a b : Obj} (X : Hom1 a b), dag (id2 X) = id2 X
  /-- Additivity of the dagger. -/
  dag_add : ∀ {a b : Obj} {X Y : Hom1 a b} (f g : Hom2 X Y),
    dag (f + g) = dag f + dag g
  /-- Conjugate-linearity of the dagger. -/
  dag_smul : ∀ {a b : Obj} {X Y : Hom1 a b} (c : ℂ) (f : Hom2 X Y),
    dag (c • f) = star c • dag f
  /-- `C⋆`-faithfulness of the dagger: `vcomp f (dag f) = 0` implies `f = 0`. -/
  vcomp_dag_eq_zero : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y),
    vcomp f (dag f) = 0 → f = 0
  /-- `C⋆`-positivity of scalar `vcomp f (dag f)` endomorphisms. -/
  vcomp_dag_scalar_nonneg : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y) (c : ℂ),
    vcomp f (dag f) = c • id2 X → id2 X ≠ 0 → 0 ≤ c.re
  /-- Zero 1-morphism between any pair of 0-cells. -/
  zero1 : (a b : Obj) → Hom1 a b
  /-- Vanishing of the identity on each zero 1-morphism. -/
  id2_zero1 : ∀ (a b : Obj),
    id2 (zero1 a b) = 0
  /-- Orthogonal direct sum of parallel 1-morphisms. -/
  dsum : {a b : Obj} → Hom1 a b → Hom1 a b → Hom1 a b
  /-- First isometric injection into an orthogonal direct sum. -/
  inl : {a b : Obj} → (X Y : Hom1 a b) → Hom2 X (dsum X Y)
  /-- Second isometric injection into an orthogonal direct sum. -/
  inr : {a b : Obj} → (X Y : Hom1 a b) → Hom2 Y (dsum X Y)
  /-- Isometricity of `inl`. -/
  inl_dag : ∀ {a b : Obj} (X Y : Hom1 a b), vcomp (inl X Y) (dag (inl X Y)) = id2 X
  /-- Isometricity of `inr`. -/
  inr_dag : ∀ {a b : Obj} (X Y : Hom1 a b), vcomp (inr X Y) (dag (inr X Y)) = id2 Y
  /-- Mutual orthogonality of `inl` and `inr`. -/
  inl_dag_inr : ∀ {a b : Obj} (X Y : Hom1 a b),
    vcomp (inl X Y) (dag (inr X Y)) = 0
  /-- Partition of unity for `inl` and `inr`. -/
  dag_inl_add_dag_inr : ∀ {a b : Obj} (X Y : Hom1 a b),
    vcomp (dag (inl X Y)) (inl X Y) + vcomp (dag (inr X Y)) (inr X Y) = id2 (dsum X Y)
  /-- Unitary Karoubi completeness: every orthogonal projection splits via an isometry. -/
  splitProj : ∀ {a b : Obj} {X : Hom1 a b} (p : Hom2 X X),
    vcomp p p = p → dag p = p →
    ∃ (Y : Hom1 a b) (ι : Hom2 Y X), vcomp ι (dag ι) = id2 Y ∧ vcomp (dag ι) ι = p
  /-- Unit 1-morphism on each 0-cell (representing `L²(N)` as an `N`-`N` bimodule). -/
  one1 : (a : Obj) → Hom1 a a
  /-- Simplicity of each unit 1-morphism (`End(1_a) ≅ ℂ`, encoding the factor condition). -/
  finrank_one1 : ∀ (a : Obj), Module.finrank ℂ (Hom2 (one1 a) (one1 a)) = 1
  /-- Horizontal composition of 1-morphisms (Connes relative tensor product). -/
  comp1 : {a b c : Obj} → Hom1 a b → Hom1 b c → Hom1 a c
  /-- Horizontal composition of 2-morphisms. -/
  hcomp : {a b c : Obj} → {X₁ X₂ : Hom1 a b} → {Y₁ Y₂ : Hom1 b c} →
    Hom2 X₁ X₂ → Hom2 Y₁ Y₂ → Hom2 (comp1 X₁ Y₁) (comp1 X₂ Y₂)
  /-- Preservation of identity 2-morphisms by horizontal composition. -/
  hcomp_id2 : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    hcomp (id2 X) (id2 Y) = id2 (comp1 X Y)
  /-- Interchange law between vertical and horizontal composition. -/
  hcomp_vcomp : ∀ {a b c : Obj} {X₁ X₂ X₃ : Hom1 a b} {Y₁ Y₂ Y₃ : Hom1 b c}
    (f₁ : Hom2 X₁ X₂) (f₂ : Hom2 X₂ X₃) (g₁ : Hom2 Y₁ Y₂) (g₂ : Hom2 Y₂ Y₃),
    vcomp (hcomp f₁ g₁) (hcomp f₂ g₂) = hcomp (vcomp f₁ f₂) (vcomp g₁ g₂)
  /-- Compatibility of horizontal composition with the dagger. -/
  dag_hcomp : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (f : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂),
    dag (hcomp f g) = hcomp (dag f) (dag g)
  /-- Left additivity of horizontal composition. -/
  add_hcomp : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (f₁ f₂ : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂),
    hcomp (f₁ + f₂) g = hcomp f₁ g + hcomp f₂ g
  /-- Right additivity of horizontal composition. -/
  hcomp_add : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (f : Hom2 X₁ X₂) (g₁ g₂ : Hom2 Y₁ Y₂),
    hcomp f (g₁ + g₂) = hcomp f g₁ + hcomp f g₂
  /-- Left complex linearity of horizontal composition. -/
  smul_hcomp : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (z : ℂ) (f : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂),
    hcomp (z • f) g = z • hcomp f g
  /-- Right complex linearity of horizontal composition. -/
  hcomp_smul : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (z : ℂ) (f : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂),
    hcomp f (z • g) = z • hcomp f g
  /-- Unitary associator `((X ⊗ Y) ⊗ Z) → (X ⊗ (Y ⊗ Z))`. -/
  assoc : {a b c d : Obj} → (X : Hom1 a b) → (Y : Hom1 b c) → (Z : Hom1 c d) →
    Hom2 (comp1 (comp1 X Y) Z) (comp1 X (comp1 Y Z))
  /-- Left unitarity of the associator. -/
  assoc_dag : ∀ {a b c d : Obj} (X : Hom1 a b) (Y : Hom1 b c) (Z : Hom1 c d),
    vcomp (assoc X Y Z) (dag (assoc X Y Z)) = id2 (comp1 (comp1 X Y) Z)
  /-- Right unitarity of the associator. -/
  dag_assoc : ∀ {a b c d : Obj} (X : Hom1 a b) (Y : Hom1 b c) (Z : Hom1 c d),
    vcomp (dag (assoc X Y Z)) (assoc X Y Z) = id2 (comp1 X (comp1 Y Z))
  /-- Naturality of the associator. -/
  assoc_natural : ∀ {a b c d : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c} {Z₁ Z₂ : Hom1 c d}
    (f : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂) (h : Hom2 Z₁ Z₂),
    vcomp (hcomp (hcomp f g) h) (assoc X₂ Y₂ Z₂) =
      vcomp (assoc X₁ Y₁ Z₁) (hcomp f (hcomp g h))
  /-- Unitary left unitor `(1_a ⊗ X) → X`. -/
  leftUnitor : {a b : Obj} → (X : Hom1 a b) → Hom2 (comp1 (one1 a) X) X
  /-- Left unitarity of `leftUnitor`. -/
  leftUnitor_dag : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (leftUnitor X) (dag (leftUnitor X)) = id2 (comp1 (one1 a) X)
  /-- Right unitarity of `leftUnitor`. -/
  dag_leftUnitor : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (dag (leftUnitor X)) (leftUnitor X) = id2 X
  /-- Naturality of `leftUnitor`. -/
  leftUnitor_natural : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y),
    vcomp (hcomp (id2 (one1 a)) f) (leftUnitor Y) = vcomp (leftUnitor X) f
  /-- Unitary right unitor `(X ⊗ 1_b) → X`. -/
  rightUnitor : {a b : Obj} → (X : Hom1 a b) → Hom2 (comp1 X (one1 b)) X
  /-- Left unitarity of `rightUnitor`. -/
  rightUnitor_dag : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (rightUnitor X) (dag (rightUnitor X)) = id2 (comp1 X (one1 b))
  /-- Right unitarity of `rightUnitor`. -/
  dag_rightUnitor : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (dag (rightUnitor X)) (rightUnitor X) = id2 X
  /-- Naturality of `rightUnitor`. -/
  rightUnitor_natural : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y),
    vcomp (hcomp f (id2 (one1 b))) (rightUnitor Y) = vcomp (rightUnitor X) f
  /-- Mac Lane pentagon identity for the associator. -/
  pentagon : ∀ {a b c d e : Obj}
    (W : Hom1 a b) (X : Hom1 b c) (Y : Hom1 c d) (Z : Hom1 d e),
    vcomp (vcomp (hcomp (assoc W X Y) (id2 Z)) (assoc W (comp1 X Y) Z))
      (hcomp (id2 W) (assoc X Y Z)) =
      vcomp (assoc (comp1 W X) Y Z) (assoc W X (comp1 Y Z))
  /-- Mac Lane triangle identity for the associator and unitors. -/
  triangle : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    vcomp (assoc X (one1 b) Y) (hcomp (id2 X) (leftUnitor Y)) =
      hcomp (rightUnitor X) (id2 Y)
  /-- Conjugate (dual) 1-morphism. -/
  conj1 : {a b : Obj} → Hom1 a b → Hom1 b a
  /-- Longo-Roberts standard statistical (Frobenius-Perron) dimension of a 1-morphism. -/
  qdim : {a b : Obj} → Hom1 a b → ℝ
  /-- Standard right coevaluation `R_X : 1_a → X ⊗ conj1 X`. -/
  coevR : {a b : Obj} → (X : Hom1 a b) → Hom2 (one1 a) (comp1 X (conj1 X))
  /-- Standard left coevaluation `R̄_X : 1_b → conj1 X ⊗ X`. -/
  coevL : {a b : Obj} → (X : Hom1 a b) → Hom2 (one1 b) (comp1 (conj1 X) X)
  /-- First conjugate (zig-zag) identity on `X`. -/
  zigzag_right : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (vcomp (vcomp (dag (leftUnitor X)) (hcomp (coevR X) (id2 X)))
      (assoc X (conj1 X) X))
      (vcomp (hcomp (id2 X) (dag (coevL X))) (rightUnitor X)) = id2 X
  /-- Second conjugate (zig-zag) identity on `conj1 X`. -/
  zigzag_left : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (vcomp (vcomp (dag (leftUnitor (conj1 X))) (hcomp (coevL X) (id2 (conj1 X))))
      (assoc (conj1 X) X (conj1 X)))
      (vcomp (hcomp (id2 (conj1 X)) (dag (coevR X))) (rightUnitor (conj1 X))) = id2 (conj1 X)
  /-- Left-loop normalization `R_X R_X⋆ = d(X) · id_{1_a}`. -/
  coevR_dag : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (coevR X) (dag (coevR X)) = (qdim X : ℂ) • id2 (one1 a)
  /-- Right-loop normalization `R̄_X R̄_X⋆ = d(X) · id_{1_b}`. -/
  coevL_dag : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (coevL X) (dag (coevL X)) = (qdim X : ℂ) • id2 (one1 b)
  /-- Traciality of the standard Longo-Roberts categorical trace across parallel 1-morphisms. -/
  qtrace_comm : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y) (g : Hom2 Y X),
    vcomp (vcomp (coevR X) (hcomp (vcomp f g) (id2 (conj1 X)))) (dag (coevR X)) =
      vcomp (vcomp (coevR Y) (hcomp (vcomp g f) (id2 (conj1 Y)))) (dag (coevR Y))
  /-- Multiplicativity of the standard statistical dimension under horizontal composition. -/
  qdim_comp1 : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    qdim (comp1 X Y) = qdim X * qdim Y
  /-- Invariance of the standard statistical dimension under conjugation. -/
  qdim_conj1 : ∀ {a b : Obj} (X : Hom1 a b), qdim (conj1 X) = qdim X
  /-- Unitary contravariant multiplicativity `conj1 Y ⊗ conj1 X → conj1 (X ⊗ Y)`. -/
  conjComp : {a b c : Obj} → (X : Hom1 a b) → (Y : Hom1 b c) →
    Hom2 (comp1 (conj1 Y) (conj1 X)) (conj1 (comp1 X Y))
  /-- Left unitarity of `conjComp`. -/
  conjComp_dag : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    vcomp (conjComp X Y) (dag (conjComp X Y)) = id2 (comp1 (conj1 Y) (conj1 X))
  /-- Right unitarity of `conjComp`. -/
  dag_conjComp : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    vcomp (dag (conjComp X Y)) (conjComp X Y) = id2 (conj1 (comp1 X Y))
  /-- Functorial action of conjugation on 2-morphisms (preserving unitaries). -/
  conjMap : {a b : Obj} → {X Y : Hom1 a b} → Hom2 X Y → Hom2 (conj1 X) (conj1 Y)
  /-- Compatibility of `conjMap` with identity, vertical composition, and dagger. -/
  conjMap_id2 : ∀ {a b : Obj} (X : Hom1 a b), conjMap (id2 X) = id2 (conj1 X)
  /-- Functoriality of `conjMap` on vertical composites. -/
  conjMap_vcomp : ∀ {a b : Obj} {X Y Z : Hom1 a b} (f : Hom2 X Y) (g : Hom2 Y Z),
    conjMap (vcomp f g) = vcomp (conjMap f) (conjMap g)
  /-- Compatibility of `conjMap` with the dagger. -/
  conjMap_dag : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y),
    conjMap (dag f) = dag (conjMap f)

/-- Canonical additive group instance on 2-morphism spaces of a `RigidCStar2Cat`. -/
instance RigidCStar2Cat.hom2AddCommGroup (C : RigidCStar2Cat) {a b : C.Obj}
    (X Y : C.Hom1 a b) : AddCommGroup (C.Hom2 X Y) :=
  C.instAddCommGroup X Y

/-- Canonical complex vector space instance on 2-morphism spaces of a `RigidCStar2Cat`. -/
instance RigidCStar2Cat.hom2Module (C : RigidCStar2Cat) {a b : C.Obj}
    (X Y : C.Hom1 a b) : Module ℂ (C.Hom2 X Y) :=
  C.instModule X Y

/-- Canonical finite-dimensionality instance on 2-morphism spaces of a `RigidCStar2Cat`. -/
instance RigidCStar2Cat.hom2FiniteDimensional (C : RigidCStar2Cat) {a b : C.Obj}
    (X Y : C.Hom1 a b) : FiniteDimensional ℂ (C.Hom2 X Y) :=
  C.instFiniteDimensional X Y

/-- A unitary 2-isomorphism between parallel 1-morphisms in a `RigidCStar2Cat`. -/
structure RigidCStar2Cat.UnitaryIso2 (C : RigidCStar2Cat) {a b : C.Obj}
    (X Y : C.Hom1 a b) where
  /-- Forward unitary 2-morphism. -/
  hom : C.Hom2 X Y
  /-- Left unitarity `vcomp hom (dag hom) = id2 X`. -/
  hom_dag : C.vcomp hom (C.dag hom) = C.id2 X
  /-- Right unitarity `vcomp (dag hom) hom = id2 Y`. -/
  dag_hom : C.vcomp (C.dag hom) hom = C.id2 Y

/-- Two parallel 1-morphisms are unitarily isomorphic when `UnitaryIso2` is nonempty. -/
def RigidCStar2Cat.UnitarilyIso (C : RigidCStar2Cat) {a b : C.Obj}
    (X Y : C.Hom1 a b) : Prop :=
  Nonempty (C.UnitaryIso2 X Y)

/-- A 1-morphism is nonzero when its identity 2-morphism is nonzero. -/
def RigidCStar2Cat.IsNonzero1 (C : RigidCStar2Cat) {a b : C.Obj} (X : C.Hom1 a b) : Prop :=
  C.id2 X ≠ 0

/-- A 1-morphism is simple (irreducible) when its endomorphism space is 1-dimensional over `ℂ`. -/
def RigidCStar2Cat.IsSimple1 (C : RigidCStar2Cat) {a b : C.Obj} (X : C.Hom1 a b) : Prop :=
  Module.finrank ℂ (C.Hom2 X X) = 1

/-- `Y` is a subobject (isometric direct summand) of `Z` if there exists an isometry `Y → Z`. -/
def RigidCStar2Cat.IsSubobject (C : RigidCStar2Cat) {a b : C.Obj}
    (Y Z : C.Hom1 a b) : Prop :=
  ∃ ι : C.Hom2 Y Z, C.vcomp ι (C.dag ι) = C.id2 Y

/-- An endomorphism `e : Hom2 X X` is an orthogonal projection if `e² = e` and `e⋆ = e`. -/
def RigidCStar2Cat.IsOrthogonalProj (C : RigidCStar2Cat) {a b : C.Obj}
    {X : C.Hom1 a b} (e : C.Hom2 X X) : Prop :=
  C.vcomp e e = e ∧ C.dag e = e

/-- A finite-index subfactor inclusion in a rigid `C⋆`-2-category, specified by lower and upper
0-cells `N, M` and a nonzero generating 1-morphism `gen : Hom1 N M`. -/
structure SubfactorInclusion (C : RigidCStar2Cat) where
  /-- Lower factor 0-cell `N`. -/
  N : C.Obj
  /-- Upper factor 0-cell `M`. -/
  M : C.Obj
  /-- Generating `N`-`M` 1-morphism (representing `L²(M)`). -/
  gen : C.Hom1 N M
  /-- Nondegeneracy of the generating 1-morphism. -/
  gen_nonzero : C.IsNonzero1 gen

/-- Jones index `[M : N] = d(gen)²` of a subfactor inclusion. -/
def SubfactorInclusion.index {C : RigidCStar2Cat} (S : SubfactorInclusion C) : ℝ :=
  C.qdim S.gen ^ 2

/-- Even alternating tensor powers `(gen ⊗ conj1 gen)^⊗k : Hom1 N N` of the generator. -/
def SubfactorInclusion.altEven {C : RigidCStar2Cat} (S : SubfactorInclusion C) :
    ℕ → C.Hom1 S.N S.N
  | 0 => C.one1 S.N
  | k + 1 => C.comp1 (S.altEven k) (C.comp1 S.gen (C.conj1 S.gen))

/-- Odd alternating tensor powers `((gen ⊗ conj1 gen)^⊗k) ⊗ gen : Hom1 N M` of the generator. -/
def SubfactorInclusion.altOdd {C : RigidCStar2Cat} (S : SubfactorInclusion C) (k : ℕ) :
    C.Hom1 S.N S.M :=
  C.comp1 (S.altEven k) S.gen

/-- Normalized Markov trace relation `tr_{M_{2k}}(e) = z` on the odd higher relative commutant
`End(altOdd k) = N' ∩ M_{2k}`. -/
def SubfactorInclusion.HasOddMarkovTrace {C : RigidCStar2Cat} (S : SubfactorInclusion C)
    (k : ℕ) (e : C.Hom2 (S.altOdd k) (S.altOdd k)) (z : ℂ) : Prop :=
  C.vcomp (C.vcomp (C.coevR (S.altOdd k)) (C.hcomp e (C.id2 (C.conj1 (S.altOdd k)))))
    (C.dag (C.coevR (S.altOdd k))) =
    ((C.qdim S.gen ^ (2 * k + 1) : ℝ) : ℂ) • (z • C.id2 (C.one1 S.N))

/-- A subfactor inclusion is irreducible when `dim_ℂ End(gen) = 1` (`N' ∩ M = ℂ`). -/
def SubfactorInclusion.IsIrreducible {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  C.IsSimple1 S.gen

/-- A subfactor inclusion has principal-graph depth at most `d` when every simple even or odd
principal-graph summand already occurs within distance `d` from the root `1_N`. -/
def SubfactorInclusion.HasDepthAtMost {C : RigidCStar2Cat} (S : SubfactorInclusion C)
    (d : ℕ) : Prop :=
  (∀ (k : ℕ) (Z : C.Hom1 S.N S.N), C.IsSimple1 Z → C.IsSubobject Z (S.altEven k) →
    ∃ j : ℕ, 2 * j ≤ d ∧ C.IsSubobject Z (S.altEven j)) ∧
  (∀ (k : ℕ) (Y : C.Hom1 S.N S.M), C.IsSimple1 Y → C.IsSubobject Y (S.altOdd k) →
    ∃ j : ℕ, 2 * j + 1 ≤ d ∧ C.IsSubobject Y (S.altOdd j))

/-- A subfactor inclusion has finite depth when `HasDepthAtMost S d` holds for some `d : ℕ`. -/
def SubfactorInclusion.IsFiniteDepth {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  ∃ d : ℕ, S.HasDepthAtMost d

/-- A subfactor inclusion has integer Jones index when `S.index = n` for some integer `n ≥ 1`. -/
def SubfactorInclusion.HasIntegerIndex {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ S.index = (n : ℝ)

/-- A subfactor inclusion has depth at most 2 when every simple odd summand of `altOdd 1` is
already a summand of `altOdd 0`. -/
def SubfactorInclusion.IsDepthAtMostTwo {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  ∀ Y : C.Hom1 S.N S.M, C.IsSimple1 Y → C.IsSubobject Y (S.altOdd 1) →
    C.IsSubobject Y (S.altOdd 0)

/-- A full and faithful unitary rigid 2-functor between spherical rigid `C⋆`-2-categories. -/
structure Unitary2Functor (C D : RigidCStar2Cat) where
  /-- Action on 0-cells. -/
  mapObj : C.Obj → D.Obj
  /-- Action on 1-morphisms. -/
  map1 : {a b : C.Obj} → C.Hom1 a b → D.Hom1 (mapObj a) (mapObj b)
  /-- Action on 2-morphisms. -/
  map2 : {a b : C.Obj} → {X Y : C.Hom1 a b} → C.Hom2 X Y → D.Hom2 (map1 X) (map1 Y)
  /-- Preservation of identity 2-morphisms. -/
  map2_id2 : ∀ {a b : C.Obj} (X : C.Hom1 a b), map2 (C.id2 X) = D.id2 (map1 X)
  /-- Preservation of vertical composition. -/
  map2_vcomp : ∀ {a b : C.Obj} {X Y Z : C.Hom1 a b} (f : C.Hom2 X Y) (g : C.Hom2 Y Z),
    map2 (C.vcomp f g) = D.vcomp (map2 f) (map2 g)
  /-- Preservation of the dagger involution. -/
  map2_dag : ∀ {a b : C.Obj} {X Y : C.Hom1 a b} (f : C.Hom2 X Y),
    map2 (C.dag f) = D.dag (map2 f)
  /-- Additivity on 2-morphisms. -/
  map2_add : ∀ {a b : C.Obj} {X Y : C.Hom1 a b} (f g : C.Hom2 X Y),
    map2 (f + g) = map2 f + map2 g
  /-- Complex linearity on 2-morphisms. -/
  map2_smul : ∀ {a b : C.Obj} {X Y : C.Hom1 a b} (z : ℂ) (f : C.Hom2 X Y),
    map2 (z • f) = z • map2 f
  /-- Fullness and faithfulness on each 2-morphism space. -/
  map2_bijective : ∀ {a b : C.Obj} (X Y : C.Hom1 a b),
    Function.Bijective (@map2 a b X Y)
  /-- Unitary preservation of unit 1-morphisms. -/
  mapOne : ∀ (a : C.Obj), D.UnitaryIso2 (D.one1 (mapObj a)) (map1 (C.one1 a))
  /-- Unitary multiplicativity on horizontal composites. -/
  mapComp : ∀ {a b c : C.Obj} (X : C.Hom1 a b) (Y : C.Hom1 b c),
    D.UnitaryIso2 (D.comp1 (map1 X) (map1 Y)) (map1 (C.comp1 X Y))
  /-- Unitary preservation of conjugate 1-morphisms. -/
  mapConj : ∀ {a b : C.Obj} (X : C.Hom1 a b),
    D.UnitaryIso2 (D.conj1 (map1 X)) (map1 (C.conj1 X))
  /-- Preservation of Longo-Roberts statistical dimensions. -/
  map_qdim : ∀ {a b : C.Obj} (X : C.Hom1 a b), D.qdim (map1 X) = C.qdim X

/-- Equivalence of subfactor standard invariants (subfactor planar algebras): existence of a
common full and faithful unitary rigid 2-subcategory matching the two generating 1-morphisms up to
unitary 2-isomorphism. -/
def SubfactorInclusion.StandardInvariantEquiv {C₁ C₂ : RigidCStar2Cat}
    (S₁ : SubfactorInclusion C₁) (S₂ : SubfactorInclusion C₂) : Prop :=
  ∃ (C₀ : RigidCStar2Cat) (S₀ : SubfactorInclusion C₀)
    (F₁ : Unitary2Functor C₀ C₁) (F₂ : Unitary2Functor C₀ C₂)
    (hN₁ : F₁.mapObj S₀.N = S₁.N) (hM₁ : F₁.mapObj S₀.M = S₁.M)
    (hN₂ : F₂.mapObj S₀.N = S₂.N) (hM₂ : F₂.mapObj S₀.M = S₂.M),
    C₁.UnitarilyIso (hN₁ ▸ hM₁ ▸ F₁.map1 S₀.gen) S₁.gen ∧
    C₂.UnitarilyIso (hN₂ ▸ hM₂ ▸ F₂.map1 S₀.gen) S₂.gen

/-- A subfactor inclusion `S` is directly intermediate to an irreducible finite-index depth-2
subfactor `T` in `C` when `T.gen ≅ᵤ (U ⊗ S.gen) ⊗ W` for nonzero `U : P → N` and `W : M → Q`. -/
def SubfactorInclusion.IsIntermediateOfIrreducibleDepthTwo {C : RigidCStar2Cat}
    (S : SubfactorInclusion C) : Prop :=
  ∃ (T : SubfactorInclusion C) (U : C.Hom1 T.N S.N) (W : C.Hom1 S.M T.M),
    C.IsNonzero1 U ∧ C.IsNonzero1 W ∧
    C.UnitarilyIso (C.comp1 (C.comp1 U S.gen) W) T.gen ∧
    T.IsIrreducible ∧ T.IsDepthAtMostTwo

/-- A subfactor inclusion is Kac-coideal if its standard invariant (subfactor planar algebra) is
equivalent to an intermediate of an irreducible finite-index depth-2 subfactor. -/
def SubfactorInclusion.IsKacCoideal {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  ∃ (D : RigidCStar2Cat) (S' : SubfactorInclusion D),
    S.StandardInvariantEquiv S' ∧ S'.IsIntermediateOfIrreducibleDepthTwo

/-- Every irreducible finite-depth integer-index subfactor inclusion in a spherical rigid
`C⋆`-2-category is Kac-coideal (standard-invariant equivalent to an intermediate of an irreducible
finite-index depth-2 subfactor). -/
theorem main :
    ∀ (C : RigidCStar2Cat) (S : SubfactorInclusion C),
      S.IsIrreducible → S.IsFiniteDepth → S.HasIntegerIndex → S.IsKacCoideal := by
  sorry

end OMA.S_mo_179838
