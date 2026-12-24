import OMAStatements.S_mo_179838
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Mathoverflow179838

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
  vcomp_assoc : ∀ {a b : Obj} {W X Y Z : Hom1 a b} (f : Hom2 W X) (g : Hom2 X Y) (h : Hom2 Y Z),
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
  dag_add : ∀ {a b : Obj} {X Y : Hom1 a b} (f g : Hom2 X Y), dag (f + g) = dag f + dag g
  /-- Conjugate-linearity of the dagger. -/
  dag_smul : ∀ {a b : Obj} {X Y : Hom1 a b} (c : ℂ) (f : Hom2 X Y), dag (c • f) = star c • dag f
  /-- `C⋆`-faithfulness of the dagger: `vcomp f (dag f) = 0` implies `f = 0`. -/
  vcomp_dag_eq_zero : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), vcomp f (dag f) = 0 → f = 0
  /-- `C⋆`-positivity of scalar `vcomp f (dag f)` endomorphisms. -/
  vcomp_dag_scalar_nonneg : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y) (c : ℂ),
    vcomp f (dag f) = c • id2 X → id2 X ≠ 0 → 0 ≤ c.re
  /-- Zero 1-morphism between any pair of 0-cells. -/
  zero1 : (a b : Obj) → Hom1 a b
  /-- Vanishing of the identity on each zero 1-morphism. -/
  id2_zero1 : ∀ (a b : Obj), id2 (zero1 a b) = 0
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
  inl_dag_inr : ∀ {a b : Obj} (X Y : Hom1 a b), vcomp (inl X Y) (dag (inr X Y)) = 0
  /-- Partition of unity for `inl` and `inr`. -/
  dag_inl_add_dag_inr : ∀ {a b : Obj} (X Y : Hom1 a b),
    vcomp (dag (inl X Y)) (inl X Y) + vcomp (dag (inr X Y)) (inr X Y) = id2 (dsum X Y)
  /-- Unitary Karoubi completeness: every orthogonal projection splits via an isometry. -/
  splitProj : ∀ {a b : Obj} {X : Hom1 a b} (p : Hom2 X X), vcomp p p = p → dag p = p →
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
    vcomp (hcomp (hcomp f g) h) (assoc X₂ Y₂ Z₂) = vcomp (assoc X₁ Y₁ Z₁) (hcomp f (hcomp g h))
  /-- Unitary left unitor `(1_a ⊗ X) → X`. -/
  leftUnitor : {a b : Obj} → (X : Hom1 a b) → Hom2 (comp1 (one1 a) X) X
  /-- Left unitarity of `leftUnitor`. -/
  leftUnitor_dag : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (leftUnitor X) (dag (leftUnitor X)) = id2 (comp1 (one1 a) X)
  /-- Right unitarity of `leftUnitor`. -/
  dag_leftUnitor : ∀ {a b : Obj} (X : Hom1 a b), vcomp (dag (leftUnitor X)) (leftUnitor X) = id2 X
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
  pentagon : ∀ {a b c d e : Obj} (W : Hom1 a b) (X : Hom1 b c) (Y : Hom1 c d) (Z : Hom1 d e),
    vcomp (vcomp (hcomp (assoc W X Y) (id2 Z)) (assoc W (comp1 X Y) Z))
      (hcomp (id2 W) (assoc X Y Z)) =
      vcomp (assoc (comp1 W X) Y Z) (assoc W X (comp1 Y Z))
  /-- Mac Lane triangle identity for the associator and unitors. -/
  triangle : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    vcomp (assoc X (one1 b) Y) (hcomp (id2 X) (leftUnitor Y)) = hcomp (rightUnitor X) (id2 Y)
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
    vcomp (vcomp (vcomp (dag (leftUnitor X)) (hcomp (coevR X) (id2 X))) (assoc X (conj1 X) X))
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
  qdim_comp1 : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c), qdim (comp1 X Y) = qdim X * qdim Y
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
  conjMap_dag : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), conjMap (dag f) = dag (conjMap f)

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
structure RigidCStar2Cat.UnitaryIso2 (C : RigidCStar2Cat) {a b : C.Obj} (X Y : C.Hom1 a b) where
  /-- Forward unitary 2-morphism. -/
  hom : C.Hom2 X Y
  /-- Left unitarity `vcomp hom (dag hom) = id2 X`. -/
  hom_dag : C.vcomp hom (C.dag hom) = C.id2 X
  /-- Right unitarity `vcomp (dag hom) hom = id2 Y`. -/
  dag_hom : C.vcomp (C.dag hom) hom = C.id2 Y

/-- Two parallel 1-morphisms are unitarily isomorphic when `UnitaryIso2` is nonempty. -/
def RigidCStar2Cat.UnitarilyIso (C : RigidCStar2Cat) {a b : C.Obj} (X Y : C.Hom1 a b) : Prop :=
  Nonempty (C.UnitaryIso2 X Y)

/-- A 1-morphism is nonzero when its identity 2-morphism is nonzero. -/
def RigidCStar2Cat.IsNonzero1 (C : RigidCStar2Cat) {a b : C.Obj} (X : C.Hom1 a b) : Prop :=
  C.id2 X ≠ 0

/-- A 1-morphism is simple (irreducible) when its endomorphism space is 1-dimensional over `ℂ`. -/
def RigidCStar2Cat.IsSimple1 (C : RigidCStar2Cat) {a b : C.Obj} (X : C.Hom1 a b) : Prop :=
  Module.finrank ℂ (C.Hom2 X X) = 1

/-- `Y` is a subobject (isometric direct summand) of `Z` if there exists an isometry `Y → Z`. -/
def RigidCStar2Cat.IsSubobject (C : RigidCStar2Cat) {a b : C.Obj} (Y Z : C.Hom1 a b) : Prop :=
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
def SubfactorInclusion.altEven {C : RigidCStar2Cat} (S : SubfactorInclusion C) : ℕ → C.Hom1 S.N S.N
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
  ∀ Y : C.Hom1 S.N S.M, C.IsSimple1 Y → C.IsSubobject Y (S.altOdd 1) → C.IsSubobject Y (S.altOdd 0)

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
  map2_dag : ∀ {a b : C.Obj} {X Y : C.Hom1 a b} (f : C.Hom2 X Y), map2 (C.dag f) = D.dag (map2 f)
  /-- Additivity on 2-morphisms. -/
  map2_add : ∀ {a b : C.Obj} {X Y : C.Hom1 a b} (f g : C.Hom2 X Y), map2 (f + g) = map2 f + map2 g
  /-- Complex linearity on 2-morphisms. -/
  map2_smul : ∀ {a b : C.Obj} {X Y : C.Hom1 a b} (z : ℂ) (f : C.Hom2 X Y),
    map2 (z • f) = z • map2 f
  /-- Fullness and faithfulness on each 2-morphism space. -/
  map2_bijective : ∀ {a b : C.Obj} (X Y : C.Hom1 a b), Function.Bijective (@map2 a b X Y)
  /-- Unitary preservation of unit 1-morphisms. -/
  mapOne : ∀ (a : C.Obj), D.UnitaryIso2 (D.one1 (mapObj a)) (map1 (C.one1 a))
  /-- Unitary multiplicativity on horizontal composites. -/
  mapComp : ∀ {a b c : C.Obj} (X : C.Hom1 a b) (Y : C.Hom1 b c),
    D.UnitaryIso2 (D.comp1 (map1 X) (map1 Y)) (map1 (C.comp1 X Y))
  /-- Unitary preservation of conjugate 1-morphisms. -/
  mapConj : ∀ {a b : C.Obj} (X : C.Hom1 a b), D.UnitaryIso2 (D.conj1 (map1 X)) (map1 (C.conj1 X))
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
section Helpers
private noncomputable abbrev fof := @Fintype.ofFinite
private abbrev fsc := @Finset.sum_congr
private abbrev fmu := @Finset.mem_univ
private abbrev sxt := @Subtype.ext
private abbrev cnn := @Classical.not_not
private abbrev RC2 := RigidCStar2Cat
private abbrev SFI := SubfactorInclusion
private abbrev U2F := Unitary2Functor
private abbrev fms := @Finset.mul_sum
private abbrev fsm := @Finset.sum_mul
private abbrev fcm := @Finset.sum_comm
private abbrev fsz := @Finset.sum_eq_zero
private abbrev fme := @Finset.mem_erase
private abbrev fas := @Finset.add_sum_erase
private abbrev fcs := @Finset.sum_const
private abbrev fcu := @Finset.card_univ
private abbrev fsp := @Fintype.sum_prod_type
private abbrev fcp := @Fintype.card_pos
private abbrev esc := @Equiv.sum_comp
private abbrev epx := @Equiv.Perm.ext_iff
private abbrev swd := @Equiv.swap_apply_def
private abbrev eqP := Equiv.Perm
private abbrev sbg := Subgroup
private abbrev szp := @Subgroup.zpowers
private abbrev smz := @Subgroup.mem_zpowers
private abbrev smb := @Subgroup.mem_bot
private abbrev smt := @Subgroup.mem_top
private abbrev scm := @Subgroup.coe_mul
private abbrev sci := @Subgroup.coe_inv
private abbrev sco := @Subgroup.coe_one
private abbrev dgp := DihedralGroup
private abbrev dsr := @DihedralGroup.sr
private abbrev rms := @Real.mul_self_sqrt
private abbrev rsq := @Real.sq_sqrt
private abbrev cjr := Complex.conj_ofReal
private abbrev csd := Complex.star_def
private abbrev com := Complex.ofReal_mul
private noncomputable abbrev cdq := @Classical.decEq
private noncomputable abbrev cch := @Classical.choice
private abbrev pex := @Prod.ext
private abbrev sbv := @Subtype.val
private abbrev tml := @TensorProduct.tmul
private abbrev tin := @TensorProduct.induction_on
private abbrev fsa := @Finset.sum_add_distrib
private abbrev fez := @Finset.exists_ne_zero_of_sum_ne_zero
private abbrev imc := @inv_mul_cancel
private abbrev mic := @mul_inv_cancel
private abbrev mac := @mul_assoc
private abbrev mcm := @mul_comm
private abbrev cga := @congrArg
private abbrev fts := @Finset.sum_eq_single_of_mem
private abbrev fmf := @Finset.mem_filter
private abbrev rmp := @Real.sqrt_mul
private abbrev rsn := @Real.sqrt_nonneg
private abbrev rps := @Real.sqrt_pos
private abbrev ncp := @Nat.cast_pos
private abbrev ncm := @Nat.cast_mul
private abbrev nco := @Nat.cast_one
private abbrev ncn := @Nat.cast_nonneg
private abbrev drr := @DihedralGroup.r
private abbrev fcv := @Fintype.card_congr
private abbrev eqr := @Equiv.refl
private abbrev sgi := @Subgroup.inv_mem
private abbrev sgm := @Subgroup.mul_mem
private abbrev sgo := @Subgroup.one_mem
private abbrev mlc := @mul_left_cancel
private abbrev mrc := @mul_right_cancel
private abbrev mlj := @mul_left_inj
private abbrev mrj := @mul_right_inj
private abbrev mir := @mul_inv_rev
private abbrev omu := @one_mul
private abbrev muo := @mul_one
private abbrev zmu := @zero_mul
private abbrev muz := @mul_zero
private abbrev azr := @add_zero
private abbrev zad := @zero_add
private abbrev smu := @star_mul
private abbrev ssm := @star_sum
private abbrev ssr := @star_star
private abbrev ivv := @inv_inv
private abbrev ivo := @inv_one
private abbrev sdm := @Finset.sum_mul_sum
private abbrev fsb := @Finset.card_bij
private abbrev lmp := @LinearMap.ext
private abbrev fiv := @Function.Injective
private abbrev fbv := @Function.Bijective
private abbrev ssm' := @Submodule.sum_mem
private abbrev ssm2 := @Submodule.smul_mem
private abbrev sza := @Submodule.zero_mem
private abbrev sad := @Submodule.add_mem
private abbrev clm := @Complex.ofReal_injective
private abbrev cre := @Complex.ofReal_re
private abbrev cim := @Complex.ofReal_im
private abbrev aac := @add_assoc
private abbrev acm := @add_comm
private abbrev smz' := @smul_zero
private abbrev zsm := @zero_smul
private abbrev osm := @one_smul
private abbrev sms := @smul_smul
private abbrev sma := @smul_add
private abbrev asm := @add_smul
private abbrev sto := @star_one
private abbrev stz := @star_zero
private abbrev sta := @star_add
private abbrev sts := @star_smul
private abbrev dvc := @RigidCStar2Cat.vcomp_assoc
private abbrev did := @RigidCStar2Cat.id2_vcomp
private abbrev dvi := @RigidCStar2Cat.vcomp_id2
private abbrev ddg := @RigidCStar2Cat.dag_dag
private abbrev ddv := @RigidCStar2Cat.dag_vcomp
private abbrev ddh := @RigidCStar2Cat.dag_hcomp
private abbrev dhi := @RigidCStar2Cat.hcomp_id2
private abbrev dhv := @RigidCStar2Cat.hcomp_vcomp
private abbrev drn := @RigidCStar2Cat.rightUnitor_natural
private abbrev dln := @RigidCStar2Cat.leftUnitor_natural
private abbrev dan := @RigidCStar2Cat.assoc_natural
private abbrev drd := @RigidCStar2Cat.rightUnitor_dag
private abbrev ddr := @RigidCStar2Cat.dag_rightUnitor
private abbrev dld := @RigidCStar2Cat.leftUnitor_dag
private abbrev ddl := @RigidCStar2Cat.dag_leftUnitor
private abbrev dad := @RigidCStar2Cat.assoc_dag
private abbrev dda := @RigidCStar2Cat.dag_assoc
private abbrev dpt := @RigidCStar2Cat.pentagon
private abbrev dtr := @RigidCStar2Cat.triangle
private abbrev dru := @RigidCStar2Cat.rightUnitor
private abbrev dlu := @RigidCStar2Cat.leftUnitor
private abbrev dcr := @RigidCStar2Cat.coevR
private abbrev dcl := @RigidCStar2Cat.coevL
private abbrev dis := @RigidCStar2Cat.IsSubobject
private abbrev dsp := @RigidCStar2Cat.IsSimple1
private abbrev dnz := @RigidCStar2Cat.IsNonzero1
private abbrev dui := @RigidCStar2Cat.UnitaryIso2
private abbrev duo := @RigidCStar2Cat.UnitarilyIso
private abbrev dop := @RigidCStar2Cat.IsOrthogonalProj
private abbrev sao := @SubfactorInclusion.altOdd
private abbrev sae := @SubfactorInclusion.altEven
private abbrev tsm := @TensorProduct.sum_tmul
private abbrev tts := @TensorProduct.tmul_sum
private abbrev tmt := @TensorProduct.map_tmul
private abbrev emu := @Equiv.mulLeft
private abbrev emr := @Equiv.mulRight
private abbrev epc := @Equiv.prodCongr
private abbrev ncf := @Nat.card_eq_fintype_card
private abbrev scd := @Subgroup.card_dvd_of_le
private abbrev sei := @Subtype.ext_iff
private abbrev mcl := @mul_inv_cancel_left
private abbrev icl := @inv_mul_cancel_left
private abbrev mcr := @mul_inv_cancel_right
private abbrev icr := @inv_mul_cancel_right
private abbrev crd := @Complex.ofReal_div
private abbrev crn := @Complex.ofReal_natCast
private abbrev crp := @Complex.ofReal_pow
private abbrev mfe := @Module.finrank_eq_card_basis
private abbrev ltb := @LinearMap.rTensor_tmul
private abbrev llt := @LinearMap.lTensor_tmul
private abbrev pmi := @Prod.mk.injEq
private abbrev sem := @smul_eq_mul
private theorem q00 (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b}
 (c d : C.Hom2 X Y) (g : C.Hom2 Y Z) :
 C.vcomp (c + d) g = C.vcomp c g + C.vcomp d g := C.add_vcomp c d g
private theorem q01 (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b}
 (f : C.Hom2 X Y) (c d : C.Hom2 Y Z) :
 C.vcomp f (c + d) = C.vcomp f c + C.vcomp f d := C.vcomp_add f c d
private theorem q02 (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b}
 (c : ℂ) (f : C.Hom2 X Y) (g : C.Hom2 Y Z) :
 C.vcomp (c • f) g = c • C.vcomp f g := C.smul_vcomp c f g
private theorem q03 (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b}
 (c : ℂ) (f : C.Hom2 X Y) (g : C.Hom2 Y Z) :
 C.vcomp f (c • g) = c • C.vcomp f g := C.vcomp_smul c f g
private theorem q04 (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b}
 (f g : C.Hom2 X Y) : C.dag (f + g) = C.dag f + C.dag g := C.dag_add f g
private theorem q05 (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b}
 (c : ℂ) (f : C.Hom2 X Y) : C.dag (c • f) = star c • C.dag f := C.dag_smul c f
private theorem q06 (C : RC2) (a b : C.Obj) : C.id2 (C.zero1 a b) = 0 := C.id2_zero1 a b
private theorem q07 (C : RC2) {a b : C.Obj} (X Y : C.Hom1 a b) :
 C.vcomp (C.inl X Y) (C.dag (C.inr X Y)) = 0 := C.inl_dag_inr X Y
private theorem q08 (C : RC2) {a b : C.Obj} (X Y : C.Hom1 a b) :
 C.vcomp (C.dag (C.inl X Y)) (C.inl X Y) + C.vcomp (C.dag (C.inr X Y)) (C.inr X Y) =
  C.id2 (C.dsum X Y) := C.dag_inl_add_dag_inr X Y
private theorem q09 (C : RC2) {a b c : C.Obj}
 {h i : C.Hom1 a b} {j k : C.Hom1 b c}
 (d e : C.Hom2 h i) (g : C.Hom2 j k) :
 C.hcomp (d + e) g = C.hcomp d g + C.hcomp e g := C.add_hcomp d e g
private theorem q10 (C : RC2) {a b c : C.Obj}
 {d e : C.Hom1 a b} {h i : C.Hom1 b c}
 (z : ℂ) (f : C.Hom2 d e) (g : C.Hom2 h i) :
 C.hcomp (z • f) g = z • C.hcomp f g := C.smul_hcomp z f g
private theorem q11 (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) :
 C.vcomp (dcr C X) (C.dag (dcr C X)) = (C.qdim X : ℂ) • C.id2 (C.one1 a) :=
 C.coevR_dag X
private theorem c_coevL_dag (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) :
 C.vcomp (dcl C X) (C.dag (dcl C X)) = (C.qdim X : ℂ) • C.id2 (C.one1 b) :=
 C.coevL_dag X
private theorem q12 (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b} (g : C.Hom2 Y Z) :
 C.vcomp (0 : C.Hom2 X Y) g = 0 := by
 simpa using q02 C 0 (0 : C.Hom2 X Y) g
private theorem q13 (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b} (f : C.Hom2 X Y) :
 C.vcomp f (0 : C.Hom2 Y Z) = 0 := by
 simpa using q03 C 0 f (0 : C.Hom2 Y Z)
private theorem q14 (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b}
 (d c : C.Hom2 X Y) (g : C.Hom2 Y Z) :
 C.vcomp (d - c) g = C.vcomp d g - C.vcomp c g := by
 rw [sub_eq_add_neg,q00 C, ← neg_one_smul ℂ c,q02 C,neg_one_smul, ← sub_eq_add_neg]
private theorem q15 (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b}
 (f : C.Hom2 X Y) (d c : C.Hom2 Y Z) :
 C.vcomp f (d - c) = C.vcomp f d - C.vcomp f c := by
 rw [sub_eq_add_neg,q01 C, ← neg_one_smul ℂ c,q03 C,neg_one_smul, ← sub_eq_add_neg]
private theorem q16 (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b} : C.dag (0 : C.Hom2 X Y) = 0 := by
 simpa using q05 C 0 (0 : C.Hom2 X Y)
private theorem dag_sub (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b} (f g : C.Hom2 X Y) :
 C.dag (f - g) = C.dag f - C.dag g := by
 rw [sub_eq_add_neg,q04 C, ← neg_one_smul ℂ g,q05 C,star_neg,sto,neg_one_smul,
  ← sub_eq_add_neg]
private theorem q17 (C : RC2) {a b c : C.Obj}
 {d e : C.Hom1 a b} {h i : C.Hom1 b c} (g : C.Hom2 h i) :
 C.hcomp (0 : C.Hom2 d e) g = 0 := by
 simpa using q10 C 0 (0 : C.Hom2 d e) g
private theorem q18 (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b}
 (f : C.Hom2 X Y) (h : C.vcomp (C.dag f) f = 0) : f = 0 := by
 have h1 : C.dag f = 0 := C.vcomp_dag_eq_zero (C.dag f) (by rwa [ddg C])
 rw [← ddg C f,h1,q16]
private theorem q19 (C : RC2) {a b : C.Obj} (X Y : C.Hom1 a b) :
 C.vcomp (C.inr X Y) (C.dag (C.inl X Y)) = 0 := by
 rw [← ddg C (C.inr X Y), ← ddv C,q07 C,q16]
private theorem q20 (C : RC2) {a b : C.Obj} {X : C.Hom1 a b}
 (hX : dsp C X) : dnz C X := by
 intro h0
 have _ : Subsingleton (C.Hom2 X X) :=
  ⟨fun f g => by rw [← did C f, ← did C g, h0, q12, q12]⟩
 have c : Module.finrank ℂ (C.Hom2 X X)=0:=Module.finrank_zero_of_subsingleton
 exact zero_ne_one (c.symm.trans hX)
private theorem q21 (C : RC2) (a : C.Obj) : dnz C (C.one1 a) :=
 q20 C (C.finrank_one1 a)
private theorem q22 (C : RC2) {a b : C.Obj} {X : C.Hom1 a b}
 (hX : dsp C X) (f : C.Hom2 X X) :
 ∃ z : ℂ, f = z • C.id2 X := by
 have d : C.id2 X ≠ 0:=q20 C hX
 have e : Submodule.span ℂ ({C.id2 X} : Set (C.Hom2 X X)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  change Module.finrank ℂ _=Module.finrank ℂ (C.Hom2 X X);rw [hX,finrank_span_singleton d]
 have c : f ∈ Submodule.span ℂ ({C.id2 X} : Set (C.Hom2 X X)):=e ▸ Submodule.mem_top
 rcases Submodule.mem_span_singleton.mp c with ⟨z,hz⟩;exact ⟨z,hz.symm⟩
private theorem q23 (C : RC2) {a b : C.Obj} {X : C.Hom1 a b} (hX : dnz C X) {c d : ℂ}
 (h : c • C.id2 X = d • C.id2 X) : c = d := by
 exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right hX)
private theorem q24 (C : RC2) {a b : C.Obj}
 {X Y : C.Hom1 a b} (hX : dnz C X) {f : C.Hom2 X Y}
 (hf : f ≠ 0) {z : ℂ}
 (hz : C.vcomp f (C.dag f) = z • C.id2 X) : z = (z.re : ℂ) ∧ 0 < z.re := by
 have d : star z=z := by
  apply q23 C hX
  rw [← C.dag_id2 X, ← q05 C, ← hz,ddv C,ddg C,hz,C.dag_id2]
 have e : z.im=0:=Complex.conj_eq_iff_im.mp d
 have c : z = (z.re : ℂ) := Complex.ext rfl (by simp [e])
 have g : 0 ≤ z.re:=C.vcomp_dag_scalar_nonneg f z hz hX
 have h : z.re ≠ 0 := fun i =>
  hf (C.vcomp_dag_eq_zero f (by rw [hz, c, i, Complex.ofReal_zero, zsm]))
 exact ⟨c,lt_of_le_of_ne g h.symm⟩
private def uiRf (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) : dui C X X :=
 ⟨C.id2 X, by rw [C.dag_id2, did C], by rw [C.dag_id2, did C]⟩
private def uiSy (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b}
 (u : dui C X Y) : dui C Y X :=
 ⟨C.dag u.hom, by rw [ddg C, u.dag_hom], by rw [ddg C, u.hom_dag]⟩
private def uiTr (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b}
 (u : dui C X Y) (v : dui C Y Z) : dui C X Z where
 hom:=C.vcomp u.hom v.hom
 hom_dag := by
  rw [ddv C,dvc C, ← dvc C v.hom,v.hom_dag,did C,u.hom_dag]
 dag_hom := by
  rw [ddv C,dvc C, ← dvc C (C.dag u.hom),u.dag_hom,did C,v.dag_hom]
private def uiHc (C : RC2) {a b c : C.Obj}
 {d e : C.Hom1 a b} {g h : C.Hom1 b c}
 (u : dui C d e) (v : dui C g h) :
 dui C (C.comp1 d g) (C.comp1 e h) where
 hom:=C.hcomp u.hom v.hom
 hom_dag := by rw [ddh C, dhv C, u.hom_dag, v.hom_dag, dhi C]
 dag_hom := by rw [ddh C, dhv C, u.dag_hom, v.dag_hom, dhi C]
private def uiAs (C : RC2) {a b c d : C.Obj} (X : C.Hom1 a b) (Y : C.Hom1 b c) (Z : C.Hom1 c d) :
 dui C (C.comp1 (C.comp1 X Y) Z) (C.comp1 X (C.comp1 Y Z)) :=
 ⟨C.assoc X Y Z,dad C X Y Z,dda C X Y Z⟩
private def uiL (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) :
 dui C (C.comp1 (C.one1 a) X) X :=
 ⟨dlu C X,dld C X,ddl C X⟩
private def uiR (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) :
 dui C (C.comp1 X (C.one1 b)) X :=
 ⟨dru C X,drd C X,ddr C X⟩
private theorem q25 (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) : dis C X X :=
 ⟨C.id2 X, by rw [C.dag_id2, did C]⟩
private theorem q26 (C : RC2) {a b : C.Obj} {X Y Z : C.Hom1 a b}
 (c : dis C X Y) (d : dis C Y Z) : dis C X Z := by
 rcases c with ⟨ι₁,hι₁⟩;rcases d with ⟨ι₂,hι₂⟩
 exact ⟨C.vcomp ι₁ ι₂,by
  rw [ddv C,dvc C, ← dvc C ι₂,hι₂,did C,hι₁]⟩
private theorem q27 (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b}
 (u : dui C X Y) : dis C X Y :=
 ⟨u.hom,u.hom_dag⟩
private theorem q28 (C : RC2) {a b c : C.Obj}
 {d e : C.Hom1 a b} {g i : C.Hom1 b c}
 (hX : dis C d e) (hY : dis C g i) :
 dis C (C.comp1 d g) (C.comp1 e i) := by
 rcases hX with ⟨ι₁,hι₁⟩;rcases hY with ⟨ι₂,hι₂⟩
 exact ⟨C.hcomp ι₁ ι₂, by rw [ddh C, dhv C, hι₁, hι₂, dhi C]⟩
private def q29 (C : RC2) {a b : C.Obj} {X : C.Hom1 a b}
 (f : C.Hom2 X X) : C.Hom2 (C.one1 a) (C.one1 a) :=
 C.vcomp (C.vcomp (dcr C X) (C.hcomp f (C.id2 (C.conj1 X)))) (C.dag (dcr C X))
private theorem q30 (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) :
 q29 C (C.id2 X) = (C.qdim X : ℂ) • C.id2 (C.one1 a) := by
 dsimp only [q29];rw [dhi C,dvi C,q11 C]
private theorem qtrLoop_add (C : RC2) {a b : C.Obj} {X : C.Hom1 a b} (f g : C.Hom2 X X) :
 q29 C (f + g) = q29 C f + q29 C g := by
 dsimp only [q29];rw [q09 C,q01 C,q00 C]
private theorem q31 (C : RC2) {a b : C.Obj} {Y X : C.Hom1 a b}
 {ι : C.Hom2 Y X} (hι : C.vcomp ι (C.dag ι) = C.id2 Y) :
 q29 C (C.vcomp (C.dag ι) ι) = (C.qdim Y : ℂ) • C.id2 (C.one1 a) := by
 dsimp only [q29];rw [C.qtrace_comm (C.dag ι) ι,hι,dhi C,dvi C,q11 C]
private theorem q32 (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) : 0 ≤ C.qdim X :=
 C.vcomp_dag_scalar_nonneg (dcr C X) (C.qdim X : ℂ) (q11 C X) (q21 C a)
private theorem q33 (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) : 0 < C.qdim X ↔ dnz C X := by
 constructor
 · intro hp h0
   have c : dcr C X=0 := by
    rw [← dvi C (dcr C X), ← dhi C X (C.conj1 X),h0,q17,q13]
   have d : (C.qdim X : ℂ)=0:=q23 C (q21 C a)
    (by rw [← q11 C X, c, q12, zsm])
   exact ne_of_gt hp (Complex.ofReal_eq_zero.mp d)
 · intro hne
   have e : dcr C X ≠ 0 := fun c=>hne (by
    dsimp only [dcr] at c;rw [← C.zigzag_right X,c,q17,q13,q12,q12])
   exact lt_of_le_of_ne (q32 C X) fun hq=>e (C.vcomp_dag_eq_zero _
    (by rw [q11 C X, ← hq, Complex.ofReal_zero, zsm]))
private theorem q34 (C : RC2) {a b : C.Obj} {X : C.Hom1 a b}
 (h : ¬ dnz C X) : C.qdim X = 0 :=
 le_antisymm (le_of_not_gt fun hp=>h ((q33 C X).mp hp)) (q32 C X)
private theorem q35 (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b}
 (u : dui C X Y) : C.qdim X = C.qdim Y := by
 apply clm
 apply q23 C (q21 C a)
 rw [← q31 C u.hom_dag,u.dag_hom,q30]
private theorem q36 (C : RC2) {a b : C.Obj} (X Y : C.Hom1 a b) :
 C.qdim (C.dsum X Y) = C.qdim X + C.qdim Y := by
 apply clm
 apply q23 C (q21 C a)
 rw [← q30 C (C.dsum X Y), ← q08 C,qtrLoop_add,q31 C (C.inl_dag X Y),q31 C (C.inr_dag X Y),
  ← asm,Complex.ofReal_add]
private theorem q37 (C : RC2) (a : C.Obj) : C.qdim (C.one1 a) = 1 := by
 have c : 0 < C.qdim (C.one1 a):=(q33 C (C.one1 a)).mpr (q21 C a)
 have d : C.qdim (C.one1 a) * C.qdim (C.one1 a)=C.qdim (C.one1 a) * 1 := by
  rw [muo, ← C.qdim_comp1,q35 C (uiL C (C.one1 a))]
 exact mul_left_cancel₀ (ne_of_gt c) d
private theorem qdim_zero1 (C : RC2) (a b : C.Obj) : C.qdim (C.zero1 a b) = 0 :=
 q34 C fun h=>h (q06 C a b)
private theorem q38 (C : RC2) {a b : C.Obj} {X : C.Hom1 a b}
 (hX : dnz C X) : dis C (C.one1 a) (C.comp1 X (C.conj1 X)) := by
 have hd : 0 < C.qdim X:=(q33 C X).mpr hX;let c : ℂ := ((Real.sqrt (C.qdim X))⁻¹ : ℝ)
 refine ⟨c • dcr C X, ?_⟩
 rw [q05 C,q02 C,q03 C,q11 C X,sms,sms]
 have hc : c * (star c * (C.qdim X : ℂ))=1 := by
  dsimp only [c];simp only [csd,cjr];norm_cast
  rw [← mac, ← mul_inv,rms (le_of_lt hd),inv_mul_cancel₀ (ne_of_gt hd)]
 rw [mac,hc,osm]
private theorem q39 (C : RC2) {a b : C.Obj} {X : C.Hom1 a b}
 (hX : dnz C X) : dis C (C.one1 b) (C.comp1 (C.conj1 X) X) := by
 have hd : 0 < C.qdim X:=(q33 C X).mpr hX;let c : ℂ := ((Real.sqrt (C.qdim X))⁻¹ : ℝ)
 refine ⟨c • dcl C X, ?_⟩
 rw [q05 C,q02 C,q03 C,c_coevL_dag C X,sms,sms]
 have hc : c * (star c * (C.qdim X : ℂ))=1 := by
  dsimp only [c];simp only [csd,cjr];norm_cast
  rw [← mac, ← mul_inv,rms (le_of_lt hd),inv_mul_cancel₀ (ne_of_gt hd)]
 rw [mac,hc,osm]
private theorem q40 (C : RC2) {a b : C.Obj} {X : C.Hom1 a b}
 {p : C.Hom2 X X} (hp : dop C p) :
 ∃ (c d : C.Hom1 a b) (ι₁ : C.Hom2 c X) (ι₂ : C.Hom2 d X),
  C.vcomp ι₁ (C.dag ι₁) = C.id2 c ∧ C.vcomp (C.dag ι₁) ι₁ = p ∧
  C.vcomp ι₂ (C.dag ι₂) = C.id2 d ∧ C.vcomp (C.dag ι₂) ι₂ = C.id2 X - p ∧
  (C.vcomp ι₁ (C.dag ι₂) = 0) ∧
  Nonempty (dui C (C.dsum c d) X) := by
 obtain ⟨c, ι₁,hι₁,e⟩:=C.splitProj p hp.1 hp.2;let q : C.Hom2 X X:=C.id2 X - p
 have hq : C.vcomp q q=q := by
  dsimp only [q]
  rw [q14,q15,q15,did C,did C,dvi C,hp.1,sub_self,sub_zero]
 have k : C.dag q = q := by dsimp only [q]; rw [dag_sub, C.dag_id2, hp.2]
 obtain ⟨d, ι₂,hι₂,g⟩:=C.splitProj q hq k
 have i : C.vcomp ι₁ (C.dag ι₂)=0 := by
  have l : C.vcomp p q = 0 := by dsimp only [q]; rw [q15, dvi C, hp.1, sub_self]
  have h1 : C.vcomp ι₁ p = ι₁ := by rw [← e, ← dvc C, hι₁, did C]
  have h2 : C.vcomp q (C.dag ι₂) = C.dag ι₂ := by rw [← g, dvc C, hι₂, dvi C]
  rw [← h1, ← h2,dvc C, ← dvc C p,l,q12,q13]
 have j : C.vcomp ι₂ (C.dag ι₁) = 0 := by rw [← ddg C ι₂, ← ddv C, i, q16]
 let u : C.Hom2 (C.dsum c d) X :=
  C.vcomp (C.dag (C.inl c d)) ι₁ + C.vcomp (C.dag (C.inr c d)) ι₂
 refine ⟨c,d, ι₁, ι₂,hι₁,e,hι₂,g,i,⟨⟨u, ?_, ?_⟩⟩⟩
 · dsimp only [u];rw [q04 C,q00 C,q01 C,q01 C]
   simp only [ddv C,ddg C,dvc C]
   rw [← dvc C ι₁ (C.dag ι₁),hι₁,did C, ← dvc C ι₁ (C.dag ι₂),i,q12,q13,
    ← dvc C ι₂ (C.dag ι₁),j,q12,q13,
    ← dvc C ι₂ (C.dag ι₂),hι₂,did C,
    azr,zad,q08 C]
 · dsimp only [u];rw [q04 C,q00 C,q01 C,q01 C]
   simp only [ddv C,ddg C,dvc C]
   rw [← dvc C (C.inl c d),C.inl_dag,did C, ← dvc C (C.inl c d),q07 C,q12,q13,
    ← dvc C (C.inr c d),q19,q12,q13,
    ← dvc C (C.inr c d),C.inr_dag,did C,
    e,g,azr,zad,add_sub_cancel]
private theorem q41 (C : RC2) {a b : C.Obj} (W X Y : C.Hom1 a b) :
 Module.finrank ℂ (C.Hom2 W (C.dsum X Y)) =
  Module.finrank ℂ (C.Hom2 W X) + Module.finrank ℂ (C.Hom2 W Y) := by
 let e : C.Hom2 W (C.dsum X Y) ≃ₗ[ℂ] C.Hom2 W X × C.Hom2 W Y :=
  { toFun := fun f=>(C.vcomp f (C.dag (C.inl X Y)),C.vcomp f (C.dag (C.inr X Y)))
    map_add' := fun f g => by ext <;> simp [q00 C]
    map_smul' := fun c f => by ext <;> simp [q02 C]
    invFun := fun g=>C.vcomp g.1 (C.inl X Y) + C.vcomp g.2 (C.inr X Y)
    left_inv := fun f => by
      simp only [dvc C, ← q01 C,q08 C,dvi C]
    right_inv := fun g => by
      ext <;> simp [q00 C,dvc C,C.inl_dag,C.inr_dag,q07 C,q19,dvi C,q13] }
 rw [LinearEquiv.finrank_eq e,Module.finrank_prod]
private theorem q42 (C : RC2) {a b : C.Obj} (W : C.Hom1 a b)
 {X Y : C.Hom1 a b} (u : dui C X Y) :
 Module.finrank ℂ (C.Hom2 W X) = Module.finrank ℂ (C.Hom2 W Y) := by
 refine LinearEquiv.finrank_eq
  { toFun := fun f=>C.vcomp f u.hom,map_add' := fun f g=>q00 C f g u.hom
    map_smul' := fun c f=>q02 C c f u.hom
    invFun := fun g=>C.vcomp g (C.dag u.hom)
    left_inv := fun f => by dsimp; rw [dvc C, u.hom_dag, dvi C]
    right_inv := fun g => by dsimp; rw [dvc C, u.dag_hom, dvi C] }
private theorem q43 (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b} (u : dui C X Y) :
 Module.finrank ℂ (C.Hom2 X X) = Module.finrank ℂ (C.Hom2 Y Y) := by
 refine LinearEquiv.finrank_eq
  { toFun := fun f=>C.vcomp (C.dag u.hom) (C.vcomp f u.hom)
    map_add' := fun f g => by rw [q00 C, q01 C]
    map_smul' := fun c f => by rw [q02 C, q03 C]; rfl
    invFun := fun g=>C.vcomp u.hom (C.vcomp g (C.dag u.hom))
    left_inv := fun f => by
      simp only [dvc C, ← dvc C u.hom (C.dag u.hom),u.hom_dag,did C,dvi C]
    right_inv := fun g => by
      simp only [dvc C, ← dvc C (C.dag u.hom) u.hom,u.dag_hom,did C,dvi C] }
private theorem q44 (C : RC2) {a b : C.Obj} (X : C.Hom1 a b)
 (hfr : 2 ≤ Module.finrank ℂ (C.Hom2 X X)) :
 ∃ p : C.Hom2 X X, dop C p ∧ p ≠ 0 ∧ p ≠ C.id2 X := by
 have a4 : C.id2 X ≠ 0 := fun h0 => by
  have _ : Subsingleton (C.Hom2 X X) :=
   ⟨fun f g => by rw [← did C f, ← did C g, h0, q12, q12]⟩
  have hz : Module.finrank ℂ (C.Hom2 X X)=0:=Module.finrank_zero_of_subsingleton;omega
 have A : Submodule.span ℂ ({C.id2 X} : Set (C.Hom2 X X)) ≠ ⊤ := fun a5 => by
  have h1 : Module.finrank ℂ (C.Hom2 X X)=1 := by
   rw [← finrank_top ℂ (C.Hom2 X X), ← a5,finrank_span_singleton a4]
  omega
 obtain ⟨f,hf⟩ : ∃ f : C.Hom2 X X,f ∉ Submodule.span ℂ ({C.id2 X} : Set (C.Hom2 X X)) := by
  by_contra hall
  exact A (eq_top_iff.mpr fun x _=>Classical.byContradiction fun hx=>hall ⟨x,hx⟩)
 obtain ⟨h,L,a6⟩ : ∃ h : C.Hom2 X X,C.dag h=h ∧
  h ∉ Submodule.span ℂ ({C.id2 X} : Set (C.Hom2 X X)) := by
  let e : C.Hom2 X X:=(2⁻¹ : ℂ) • (f + C.dag f)
  let i : C.Hom2 X X:=(-(2⁻¹ * Complex.I)) • (f - C.dag f)
  have U : C.dag e=e := by
   dsimp only [e];rw [q05 C,q04 C,ddg C,acm];norm_num
  have V : C.dag i=i := by
   dsimp only [i];rw [q05 C,dag_sub,ddg C];rw [csd]
   simp only [map_neg,map_mul,map_inv₀,map_ofNat,Complex.conj_I,mul_neg,neg_neg]
   rw [← neg_sub (C.dag f) f,smul_neg,neg_smul,neg_neg]
  by_cases B : e ∈ Submodule.span ℂ ({C.id2 X} : Set (C.Hom2 X X))
  · refine ⟨i,V,fun W=>hf ?_⟩
    have a7 : f=e + Complex.I • i := by
     dsimp only [e,i]
     rw [sms,show Complex.I * -(2⁻¹ * Complex.I)=(2⁻¹ : ℂ) by
      rw [mul_neg,mul_left_comm,Complex.I_mul_I];norm_num,
      ← sma,add_add_sub_cancel, ← two_smul ℂ f,sms]
     norm_num
    exact a7 ▸ sad _ B (ssm2 _ _ W)
  · exact ⟨e,U,B⟩
 let D : Ring (C.Hom2 X X) :=
  { (C.instAddCommGroup X X) with
    one:=C.id2 X
    mul:=C.vcomp
    mul_assoc:=dvc C
    one_mul:=did C
    mul_one:=dvi C
    left_distrib:=q01 C
    right_distrib:=q00 C
    zero_mul:=q12 C
    mul_zero:=q13 C }
 let _ : Ring (C.Hom2 X X):=D
 let _ : Algebra ℂ (C.Hom2 X X) :=
  Algebra.ofModule (fun r x y=>q02 C r x y) (fun r x y=>q03 C r x y)
 let _ : FiniteDimensional ℂ (C.Hom2 X X):=C.instFiniteDimensional X X
 have d : ∀ q : Polynomial ℂ,
  C.dag (Polynomial.aeval h q)=Polynomial.aeval h (q.map (starRingEnd ℂ)) := by
  intro q
  induction q using Polynomial.induction_on' with
  | add ao ap Y Z => rw [map_add, Polynomial.map_add, map_add, q04 C, Y, Z]
  | monomial n c =>
    rw [Polynomial.aeval_monomial,Polynomial.map_monomial,Polynomial.aeval_monomial,
     Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
     smul_mul_assoc,omu,smul_mul_assoc,omu,q05 C]
    congr 1
    induction n with
    | zero => exact C.dag_id2 X
    | succ n ihn =>
      rw [pow_succ];change C.dag (C.vcomp (h ^ n) h)=_
      rw [ddv C,ihn,L];exact (pow_succ' h n).symm
 have _ : Nontrivial (C.Hom2 X X):=⟨⟨C.id2 X,0,a4⟩⟩;let μ : Polynomial ℂ := minpoly ℂ h
 have O : IsIntegral ℂ h:=Algebra.IsIntegral.isIntegral h
 have k : μ.Monic:=minpoly.monic O
 have ac : 2 ≤ μ.natDegree := by
  have aq : 0 < μ.natDegree:=minpoly.natDegree_pos O;by_contra hlt
  have a0 : μ.natDegree = 1 := by omega
  have E:=Polynomial.eq_X_add_C_of_degree_eq_one
   ((Polynomial.degree_eq_iff_natDegree_eq_of_pos zero_lt_one).mpr a0)
  rw [k.leadingCoeff,map_one,omu] at E
  have F : Polynomial.aeval h μ = 0:=minpoly.aeval ℂ h
  rw [E,map_add,Polynomial.aeval_X,Polynomial.aeval_C,
   Algebra.algebraMap_eq_smul_one] at F
  exact a6 (Submodule.mem_span_singleton.mpr
   ⟨-μ.coeff 0, by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left F).symm⟩)
 obtain ⟨r,hr⟩ : ∃ r : ℂ, μ.IsRoot r :=
  IsAlgClosed.exists_root μ (by
   rw [Polynomial.degree_eq_natDegree k.ne_zero]
   exact ne_of_gt (by exact_mod_cast (show 0 < μ.natDegree by omega)))
 obtain ⟨Q,hμQ⟩:=Polynomial.dvd_iff_isRoot.mpr hr
 have u : Q ≠ 0 := fun h0 => k.ne_zero (by rw [hμQ, h0, muz])
 have a1 : Q.natDegree < μ.natDegree := by
  have hm:=Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) u
  rw [← hμQ,Polynomial.natDegree_X_sub_C] at hm;omega
 let w : C.Hom2 X X:=Polynomial.aeval h Q
 have o : w ≠ 0 := fun h0 =>
  not_le_of_gt a1 (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ h h0) u)
 have ad : C.vcomp h w=r • w := by
  have F : Polynomial.aeval h μ = 0:=minpoly.aeval ℂ h
  rw [hμQ,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,
   Algebra.algebraMap_eq_smul_one] at F
  have S : C.vcomp (h - r • C.id2 X) w=0:=F
  rw [q14,q02 C,did C] at S;exact sub_eq_zero.mp S
 have l : star r=r := by
  have ae : C.vcomp (C.dag w) w ≠ 0 := fun h0=>o (q18 C w h0)
  have h1 : C.vcomp (C.dag w) (C.vcomp h w) = r • C.vcomp (C.dag w) w := by rw [ad, q03 C]
  have h2 : star r • C.vcomp (C.dag w) w=r • C.vcomp (C.dag w) w := by
   have hc:=cga C.dag h1
   rw [ddv C,ddv C,ddg C,L,dvc C,q05 C,ddv C,ddg C] at hc
   exact hc.symm.trans h1
  exact sub_eq_zero.mp
   ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h2)).resolve_right ae)
 have j : Q.eval r ≠ 0 := by
  intro h0;obtain ⟨R,af⟩:=Polynomial.dvd_iff_isRoot.mpr h0
  have a2 : μ ∣ Q * Q:=⟨R,by
   calc Q * Q = (Polynomial.X - Polynomial.C r) * R * Q := by rw [← af]
     _ = (Polynomial.X - Polynomial.C r) * Q * R := by ring
     _ = μ * R := by rw [← hμQ]⟩
  rcases a2 with ⟨T,hT⟩
  have a8 : C.vcomp w w=0 := by
   change Polynomial.aeval h Q * Polynomial.aeval h Q=0
   rw [← map_mul,hT,map_mul,minpoly.aeval ℂ h,zmu]
  have a3 : C.vcomp (C.dag w) w=C.vcomp w (C.dag w) := by
   change C.dag (Polynomial.aeval h Q) * Polynomial.aeval h Q =
    Polynomial.aeval h Q * C.dag (Polynomial.aeval h Q)
   rw [d Q, ← map_mul, ← map_mul,mcm]
  let z : C.Hom2 X X:=C.vcomp (C.dag w) w
  have ag : C.dag z = z := by simp [z, ddv C, ddg C]
  have ah : C.vcomp z (C.dag z)=0 := by
   rw [ag];dsimp only [z]
   rw [dvc C, ← dvc C w, ← a3,dvc C (C.dag w),a8,q13,q13]
  exact o (q18 C w (C.vcomp_dag_eq_zero z ah))
 let P : Polynomial ℂ := Polynomial.C (Q.eval r)⁻¹ * Q;let p : C.Hom2 X X:=Polynomial.aeval h P
 have ai : C.vcomp p p=p := by
  have a0 : Polynomial.X - Polynomial.C r ∣ P - 1 := by
   rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_one,
    inv_mul_cancel₀ j,sub_self]
  have hdμ : μ ∣ P * (P - 1) := by
   rw [hμQ,mcm (Polynomial.X - Polynomial.C r) Q]
   exact mul_dvd_mul ⟨Polynomial.C (Q.eval r)⁻¹,mcm _ _⟩ a0
  rcases hdμ with ⟨T,hT⟩
  have h0 : Polynomial.aeval h (P * (P - 1))=0 := by
   rw [hT,map_mul,minpoly.aeval ℂ h,zmu]
  rw [map_mul,map_sub,map_one] at h0;have a9 : C.vcomp p (p - C.id2 X)=0:=h0
  rw [q15,dvi C] at a9;exact sub_eq_zero.mp a9
 have aj : C.dag p=p := by
  have hμc : μ.map (starRingEnd ℂ) = μ :=
   Polynomial.eq_of_monic_of_dvd_of_natDegree_le k (k.map _)
    (minpoly.dvd ℂ h (by rw [← d μ, minpoly.aeval ℂ h, q16]))
    Polynomial.natDegree_map_le
  have aa : Q.map (starRingEnd ℂ)=Q := by
   apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r)
   have hc:=cga (Polynomial.map (starRingEnd ℂ)) hμQ
   rw [hμc,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at hc
   change μ = (Polynomial.X - Polynomial.C (star r)) * Q.map (starRingEnd ℂ) at hc
   rw [l,hμQ] at hc;exact hc.symm
  have ab : star (Q.eval r)=Q.eval r := by
   calc star (Q.eval r) = (starRingEnd ℂ) (Q.eval r) := rfl
     _ = Q.eval₂ (starRingEnd ℂ) ((starRingEnd ℂ) r) :=
         Q.hom_eval₂ (RingHom.id ℂ) (starRingEnd ℂ) r
     _ = (Q.map (starRingEnd ℂ)).eval (star r) :=
         (Polynomial.eval_map (starRingEnd ℂ) (star r)).symm
     _ = Q.eval r := by rw [aa, l]
  have ak : P.map (starRingEnd ℂ)=P := by
   dsimp only [P];rw [Polynomial.map_mul,Polynomial.map_C,aa];congr 2
   change star (Q.eval r)⁻¹ = (Q.eval r)⁻¹;rw [star_inv₀,ab]
  rw [d P,ak]
 have G : p ≠ 0 := by
  dsimp only [p,P]
  rw [map_mul,Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,omu]
  exact smul_ne_zero (inv_ne_zero j) o
 have H : p ≠ C.id2 X := fun al => by
  have am : P.natDegree=Q.natDegree := by
   rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero j)) u,
    Polynomial.natDegree_C,zad]
  have an : 1 ≤ Q.natDegree := by
   have hm:=Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) u
   rw [← hμQ,Polynomial.natDegree_X_sub_C] at hm;omega
  have J : P - 1 ≠ 0 := fun h0 => by
   have : P.natDegree = 0 := by rw [sub_eq_zero.mp h0, Polynomial.natDegree_one]
   omega
  have K : (P - 1).natDegree < μ.natDegree :=
   lt_of_le_of_lt (Polynomial.natDegree_sub_le P 1)
    (by rw [am, Polynomial.natDegree_one]; omega)
  have h0 : Polynomial.aeval h (P - 1) = 0 := by rw [map_sub, map_one]; exact sub_eq_zero.mpr al
  exact not_le_of_gt K (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ h h0) J)
 exact ⟨p,⟨ai,aj⟩,G,H⟩
private def nDs (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) : ℕ → C.Hom1 a b
 | 0 => C.zero1 a b
 | n + 1 => C.dsum X (nDs C X n)
private def uiDs (C : RC2) {a b : C.Obj} {c d e g : C.Hom1 a b}
 (u : dui C c d) (v : dui C e g) :
 dui C (C.dsum c e) (C.dsum d g) := by
 refine ⟨C.vcomp (C.dag (C.inl c e)) (C.vcomp u.hom (C.inl d g)) +
  C.vcomp (C.dag (C.inr c e)) (C.vcomp v.hom (C.inr d g)), ?_, ?_⟩
 · rw [q04 C,q00 C,q01 C,q01 C];simp only [ddv C,ddg C,dvc C]
   rw [← dvc C (C.inl d g),C.inl_dag,did C, ← dvc C u.hom,u.hom_dag,did C,
    ← dvc C (C.inl d g),q07 C,q12,q13,q13,
    ← dvc C (C.inr d g),q19,q12,q13,q13,
    ← dvc C (C.inr d g),C.inr_dag,did C,
    ← dvc C v.hom,v.hom_dag,did C,
    azr,zad,q08 C]
 · rw [q04 C,q00 C,q01 C,q01 C];simp only [ddv C,ddg C,dvc C]
   rw [← dvc C (C.inl c e),C.inl_dag,did C, ← dvc C (C.dag u.hom),u.dag_hom,did C,
    ← dvc C (C.inl c e),q07 C,q12,q13,q13,
    ← dvc C (C.inr c e),q19,q12,q13,q13,
    ← dvc C (C.inr c e),C.inr_dag,did C,
    ← dvc C (C.dag v.hom),v.dag_hom,did C,
    azr,zad,q08 C]
private def uiNA (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) :
 ∀ m n : ℕ, dui C (C.dsum (nDs C X m) (nDs C X n)) (nDs C X (m + n))
 | 0, n => by
   rw [zad]; dsimp only [nDs]
   refine ⟨C.dag (C.inr (C.zero1 a b) (nDs C X n)), ?_, by rw [ddg C, C.inr_dag]⟩
   have l : C.inl (C.zero1 a b) (nDs C X n) = 0 := by
    rw [← did C (C.inl _ _),q06 C,q12]
   have h:=q08 C (C.zero1 a b) (nDs C X n);rw [l,q13,zad] at h;rw [ddg C];exact h
 | m + 1, n =>
   have c : ∀ A B D : C.Hom1 a b,
    dui C (C.dsum (C.dsum A B) D) (C.dsum A (C.dsum B D)) := fun A B D =>
    let d:=C.vcomp (C.inl A B) (C.inl (C.dsum A B) D)
    let e:=C.vcomp (C.inr A B) (C.inl (C.dsum A B) D);let g:=C.inr (C.dsum A B) D
    let i:=C.inl A (C.dsum B D);let j:=C.vcomp (C.inl B D) (C.inr A (C.dsum B D))
    let k:=C.vcomp (C.inr B D) (C.inr A (C.dsum B D))
    { hom:=(C.vcomp (C.dag d) i + C.vcomp (C.dag e) j) + C.vcomp (C.dag g) k
      hom_dag := by
        dsimp only [d,e,g,i,j,k]
        simp only [q04 C,q00 C,q01 C,ddv C,ddg C,dvc C]
        simp only [← dvc C (C.inl A (C.dsum B D)), ← dvc C (C.inr A (C.dsum B D)),
          C.inl_dag,C.inr_dag,q07 C,q19,did C,q12,q13]
        simp only [← dvc C (C.inl B D), ← dvc C (C.inr B D),C.inl_dag,
          C.inr_dag,q07 C,q19,did C,q12,q13,
          azr,zad]
        have q : C.vcomp (C.dag (C.inl (C.dsum A B) D))
            (C.vcomp (C.dag (C.inl A B)) (C.vcomp (C.inl A B) (C.inl (C.dsum A B) D))) +
            C.vcomp (C.dag (C.inl (C.dsum A B) D))
            (C.vcomp (C.dag (C.inr A B)) (C.vcomp (C.inr A B) (C.inl (C.dsum A B) D))) =
            C.vcomp (C.dag (C.inl (C.dsum A B) D)) (C.inl (C.dsum A B) D) := by
          rw [← q01 C, ← dvc C (C.dag (C.inl A B)), ← dvc C (C.dag (C.inr A B)), ← q00 C,
            q08 C,did C]
        rw [q,q08 C]
      dag_hom := by
        dsimp only [d,e,g,i,j,k]
        simp only [q04 C,q00 C,q01 C,ddv C,ddg C,dvc C]
        simp only [← dvc C (C.inl (C.dsum A B) D), ← dvc C (C.inr (C.dsum A B) D),
          C.inl_dag,C.inr_dag,q07 C,q19,did C,q12,q13]
        simp only [← dvc C (C.inl A B), ← dvc C (C.inr A B),C.inl_dag,
          C.inr_dag,q07 C,q19,did C,q12,q13,
          azr,zad]
        have u : C.vcomp (C.dag (C.inr A (C.dsum B D)))
            (C.vcomp (C.dag (C.inl B D)) (C.vcomp (C.inl B D) (C.inr A (C.dsum B D)))) +
            C.vcomp (C.dag (C.inr A (C.dsum B D)))
            (C.vcomp (C.dag (C.inr B D)) (C.vcomp (C.inr B D) (C.inr A (C.dsum B D)))) =
            C.vcomp (C.dag (C.inr A (C.dsum B D))) (C.inr A (C.dsum B D)) := by
          rw [← q01 C, ← dvc C (C.dag (C.inl B D)), ← dvc C (C.dag (C.inr B D)), ← q00 C,
            q08 C,did C]
        rw [aac,u,q08 C] }
   have o:=uiTr C (c X (nDs C X m) (nDs C X n))
    (uiDs C (uiRf C X) (uiNA C X m n))
   Nat.succ_add m n ▸ o
private def uiHDL (C : RC2) {a b c : C.Obj} (d e : C.Hom1 a b) (Y : C.Hom1 b c) :
 dui C (C.comp1 (C.dsum d e) Y) (C.dsum (C.comp1 d Y) (C.comp1 e Y)) := by
 let A:=C.comp1 d Y;let B:=C.comp1 e Y;let D:=C.comp1 (C.dsum d e) Y
 refine ⟨C.vcomp (C.hcomp (C.dag (C.inl d e)) (C.id2 Y)) (C.inl A B) +
  C.vcomp (C.hcomp (C.dag (C.inr d e)) (C.id2 Y)) (C.inr A B), ?_, ?_⟩
 · simp only [q04 C,q00 C,q01 C,ddv C,ddg C,ddh C,C.dag_id2,dvc C]
   rw [← dvc C (C.inl A B),C.inl_dag,did C, ← dvc C (C.inl A B),q07 C,q12,q13,azr,
    ← dvc C (C.inr A B),q19,q12,q13,zad,
    ← dvc C (C.inr A B),C.inr_dag,did C,
    dhv C,dhv C,did C, ← q09 C,
    q08 C,dhi C]
 · simp only [q04 C,q00 C,q01 C,ddv C,ddg C,ddh C,C.dag_id2,dvc C]
   rw [← dvc C (C.hcomp (C.inl d e) _),dhv C,C.inl_dag,did C,dhi C,did C,
    ← dvc C (C.hcomp (C.inl d e) _),dhv C,q07 C,q17,
    q12,q13,azr,
    ← dvc C (C.hcomp (C.inr d e) _),dhv C,q19,q17,
    q12,q13,zad,
    ← dvc C (C.hcomp (C.inr d e) _),dhv C,C.inr_dag,did C,
    dhi C,did C,q08 C]
private def uiHNL (C : RC2) {a b c : C.Obj} (X : C.Hom1 a b) (Y : C.Hom1 b c) :
 ∀ n : ℕ, dui C (C.comp1 (nDs C X n) Y) (nDs C (C.comp1 X Y) n)
 | 0 => by
   dsimp only [nDs]
   exact ⟨0, by rw [q12, ← dhi C, q06 C, q17],
    by rw [q13, q06 C]⟩
 | n + 1 =>
   uiTr C (uiHDL C X (nDs C X n) Y)
    (uiDs C (uiRf C (C.comp1 X Y)) (uiHNL C X Y n))
private def uiNC (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b}
 (u : dui C X Y) : ∀ n : ℕ, dui C (nDs C X n) (nDs C Y n)
 | 0 => uiRf C (C.zero1 a b)
 | n + 1 => uiDs C u (uiNC C u n)
private def uiNM (C : RC2) {a b : C.Obj} (X : C.Hom1 a b) (m : ℕ) :
 ∀ n : ℕ, dui C (nDs C (nDs C X m) n) (nDs C X (m * n))
 | 0 => Nat.mul_zero m ▸ uiRf C (C.zero1 a b)
 | n + 1 =>
   have h := uiTr C (uiDs C (uiRf C _) (uiNM C X m n))
    (uiNA C X m (m * n))
   (by rw [Nat.mul_succ, acm] : m + m * n = m * (n + 1)) ▸ h
private theorem q45 (C : RC2) {a b : C.Obj}
 {Y X : C.Hom1 a b} (hY : dsp C Y) (hX : dsp C X)
 (d : dis C Y X) : duo C Y X := by
 rcases d with ⟨ι,hι⟩;rcases q22 C hX (C.vcomp (C.dag ι) ι) with ⟨z,hz⟩
 have c : z * z=z := by
  apply q23 C (q20 C hX)
  calc (z * z) • C.id2 X = C.vcomp (z • C.id2 X) (C.vcomp (C.dag ι) ι) := by
        rw [q02 C,did C,hz,sms]
    _ = C.vcomp (C.vcomp (C.dag ι) ι) (C.vcomp (C.dag ι) ι) := by rw [← hz]
    _ = z • C.id2 X := by rw [dvc C, ← dvc C ι, hι, did C, hz]
 have e : z ≠ 0 := fun h0=>q20 C hY (by
  have hι0 : ι = 0 := by exact q18 C ι (by rw [hz, h0, zsm])
  rw [← hι,hι0,q12])
 have g : z=1:=mul_left_cancel₀ e (c.trans (muo z).symm)
 exact ⟨⟨ι, hι, by rw [hz, g, osm]⟩⟩
private theorem iso_nfold (C : RC2) {a b : C.Obj}
 {X : C.Hom1 a b} (Z : C.Hom1 a b)
 (B : ∀ Y : C.Hom1 a b, dsp C Y → dis C Y Z → duo C Y X) :
 ∃ m : ℕ, duo C Z (nDs C X m) := by
 suffices ∀ n : ℕ,∀ W : C.Hom1 a b,
  (Module.finrank ℂ (C.Hom2 W W) ≤ n) →
  (∀ Y : C.Hom1 a b,dsp C Y → dis C Y W → duo C Y X) →
  ∃ m : ℕ,duo C W (nDs C X m) from this _ Z le_rfl B
 intro n
 induction n with
 | zero =>
   intro W hW _
   have _ : Subsingleton (C.Hom2 W W):=Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hW)
   exact ⟨0, ⟨⟨0, Subsingleton.elim _ _, by rw [q13]; exact (q06 C a b).symm⟩⟩⟩
 | succ n ih =>
   intro W hW i;by_cases D : Module.finrank ℂ (C.Hom2 W W) ≤ 1
   · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp D with h0 | h1
     · exact ih W (by omega) i
     · obtain ⟨u⟩:=i W h1 (q25 C W);refine ⟨1,⟨uiTr C u ?_⟩⟩
       exact uiSy C (by
        simpa [nDs] using uiTr C
         (uiDs C (uiRf C X) (uiRf C (C.zero1 a b)))
         (by
          have y : C.inr X (C.zero1 a b)=0 := by
           rw [← did C (C.inr _ _),q06 C,q12]
          exact { hom:=C.dag (C.inl X (C.zero1 a b))
                  hom_dag := by
                    have h:=q08 C X (C.zero1 a b)
                    rw [y,q13,azr] at h;rw [ddg C];exact h
                  dag_hom := by rw [ddg C, C.inl_dag] }))
   · obtain ⟨p, hp, I, J⟩ := q44 C W (by omega)
     obtain ⟨d,e, ι₁, ι₂,hι₁,z,hι₂,A,_,⟨u⟩⟩:=q40 C hp
     have E : 1 ≤ Module.finrank ℂ (C.Hom2 d d) :=
       Nat.one_le_iff_ne_zero.mpr fun h0=>I (by
         have _ : Subsingleton (C.Hom2 d d):=Module.finrank_zero_iff.mp h0
         rw [← z, ← did C ι₁,Subsingleton.elim (C.id2 d) 0,q12,q13])
     have F : 1 ≤ Module.finrank ℂ (C.Hom2 e e) :=
       Nat.one_le_iff_ne_zero.mpr fun h0=>J (eq_comm.mp (sub_eq_zero.mp (by
         have _ : Subsingleton (C.Hom2 e e):=Module.finrank_zero_iff.mp h0
         rw [← A, ← did C ι₂,Subsingleton.elim (C.id2 e) 0,q12,q13])))
     have K : Module.finrank ℂ (C.Hom2 d d) ≤
         Module.finrank ℂ (C.Hom2 (C.dsum d e) d) := by
       let l : C.Hom2 d d →ₗ[ℂ] C.Hom2 (C.dsum d e) d :=
         { toFun := fun g=>C.vcomp (C.dag (C.inl d e)) g
           map_add' := fun j k=>q01 C _ j k
           map_smul' := fun c g=>q03 C c _ g }
       exact LinearMap.finrank_le_finrank_of_injective (f:=l) fun j k hg => by
         simpa [l, ← dvc C,C.inl_dag,did C] using
           cga (C.vcomp (C.inl d e)) hg
     have L : Module.finrank ℂ (C.Hom2 e e) ≤
         Module.finrank ℂ (C.Hom2 (C.dsum d e) e) := by
       let o : C.Hom2 e e →ₗ[ℂ] C.Hom2 (C.dsum d e) e :=
         { toFun := fun g=>C.vcomp (C.dag (C.inr d e)) g
           map_add' := fun j k=>q01 C _ j k
           map_smul' := fun c g=>q03 C c _ g }
       exact LinearMap.finrank_le_finrank_of_injective (f:=o) fun j k hg => by
         simpa [o, ← dvc C,C.inr_dag,did C] using
           cga (C.vcomp (C.inr d e)) hg
     have O : Module.finrank ℂ (C.Hom2 d d) + Module.finrank ℂ (C.Hom2 e e) ≤
         Module.finrank ℂ (C.Hom2 W W) := by
       have h1:=q43 C u;have h2:=q41 C (C.dsum d e) d e;omega
     obtain ⟨q, ⟨G⟩⟩ := ih d (by omega)
       (fun Y hY hs=>i Y hY (q26 C hs ⟨ι₁,hι₁⟩))
     obtain ⟨w, ⟨H⟩⟩ := ih e (by omega)
       (fun Y hY hs=>i Y hY (q26 C hs ⟨ι₂,hι₂⟩))
     exact ⟨q + w,⟨uiTr C (uiSy C u) (uiTr C (uiDs C G H) (uiNA C X q w))⟩⟩
private theorem q46 (C : RC2) (T : SFI C) (j : T.IsIrreducible) (l : T.IsDepthAtMostTwo) :
 ∀ k : ℕ, ∃ m : ℕ, duo C (T.altOdd k) (nDs C T.gen m) := by
 have h1 : ∃ M : ℕ,duo C (T.altOdd 1) (nDs C T.gen M) := by
  apply iso_nfold C (T.altOdd 1)
  intro Y hY hsub
  exact q45 C hY j
   (q26 C (l Y hY hsub) (q27 C (uiL C T.gen)))
 rcases h1 with ⟨M,⟨u1⟩⟩
 have n : dui C (C.comp1 (C.comp1 T.gen (C.conj1 T.gen)) T.gen)
  (nDs C T.gen M) := by
  refine uiTr C ?_ u1
  exact uiHc C (uiSy C (uiL C _)) (uiRf C T.gen)
 intro k
 induction k with
 | zero =>
   refine ⟨1,⟨uiTr C (uiL C T.gen) ?_⟩⟩
   have c : C.inr T.gen (C.zero1 T.N T.M) = 0 := by rw [← did C (C.inr _ _), q06 C, q12]
   exact { hom:=C.inl T.gen (C.zero1 T.N T.M),hom_dag:=C.inl_dag _ _
           dag_hom := by
             have h:=q08 C T.gen (C.zero1 T.N T.M)
             rw [c,q13,azr] at h;exact h }
 | succ k ih =>
   rcases ih with ⟨mk,⟨uk⟩⟩
   have d : dui C (T.altOdd (k + 1))
    (C.comp1 (C.comp1 (T.altOdd k) (C.conj1 T.gen)) T.gen) :=
    uiHc C (uiSy C (uiAs C (T.altEven k) T.gen (C.conj1 T.gen)))
     (uiRf C T.gen)
   have e : dui C (C.comp1 (C.comp1 (T.altOdd k) (C.conj1 T.gen)) T.gen)
    (C.comp1 (C.comp1 (nDs C T.gen mk) (C.conj1 T.gen)) T.gen) :=
    uiHc C (uiHc C uk (uiRf C _)) (uiRf C _)
   have g : dui C
    (C.comp1 (C.comp1 (nDs C T.gen mk) (C.conj1 T.gen)) T.gen)
    (nDs C (C.comp1 (C.comp1 T.gen (C.conj1 T.gen)) T.gen) mk) :=
    uiTr C (uiHc C (uiHNL C T.gen (C.conj1 T.gen) mk) (uiRf C T.gen))
     (uiHNL C (C.comp1 T.gen (C.conj1 T.gen)) T.gen mk)
   have i:=uiTr C (uiNC C n mk) (uiNM C T.gen M mk)
   exact ⟨M * mk,⟨uiTr C d (uiTr C e (uiTr C g i))⟩⟩
private theorem q47 (C : RC2) {a b : C.Obj}
 {X Z : C.Hom1 a b} (d : ∀ f : C.Hom2 X Z, f = 0) :
 ∀ (N : ℕ) (ι : C.Hom2 Z (nDs C X N)),
  C.vcomp ι (C.dag ι) = C.id2 Z → ¬ dnz C Z := by
 intro N
 induction N with
 | zero =>
   intro ι hι hne;apply hne
   dsimp only [nDs] at ι hι;rw [← hι, ← dvi C ι,q06 C,q13,q12]
 | succ N ih =>
   intro ι hι;dsimp only [nDs] at ι hι
   have c : C.vcomp ι (C.dag (C.inl X (nDs C X N)))=0 := by
    have hd : C.dag (C.vcomp ι (C.dag (C.inl X (nDs C X N))))=0:=d _
    rw [← ddg C (C.vcomp ι _),hd,q16]
   let ι' : C.Hom2 Z (nDs C X N):=C.vcomp ι (C.dag (C.inr X (nDs C X N)));refine ih ι' ?_
   have h1 : C.vcomp ι (C.dag ι)=C.vcomp ι' (C.dag ι') := by
    calc C.vcomp ι (C.dag ι)
        = C.vcomp (C.vcomp ι (C.vcomp (C.dag (C.inl X (nDs C X N))) (C.inl X (nDs C X N)) +
            C.vcomp (C.dag (C.inr X (nDs C X N)))
              (C.inr X (nDs C X N)))) (C.dag ι) := by
            rw [q08 C,dvi C]
      _ = C.vcomp ι' (C.dag ι') := by
            rw [q01 C,q00 C, ← dvc C ι,c,q12,q12,zad]
            simp only [ι',ddv C,ddg C,dvc C]
   exact h1.symm.trans hι
private theorem q48 (C : RC2) {a b : C.Obj}
 {X : C.Hom1 a b} (hX : dsp C X) {N : ℕ} {Z : C.Hom1 a b}
 (j : dis C Z (nDs C X N)) :
 C.qdim Z = (Module.finrank ℂ (C.Hom2 X Z) : ℝ) * C.qdim X := by
 suffices ∀ m : ℕ,∀ W : C.Hom1 a b,dis C W (nDs C X N) →
  (Module.finrank ℂ (C.Hom2 X W)=m) →
  C.qdim W=(m : ℝ) * C.qdim X by
  exact this _ Z j rfl
 intro m
 induction m with
 | zero =>
   intro W hW hm;have _ : Subsingleton (C.Hom2 X W):=Module.finrank_zero_iff.mp hm
   rcases hW with ⟨ι,hι⟩;rw [Nat.cast_zero,zmu]
   exact q34 C
    (q47 C (fun f=>Subsingleton.elim f 0) N ι hι)
 | succ m ih =>
   intro W hW hm
   have o : 0 < Module.finrank ℂ (C.Hom2 X W) := by omega
   obtain ⟨f,hf⟩ : ∃ f : C.Hom2 X W,f ≠ 0 := by
    by_contra hall
    have _ : Subsingleton (C.Hom2 X W) :=
     ⟨fun x y => by
      rw [cnn.mp (fun h=>hall ⟨x,h⟩),cnn.mp (fun h=>hall ⟨y,h⟩)]⟩
    have : Module.finrank ℂ (C.Hom2 X W)=0:=Module.finrank_zero_of_subsingleton;omega
   rcases q22 C hX (C.vcomp f (C.dag f)) with ⟨z,hz⟩
   obtain ⟨k,d⟩:=q24 C (q20 C hX) hf hz
   let v : C.Hom2 X W:=(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • f
   have hv : C.vcomp v (C.dag v)=C.id2 X := by
    dsimp only [v]
    rw [q05 C,q02 C,q03 C,hz,k,sms,sms,cre,csd,cjr]
    have hc : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) *
     (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (z.re : ℂ)=1 := by
     norm_cast
     rw [← mul_inv,rms (le_of_lt d),inv_mul_cancel₀ (ne_of_gt d)]
    rw [hc,osm]
   have hp : dop C (C.vcomp (C.dag v) v) :=
    ⟨by rw [dvc C, ← dvc C v, hv, did C],
     by rw [ddv C, ddg C]⟩
   obtain ⟨i,e, ι₁, ι₂,hι₁,g,hι₂,_,_,⟨u⟩⟩:=q40 C hp
   have c : dui C X i :=
    { hom:=C.vcomp v (C.dag ι₁)
      hom_dag := by
        rw [ddv C,ddg C,dvc C, ← dvc C (C.dag ι₁),g]
        simp only [← dvc C,hv,did C]
      dag_hom := by
        rw [ddv C,ddg C,dvc C, ← dvc C (C.dag v), ← g]
        simp only [← dvc C,hι₁,did C] }
   have l : (Module.finrank ℂ (C.Hom2 X e))=m := by
    have h1:=q42 C X u;have h2:=q41 C X i e
    have h3:=q42 C X c;have q : Module.finrank ℂ (C.Hom2 X X)=1:=hX;omega
   have n:=ih e (q26 C ⟨ι₂,hι₂⟩ hW) l
   rw [← q35 C u,q36, ← q35 C c,n,Nat.cast_succ,add_mul,omu,acm]
private def uiCj (C : RC2) {a b : C.Obj} {X Y : C.Hom1 a b}
 (u : dui C X Y) : dui C (C.conj1 X) (C.conj1 Y) where
 hom:=C.conjMap u.hom
 hom_dag := by rw [← C.conjMap_dag, ← C.conjMap_vcomp, u.hom_dag, C.conjMap_id2]
 dag_hom := by rw [← C.conjMap_dag, ← C.conjMap_vcomp, u.dag_hom, C.conjMap_id2]
private def uiCC (C : RC2) {a b c : C.Obj} (X : C.Hom1 a b) (Y : C.Hom1 b c) :
 dui C (C.comp1 (C.conj1 Y) (C.conj1 X)) (C.conj1 (C.comp1 X Y)) :=
 ⟨C.conjComp X Y,C.conjComp_dag X Y,C.dag_conjComp X Y⟩
private theorem q49 (C : RC2) (S : SFI C)
 {T : SFI C} {U : C.Hom1 T.N S.N} {W : C.Hom1 S.M T.M}
 (hU : dnz C U) (hW : dnz C W)
 (hX : dui C (C.comp1 (C.comp1 U S.gen) W) T.gen) :
 ∀ k : ℕ, dis C (C.comp1 U (sae S k)) (C.comp1 (T.altEven k) U) := by
 have e : dis C (C.one1 S.M) (C.comp1 W (C.conj1 W)):=q38 C hW
 have g : dis C (C.one1 S.N) (C.comp1 (C.conj1 U) U):=q39 C hU
 have c : dui C
  (C.comp1 (C.conj1 W) (C.comp1 (C.conj1 S.gen) (C.conj1 U))) (C.conj1 T.gen) :=
  uiTr C (uiHc C (uiRf C (C.conj1 W)) (uiCC C U S.gen))
   (uiTr C (uiCC C (C.comp1 U S.gen) W) (uiCj C hX))
 have d : dis C
  (C.comp1 (C.comp1 U (C.comp1 S.gen (C.conj1 S.gen))) (C.conj1 U))
  (C.comp1 T.gen (C.conj1 T.gen)) := by
  let V:=S.gen
  have i1 : dui C (C.comp1 (C.comp1 U (C.comp1 V (C.conj1 V))) (C.conj1 U))
   (C.comp1 (C.comp1 (C.comp1 U V) (C.one1 S.M)) (C.comp1 (C.conj1 V) (C.conj1 U))) :=
   uiTr C (uiHc C (uiSy C (uiAs C U V (C.conj1 V))) (uiRf C _))
    (uiTr C (uiAs C (C.comp1 U V) (C.conj1 V) (C.conj1 U))
     (uiHc C (uiSy C (uiR C (C.comp1 U V))) (uiRf C _)))
  have s2:=q28 C
   (q28 C (q25 C (C.comp1 U V)) e)
   (q25 C (C.comp1 (C.conj1 V) (C.conj1 U)))
  have i3 : dui C
   (C.comp1 (C.comp1 (C.comp1 U V) (C.comp1 W (C.conj1 W))) (C.comp1 (C.conj1 V) (C.conj1 U)))
   (C.comp1 T.gen (C.conj1 T.gen)) :=
   uiTr C
    (uiHc C (uiSy C (uiAs C (C.comp1 U V) W (C.conj1 W))) (uiRf C _))
    (uiTr C (uiAs C (C.comp1 (C.comp1 U V) W) (C.conj1 W) (C.comp1 (C.conj1 V) (C.conj1 U)))
     (uiHc C hX c))
  exact q26 C (q27 C i1)
   (q26 C s2 (q27 C i3))
 intro k
 induction k with
 | zero =>
   exact q27 C (uiTr C (uiR C U) (uiSy C (uiL C U)))
 | succ k ih =>
   let VV:=C.comp1 S.gen (C.conj1 S.gen);have i1:=uiSy C (uiAs C U (sae S k) VV)
   have s2:=q28 C ih (q25 C VV)
   have i3:=uiTr C (uiAs C (T.altEven k) U VV)
    (uiHc C (uiRf C _) (uiSy C (uiR C (C.comp1 U VV))))
   have s4:=q28 C (q25 C (T.altEven k))
    (q28 C (q25 C (C.comp1 U VV)) g)
   have i5:=uiTr C
    (uiHc C (uiRf C (T.altEven k)) (uiSy C (uiAs C (C.comp1 U VV) (C.conj1 U) U)))
    (uiSy C (uiAs C (T.altEven k) _ U))
   have s6:=q28 C
    (q28 C (q25 C (T.altEven k)) d) (q25 C U)
   exact q26 C (q27 C i1)
    (q26 C s2 (q26 C (q27 C i3) (q26 C s4 (q26 C (q27 C i5) s6))))
private theorem q50 (C : RC2) (S : SFI C)
 {T : SFI C} {U : C.Hom1 T.N S.N} {W : C.Hom1 S.M T.M}
 (hU : dnz C U) (hW : dnz C W)
 (hX : dui C (C.comp1 (C.comp1 U S.gen) W) T.gen) (k : ℕ) :
 dis C (C.comp1 (C.comp1 U (sao S k)) W) (T.altOdd k) := by
 have i1:=uiHc C (uiSy C (uiAs C U (sae S k) S.gen)) (uiRf C W)
 have s2:=q28 C
  (q28 C (q49 C S hU hW hX k) (q25 C S.gen))
  (q25 C W)
 have i3:=uiTr C (uiHc C (uiAs C (T.altEven k) U S.gen) (uiRf C W))
  (uiTr C (uiAs C (T.altEven k) (C.comp1 U S.gen) W) (uiHc C (uiRf C (T.altEven k)) hX))
 exact q26 C (q27 C i1)
  (q26 C s2 (q27 C i3))
private def q51 {C D : RC2} (F : U2F C D) (S : SFI C) {S' : SFI D}
 (hN : F.mapObj S.N = S'.N) (hM : F.mapObj S.M = S'.M)
 (hG : D.UnitaryIso2 (hN ▸ hM ▸ F.map1 S.gen) S'.gen) :
 ∀ k : ℕ, D.UnitaryIso2 (hN ▸ F.map1 (sae S k)) (S'.altEven k) := by
 rcases S' with ⟨N',M',c,g⟩;dsimp only at hN hM hG ⊢;subst hN;subst hM
 have d : D.UnitaryIso2 (F.map1 (C.conj1 S.gen)) (D.conj1 c) :=
  uiTr D (uiSy D (F.mapConj S.gen)) (uiCj D hG)
 intro k
 induction k with
 | zero => exact uiSy D (F.mapOne S.N)
 | succ k ih =>
   have e : D.UnitaryIso2 (F.map1 (C.comp1 S.gen (C.conj1 S.gen)))
    (D.comp1 c (D.conj1 c)) :=
    uiTr D (uiSy D (F.mapComp S.gen (C.conj1 S.gen))) (uiHc D hG d)
   exact uiTr D (uiSy D (F.mapComp (sae S k) _)) (uiHc D ih e)
private def q52 {C D : RC2} (F : U2F C D) (S : SFI C) {S' : SFI D}
 (hN : F.mapObj S.N = S'.N) (hM : F.mapObj S.M = S'.M)
 (hG : D.UnitaryIso2 (hN ▸ hM ▸ F.map1 S.gen) S'.gen) (k : ℕ) :
 D.UnitaryIso2 (hN ▸ hM ▸ F.map1 (sao S k)) (S'.altOdd k) := by
 have he:=q51 F S hN hM hG k
 rcases S' with ⟨N',M',c,d⟩;dsimp only at hN hM hG he ⊢;subst hN;subst hM
 exact uiTr D (uiSy D (F.mapComp (sae S k) S.gen)) (uiHc D he hG)
private theorem q53 {C D : RC2} (F : U2F C D)
 {a b : C.Obj} {A : C.Hom1 a b} {B Y : D.Hom1 (F.mapObj a) (F.mapObj b)}
 (u : D.UnitaryIso2 (F.map1 A) B) (hY : D.IsSubobject Y B) :
 ∃ c : C.Hom1 a b, dis C c A ∧ C.qdim c = D.qdim Y := by
 rcases hY with ⟨ι,hι⟩;let j : D.Hom2 Y (F.map1 A):=D.vcomp ι (D.dag u.hom)
 have hj : D.vcomp j (D.dag j)=D.id2 Y := by
  dsimp only [j]
  rw [ddv D,ddg D,dvc D, ← dvc D (D.dag u.hom),u.dag_hom,did D,hι]
 let p : D.Hom2 (F.map1 A) (F.map1 A):=D.vcomp (D.dag j) j
 obtain ⟨d,g⟩:=(F.map2_bijective A A).2 p;have l:=(F.map2_bijective A A).1
 have e : C.vcomp d d=d:=l (by
  rw [F.map2_vcomp,g];dsimp only [p]
  rw [dvc D, ← dvc D j,hj,did D])
 have i : C.dag d=d:=l (by
  rw [F.map2_dag,g];dsimp only [p];rw [ddv D,ddg D])
 obtain ⟨c, ι₀,hι₀,hp₀_eq⟩:=C.splitProj d e i;refine ⟨c,⟨ι₀,hι₀⟩, ?_⟩
 rw [← F.map_qdim c]
 have hmap_ι : D.vcomp (F.map2 ι₀) (D.dag (F.map2 ι₀))=D.id2 (F.map1 c) := by
  rw [← F.map2_dag, ← F.map2_vcomp,hι₀,F.map2_id2]
 have k : D.vcomp (D.dag (F.map2 ι₀)) (F.map2 ι₀)=p := by
  rw [← F.map2_dag, ← F.map2_vcomp,hp₀_eq,g]
 apply clm
 apply q23 D (q21 D (F.mapObj a))
 rw [← q31 D hmap_ι,k,q31 D hj]
private theorem q54 {e d : RC2}
 {g : SFI e} {i : SFI d}
 (J : g.StandardInvariantEquiv i) (k : ℕ) {Y : e.Hom1 g.N g.M}
 (hY : e.IsSubobject Y (g.altOdd k)) :
 e.qdim g.gen = d.qdim i.gen ∧
 ∃ D : d.Hom1 i.N i.M, d.IsSubobject D (i.altOdd k) ∧ d.qdim D = e.qdim Y := by
 rcases J with ⟨L,q,u,c,j,l,n,o,⟨w⟩,⟨y⟩⟩
 have z:=q52 u q j l w k;have A:=q52 c q n o y k
 rcases g with ⟨O,P,H,K⟩;rcases i with ⟨Q,R,E,F⟩
 dsimp only at j l n o w y z A hY ⊢;subst j;subst l;subst n;subst o
 have I : e.qdim H = d.qdim E := by rw [← q35 e w, u.map_qdim, ← c.map_qdim, q35 d y]
 obtain ⟨B,⟨ι₀,hι₀⟩,G⟩:=q53 u z hY
 have C : d.IsSubobject (c.map1 B)
  ((SubfactorInclusion.mk (c.mapObj q.N) (c.mapObj q.M) E F).altOdd k) :=
  q26 d
   ⟨c.map2 ι₀, by rw [← c.map2_dag, ← c.map2_vcomp, hι₀, c.map2_id2]⟩
   (q27 d A)
 exact ⟨I,c.map1 B,C,(c.map_qdim B).trans G⟩
private theorem q55 {o d : RC2}
 {e : SFI o} {g : SFI d}
 (E : e.StandardInvariantEquiv g) (k : ℕ) {Z : o.Hom1 e.N e.N}
 (hZ : o.IsSubobject Z (e.altEven k)) :
 ∃ w : d.Hom1 g.N g.N, d.IsSubobject w (g.altEven k) ∧ d.qdim w = o.qdim Z := by
 rcases E with ⟨H,y,z,c,i,j,l,n,⟨A⟩,⟨B⟩⟩
 have q:=q51 z y i j A k;have u:=q51 c y l n B k
 rcases e with ⟨I,J,K,F⟩;rcases g with ⟨L,O,P,G⟩
 dsimp only at i j l n A B q u hZ ⊢;subst i;subst j;subst l;subst n
 obtain ⟨C,⟨ι₀,hι₀⟩,D⟩:=q53 z q hZ
 exact ⟨c.map1 C,q26 d
  ⟨c.map2 ι₀, by rw [← c.map2_dag, ← c.map2_vcomp, hι₀, c.map2_id2]⟩
  (q27 d u),(c.map_qdim C).trans D⟩
private theorem q56 (C : RC2) (S : SFI C) (y : S.IsKacCoideal) (k : ℕ) {Y : C.Hom1 S.N S.M}
 (q : dnz C Y) (j : dis C Y (sao S k)) :
 ∃ m : ℕ, 1 ≤ m ∧ C.qdim Y = (m : ℝ) * C.qdim S.gen := by
 rcases y with ⟨D,S',heq,⟨T,U,W,hU,hW,⟨hX⟩,hirr,hd2⟩⟩
 obtain ⟨u,Y',g,i⟩:=q54 heq k j
 have w : 0 < D.qdim Y':=i.symm ▸ (q33 C Y).mpr q
 have l : 0 < D.qdim U:=(q33 D U).mpr hU
 have n : 0 < D.qdim W:=(q33 D W).mpr hW;obtain ⟨N,⟨uN⟩⟩:=q46 D T hirr hd2 k
 let Z : D.Hom1 T.N T.M:=D.comp1 (D.comp1 U Y') W
 have o : D.IsSubobject Z (nDs D T.gen N) :=
  q26 D
   (q28 D (q28 D (q25 D U) g) (q25 D W))
   (q26 D (q50 D S' hU hW hX k) (q27 D uN))
 let m : ℕ := Module.finrank ℂ (D.Hom2 T.gen Z)
 have z : D.qdim Z=(m : ℝ) * D.qdim T.gen:=q48 D hirr o
 have c : D.qdim Z=D.qdim U * D.qdim Y' * D.qdim W := by
  dsimp only [Z];rw [D.qdim_comp1,D.qdim_comp1]
 have d : D.qdim T.gen=D.qdim U * D.qdim S'.gen * D.qdim W := by
  rw [← q35 D hX,D.qdim_comp1,D.qdim_comp1]
 have A : D.qdim U * D.qdim W ≠ 0:=ne_of_gt (mul_pos l n)
 have e : D.qdim Y'=(m : ℝ) * D.qdim S'.gen := by
  apply mul_left_cancel₀ A
  calc D.qdim U * D.qdim W * D.qdim Y'
      = D.qdim U * D.qdim Y' * D.qdim W := by ring
    _ = (m : ℝ) * D.qdim T.gen := (z.symm.trans c).symm
    _ = (m : ℝ) * (D.qdim U * D.qdim S'.gen * D.qdim W) := by rw [d]
    _ = D.qdim U * D.qdim W * ((m : ℝ) * D.qdim S'.gen) := by ring
 have h : 1 ≤ m := by
  by_contra h0
  have B : m = 0 := by omega
  rw [B,Nat.cast_zero,zmu] at e;linarith
 exact ⟨m, h, by rw [← i, e, u]⟩
private theorem odG (C : RC2) (S : SFI C)
 (g : S.IsKacCoideal) {n D r : ℕ} (hn : S.index = (n : ℝ))
 (Y : Fin r → C.Hom1 S.N S.M) (k : Fin r → ℕ)
 (h : ∀ i, dnz C (Y i)) (d : ∀ i, dis C (Y i) (sao S (k i)))
 (c : ∑ i : Fin r, C.qdim (Y i) ^ 2 = (D : ℝ)) :
 n ∣ D ∧ n * r ≤ D := by
 have hq : ∀ i : Fin r,∃ m : ℕ,1 ≤ m ∧ C.qdim (Y i) ^ 2=((m ^ 2 * n : ℕ) : ℝ) := by
  intro i;obtain ⟨m,hm,hi⟩:=q56 C S g (k i) (h i) (d i);refine ⟨m,hm, ?_⟩
  rw [hi,mul_pow];change (m : ℝ) ^ 2 * S.index=_;rw [hn];push_cast;rfl
 choose m hm hmeq using hq
 have e : (D : ℝ)=((n * ∑ i : Fin r,m i ^ 2 : ℕ) : ℝ) := by
  rw [← c]
  simp_rw [hmeq]
  push_cast
  rw [fms];refine fsc rfl fun i _=>mcm _ _
 have hD : D=n * ∑ i : Fin r,m i ^ 2:=Nat.cast_injective e
 refine ⟨⟨∑ i : Fin r,m i ^ 2,hD⟩, ?_⟩
 rw [hD];refine Nat.mul_le_mul_left n ?_
 calc r = ∑ _i : Fin r, 1 := by simp
   _ ≤ ∑ i : Fin r, m i ^ 2 :=
     Finset.sum_le_sum fun i _ => by nlinarith [hm i]
private theorem evI (C : RC2) (S : SFI C) (aa : S.IsKacCoideal) (k : ℕ) {Z : C.Hom1 S.N S.N}
 (a5 : dnz C Z) (G : dis C Z (sae S k)) :
 (∃ q : ℚ, 0 < q ∧ C.qdim Z = (q : ℝ)) ∧
 (IsIntegral ℤ (C.qdim Z) → ∃ d : ℕ, 1 ≤ d ∧ C.qdim Z = (d : ℝ)) := by
 rcases aa with ⟨D,S',heq,⟨T,U,W,hU,hW,⟨hX⟩,hirr,hd2⟩⟩
 obtain ⟨Z',u,F⟩:=q55 heq k G
 have w : 0 < D.qdim Z':=F.symm ▸ (q33 C Z).mpr a5
 have g : 0 < D.qdim U:=(q33 D U).mpr hU
 have H : 0 < D.qdim T.gen:=(q33 D T.gen).mpr T.gen_nonzero
 have c : ∀ (j : ℕ) (A : D.Hom1 S'.N S'.N),
  D.IsSubobject A (S'.altEven j) → ∃ m : ℕ,D.qdim U ^ 2 * D.qdim A=(m : ℝ) := by
  intro j A hA
  have I : D.IsSubobject (D.one1 S'.N) (D.comp1 S'.gen (D.conj1 S'.gen)) :=
   q38 D S'.gen_nonzero
  have J : D.IsSubobject (D.one1 S'.M) (D.comp1 W (D.conj1 W)):=q38 D hW
  have y : D.UnitaryIso2
   (D.comp1 (D.conj1 W) (D.comp1 (D.conj1 S'.gen) (D.conj1 U))) (D.conj1 T.gen) :=
   uiTr D (uiHc D (uiRf D (D.conj1 W)) (uiCC D U S'.gen))
    (uiTr D (uiCC D (D.comp1 U S'.gen) W) (uiCj D hX))
  have ab : D.IsSubobject (D.comp1 U (D.conj1 U)) (D.comp1 T.gen (D.conj1 T.gen)) := by
   have s1 : D.IsSubobject (D.comp1 U (D.conj1 U))
    (D.comp1 (D.comp1 U (D.comp1 S'.gen (D.conj1 S'.gen))) (D.conj1 U)) :=
    q26 D
     (q28 D (q27 D (uiSy D (uiR D U))) (q25 D (D.conj1 U)))
     (q28 D (q28 D (q25 D U) I) (q25 D (D.conj1 U)))
   have i2:=uiTr D
    (uiHc D (uiSy D (uiAs D U S'.gen (D.conj1 S'.gen))) (uiRf D _))
    (uiTr D (uiAs D (D.comp1 U S'.gen) (D.conj1 S'.gen) (D.conj1 U))
     (uiHc D (uiSy D (uiR D (D.comp1 U S'.gen))) (uiRf D _)))
   have s3:=q28 D
    (q28 D (q25 D (D.comp1 U S'.gen)) J)
    (q25 D (D.comp1 (D.conj1 S'.gen) (D.conj1 U)))
   have i4:=uiTr D
    (uiHc D (uiSy D (uiAs D (D.comp1 U S'.gen) W (D.conj1 W))) (uiRf D _))
    (uiTr D (uiAs D (D.comp1 (D.comp1 U S'.gen) W) (D.conj1 W) _) (uiHc D hX y))
   exact q26 D s1 (q26 D (q27 D i2) (q26 D s3 (q27 D i4)))
  have ac : D.IsSubobject (D.comp1 U A) (D.comp1 (T.altEven j) U) :=
   q26 D (q28 D (q25 D U) hA)
    (q49 D S' hU hW hX j)
  let B : D.Hom1 T.N T.M:=D.comp1 (D.comp1 (D.comp1 U A) (D.conj1 U)) T.gen
  have K : D.IsSubobject B (T.altOdd (j + 1)) :=
   q26 D
    (q28 D (q28 D ac (q25 D (D.conj1 U))) (q25 D T.gen))
    (q26 D (q27 D (uiHc D (uiAs D (T.altEven j) U (D.conj1 U)) (uiRf D T.gen)))
     (q28 D (q28 D (q25 D _) ab) (q25 D T.gen)))
  obtain ⟨N,⟨uN⟩⟩:=q46 D T hirr hd2 (j + 1);let m : ℕ := Module.finrank ℂ (D.Hom2 T.gen B)
  have ad : D.qdim B=(m : ℝ) * D.qdim T.gen :=
   q48 D hirr
    (q26 D K (q27 D uN))
  have h : D.qdim B=D.qdim U ^ 2 * D.qdim A * D.qdim T.gen := by
   dsimp only [B];rw [D.qdim_comp1,D.qdim_comp1,D.qdim_comp1,D.qdim_conj1];ring
  exact ⟨m,mul_right_cancel₀ (ne_of_gt H) (h.symm.trans ad)⟩
 obtain ⟨mZ,a6⟩:=c k Z' u
 obtain ⟨m1,L⟩:=c 0 (D.one1 S'.N) (q25 D _);rw [q37,muo] at L
 have l : (0 : ℝ) < (m1 : ℝ):=L ▸ sq_pos_of_pos g
 have n : (0 : ℝ) < (mZ : ℝ):=a6 ▸ mul_pos (sq_pos_of_pos g) w
 let q : ℚ := (mZ : ℚ) / (m1 : ℚ)
 have O : 0 < q := div_pos (by exact_mod_cast n) (by exact_mod_cast l)
 have Q : C.qdim Z=(q : ℝ) := by
  rw [← F];dsimp only [q]
  push_cast
  rw [← a6, ← L,mul_div_cancel_left₀ _ (ne_of_gt (sq_pos_of_pos g))]
 refine ⟨⟨q,O,Q⟩,fun a7 => ?_⟩
 have R : ∃ z : ℤ,(z : ℚ)=q := by
  rcases a7 with ⟨P,V,a8⟩
  have X : Polynomial.eval₂ (Int.castRingHom ℚ) q P=0 := by
   have Y : ((Polynomial.eval₂ (Int.castRingHom ℚ) q P : ℚ) : ℝ)=0 := by
    change (Rat.castHom ℝ) (Polynomial.eval₂ (Int.castRingHom ℚ) q P)=0
    rw [Polynomial.hom_eval₂ P (Int.castRingHom ℚ) (Rat.castHom ℝ) q]
    have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ)=Int.castRingHom ℝ :=
     RingHom.ext fun _ => by simp
    rw [hcomp];change Polynomial.eval₂ (Int.castRingHom ℝ) (q : ℝ) P=0
    rw [← Q];exact a8
   exact_mod_cast Y
  let d:=P.natDegree;have o : (q.den : ℚ) ≠ 0:=Nat.cast_ne_zero.mpr q.den_pos.ne'
  have e : (q.den : ℚ) ^ d * Polynomial.eval₂ (Int.castRingHom ℚ) q P=0 := by
   rw [X,muz]
  rw [Polynomial.eval₂_eq_sum_range,fms,Finset.sum_range_succ] at e
  simp only [Int.coe_castRingHom] at e
  change ∑ i ∈ Finset.range d,_ + (q.den : ℚ) ^ d * ((P.coeff d : ℚ) * q ^ d)=0 at e
  have a0 : ∀ i ∈ Finset.range d,
   (q.den : ℚ) ^ d * ((P.coeff i : ℚ) * q ^ i) =
    ((P.coeff i * q.num ^ i * (q.den : ℤ) ^ (d - 1 - i) * (q.den : ℤ) : ℤ) : ℚ) := by
   intro i hi;have hid : i < d:=Finset.mem_range.mp hi
   have ae : (q.den : ℚ) ^ i ≠ 0:=pow_ne_zero i o
   have E : (q.den : ℚ) ^ d=(q.den : ℚ) ^ i * ((q.den : ℚ) ^ (d - 1 - i) * q.den) := by
    rw [← mac, ← pow_add, ← pow_succ];congr 1;omega
   have af : q ^ i = (q.num : ℚ) ^ i / (q.den : ℚ) ^ i := by rw [← div_pow, Rat.num_div_den]
   conv_lhs=>rw [af,E]
   push_cast
   calc (q.den : ℚ) ^ i * ((q.den : ℚ) ^ (d - 1 - i) * q.den) *
         ((P.coeff i : ℚ) * ((q.num : ℚ) ^ i / (q.den : ℚ) ^ i))
       = (P.coeff i : ℚ) * ((q.den : ℚ) ^ i * ((q.num : ℚ) ^ i / (q.den : ℚ) ^ i)) *
           (q.den : ℚ) ^ (d - 1 - i) * q.den := by ring
     _ = _ := by rw [mul_div_cancel₀ _ ae]
  have a9 : (q.den : ℚ) ^ d * ((P.coeff d : ℚ) * q ^ d)=((q.num ^ d : ℤ) : ℚ) := by
   have ag : P.coeff d=1:=V.leadingCoeff
   have ah : q ^ d = (q.num : ℚ) ^ d / (q.den : ℚ) ^ d := by rw [← div_pow, Rat.num_div_den]
   rw [ag,Int.cast_one,omu,ah,mul_div_cancel₀ _ (pow_ne_zero d o)]
   push_cast;rfl
  rw [fsc rfl a0,a9] at e
  have hZ : (∑ i ∈ Finset.range d,P.coeff i * q.num ^ i * (q.den : ℤ) ^ (d - 1 - i)) *
   (q.den : ℤ) + q.num ^ d=0 := by
   rw [fsm];exact_mod_cast e
  have a1 : (q.den : ℤ) ∣ q.num ^ d :=
   ⟨-(∑ i ∈ Finset.range d,P.coeff i * q.num ^ i * (q.den : ℤ) ^ (d - 1 - i)),
    by linarith⟩
  have a2 : q.den ∣ q.num.natAbs ^ d := by
   rw [← Int.natAbs_pow];exact Int.natCast_dvd.mp a1
  have a3 : q.den=1:=(q.reduced.symm.pow_right d).eq_one_of_dvd a2
  exact ⟨q.num, by conv_rhs => rw [← Rat.num_div_den q]; rw [a3, nco, div_one]⟩
 obtain ⟨z,hz⟩:=R
 have a4 : 0 < z := by
  have : (0 : ℚ) < (z : ℚ) := by rwa [hz]
  exact_mod_cast this
 refine ⟨z.toNat, by omega, ?_⟩
 rw [Q,show q=(z : ℚ) from hz.symm]
 have ai : (z.toNat : ℤ)=z:=Int.toNat_of_nonneg (le_of_lt a4);exact_mod_cast ai.symm
private def idU2F (C : RC2) : U2F C C where
 mapObj a:=a
 map1 X:=X
 map2 f:=f
 map2_id2 _:=rfl
 map2_vcomp _ _:=rfl
 map2_dag _:=rfl
 map2_add _ _:=rfl
 map2_smul _ _:=rfl
 map2_bijective _ _:=Function.bijective_id
 mapOne a:=uiRf C (C.one1 a)
 mapComp X Y:=uiRf C (C.comp1 X Y)
 mapConj X:=uiRf C (C.conj1 X)
 map_qdim _:=rfl
private theorem sie_refl {C : RC2} (S : SFI C) : S.StandardInvariantEquiv S :=
 ⟨C,S,idU2F C,idU2F C,rfl,rfl,rfl,rfl,⟨uiRf C S.gen⟩,⟨uiRf C S.gen⟩⟩
private theorem q57 {C : RC2} {S : SFI C}
 (h : S.IsIntermediateOfIrreducibleDepthTwo) : S.IsKacCoideal :=
 ⟨C,S,sie_refl S,h⟩
private theorem inv_qdim1 (C : RC2) {a b : C.Obj} {X : C.Hom1 a b} (hq : C.qdim X = 1) :
 duo C (C.one1 a) (C.comp1 X (C.conj1 X)) ∧
 duo C (C.one1 b) (C.comp1 (C.conj1 X) X) := by
 have n : dnz C X := (q33 C X).mp (by linarith)
 have h1 : duo C (C.one1 a) (C.comp1 X (C.conj1 X)) := by
  rcases q38 C n with ⟨ι,hι⟩
  have hp : dop C (C.vcomp (C.dag ι) ι) :=
   ⟨by rw [dvc C, ← dvc C ι, hι, did C],
    by rw [ddv C, ddg C]⟩
  obtain ⟨d,c, ι₁, ι₂,hι₁,e,hι₂,g,_,⟨u⟩⟩:=q40 C hp
  have l : C.qdim d=1 := by
   have hc : (C.qdim d : ℂ)=(C.qdim (C.one1 a) : ℂ) :=
    q23 C (q21 C a)
     (by rw [← q31 C hι₁, e, q31 C hι])
   rw [clm hc,q37]
  have i : C.qdim c=0 := by
   have j:=q35 C u;rw [q36,C.qdim_comp1,C.qdim_conj1,hq,l,muo] at j;linarith
  have hι₂_0 : C.vcomp (C.dag ι₂) ι₂=0 := by
   have k : C.id2 c=0:=cnn.mp fun h=>ne_of_gt ((q33 C c).mpr h) i
   rw [← did C ι₂,k,q12,q13]
  exact ⟨⟨ι,hι,(sub_eq_zero.mp (g.symm.trans hι₂_0)).symm⟩⟩
 have h2 : duo C (C.one1 b) (C.comp1 (C.conj1 X) X) := by
  rcases q39 C n with ⟨ι,hι⟩
  have hp : dop C (C.vcomp (C.dag ι) ι) :=
   ⟨by rw [dvc C, ← dvc C ι, hι, did C],
    by rw [ddv C, ddg C]⟩
  obtain ⟨d,c, ι₁, ι₂,hι₁,e,_,g,_,⟨u⟩⟩:=q40 C hp
  have l : C.qdim d=1 := by
   have hc : (C.qdim d : ℂ)=(C.qdim (C.one1 b) : ℂ) :=
    q23 C (q21 C b)
     (by rw [← q31 C hι₁, e, q31 C hι])
   rw [clm hc,q37]
  have i : C.qdim c=0 := by
   have j:=q35 C u;rw [q36,C.qdim_comp1,C.qdim_conj1,hq,l,muo] at j;linarith
  have hι₂_0 : C.vcomp (C.dag ι₂) ι₂=0 := by
   have k : C.id2 c=0:=cnn.mp fun h=>ne_of_gt ((q33 C c).mpr h) i
   rw [← did C ι₂,k,q12,q13]
  exact ⟨⟨ι,hι,(sub_eq_zero.mp (g.symm.trans hι₂_0)).symm⟩⟩
 exact ⟨h1,h2⟩
private theorem omt_q (C : RigidCStar2Cat) (S : SubfactorInclusion C)
 (j : S.IsKacCoideal) (k : ℕ) {e : C.Hom2 (sao S k) (sao S k)}
 (he : dop C e)
 (d : e ≠ 0) :
 ∃ m : ℕ, 1 ≤ m ∧ S.HasOddMarkovTrace k e (((m : ℝ) / S.index ^ k : ℝ) : ℂ) := by
 obtain ⟨Y, ι,hι,g⟩:=C.splitProj e he.1 he.2
 have i : dnz C Y := fun h0=>d (by
  rw [← g, ← C.id2_vcomp ι,h0,q12,q13])
 obtain ⟨m,hm,l⟩:=q56 C S j k i ⟨ι,hι⟩
 refine ⟨m,hm, ?_⟩
 unfold SubfactorInclusion.HasOddMarkovTrace
 have c:=q31 C hι
 rw [g] at c
 dsimp only [q29] at c
 rw [c,l,smul_smul]
 congr 1
 have hd : C.qdim S.gen ≠ 0:=ne_of_gt ((q33 C S.gen).mpr S.gen_nonzero)
 have o : S.index ^ k ≠ 0 := by
  unfold SubfactorInclusion.index;positivity
 norm_cast
 unfold SubfactorInclusion.index
 have n : C.qdim S.gen ≠ 0:=ne_of_gt ((q33 C S.gen).mpr S.gen_nonzero)
 have q : C.qdim S.gen ^ (2 * k) ≠ 0:=pow_ne_zero _ n
 rw [← pow_mul,pow_succ];field_simp
private theorem ikc_d2 {C : RigidCStar2Cat} {S : SubfactorInclusion C}
 (c : S.IsIrreducible) (d : S.IsDepthAtMostTwo) : S.IsKacCoideal :=
 q57 ⟨S,C.one1 S.N,C.one1 S.M,q21 C S.N,
  q21 C S.M,⟨uiTr C (uiR C _) (uiL C S.gen)⟩,c,d⟩
private theorem id2_12 (C : RigidCStar2Cat) (S : SubfactorInclusion C)
 (e : S.IsIrreducible) (Z : S.index = 1 ∨ S.index = 2) :
 S.IsDepthAtMostTwo ∧ S.IsKacCoideal := by
 suffices hd2 : S.IsDepthAtMostTwo from ⟨hd2,ikc_d2 e hd2⟩
 rcases Z with h1 | h2
 · have hq : C.qdim S.gen=1 := by
     have hnn:=q32 C S.gen
     unfold SubfactorInclusion.index at h1
     nlinarith
   obtain ⟨⟨D⟩,_⟩:=inv_qdim1 C hq
   have a0 : dui C (sao S 1) (sao S 0):=uiHc C (uiTr C (uiL C _) (uiSy C D)) (uiRf C S.gen)
   exact fun Y _ j=>q26 C j (q27 C a0)
 · rcases q38 C S.gen_nonzero with ⟨ι,hι⟩
   have hp : dop C (C.vcomp (C.dag ι) ι) := ⟨by rw [dvc C, ← C.vcomp_assoc ι, hι, did C],
      by rw [ddv C, ddg C]⟩
   obtain ⟨H,g, ι₁, ιg,hι₁,k,hιg,_,_,⟨D⟩⟩:=q40 C hp
   have a1 : dui C (C.one1 S.N) H :=
    { hom:=C.vcomp ι (C.dag ι₁)
      hom_dag := by
        rw [ddv C,ddg C,dvc C, ← C.vcomp_assoc (C.dag ι₁),k]
        simp only [← C.vcomp_assoc,hι,did C]
      dag_hom := by
        rw [ddv C,ddg C,dvc C, ← C.vcomp_assoc (C.dag ι), ← k]
        simp only [← C.vcomp_assoc,hι₁,did C] }
   have ai : C.qdim g=1 := by
    have a2:=q35 C D
    have aj : C.qdim (C.comp1 S.gen (C.conj1 S.gen))=2 := by
     rw [C.qdim_comp1,C.qdim_conj1, ← sq];exact h2
    rw [q36, ← q35 C a1,q37,aj] at a2
    linarith
   let c : C.Hom2 (C.comp1 g S.gen) S.gen:=C.vcomp (C.hcomp ιg (C.id2 S.gen))
    (C.vcomp (C.assoc S.gen (C.conj1 S.gen) S.gen)
     (C.vcomp (C.hcomp (C.id2 S.gen) (C.dag (dcl C S.gen))) (dru C S.gen)))
   have a3 : c ≠ 0 := by
    intro J
    have a4 : ιg=C.vcomp (C.vcomp (C.dag (dru C g))
     (C.hcomp (C.id2 g) (dcr C S.gen)))
     (C.vcomp (C.dag (C.assoc g S.gen (C.conj1 S.gen)))
      (C.hcomp c (C.id2 (C.conj1 S.gen)))) := by
     have h1 : C.vcomp (C.vcomp (C.dag (dru C g))
      (C.hcomp (C.id2 g) (dcr C S.gen)))
      (C.vcomp (C.dag (C.assoc g S.gen (C.conj1 S.gen)))
       (C.hcomp (C.hcomp ιg (C.id2 S.gen)) (C.id2 (C.conj1 S.gen)))) =
      C.vcomp ιg (C.vcomp (C.dag (dru C (C.comp1 S.gen (C.conj1 S.gen))))
       (C.vcomp (C.hcomp (C.id2 _) (dcr C S.gen))
        (C.dag (C.assoc (C.comp1 S.gen (C.conj1 S.gen)) S.gen (C.conj1 S.gen))))) := by
      have ha : C.vcomp (C.dag (C.assoc g S.gen (C.conj1 S.gen)))
       (C.hcomp (C.hcomp ιg (C.id2 S.gen)) (C.id2 (C.conj1 S.gen))) =
       C.vcomp (C.hcomp ιg (C.hcomp (C.id2 S.gen) (C.id2 (C.conj1 S.gen))))
        (C.dag (C.assoc (C.comp1 S.gen (C.conj1 S.gen)) S.gen (C.conj1 S.gen))) := by
       have hn:=dan C ιg (C.id2 S.gen) (C.id2 (C.conj1 S.gen))
       calc C.vcomp (C.dag (C.assoc g S.gen (C.conj1 S.gen))) _
           = C.vcomp (C.dag (C.assoc g S.gen (C.conj1 S.gen)))
               (C.vcomp (C.vcomp (C.hcomp (C.hcomp ιg (C.id2 S.gen)) (C.id2 _))
                 (C.assoc _ S.gen (C.conj1 S.gen))) (C.dag (C.assoc _ S.gen _))) := by
             rw [C.vcomp_assoc (C.hcomp _ _),dad C,dvi C]
         _ = _ := by
             rw [hn, ← C.vcomp_assoc (C.dag _), ← C.vcomp_assoc (C.dag _),dda C,did C]
      rw [C.vcomp_assoc (C.dag (dru C g)),ha,dhi C,
       ← C.vcomp_assoc (C.hcomp (C.id2 g) (dcr C S.gen)),
       dhv C,did C,dvi C, ← C.vcomp_assoc]
      have hr : C.vcomp (C.dag (dru C g)) (C.hcomp ιg (dcr C S.gen)) =
       C.vcomp ιg (C.vcomp (C.dag (dru C _))
       (C.hcomp (C.id2 _) (dcr C S.gen))) := by
       have hn:=drn C ιg
       have hd : C.vcomp (C.dag (dru C g)) (C.hcomp ιg (C.id2 (C.one1 S.N))) =
        C.vcomp ιg (C.dag (dru C _)) := by
        calc C.vcomp (C.dag (dru C g)) (C.hcomp ιg (C.id2 _))
            = C.vcomp (C.dag (dru C g))
                (C.vcomp (C.vcomp (C.hcomp ιg (C.id2 _)) (dru C _))
                  (C.dag (dru C _))) := by
              rw [C.vcomp_assoc (C.hcomp _ _),drd C,dvi C]
          _ = _ := by
              rw [hn, ← C.vcomp_assoc, ← C.vcomp_assoc,ddr C,did C]
       rw [← C.vcomp_id2 ιg, ← C.id2_vcomp (dcr C S.gen), ← C.hcomp_vcomp,
        ← C.vcomp_assoc,hd,dvc C,dvi C,did C]
      rw [C.vcomp_assoc (C.dag (dru C g)), ← C.vcomp_assoc (C.dag (dru C g)),hr]
      simp only [dvc C]
     let V:=S.gen;let Vb:=C.conj1 V
     have l : C.vcomp (C.dag (dru C (C.comp1 V Vb)))
      (C.vcomp (C.hcomp (C.id2 (C.comp1 V Vb)) (dcr C V))
       (C.vcomp (C.dag (C.assoc (C.comp1 V Vb) V Vb))
        (C.hcomp (C.vcomp (C.assoc V Vb V)
         (C.vcomp (C.hcomp (C.id2 V) (C.dag (dcl C V))) (dru C V)))
         (C.id2 Vb))))=C.id2 (C.comp1 V Vb) := by
      have a5:=congrArg C.dag (C.zigzag_left V)
      simp only [ddv C,ddg C,ddh C,C.dag_id2,dvc C] at a5
      have I:=congrArg (C.hcomp (C.id2 V)) a5
      have ak : C.vcomp (C.dag (dru C (C.comp1 V Vb)))
       (C.assoc V Vb (C.one1 S.N)) =
       C.hcomp (C.id2 V) (C.dag (dru C Vb)) := by
       have a6:=dtr C (C.comp1 V Vb) (C.one1 S.N)
       have a7:=dtr C Vb (C.one1 S.N)
       have a8:=dpt C V Vb (C.one1 S.N) (C.one1 S.N)
       have a9:=dan C (C.id2 V) (C.id2 Vb) (dlu C (C.one1 S.N))
       have K : ∀ {X Y : C.Hom1 S.N S.N} (n o : C.Hom2 X Y),
        C.hcomp n (C.id2 (C.one1 S.N))=C.hcomp o (C.id2 (C.one1 S.N)) → n=o := by
        intro X Y n o hf
        have:=congrArg (fun t=>C.vcomp (C.dag (dru C X))
         (C.vcomp t (dru C Y))) hf
        simpa only [drn C, ← C.vcomp_assoc,ddr C,did C] using this
       have q : C.vcomp (C.assoc V Vb (C.one1 S.N))
        (C.hcomp (C.id2 V) (dru C Vb))=dru C (C.comp1 V Vb) := by
        apply K
        rw [← a6]
        have al : C.hcomp (C.hcomp (C.id2 V) (dru C Vb)) (C.id2 (C.one1 S.N)) =
         C.vcomp (C.assoc V (C.comp1 Vb (C.one1 S.N)) (C.one1 S.N))
          (C.vcomp (C.hcomp (C.id2 V) (C.hcomp (dru C Vb) (C.id2 (C.one1 S.N))))
           (C.dag (C.assoc V Vb (C.one1 S.N)))) := by
         have hn:=dan C (C.id2 V) (dru C Vb) (C.id2 (C.one1 S.N))
         rw [← C.vcomp_assoc, ← hn,dvc C,dad C,dvi C]
        have L : C.hcomp (C.id2 V) (C.vcomp (C.assoc Vb (C.one1 S.N) (C.one1 S.N))
         (C.hcomp (C.id2 Vb) (dlu C (C.one1 S.N)))) =
         C.vcomp (C.hcomp (C.id2 V) (C.assoc Vb (C.one1 S.N) (C.one1 S.N)))
          (C.hcomp (C.id2 V) (C.hcomp (C.id2 Vb) (dlu C (C.one1 S.N)))) := by
         rw [dhv C,did C]
        have aa : C.hcomp (C.vcomp (C.assoc V Vb (C.one1 S.N))
         (C.hcomp (C.id2 V) (dru C Vb))) (C.id2 (C.one1 S.N)) =
         C.vcomp (C.hcomp (C.assoc V Vb (C.one1 S.N)) (C.id2 (C.one1 S.N)))
          (C.hcomp (C.hcomp (C.id2 V) (dru C Vb)) (C.id2 (C.one1 S.N))) := by
         rw [dhv C,did C]
        rw [aa,al, ← a7,L]
        simp only [dvc C]
        have am : C.vcomp (C.hcomp (C.assoc V Vb (C.one1 S.N)) (C.id2 (C.one1 S.N)))
         (C.vcomp (C.assoc V (C.comp1 Vb (C.one1 S.N)) (C.one1 S.N))
          (C.vcomp (C.hcomp (C.id2 V) (C.assoc Vb (C.one1 S.N) (C.one1 S.N)))
           (C.vcomp (C.hcomp (C.id2 V) (C.hcomp (C.id2 Vb) (dlu C (C.one1 S.N))))
            (C.dag (C.assoc V Vb (C.one1 S.N))))))=C.vcomp (C.vcomp (C.vcomp
          (C.hcomp (C.assoc V Vb (C.one1 S.N)) (C.id2 (C.one1 S.N)))
          (C.assoc V (C.comp1 Vb (C.one1 S.N)) (C.one1 S.N)))
          (C.hcomp (C.id2 V) (C.assoc Vb (C.one1 S.N) (C.one1 S.N))))
          (C.vcomp (C.hcomp (C.id2 V) (C.hcomp (C.id2 Vb) (dlu C (C.one1 S.N))))
           (C.dag (C.assoc V Vb (C.one1 S.N)))) := by simp only [dvc C]
        rw [am,a8,C.vcomp_assoc (C.assoc (C.comp1 V Vb) _ _),
         ← C.vcomp_assoc (C.assoc V Vb _), ← a9,C.vcomp_assoc (C.hcomp _ _),dad C,dvi C,dhi C]
       calc C.vcomp (C.dag (dru C (C.comp1 V Vb))) (C.assoc V Vb (C.one1 S.N))
           = C.vcomp (C.dag (dru C (C.comp1 V Vb)))
               (C.vcomp (C.assoc V Vb (C.one1 S.N))
                 (C.vcomp (C.hcomp (C.id2 V) (dru C Vb))
                   (C.hcomp (C.id2 V) (C.dag (dru C Vb))))) := by
             rw [dhv C,did C,drd C,dhi C,dvi C]
         _ = C.hcomp (C.id2 V) (C.dag (dru C Vb)) := by
             rw [← C.vcomp_assoc (C.assoc V Vb _),q, ← C.vcomp_assoc,ddr C,did C]
      have O : C.vcomp (C.dag (C.assoc V Vb (C.comp1 V Vb)))
       (C.vcomp (C.dag (C.assoc (C.comp1 V Vb) V Vb))
        (C.hcomp (C.assoc V Vb V) (C.id2 Vb))) =
         C.vcomp (C.hcomp (C.id2 V) (C.dag (C.assoc Vb V Vb)))
        (C.dag (C.assoc V (C.comp1 Vb V) Vb)) := by
       have hp:=dpt C V Vb V Vb
       calc C.vcomp (C.dag (C.assoc V Vb (C.comp1 V Vb)))
             (C.vcomp (C.dag (C.assoc (C.comp1 V Vb) V Vb))
               (C.hcomp (C.assoc V Vb V) (C.id2 Vb)))
           = C.vcomp (C.dag (C.vcomp (C.assoc (C.comp1 V Vb) V Vb)
               (C.assoc V Vb (C.comp1 V Vb))))
               (C.hcomp (C.assoc V Vb V) (C.id2 Vb)) := by
             rw [ddv C,dvc C]
         _ = _ := by
             rw [← hp]
             simp only [ddv C,ddh C,C.dag_id2,dvc C]
             rw [dhv C,dda C,did C,dhi C,dvi C]
      have P : C.vcomp (C.hcomp (C.id2 (C.comp1 V Vb)) (dcr C V))
       (C.assoc V Vb (C.comp1 V Vb))=C.vcomp (C.assoc V Vb (C.one1 S.N))
        (C.hcomp (C.id2 V) (C.hcomp (C.id2 Vb) (dcr C V))) := by
       simpa [dhi C] using dan C (C.id2 V) (C.id2 Vb) (dcr C V)
      have Q : C.vcomp (C.dag (C.assoc V (C.comp1 Vb V) Vb))
       (C.hcomp (C.hcomp (C.id2 V) (C.dag (dcl C V))) (C.id2 Vb)) =
        C.vcomp (C.hcomp (C.id2 V) (C.hcomp (C.dag (dcl C V)) (C.id2 Vb)))
        (C.dag (C.assoc V (C.one1 S.M) Vb)) := by
       have hn:=dan C (C.id2 V) (C.dag (dcl C V)) (C.id2 Vb)
       calc C.vcomp (C.dag (C.assoc V (C.comp1 Vb V) Vb)) _
           = C.vcomp (C.dag (C.assoc V (C.comp1 Vb V) Vb))
               (C.vcomp (C.vcomp (C.hcomp (C.hcomp (C.id2 V) (C.dag (dcl C V))) (C.id2 Vb))
                 (C.assoc V (C.one1 S.M) Vb)) (C.dag (C.assoc V (C.one1 S.M) Vb))) := by
             rw [C.vcomp_assoc (C.hcomp _ _),dad C,dvi C]
         _ = _ := by
             rw [hn, ← C.vcomp_assoc, ← C.vcomp_assoc,dda C,did C]
      have ab : C.vcomp (C.dag (C.assoc V (C.one1 S.M) Vb))
       (C.hcomp (dru C V) (C.id2 Vb)) =
       C.hcomp (C.id2 V) (dlu C Vb) := by
       rw [← dtr C V Vb, ← C.vcomp_assoc,dda C,did C]
      have ac : C.hcomp (C.id2 (C.comp1 V Vb)) (dcr C V) =
       C.vcomp (C.vcomp (C.hcomp (C.id2 (C.comp1 V Vb)) (dcr C V))
       (C.assoc V Vb (C.comp1 V Vb))) (C.dag (C.assoc V Vb (C.comp1 V Vb))) := by
       rw [dvc C,dad C,dvi C]
      have i : C.vcomp (C.dag (C.assoc V Vb (C.comp1 V Vb)))
       (C.vcomp (C.dag (C.assoc (C.comp1 V Vb) V Vb))
        (C.hcomp (C.assoc V Vb V) (C.id2 Vb))) =
         C.vcomp (C.hcomp (C.id2 V) (C.dag (C.assoc Vb V Vb)))
        (C.dag (C.assoc V (C.comp1 Vb V) Vb)):=O
      have ad : C.hcomp (C.vcomp (C.assoc V Vb V)
       (C.vcomp (C.hcomp (C.id2 V) (C.dag (dcl C V))) (dru C V))) (C.id2 Vb) =
        C.vcomp (C.hcomp (C.assoc V Vb V) (C.id2 Vb))
        (C.vcomp (C.hcomp (C.hcomp (C.id2 V) (C.dag (dcl C V))) (C.id2 Vb))
         (C.hcomp (dru C V) (C.id2 Vb))) := by
       rw [dhv C,dhv C,did C,did C]
      rw [ac,P,ad]
      simp only [dvc C]
      rw [← C.vcomp_assoc (C.dag (C.assoc (C.comp1 V Vb) V Vb)),
       ← C.vcomp_assoc (C.dag (C.assoc V Vb (C.comp1 V Vb)))]
      have hp2 : C.vcomp (C.vcomp (C.dag (C.assoc V Vb (C.comp1 V Vb)))
       (C.dag (C.assoc (C.comp1 V Vb) V Vb))) (C.hcomp (C.assoc V Vb V) (C.id2 Vb)) =
       C.vcomp (C.hcomp (C.id2 V) (C.dag (C.assoc Vb V Vb)))
        (C.dag (C.assoc V (C.comp1 Vb V) Vb)) := by rw [dvc C]; exact i
      rw [i]
      simp only [dvc C]
      rw [← C.vcomp_assoc (C.dag (C.assoc V (C.comp1 Vb V) Vb)),Q]
      simp only [dvc C]
      rw [ab]
      rw [← C.vcomp_assoc (C.dag (dru C (C.comp1 V Vb))),ak]
      rw [← C.vcomp_assoc (C.hcomp (C.id2 V) _), ← C.vcomp_assoc (C.hcomp (C.id2 V) _),
       dhv C,dhv C,dhv C,did C,did C,dhv C,did C]
      simp only [← C.vcomp_assoc] at I ⊢;exact I.trans (C.hcomp_id2 V Vb)
     dsimp only [c]
     have u : C.hcomp c (C.id2 (C.conj1 S.gen)) =
      C.vcomp (C.hcomp (C.hcomp ιg (C.id2 S.gen)) (C.id2 (C.conj1 S.gen)))
       (C.hcomp (C.vcomp (C.assoc S.gen (C.conj1 S.gen) S.gen)
        (C.vcomp (C.hcomp (C.id2 S.gen) (C.dag (dcl C S.gen)))
         (dru C S.gen))) (C.id2 (C.conj1 S.gen))) := by
      dsimp only [c];rw [dhv C,did C]
     rw [u]
     rw [← C.vcomp_assoc (C.dag (C.assoc g S.gen (C.conj1 S.gen))),
      ← C.vcomp_assoc (C.vcomp (C.dag (dru C g)) _),h1]
     simp only [dvc C]
     rw [l,dvi C]
    have hιg0 : ιg = 0 := by rw [a4, J, q17, q13, q13]
    have ae : C.id2 g=0 := by
     rw [← hιg,hιg0,q12]
    exact ne_of_gt (by linarith : 0 < C.qdim g) (q34 C fun h => h ae)
   have af : duo C (C.comp1 g S.gen) S.gen := by
    have an : C.dag c ≠ 0 := fun h0 => a3 (by rw [← C.dag_dag c, h0, q16])
    rcases q22 C e (C.vcomp (C.dag c) (C.dag (C.dag c))) with ⟨z,hz⟩
    obtain ⟨w,d⟩:=q24 C S.gen_nonzero an hz
    rw [ddg C] at hz
    let v : C.Hom2 S.gen (C.comp1 g S.gen):=(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • C.dag c
    have hv : C.vcomp v (C.dag v)=C.id2 S.gen := by
     dsimp only [v]
     rw [q05 C,ddg C,q02 C,q03 C,hz,w,smul_smul,smul_smul,
      Complex.star_def,Complex.conj_ofReal]
     have C.hcomp : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (z.re : ℂ))=1 := by
      norm_cast
      rw [← mul_assoc, ← mul_inv,Real.mul_self_sqrt (le_of_lt d),
       inv_mul_cancel₀ (ne_of_gt d)]
     rw [Complex.ofReal_re,mul_assoc,C.hcomp,one_smul]
    have ao : dop C (C.vcomp (C.dag v) v) := ⟨by rw [dvc C, ← C.vcomp_assoc v, hv, did C],
       by rw [ddv C, ddg C]⟩
    obtain ⟨ag,A,av,B,R,E,_,F,_,⟨uW⟩⟩:=q40 C ao
    have ap : C.qdim ag=C.qdim S.gen := by
     exact Complex.ofReal_injective (q23 C (q21 C S.N)
      (by rw [← q31 C R, E, q31 C hv]))
    have aq : C.qdim A=0 := by
     have ht:=q35 C uW
     rw [q36,ap,C.qdim_comp1,ai,one_mul] at ht;linarith
    have G : C.vcomp (C.dag B) B=0 := by
     have ah : C.id2 A=0:=Classical.not_not.mp fun h=>ne_of_gt ((q33 C A).mpr h) aq
     rw [← C.id2_vcomp B,ah,q12,q13]
    exact ⟨uiSy C ⟨v,hv,(sub_eq_zero.mp (F.symm.trans G)).symm⟩⟩
   rcases af with ⟨ar⟩
   have T : dui C (sao S 1) (C.dsum S.gen S.gen):=uiTr C
    (uiHc C (uiTr C (uiL C _) (uiSy C D)) (uiRf C S.gen))
    (uiTr C (uiHDL C H g S.gen)
     (uiDs C
      (uiTr C (uiHc C (uiSy C a1) (uiRf C S.gen)) (uiL C S.gen))
      ar))
   intro Y hY j
   have U : dis C Y (nDs C S.gen 2) := by
    refine q26 C j (q27 C (uiTr C T ?_))
    refine uiDs C (uiRf C S.gen) ?_
    have W : C.inr S.gen (C.zero1 S.N S.M)=0 := by
     rw [← C.id2_vcomp (C.inr _ _),q06 C,q12]
    exact ⟨C.inl S.gen (C.zero1 S.N S.M),C.inl_dag _ _,by
     have h:=q08 C S.gen (C.zero1 S.N S.M)
     rw [W,q13,add_zero] at h;exact h⟩
   have as:=q48 C e U
   have aw : 0 < Module.finrank ℂ (C.Hom2 S.gen Y) := by
    by_contra h0
    have J : Module.finrank ℂ (C.Hom2 S.gen Y) = 0 := by omega
    rw [J,Nat.cast_zero,zero_mul] at as
    linarith [(q33 C Y).mpr (q20 C hY)]
   obtain ⟨f,hf⟩ : ∃ f : C.Hom2 S.gen Y,f ≠ 0 := by
    by_contra hall
    have _ : Subsingleton (C.Hom2 S.gen Y) :=
     ⟨fun x y => by
      rw [Classical.not_not.mp (fun h=>hall ⟨x,h⟩),
       Classical.not_not.mp (fun h=>hall ⟨y,h⟩)]⟩
    have : Module.finrank ℂ (C.Hom2 S.gen Y)=0:=Module.finrank_zero_of_subsingleton
    omega
   rcases q22 C e (C.vcomp f (C.dag f)) with ⟨z,hz⟩
   obtain ⟨w,d⟩:=q24 C S.gen_nonzero hf hz
   let v : C.Hom2 S.gen Y:=(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • f
   have hv : C.vcomp v (C.dag v)=C.id2 S.gen := by
    dsimp only [v]
    rw [q05 C,q02 C,q03 C,hz,w,smul_smul,smul_smul,
     Complex.ofReal_re,Complex.star_def,Complex.conj_ofReal]
    have C.hcomp : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) *
     (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (z.re : ℂ)=1 := by
     norm_cast
     rw [← mul_inv,Real.mul_self_sqrt (le_of_lt d),inv_mul_cancel₀ (ne_of_gt d)]
    rw [C.hcomp,one_smul]
   obtain ⟨au⟩:=q45 C e hY ⟨v,hv⟩
   exact q26 C (q27 C (uiSy C au))
    (q27 C (uiSy C (uiL C S.gen)))
end Helpers
/-- Conjugate-adjoint linear functional `φ⋆(x) =
  star (φ (star x))` on a complex `⋆`-module. -/
def starLinearDual {V : Type} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    (φ : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ where
  toFun x := star (φ (star x))
  map_add' x y := (congrArg (fun z => star (φ z)) (star_add x y)).trans
      ((congrArg star (φ.map_add (star x) (star y))).trans (star_add _ _))
  map_smul' c x := (congrArg (fun z => star (φ z)) (star_smul c x)).trans
      ((congrArg star (φ.map_smul (star c) (star x))).trans
        ((mul_comm (star c) (φ (star x)) ▸ star_mul (φ (star x)) (star c)).trans
          (congrArg (· * star (φ (star x))) (star_star c))))

/-- A finite-dimensional complex Kac algebra (involutive Hopf `C⋆`-algebra): a finite-dimensional
complex `⋆`-algebra equipped with a coassociative counital `⋆`-algebra comultiplication `comul`,
`⋆`-algebra counit `counit`, involutive `⋆`-compatible two-sided antipode `antipode` (`S² = id`),
and a faithful positive-definite tracial left- and right-invariant normalized Haar state `haar`. -/
structure KacAlgebra where
  /-- Underlying complex `⋆`-algebra carrier. -/
  Carrier : Type
  /-- Ring structure on `Carrier`. -/
  [instRing : Ring Carrier]
  /-- Complex algebra structure on `Carrier`. -/
  [instAlgebra : Algebra ℂ Carrier]
  /-- Involutive `⋆`-ring structure on `Carrier`. -/
  [instStarRing : StarRing Carrier]
  /-- Conjugate-linearity of `⋆` over `ℂ`. -/
  [instStarModule : StarModule ℂ Carrier]
  /-- Finite-dimensionality of `Carrier` over `ℂ`. -/
  [instFiniteDimensional : FiniteDimensional ℂ Carrier]
  /-- Comultiplication `Δ : A →ₗ[ℂ] A ⊗[ℂ] A`. -/
  comul : Carrier →ₗ[ℂ] TensorProduct ℂ Carrier Carrier
  /-- Counit `ε : A →ₗ[ℂ] ℂ`. -/
  counit : Carrier →ₗ[ℂ] ℂ
  /-- Antipode `S : A →ₗ[ℂ] A`. -/
  antipode : Carrier →ₗ[ℂ] Carrier
  /-- Normalized faithful tracial Haar state `τ : A →ₗ[ℂ] ℂ`. -/
  haar : Carrier →ₗ[ℂ] ℂ
  /-- Coassociativity `α ∘ (Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`. -/
  comul_assoc : ∀ a : Carrier, (TensorProduct.assoc ℂ Carrier Carrier Carrier)
      ((TensorProduct.map comul LinearMap.id) (comul a)) =
      (TensorProduct.map LinearMap.id comul) (comul a)
  /-- Left counitality `(ε ⊗ id) ∘ Δ = id`. -/
  counit_comul_left : ∀ a : Carrier,
    (TensorProduct.lid ℂ Carrier) ((TensorProduct.map counit LinearMap.id) (comul a)) = a
  /-- Right counitality `(id ⊗ ε) ∘ Δ = id`. -/
  counit_comul_right : ∀ a : Carrier,
    (TensorProduct.rid ℂ Carrier) ((TensorProduct.map LinearMap.id counit) (comul a)) = a
  /-- Unitality of `Δ`: `Δ(1) = 1 ⊗ 1`. -/
  comul_one : comul 1 = 1
  /-- Multiplicativity of `Δ`: `Δ(a b) = Δ(a) Δ(b)`. -/
  comul_mul : ∀ a b : Carrier, comul (a * b) = comul a * comul b
  /-- Compatibility of `Δ` with `⋆`: `Δ(a⋆) = Δ(a)⋆` on all factorized dual pairings. -/
  comul_star : ∀ (φ ψ : Carrier →ₗ[ℂ] ℂ) (a : Carrier),
    (TensorProduct.lid ℂ ℂ) ((TensorProduct.map φ ψ) (comul (star a))) =
      star ((TensorProduct.lid ℂ ℂ)
        ((TensorProduct.map (starLinearDual φ) (starLinearDual ψ)) (comul a)))
  /-- Unitality of `ε`: `ε(1) = 1`. -/
  counit_one : counit 1 = 1
  /-- Multiplicativity of `ε`: `ε(a b) = ε(a) ε(b)`. -/
  counit_mul : ∀ a b : Carrier, counit (a * b) = counit a * counit b
  /-- Compatibility of `ε` with `⋆`: `ε(a⋆) = star (ε a)`. -/
  counit_star : ∀ a : Carrier, counit (star a) = star (counit a)
  /-- Left antipode identity `μ ∘ (S ⊗ id) ∘ Δ = η ∘ ε`. -/
  antipode_left : ∀ a : Carrier,
    LinearMap.mul' ℂ Carrier ((TensorProduct.map antipode LinearMap.id) (comul a)) =
      counit a • (1 : Carrier)
  /-- Right antipode identity `μ ∘ (id ⊗ S) ∘ Δ = η ∘ ε`. -/
  antipode_right : ∀ a : Carrier,
    LinearMap.mul' ℂ Carrier ((TensorProduct.map LinearMap.id antipode) (comul a)) =
      counit a • (1 : Carrier)
  /-- Kac involutivity axiom `S(S(a)) = a`. -/
  antipode_antipode : ∀ a : Carrier, antipode (antipode a) = a
  /-- `⋆`-compatibility of the antipode `S(a⋆) = S(a)⋆` (so `(S ∘ ⋆)² = id`). -/
  antipode_star : ∀ a : Carrier, antipode (star a) = star (antipode a)
  /-- Normalization of the Haar state `τ(1) = 1`. -/
  haar_one : haar 1 = 1
  /-- Traciality of the Haar state `τ(a b) = τ(b a)`. -/
  haar_mul_comm : ∀ a b : Carrier, haar (a * b) = haar (b * a)
  /-- Reality of `τ(a⋆ a)`. -/
  haar_star_self_im : ∀ a : Carrier, (haar (star a * a)).im = 0
  /-- Positivity of `τ(a⋆ a)`. -/
  haar_star_self_nonneg : ∀ a : Carrier, 0 ≤ (haar (star a * a)).re
  /-- Faithfulness of `τ`: `τ(a⋆ a) = 0 → a = 0`. -/
  haar_star_self_eq_zero : ∀ a : Carrier, (haar (star a * a)).re = 0 → a = 0
  /-- Antipode invariance `τ(S(a)) = τ(a)`. -/
  haar_antipode : ∀ a : Carrier, haar (antipode a) = haar a
  /-- Right Haar invariance `(τ ⊗ id)(Δ(a)) = τ(a) · 1`. -/
  haar_comul_left : ∀ a : Carrier,
    (TensorProduct.lid ℂ Carrier) ((TensorProduct.map haar LinearMap.id) (comul a)) =
      haar a • (1 : Carrier)
  /-- Left Haar invariance `(id ⊗ τ)(Δ(a)) = τ(a) · 1`. -/
  haar_comul_right : ∀ a : Carrier,
    (TensorProduct.rid ℂ Carrier) ((TensorProduct.map LinearMap.id haar) (comul a)) =
      haar a • (1 : Carrier)

/-- Canonical ring instance on the carrier of a `KacAlgebra`. -/
instance KacAlgebra.carrierRing (A : KacAlgebra) : Ring A.Carrier := A.instRing

/-- Canonical complex algebra instance on the carrier of a `KacAlgebra`. -/
instance KacAlgebra.carrierAlgebra (A : KacAlgebra) : Algebra ℂ A.Carrier := A.instAlgebra

/-- Canonical `⋆`-ring instance on the carrier of a `KacAlgebra`. -/
instance KacAlgebra.carrierStarRing (A : KacAlgebra) : StarRing A.Carrier := A.instStarRing

/-- Canonical `⋆`-module instance on the carrier of a `KacAlgebra`. -/
instance KacAlgebra.carrierStarModule (A : KacAlgebra) : StarModule ℂ A.Carrier := A.instStarModule

/-- Canonical finite-dimensionality instance on the carrier of a `KacAlgebra`. -/
instance KacAlgebra.carrierFiniteDimensional (A : KacAlgebra) : FiniteDimensional ℂ A.Carrier :=
  A.instFiniteDimensional

/-- Complex vector-space dimension of a finite-dimensional Kac algebra. -/
noncomputable def KacAlgebra.dim (A : KacAlgebra) : ℕ := Module.finrank ℂ A.Carrier

/-- A left coideal `⋆`-subalgebra `B ⊆ A` of a finite-dimensional Kac algebra: a unital `⋆`-closed
subalgebra satisfying `Δ(B) ⊆ A ⊗[ℂ] B`. -/
structure LeftCoidealStarSubalgebra (A : KacAlgebra) where
  /-- Underlying complex subspace of `A`. -/
  toSubmodule : Submodule ℂ A.Carrier
  /-- Unitality `1 ∈ B`. -/
  one_mem : (1 : A.Carrier) ∈ toSubmodule
  /-- Multiplicative closure `x, y ∈ B → x * y ∈ B`. -/
  mul_mem : ∀ {x y : A.Carrier}, x ∈ toSubmodule → y ∈ toSubmodule → x * y ∈ toSubmodule
  /-- `⋆`-closure `x ∈ B → x⋆ ∈ B`. -/
  star_mem : ∀ {x : A.Carrier}, x ∈ toSubmodule → star x ∈ toSubmodule
  /-- Left coideal property `Δ(B) ⊆ range(id_A ⊗ ι_B)`. -/
  left_coideal : ∀ {b : A.Carrier}, b ∈ toSubmodule → A.comul b ∈ LinearMap.range
      (TensorProduct.map (LinearMap.id : A.Carrier →ₗ[ℂ] A.Carrier) toSubmodule.subtype)

/-- Inclusion relation `I ⊆ J` between left coideal `⋆`-subalgebras of `A`. -/
def LeftCoidealStarSubalgebra.IsContainedIn {A : KacAlgebra}
    (I J : LeftCoidealStarSubalgebra A) : Prop :=
  I.toSubmodule ≤ J.toSubmodule

/-- Complex dimension of a left coideal `⋆`-subalgebra `B ⊆ A`. -/
noncomputable def LeftCoidealStarSubalgebra.dim {A : KacAlgebra}
    (B : LeftCoidealStarSubalgebra A) : ℕ :=
  Module.finrank ℂ B.toSubmodule

/-- A left coideal `⋆`-subalgebra `B ⊆ A` is a sub-bialgebra (two-sided coideal) when
`Δ(B) ⊆ range(ι_B ⊗ ι_B)`. -/
def LeftCoidealStarSubalgebra.IsSubbialgebra {A : KacAlgebra}
    (B : LeftCoidealStarSubalgebra A) : Prop :=
  ∀ {b : A.Carrier}, b ∈ B.toSubmodule →
    A.comul b ∈ LinearMap.range (TensorProduct.map B.toSubmodule.subtype B.toSubmodule.subtype)

/-- A left coideal `⋆`-subalgebra `B ⊆ A` is a Hopf (Kac) `⋆`-subalgebra when it is a sub-bialgebra
stable under the antipode `S`. -/
def LeftCoidealStarSubalgebra.IsHopfStarSubalgebra {A : KacAlgebra}
    (B : LeftCoidealStarSubalgebra A) : Prop :=
  B.IsSubbialgebra ∧ ∀ {b : A.Carrier}, b ∈ B.toSubmodule → A.antipode b ∈ B.toSubmodule

/-- A normalized two-sided Haar projection (counital integral) of a left coideal `⋆`-subalgebra
`B ⊆ A`: a self-adjoint idempotent `p ∈ B` with `ε(p) = 1` and `b p = ε(b) p = p b` for all
`b ∈ B`. -/
def LeftCoidealStarSubalgebra.IsHaarProjection {A : KacAlgebra}
    (B : LeftCoidealStarSubalgebra A) (p : A.Carrier) : Prop :=
  p ∈ B.toSubmodule ∧ p * p = p ∧ star p = p ∧ A.counit p = 1 ∧
  ∀ b : A.Carrier, b ∈ B.toSubmodule → b * p = A.counit b • p ∧ p * b = A.counit b • p

/-- Exact factorization `G = F₁ · F₂` of a group (`F₁ ∩ F₂ = {1}` and `F₁ · F₂ = G`). -/
def IsExactFactorization {G : Type} [Group G] (F₁ F₂ : Subgroup G) : Prop :=
  F₁ ⊓ F₂ = ⊥ ∧ ∀ g : G, ∃ u ∈ F₁, ∃ s ∈ F₂, u * s = g

/-- Two subgroups `H, K ≤ G` are conjugate-disjoint if `H ∩ g K g⁻¹ = {1}` for every `g ∈ G`. -/
def AreConjugateDisjoint {G : Type} [Group G] (H K : Subgroup G) : Prop :=
  ∀ g : G, ∀ k ∈ K, g * k * g⁻¹ ∈ H → k = 1

/-- Two subgroups `H, K ≤ G` admit a finite overgroup exact factorization if `G` embeds injectively
into a finite group `G'` admitting an exact factorization `G' = F₁ · F₂` with `ι(H) ≤ F₁` and
`ι(K) ≤ F₂`. -/
def AdmitsOvergroupExactFactorization {G : Type} [Group G] (H K : Subgroup G) : Prop :=
  ∃ (G' : Type) (instG : Group G') (_ : Fintype G') (_ : DecidableEq G')
    (ι : let _ := instG; G →* G') (F₁ F₂ : @Subgroup G' instG),
    Function.Injective ι ∧ @IsExactFactorization G' instG F₁ F₂ ∧
    (∀ h ∈ H, ι h ∈ F₁) ∧ (∀ k ∈ K, ι k ∈ F₂)

/-- Existence of a finite-dimensional Kac algebra `A` and nested left coideal `⋆`-subalgebras
`I ⊆ J ⊆ A` with normalized two-sided Haar projections `p_I, p_J` realizing the exact index and
Haar-trace ratio `|H| * |K|` (from a finite overgroup Takeuchi bicrossed product of `(G, H, K)`). -/
def AdmitsTakeuchiKacCoidealModel {G : Type} [Group G] [Fintype G] (H K : Subgroup G) : Prop :=
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype K := Fintype.ofFinite K
  ∃ (G' : Type) (instG : Group G') (_ : Fintype G') (_ : DecidableEq G')
    (ι : let _ := instG; G →* G') (F₁ F₂ : @Subgroup G' instG)
    (A : KacAlgebra) (I J : LeftCoidealStarSubalgebra A) (pI pJ : A.Carrier),
    Function.Injective ι ∧ @IsExactFactorization G' instG F₁ F₂ ∧
    (∀ h ∈ H, ι h ∈ F₁) ∧ (∀ k ∈ K, ι k ∈ F₂) ∧
    A.dim = Fintype.card G' ∧
    I.IsContainedIn J ∧ 1 ≤ I.dim ∧
    J.dim = (Fintype.card H * Fintype.card K) * I.dim ∧
    I.IsHaarProjection pI ∧ J.IsHaarProjection pJ ∧
    A.haar pI = (I.dim : ℂ)⁻¹ ∧ A.haar pJ = (J.dim : ℂ)⁻¹ ∧
    A.haar pI / A.haar pJ = ((Fintype.card H * Fintype.card K : ℕ) : ℂ)
section TakeuchiProofs
private abbrev IEF := @IsExactFactorization
private abbrev KAl := KacAlgebra
private abbrev LCS := LeftCoidealStarSubalgebra
private theorem q58 {G : Type} [Group G] {c d : Subgroup G} (hF : IEF c d) (g : G) :
 ∃! p : d × c, p.1.1 * p.2.1 = g := by
 rcases hF.2 g⁻¹ with ⟨u,hu,s,hs,o⟩
 refine ⟨(⟨s⁻¹,d.inv_mem hs⟩,⟨u⁻¹,c.inv_mem hu⟩), ?_, ?_⟩
 · change s⁻¹ * u⁻¹ = g;rw [← mir,o,ivv]
 · rintro ⟨⟨e,j⟩,⟨h,k⟩⟩ heq
   have q : s⁻¹ * u⁻¹ = g := by rw [← mir, o, ivv]
   have i : h * (u⁻¹)⁻¹ ∈ c ⊓ d := by
    refine ⟨c.mul_mem k (c.inv_mem (c.inv_mem hu)), ?_⟩
    have : h * (u⁻¹)⁻¹ = e⁻¹ * s⁻¹ := by
     have h1 : e * h=s⁻¹ * u⁻¹ := heq.trans q.symm;apply mlc (a:=e)
     rw [ivv, ← mac,h1];group
    rw [this];exact d.mul_mem (d.inv_mem j) (d.inv_mem hs)
   rw [hF.1,smb,ivv] at i
   have l : h=u⁻¹ := eq_inv_of_mul_eq_one_left i;subst l
   have n : e=s⁻¹ := mrc (heq.trans q.symm);subst n;rfl
private noncomputable def q59 {G : Type} [Group G] {d c : Subgroup G}
 (hF : IEF d c) (u : d) (s : c) : c :=
 (Classical.choose (q58 hF (u.1 * s.1))).1
private noncomputable def q60 {G : Type} [Group G] {c d : Subgroup G}
 (hF : IEF c d) (u : c) (s : d) : c :=
 (Classical.choose (q58 hF (u.1 * s.1))).2
private theorem q61 {G : Type} [Group G] {c d : Subgroup G} (hF : IEF c d) (u : c) (s : d) :
 (q59 hF u s).1 * (q60 hF u s).1 = u.1 * s.1 :=
 (Classical.choose_spec (q58 hF (u.1 * s.1))).1
private theorem mp_eq {G : Type} [Group G] {c d : Subgroup G}
 (hF : IEF c d) {u : c} {s s' : d} {u' : c}
 (h : s'.1 * u'.1 = u.1 * s.1) : q59 hF u s = s' ∧ q60 hF u s = u' := by
 have hu:=(Classical.choose_spec (q58 hF (u.1 * s.1))).2 (s',u') h
 exact ⟨(cga Prod.fst hu).symm,(cga Prod.snd hu).symm⟩
private theorem q62 {G : Type} [Group G] {d c : Subgroup G} (hF : IEF d c) (s : c) :
 q59 hF 1 s = s ∧ q60 hF 1 s = 1 :=
 mp_eq hF (by simp)
private theorem q63 {G : Type} [Group G] {c d : Subgroup G} (hF : IEF c d) (u : c) :
 q59 hF u 1 = 1 ∧ q60 hF u 1 = u :=
 mp_eq hF (by simp)
private theorem q64 {G : Type} [Group G] {e g : Subgroup G}
 (hF : IEF e g) (d c : e) (s : g) :
 q59 hF (d * c) s = q59 hF d (q59 hF c s) ∧
 q60 hF (d * c) s = q60 hF d (q59 hF c s) * q60 hF c s :=
 mp_eq hF (by
  change (q59 hF d (q59 hF c s)).1 *
   ((q60 hF d (q59 hF c s)).1 * (q60 hF c s).1)=(d.1 * c.1) * s.1
  rw [← mac,q61,mac,q61,mac])
private theorem q65 {G : Type} [Group G] {e g : Subgroup G}
 (hF : IEF e g) (u : e) (c d : g) :
 q59 hF u (c * d) = q59 hF u c * q59 hF (q60 hF u c) d ∧
 q60 hF u (c * d) = q60 hF (q60 hF u c) d :=
 mp_eq hF (by
  change ((q59 hF u c).1 * (q59 hF (q60 hF u c) d).1) *
   (q60 hF (q60 hF u c) d).1=u.1 * (c.1 * d.1)
  rw [mac,q61, ← mac,q61,mac])
private theorem q66 {G : Type} [Group G] {c d : Subgroup G} (hF : IEF c d) (u : c) (s : d) :
 q59 hF (q60 hF u s)⁻¹ (q59 hF u s)⁻¹ = s⁻¹ ∧
 q60 hF (q60 hF u s)⁻¹ (q59 hF u s)⁻¹ = u⁻¹ :=
 mp_eq hF (by
  change s.1⁻¹ * u.1⁻¹ = (q60 hF u s).1⁻¹ * (q59 hF u s).1⁻¹
  rw [← mir, ← mir,q61])
private theorem q67 {G : Type} [Group G] {c d : Subgroup G} (hF : IEF c d) (u : c) (s : d) :
 q59 hF u⁻¹ (q59 hF u s) = s ∧
 q60 hF u⁻¹ (q59 hF u s) = (q60 hF u s)⁻¹ := by
 have h:=q64 hF u⁻¹ u s;rw [imc,(q62 hF s).1,(q62 hF s).2] at h
 exact ⟨h.1.symm,eq_inv_of_mul_eq_one_left h.2.symm⟩
private theorem q68 {G : Type} [Group G] {g e : Subgroup G} (hF : IEF g e) (s : e) :
 fiv (fun u : g => q60 hF u s) := by
 intro d c h;have h1:=q61 hF d s
 have h2:=q61 hF c s;change q60 hF d s=q60 hF c s at h;rw [h] at h1
 have hm : d.1 * c.1⁻¹ ∈ g ⊓ e := by
  refine ⟨(d * c⁻¹).2, ?_⟩
  have : d.1 * c.1⁻¹ = (q59 hF d s).1 * (q59 hF c s).1⁻¹ := by
   apply mrc (b:=c.1 * s.1)
   rw [mac,icl, ← h1, ← h2,mac,icl]
  change d.1 * c.1⁻¹ ∈ e;rw [this];exact (q59 hF d s * (q59 hF c s)⁻¹).2
 have i : d.1 * c.1⁻¹ = 1:=smb.mp (hF.1 ▸ hm);exact sxt (mul_inv_eq_one.mp i)
private theorem q69 {G : Type} [Group G] {c d : Subgroup G} (hF : IEF c d) (u : c) (s : d) :
 q60 hF u s = 1 ↔ u = 1 :=
 ⟨fun h=>q68 hF s (h.trans (q62 hF s).2.symm),fun h=>h ▸ (q62 hF s).2⟩
private theorem q70 {G : Type} [Group G] {c d : Subgroup G} (hF : IEF c d) (u : c) (s : d) :
 q59 hF u s = 1 ↔ s = 1 := by
 refine ⟨fun h => ?_,fun h=>h ▸ (q63 hF u).1⟩
 have hs:=q61 hF u s;rw [h,sco,omu] at hs
 have hm : s.1 ∈ c ⊓ d :=
  ⟨by have : s.1 = u.1⁻¹ * (q60 hF u s).1 := eq_inv_mul_of_mul_eq hs.symm
      rw [this];exact (u⁻¹ * q60 hF u s).2,s.2⟩
 exact sxt (smb.mp (hF.1 ▸ hm))
private structure TkC {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {F₁ F₂ : Subgroup G} (_hF : IEF F₁ F₂) where
 coeff : F₁ × F₂ → ℂ
private theorem q71 {G : Type} [Group G] [Fintype G] [DecidableEq G] {c d : Subgroup G}
 {hF : IEF c d} {x y : TkC hF}
 (h : ∀ p, x.coeff p = y.coeff p) : x = y := by
 cases x;cases y;simp only [TkC.mk.injEq];funext p;exact h p
private noncomputable instance tkRing {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d j : Subgroup G} (hF : IEF d j) : Ring (TkC hF) :=
 let _:=fof d;let i : TkC hF:=⟨fun p=>if p.1=1 then 1 else 0⟩
 let g : TkC hF → TkC hF → TkC hF := fun x y =>
  ⟨fun p=>∑ e : d,x.coeff (p.1 * e⁻¹,q59 hF e p.2) * y.coeff (e,p.2)⟩
 { zero:=⟨fun _=>0⟩,add := fun x y=>⟨fun p=>x.coeff p + y.coeff p⟩
   neg := fun x=>⟨fun p => -x.coeff p⟩
   sub := fun x y=>⟨fun p=>x.coeff p - y.coeff p⟩
   sub_eq_add_neg := fun _ _=>q71 fun _=>sub_eq_add_neg _ _
   one:=i
   mul:=g
   nsmul := fun n x=>⟨fun p=>n • x.coeff p⟩
   nsmul_zero := fun _=>q71 fun _=>zero_nsmul _
   nsmul_succ := fun n _=>q71 fun _=>succ_nsmul _ n
   zsmul := fun n x=>⟨fun p=>n • x.coeff p⟩
   zsmul_zero' := fun _=>q71 fun _=>zero_zsmul _
   zsmul_succ' := fun n _=>q71 fun _=>SubNegMonoid.zsmul_succ' n _
   zsmul_neg' := fun n _=>q71 fun _=>SubNegMonoid.zsmul_neg' n _
   npow := fun n x=>Nat.rec i (fun _ k=>g k x) n
   npow_zero := fun _=>rfl
   npow_succ := fun _ _=>rfl
   natCast := fun n=>⟨fun p=>if p.1=1 then (n : ℂ) else 0⟩
   natCast_zero:=q71 fun _ => by
     change (if _ then ((0 : ℕ) : ℂ) else 0)=0;split_ifs <;> simp
   natCast_succ := fun n=>q71 fun _ => by
     change (if _ then ((n + 1 : ℕ) : ℂ) else 0)=(if _ then (n : ℂ) else 0) + if _ then 1 else 0
     split_ifs <;> simp
   intCast := fun n=>⟨fun p=>if p.1=1 then (n : ℂ) else 0⟩
   intCast_ofNat := fun _=>rfl
   intCast_negSucc := fun n=>q71 fun p => by
     change (if _ then ((Int.negSucc n : ℤ) : ℂ) else 0) = -if _ then ((n + 1 : ℕ) : ℂ) else 0
     by_cases h : p.1=1
     · rw [if_pos h,if_pos h,Int.cast_negSucc]
     · rw [if_neg h,if_neg h,neg_zero]
   add_assoc := fun _ _ _=>q71 fun _=>aac _ _ _
   zero_add := fun _=>q71 fun _=>zad _
   add_zero := fun _=>q71 fun _=>azr _
   neg_add_cancel := fun _=>q71 fun _=>neg_add_cancel _
   add_comm := fun _ _=>q71 fun _=>acm _ _
   left_distrib := fun x y z=>q71 fun p => by
     change ∑ _,_ * (_ + _)=(∑ _,_) + ∑ _,_;simp_rw [mul_add,fsa]
   right_distrib := fun x y z=>q71 fun p => by
     change ∑ _,(_ + _) * _=(∑ _,_) + ∑ _,_;simp_rw [add_mul,fsa]
   zero_mul := fun _=>q71 fun _=>fsz fun _ _=>zmu _
   mul_zero := fun _=>q71 fun _=>fsz fun _ _=>muz _
   one_mul := fun x=>q71 fun ⟨w,t⟩ => by
     change ∑ e : d,(if w * e⁻¹ = 1 then (1 : ℂ) else 0) * x.coeff (e,t)=_;
       rw [Finset.sum_eq_single w]
     · simp
     · intro u _ hu
       have : w * u⁻¹ ≠ 1 := fun h=>hu (mul_inv_eq_one.mp h).symm
       simp [this]
     · intro h;exact absurd (fmu _) h
   mul_one := fun x=>q71 fun ⟨w,t⟩ => by
     change ∑ e : d,x.coeff (w * e⁻¹,q59 hF e t) * (if e=1 then (1 : ℂ) else 0)=_
     rw [Finset.sum_eq_single (1 : d)]
     · simp [(q62 hF t).1]
     · intro u _ hu;simp [hu]
     · intro h;exact absurd (fmu _) h
   mul_assoc := fun x y z=>q71 fun ⟨w,t⟩ => by
     change ∑ c : d,(∑ v : d,x.coeff (w * c⁻¹ * v⁻¹,q59 hF v (q59 hF c t)) *
         y.coeff (v,q59 hF c t)) * z.coeff (c,t) =
       ∑ u : d,x.coeff (w * u⁻¹,q59 hF u t) *
         ∑ c : d,y.coeff (u * c⁻¹,q59 hF c t) * z.coeff (c,t)
     simp_rw [fsm,fms,mac]
     conv_rhs=>rw [fcm]
     refine fsc rfl fun c _ => ?_
     rw [← esc (emr c⁻¹)];refine fsc rfl fun u _ => ?_
     dsimp only [Equiv.coe_mulRight]
     rw [← (q64 hF (u * c⁻¹) c t).1,icr,
       show w * (c⁻¹ * (u * c⁻¹)⁻¹) = w * u⁻¹ by group] }
private noncomputable instance tkModule {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d e : Subgroup G} (hF : IEF d e) : Module ℂ (TkC hF) where
 smul c x:=⟨fun p=>c * x.coeff p⟩
 one_smul _:=q71 fun _=>omu _
 mul_smul _ _ _:=q71 fun _=>mac _ _ _
 smul_zero _:=q71 fun _=>muz _
 smul_add _ _ _:=q71 fun _=>mul_add _ _ _
 add_smul _ _ _:=q71 fun _=>add_mul _ _ _
 zero_smul _:=q71 fun _=>zmu _
private noncomputable instance tkAlgebra {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {e g : Subgroup G} (hF : IEF e g) : Algebra ℂ (TkC hF) :=
 let _:=fof e
 Algebra.ofModule
  (fun c x y=>q71 fun p => by
   change ∑ d,(c * x.coeff _) * y.coeff _=c * ∑ d,x.coeff _ * y.coeff _
   rw [fms]; exact fsc rfl fun _ _ => by ring)
  (fun c x y=>q71 fun p => by
   change ∑ d,x.coeff _ * (c * y.coeff _)=c * ∑ d,x.coeff _ * y.coeff _
   rw [fms]; exact fsc rfl fun _ _ => by ring)
private noncomputable instance tkStarRing {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d e : Subgroup G} (hF : IEF d e) :
 StarRing (TkC hF) :=
 let _:=fof d
 { star := fun x=>⟨fun p=>star (x.coeff (p.1⁻¹,q59 hF p.1 p.2))⟩
   star_involutive := fun x=>q71 fun ⟨u,t⟩ => by
     change star (star (x.coeff (u⁻¹⁻¹,q59 hF u⁻¹ (q59 hF u t))))=x.coeff (u,t)
     rw [ssr,ivv,(q67 hF u t).1]
   star_add := fun x y=>q71 fun _=>map_add (starRingEnd ℂ) _ _
   star_mul := fun x y=>q71 fun ⟨w,t⟩ => by
     change star (∑ c,x.coeff (w⁻¹ * c⁻¹,q59 hF c (q59 hF w t)) *
         y.coeff (c,q59 hF w t)) =
       ∑ v,star (y.coeff ((w * v⁻¹)⁻¹,q59 hF (w * v⁻¹) (q59 hF v t))) *
         star (x.coeff (v⁻¹,q59 hF v t))
     rw [ssm, ← esc (emr w⁻¹)]
     refine fsc rfl fun v _ => ?_
     have g : q59 hF (v * w⁻¹) (q59 hF w t)=q59 hF v t := by
       rw [(q64 hF v w⁻¹ _).1,(q67 hF w t).1]
     have h : q59 hF (w * v⁻¹) (q59 hF v t)=q59 hF w t := by
       rw [← (q64 hF (w * v⁻¹) v t).1,icr]
     have i : w⁻¹ * (v * w⁻¹)⁻¹ = v⁻¹ := by group
     have j : (w * v⁻¹)⁻¹ = v * w⁻¹ := by group
     dsimp only [Equiv.coe_mulRight]
     rw [smu,g,h,i,j,mcm] }
private noncomputable instance q72 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d e : Subgroup G} (hF : IEF d e) : StarModule ℂ (TkC hF) :=
 ⟨fun c x=>q71 fun p => by
  change star (c * x.coeff _)=star c * star (x.coeff _);rw [smu,mcm]⟩
private theorem q73 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) {ι : Type}
 (S : Finset ι) (f : ι → TkC hF) (p : c × d) :
 (∑ i ∈ S, f i).coeff p = ∑ i ∈ S, (f i).coeff p := by
 induction S using Finset.cons_induction with
 | empty => rfl
 | cons i S hi ih =>
   rw [Finset.sum_cons,Finset.sum_cons];exact cga ((f i).coeff p + ·) ih
private noncomputable def tkE {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d)
 (p : c × d) : TkC hF :=
 ⟨fun q=>if q=p then 1 else 0⟩
private theorem q74 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) (x : TkC hF) :
 let _ := fof c; let _ := fof d
 x=∑ p : c × d,x.coeff p • tkE hF p := by
 let _:=fof c;let _:=fof d
 refine q71 fun q => ?_
 rw [q73 hF,Finset.sum_eq_single q]
 · exact (by change x.coeff q * (if q = q then (1 : ℂ) else 0) = x.coeff q; simp : _ = _).symm
 · intro p _ hp;change x.coeff p * (if q=p then (1 : ℂ) else 0)=0;simp [Ne.symm hp]
 · intro h;exact absurd (fmu q) h
private theorem q75 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {i j : Subgroup G} (hF : IEF i j) (d c : i) (g e : j) :
 tkE hF (d, g) * tkE hF (c, e) =
  if g = q59 hF c e then tkE hF (d * c, e) else 0 := by
 let _:=fof i;refine q71 fun ⟨w,t⟩ => ?_
 change ∑ v : i,(if (w * v⁻¹,q59 hF v t)=(d,g) then (1 : ℂ) else 0) *
  (if (v,t)=(c,e) then 1 else 0)=_
 rw [Finset.sum_eq_single c]
 · by_cases ht : t=e
   · subst ht;simp only [ite_true,muo,pmi];by_cases ha : g=q59 hF c t
     · rw [if_pos ha]
       change (if w * c⁻¹ = d ∧ q59 hF c t=g then (1 : ℂ) else 0) =
        if (w,t)=(d * c,t) then 1 else 0
       have hw : w * c⁻¹ = d ↔ w=d * c :=
        ⟨fun h => by rw [← h, icr], fun h => by rw [h, mcr]⟩
       simp [hw,ha.symm]
     · rw [if_neg ha]
       have : ¬ (w * c⁻¹ = d ∧ q59 hF c t=g) := fun h=>ha h.2.symm
       rw [if_neg this];rfl
   · have h1 : (c,t) ≠ (c,e) := fun h=>ht (Prod.mk.inj h).2
     rw [if_neg h1,muz];by_cases ha : g=q59 hF c e
     · rw [if_pos ha];change 0 = if (w,t)=(d * c,e) then (1 : ℂ) else 0
       rw [if_neg fun h=>ht (Prod.mk.inj h).2]
     · rw [if_neg ha];rfl
 · intro v _ hv
   have : (v,t) ≠ (c,e) := fun h=>hv (Prod.mk.inj h).1
   rw [if_neg this,muz]
 · intro h;exact absurd (fmu c) h
private theorem q76 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) (u : c) (t : d) :
 star (tkE hF (u, t)) = tkE hF (u⁻¹, q59 hF u t) := by
 refine q71 fun ⟨w,s⟩ => ?_
 change star (if (w⁻¹,q59 hF w s)=(u,t) then (1 : ℂ) else 0) =
  if (w,s)=(u⁻¹,q59 hF u t) then 1 else 0
 have e : (w⁻¹,q59 hF w s)=(u,t) ↔ (w,s)=(u⁻¹,q59 hF u t) := by
  simp only [pmi];refine ⟨fun ⟨hw,hs⟩ => ?_,fun ⟨hw,hs⟩ => ?_⟩
  · have g : w=u⁻¹ := inv_eq_iff_eq_inv.mp hw;subst g
    exact ⟨rfl, by have h := (q67 hF u⁻¹ s).1; rw [ivv, hs] at h; exact h.symm⟩
  · subst hw;subst hs;exact ⟨ivv u,(q67 hF u t).1⟩
 by_cases h : (w,s)=(u⁻¹,q59 hF u t) <;> simp [e,h]
private noncomputable def tkB {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) :
 let _ := fof c; let _ := fof d
 Module.Basis (c × d) ℂ (TkC hF) :=
 let _:=fof c;let _:=fof d
 Module.Basis.ofEquivFun
  { toFun:=TkC.coeff,map_add' := fun _ _=>rfl,map_smul' := fun _ _=>rfl
    invFun:=TkC.mk
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
private theorem q77 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) (p : c × d) :
 tkB hF p = tkE hF p := by
 refine q71 fun q => ?_
 have hc : (tkB hF p).coeff q=(tkB hF).repr (tkB hF p) q:=rfl
 rw [hc,Module.Basis.repr_self,Finsupp.single_apply]
 change (if p=q then (1 : ℂ) else 0) = if q=p then 1 else 0
 by_cases h : p=q <;> simp [h,eq_comm]
private noncomputable instance q78 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) :
 FiniteDimensional ℂ (TkC hF) :=
 Module.Finite.of_basis (tkB hF)
private noncomputable def tkD {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d c : Subgroup G} (hF : IEF d c) :
 let _ := fof d; let _ := fof c
 TkC hF →ₗ[ℂ] TensorProduct ℂ (TkC hF) (TkC hF) :=
 let _:=fof d;let _:=fof c
 (tkB hF).constr ℂ fun p=>∑ s : c,tml ℂ (tkE hF (p.1,s)) (tkE hF (q60 hF p.1 s,s⁻¹ * p.2))
private noncomputable def tkCu {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) : TkC hF →ₗ[ℂ] ℂ :=
 let _:=fof c;let _:=fof d
 (tkB hF).constr ℂ fun p=>if p.2=1 then 1 else 0
private noncomputable def tkH {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d c : Subgroup G} (hF : IEF d c) : TkC hF →ₗ[ℂ] ℂ :=
 let _:=fof d;let _:=fof c
 (tkB hF).constr ℂ fun p=>if p.1=1 then (Fintype.card c : ℂ)⁻¹ else 0
private theorem q79 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d c : Subgroup G} (hF : IEF d c) (u : d) (t : c) :
 let _ := fof c
 tkD hF (tkE hF (u,t)) =
  ∑ s : c,tml ℂ (tkE hF (u,s)) (tkE hF (q60 hF u s,s⁻¹ * t)) := by
 let _:=fof d;let _:=fof c
 dsimp only [tkD];rw [← q77 hF];exact (tkB hF).constr_basis ℂ _ (u,t)
private theorem q80 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) (u : c) (t : d) :
 tkCu hF (tkE hF (u, t)) = if t = 1 then 1 else 0 := by
 let _:=fof c;let _:=fof d
 dsimp only [tkCu];rw [← q77 hF];exact (tkB hF).constr_basis ℂ _ (u,t)
private theorem q81 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d c : Subgroup G} (hF : IEF d c) (u : d) (t : c) :
 let _ := fof c
 tkH hF (tkE hF (u,t)) = if u=1 then (Fintype.card c : ℂ)⁻¹ else 0 := by
 let _:=fof d;let _:=fof c
 dsimp only [tkH];rw [← q77 hF];exact (tkB hF).constr_basis ℂ _ (u,t)
private noncomputable def tAl {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {j c : Subgroup G} (hF : IEF j c) : KAl :=
 let _:=fof j;let _:=fof c;let B:=tkB hF
 let comul : TkC hF →ₗ[ℂ] TensorProduct ℂ (TkC hF) (TkC hF) :=
  B.constr ℂ fun p : j × c =>
   ∑ s : c,tml ℂ (tkE hF (p.1,s))
    (tkE hF (q60 hF p.1 s,s⁻¹ * p.2))
 let counit : TkC hF →ₗ[ℂ] ℂ := B.constr ℂ fun p : j × c=>if p.2=1 then 1 else 0
 let antipode : TkC hF →ₗ[ℂ] TkC hF :=
  B.constr ℂ fun p : j × c=>tkE hF ((q60 hF p.1 p.2)⁻¹,(q59 hF p.1 p.2)⁻¹)
 let haar : TkC hF →ₗ[ℂ] ℂ :=
  B.constr ℂ fun p : j × c=>if p.1=1 then (Fintype.card c : ℂ)⁻¹ else 0
 have k:=q79 hF;have d:=q80 hF
 have n : ∀ u t,antipode (tkE hF (u,t)) =
  tkE hF ((q60 hF u t)⁻¹,(q59 hF u t)⁻¹) := fun u t => by
  rw [← q77 hF];exact B.constr_basis ℂ _ (u,t)
 have z:=q81 hF
 have o : (1 : TkC hF)=∑ t : c,tkE hF (1,t) := by
  rw [q74 hF 1,fsp];rw [Finset.sum_eq_single (1 : j)]
  · refine fsc rfl fun t _ => ?_
    change (if (1 : j)=1 then (1 : ℂ) else 0) • tkE hF (1,t)=_;simp
  · intro u _ hu;refine fsz fun t _ => ?_
    change (if u=1 then (1 : ℂ) else 0) • tkE hF (u,t)=0;simp [hu]
  · intro h;exact absurd (fmu _) h
 have g : ∀ x : TkC hF,
  tkH hF x=(Fintype.card c : ℂ)⁻¹ * ∑ t : c,x.coeff (1,t) := fun x => by
  conv_lhs=>rw [q74 hF x]
  rw [map_sum,fsp,Finset.sum_eq_single (1 : j)]
  · simp only [map_smul,z,sem];rw [fms];exact fsc rfl fun _ _=>mcm _ _
  · intro u _ hu; refine fsz fun t _ => by simp [z, hu]
  · intro h;exact absurd (fmu _) h
 { Carrier:=TkC hF,instRing:=tkRing hF,instAlgebra:=tkAlgebra hF
   instStarRing:=tkStarRing hF
   instStarModule:=q72 hF
   instFiniteDimensional:=q78 hF
   comul:=tkD hF
   counit:=tkCu hF
   antipode:=antipode
   haar:=tkH hF
   comul_assoc := fun a => by
     rw [q74 hF a];simp only [map_sum,map_smul]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩;congr 1
     simp only [ k,map_sum,tmt,LinearMap.id_apply,tts,tsm,TensorProduct.assoc_tmul]
     rw [fcm];refine fsc rfl fun K _ => ?_
     rw [← esc (emu K)];refine fsc rfl fun r _ => ?_
     dsimp only [Equiv.coe_mulLeft];rw [icl,(q65 hF u K r).2,mir,mac]
   counit_comul_left := fun a => by
     rw [q74 hF a];simp only [map_sum,map_smul]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩;congr 1
     simp only [ k,map_sum,tmt,LinearMap.id_apply,TensorProduct.lid_tmul,d]
     rw [Finset.sum_eq_single (1 : c)]
     · simp [(q63 hF u).2]
     · intro s _ hs;simp [hs]
     · intro h;exact absurd (fmu _) h
   counit_comul_right := fun a => by
     rw [q74 hF a];simp only [map_sum,map_smul]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩;congr 1
     simp only [ k,map_sum,tmt,LinearMap.id_apply,TensorProduct.rid_tmul,d]
     rw [Finset.sum_eq_single t]
     · simp
     · intro s _ hs
       have : s⁻¹ * t ≠ 1 := fun h=>hs (inv_mul_eq_one.mp h)
       simp [this]
     · intro h;exact absurd (fmu _) h
   comul_one := by
     change tkD hF 1=tml ℂ (1 : TkC hF) (1 : TkC hF)
     rw [o,map_sum];simp_rw [k,(q62 hF _).2]
     rw [fcm];change ∑ s,∑ r,(tkE hF (1,s)) ⊗ₜ[ℂ] (tkE hF (1,s⁻¹ * r)) =
       (∑ t,tkE hF (1,t)) ⊗ₜ[ℂ] (∑ t,tkE hF (1,t))
     rw [tsm];refine fsc rfl fun s _ => ?_
     rw [tts, ← esc (emu s)]
     exact fsc rfl fun r _ => by dsimp; rw [icl]
   comul_mul := fun a b => by
     rw [q74 hF a,q74 hF b]
     simp only [fsm,fms,mul_smul_comm,smul_mul_assoc,map_sum,map_smul]
     refine fsc rfl fun E _ => ?_;congr 1
     refine fsc rfl fun F _ => ?_
     rcases E with ⟨v,w⟩;rcases F with ⟨u,t⟩;congr 1
     simp only [q75 hF,k,fsm,fms,Algebra.TensorProduct.tmul_mul_tmul]
     have hαeq : ∀ q : c,
         q59 hF (q60 hF v q) (q⁻¹ * w)=(q59 hF v q)⁻¹ * q59 hF v w := fun q => by
       have hm:=(q65 hF v q (q⁻¹ * w)).1;rw [mcl] at hm
       exact eq_inv_mul_of_mul_eq hm.symm
     conv_rhs =>
       arg 2;ext q
       rw [Finset.sum_eq_single (q59 hF v q)
         (fun s _ hs => by rw [if_neg hs, TensorProduct.zero_tmul])
         (absurd (fmu _))]
     simp only [hαeq]
     have l : ∀ q : c,
         ((q59 hF v q)⁻¹ * t=(q59 hF v q)⁻¹ * q59 hF v w) ↔ t=q59 hF v w :=
       fun q=>mul_left_cancel_iff
     simp_rw [l];by_cases ht : t=q59 hF v w
     · simp only [ht,if_true,k]
       exact fsc rfl fun q _ => by rw [(q64 hF u v q).2]
     · simp [ht]
   comul_star := fun φ ψ a => by
     rw [q74 hF a];simp only [ssm,sts,map_sum,map_smul,sem,smu]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩
     rw [mcm _ (star (a.coeff (u,t)))];refine cga (star (a.coeff (u,t)) * ·) ?_
     simp only [q76 hF,k,map_sum,tmt,TensorProduct.lid_tmul,
       sem,starLinearDual,LinearMap.coe_mk,AddHom.coe_mk,ssm,smu]
     have C : ∑ i : c, φ (tkE hF (u⁻¹,q59 hF u i)) *
         ψ (tkE hF ((q60 hF u⁻¹ (q59 hF u i)),(q59 hF u i)⁻¹ * q59 hF u t)) =
         ∑ i : c,star (star (φ (tkE hF (u⁻¹,i)))) *
           star (star (ψ (tkE hF (q60 hF u⁻¹ i,i⁻¹ * q59 hF u t)))) := by
       let eα : c ≃ c :=
         { toFun:=q59 hF u,invFun:=q59 hF u⁻¹,left_inv := fun s=>(q67 hF u s).1
           right_inv := fun r => by simpa using (q67 hF u⁻¹ r).1 }
       simp_rw [ssr]
       exact esc eα fun x => φ (tkE hF (u⁻¹,x)) * ψ (tkE hF (q60 hF u⁻¹ x,x⁻¹ * q59 hF u t))
     simp_rw [ssr] at C ⊢;refine C.symm.trans (fsc rfl fun s _ => ?_);symm
     have hβ : q60 hF u⁻¹ (q59 hF u s)=(q60 hF u s)⁻¹ := (q67 hF u s).2
     have hα : q59 hF (q60 hF u s) (s⁻¹ * t)=(q59 hF u s)⁻¹ * q59 hF u t := by
       have hm:=(q65 hF u s (s⁻¹ * t)).1;rw [mcl] at hm
       exact eq_inv_mul_of_mul_eq hm.symm
     rw [hβ,hα,mcm]
   counit_one := by
     rw [o,map_sum,Finset.sum_eq_single (1 : c)]
     · simp [d]
     · intro t _ ht;simp [d,ht]
     · intro h;exact absurd (fmu _) h
   counit_mul := fun a b => by
     rw [q74 hF a,q74 hF b]
     simp only [fsm,fms,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,sem]
     refine fsc rfl fun E _=>fsc rfl fun F _ => ?_
     rcases E with ⟨y,A⟩;rcases F with ⟨L,D⟩
     have R : tkCu hF (tkE hF (L,D) * tkE hF (y,A)) =
         tkCu hF (tkE hF (L,D)) * tkCu hF (tkE hF (y,A)) := by
       rw [q75 hF,d,d];by_cases H : A=1 <;> by_cases J : D=1
       · subst H J;simp [(q63 hF y).1,d]
       · subst H;simp [(q63 hF y).1,J]
       · subst J
         have O : (1 : c) ≠ q59 hF y A := fun h=>H ((q70 hF y A).mp h.symm)
         simp [H,O]
       · by_cases ha : D=q59 hF y A <;> simp [ha,d,H,J]
     rw [R];ring
   counit_star := fun a => by
     rw [q74 hF a];simp only [ssm,sts,map_sum,map_smul,sem]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩
     rw [q76 hF,d,d];by_cases ht : t=1
     · subst ht;rw [(q63 hF u).1];simp
     · have O : q59 hF u t ≠ 1:=mt (q70 hF u t).mp ht;simp [ht,O]
   antipode_left := fun a => by
     rw [q74 hF a];simp only [map_sum,map_smul,Finset.sum_smul,smul_assoc]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩;congr 1
     simp only [k,map_sum,tmt,LinearMap.id_apply,n,
       LinearMap.mul'_apply,q75 hF,d]
     have l : ∀ s : c,
         ((q59 hF u s)⁻¹ = q59 hF (q60 hF u s) (s⁻¹ * t)) ↔ t=1 := fun s => by
       have hm:=(q65 hF u s (s⁻¹ * t)).1;rw [mcl] at hm;constructor
       · intro he;rw [← he,mic] at hm;exact (q70 hF u t).mp hm
       · rintro rfl;rw [(q63 hF u).1] at hm;exact inv_eq_of_mul_eq_one_right hm.symm
     by_cases ht : t=1
     · subst ht;rw [if_pos rfl,osm,o]
       have : ∀ s : c,
           (if (q59 hF u s)⁻¹ = q59 hF (q60 hF u s) (s⁻¹ * 1) then
             tkE hF ((q60 hF u s)⁻¹ * q60 hF u s,s⁻¹ * 1) else 0) =
           tkE hF (1,s⁻¹) := fun s => by
         rw [if_pos ((l s).mpr rfl),imc,muo]
       simp_rw [this];exact esc (Equiv.inv c) (fun r=>tkE hF (1,r))
     · simp only [if_neg ht,zsm];exact fsz fun s _=>if_neg (mt (l s).mp ht)
   antipode_right := fun a => by
     rw [q74 hF a];simp only [map_sum,map_smul,Finset.sum_smul,smul_assoc]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩;congr 1
     simp only [k,map_sum,tmt,LinearMap.id_apply,n,
       LinearMap.mul'_apply,q75 hF,d]
     have l : ∀ s : c,
         (s=q59 hF (q60 hF (q60 hF u s) (s⁻¹ * t))⁻¹
           (q59 hF (q60 hF u s) (s⁻¹ * t))⁻¹) ↔ t=1 := fun s => by
       rw [(q66 hF (q60 hF u s) (s⁻¹ * t)).1,mir,ivv]
       exact ⟨fun h => inv_eq_one.mp (mrc (b := s) (by rw [omu]; exact h.symm)),
              fun h => by rw [h, ivo, omu]⟩
     by_cases ht : t=1
     · subst ht;rw [if_pos rfl,osm,o]
       let eα : c ≃ c :=
         ⟨q59 hF u,q59 hF u⁻¹,fun s=>(q67 hF u s).1,
           fun r => by simpa using (q67 hF u⁻¹ r).1⟩
       conv_rhs=>rw [← esc eα (fun r=>tkE hF (1,r))]
       refine fsc rfl fun s _ => ?_
       have hβ : q60 hF (q60 hF u s) (s⁻¹ * 1)=u := by
         have hm:=(q65 hF u s s⁻¹).2
         rw [mic,(q63 hF u).2] at hm;simpa only [muo] using hm.symm
       have ha : (q59 hF (q60 hF u s) (s⁻¹ * 1))⁻¹ = q59 hF u s := by
         have hm:=(q65 hF u s s⁻¹).1;rw [mic,(q63 hF u).1] at hm
         simpa only [muo] using (eq_inv_of_mul_eq_one_left hm.symm).symm
       rw [if_pos ((l s).mpr rfl),hβ,mic,ha];rfl
     · simp only [if_neg ht,zsm];exact fsz fun s _=>if_neg (mt (l s).mp ht)
   antipode_antipode := fun a => by
     rw [q74 hF a];simp only [map_sum,map_smul]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩;congr 1
     simp only [ n,(q66 hF u t).1,(q66 hF u t).2,ivv]
   antipode_star := fun a => by
     rw [q74 hF a];simp only [ssm,sts,map_sum,map_smul]
     refine fsc rfl fun ⟨u,t⟩ _ => ?_
     congr 1
     rw [q76 hF,n,n,q76 hF,(q67 hF u t).1,(q67 hF u t).2,ivv,(q66 hF u t).1]
   haar_one := by
     have hc : (Fintype.card c : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne';rw [o,map_sum];
       simp [z]
   haar_mul_comm := fun a b => by
     rw [g,g];congr 1
     change ∑ t : c,∑ u : j,a.coeff (1 * u⁻¹,q59 hF u t) * b.coeff (u,t) =
       ∑ s : c,∑ v : j,b.coeff (1 * v⁻¹,q59 hF v s) * a.coeff (v,s)
     simp_rw [omu];rw [fcm]
     conv_rhs=>rw [fcm]
     rw [← esc (Equiv.inv j)];refine fsc rfl fun v _ => ?_
     simp only [Equiv.inv_apply,ivv]
     let eα : c ≃ c :=
       { toFun:=q59 hF v,invFun:=q59 hF v⁻¹,left_inv := fun s=>(q67 hF v s).1
         right_inv := fun t => by simpa using (q67 hF v⁻¹ t).1 }
     rw [← esc eα];refine fsc rfl fun s _ => ?_
     dsimp [eα];rw [(q67 hF v s).1,mcm]
   haar_star_self_im := fun a => by
     rw [g]
     have I : ∑ t : c,(star a * a).coeff (1,t) =
         ((∑ p : j × c,Complex.normSq (a.coeff p) : ℝ) : ℂ) := by
       rw [fsp,fcm,Complex.ofReal_sum]
       refine fsc rfl fun t _ => ?_
       rw [Complex.ofReal_sum];refine fsc rfl fun u _ => ?_
       change star (a.coeff ((1 * u⁻¹)⁻¹,q59 hF (1 * u⁻¹) (q59 hF u t))) * a.coeff (u,t)=_
       rw [omu,ivv,(q67 hF u t).1,mcm,csd,Complex.mul_conj]
     rw [I, ← crn, ← Complex.ofReal_inv, ← com,cim]
   haar_star_self_nonneg := fun a => by
     rw [g]
     have I : ∑ t : c,(star a * a).coeff (1,t) =
         ((∑ p : j × c,Complex.normSq (a.coeff p) : ℝ) : ℂ) := by
       rw [fsp,fcm,Complex.ofReal_sum]
       refine fsc rfl fun t _ => ?_
       rw [Complex.ofReal_sum];refine fsc rfl fun u _ => ?_
       change star (a.coeff ((1 * u⁻¹)⁻¹,q59 hF (1 * u⁻¹) (q59 hF u t))) * a.coeff (u,t)=_
       rw [omu,ivv,(q67 hF u t).1,mcm,csd,Complex.mul_conj]
     rw [I, ← crn, ← Complex.ofReal_inv, ← com,cre]
     exact mul_nonneg (inv_nonneg.mpr (ncn _))
       (Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _)
   haar_star_self_eq_zero := fun a h0 => by
     rw [g] at h0
     have I : ∑ t : c,(star a * a).coeff (1,t) =
         ((∑ p : j × c,Complex.normSq (a.coeff p) : ℝ) : ℂ) := by
       rw [fsp,fcm,Complex.ofReal_sum]
       refine fsc rfl fun t _ => ?_
       rw [Complex.ofReal_sum];refine fsc rfl fun u _ => ?_
       change star (a.coeff ((1 * u⁻¹)⁻¹,q59 hF (1 * u⁻¹) (q59 hF u t))) * a.coeff (u,t)=_
       rw [omu,ivv,(q67 hF u t).1,mcm,csd,Complex.mul_conj]
     rw [I, ← crn, ← Complex.ofReal_inv, ← com,cre] at h0
     have hc : ((Fintype.card c : ℝ)⁻¹) ≠ 0:=inv_ne_zero (Nat.cast_ne_zero.mpr fcp.ne')
     have P:=(mul_eq_zero.mp h0).resolve_left hc
     have Q:=(Finset.sum_eq_zero_iff_of_nonneg fun _ _=>Complex.normSq_nonneg _).mp P
     exact q71 fun p=>Complex.normSq_eq_zero.mp (Q p (fmu p))
   haar_antipode := fun a => by
     rw [q74 hF a];simp only [map_sum,map_smul]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩;congr 1
     simp only [n,z,inv_eq_one,q69 hF]
   haar_comul_left := fun a => by
     rw [q74 hF a];simp only [map_sum,map_smul,Finset.sum_smul,smul_assoc]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩;congr 1
     simp only [ k,map_sum,tmt,LinearMap.id_apply,TensorProduct.lid_tmul,z]
     by_cases hu : u=1
     · subst hu;simp only [(q62 hF _).2, ← Finset.smul_sum];rw [o];congr 1
       exact esc ((Equiv.inv c).trans (emr t))
         (fun r=>tkE hF (1,r))
     · simp [hu]
   haar_comul_right := fun a => by
     rw [q74 hF a];simp only [map_sum,map_smul,Finset.sum_smul,smul_assoc]
     refine fsc rfl fun p _ => ?_;rcases p with ⟨u,t⟩;congr 1
     simp only [ k,map_sum,tmt,LinearMap.id_apply,TensorProduct.rid_tmul,z,q69 hF]
     by_cases hu : u=1
     · subst hu;simp only [← Finset.smul_sum];rw [o]
     · simp [hu] }
private theorem q82 {G : Type} [Group G] [Fintype G]
 {c d : Subgroup G} (hF : IEF c d) :
 let _ := fof c; let _ := fof d
 Fintype.card c * Fintype.card d=Fintype.card G := by
 let _:=fof c;let _:=fof d
 change Fintype.card c * Fintype.card d=Fintype.card G;rw [← Fintype.card_prod c d]
 refine fcv
  (Equiv.ofBijective (fun p : c × d=>p.1.1 * p.2.1) ⟨?_, ?_⟩)
 · rintro ⟨e,i⟩ ⟨j,k⟩ h
   have l : j.1⁻¹ * e.1 ∈ c ⊓ d :=
    ⟨c.mul_mem (c.inv_mem j.2) e.2,by
     have : j.1⁻¹ * e.1=k.1 * i.1⁻¹ := by
      apply mrc (b:=i.1)
      change e.1 * i.1=j.1 * k.1 at h
      rw [icr,mac,h,icl]
     rw [this];exact d.mul_mem k.2 (d.inv_mem i.2)⟩
   rw [hF.1,smb] at l;have hu : e.1=j.1:=(inv_mul_eq_one.mp l).symm
   have hs : i.1=k.1 :=
    mlc (by change e.1 * i.1 = j.1 * k.1 at h; rwa [hu] at h)
   exact pex (sxt hu) (sxt hs)
 · intro g;obtain ⟨u,hu,s,hs,rfl⟩:=hF.2 g;exact ⟨(⟨u,hu⟩,⟨s,hs⟩),rfl⟩
private theorem tDm {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) :
 let _ := fof c; let _ := fof d
 (tAl hF).dim=Fintype.card c * Fintype.card d ∧
  (tAl hF).dim=Fintype.card G := by
 let _:=fof c;let _:=fof d
 have h1 : (tAl hF).dim=Fintype.card c * Fintype.card d := by
  dsimp only [KacAlgebra.dim,tAl]
  rw [mfe (tkB hF),Fintype.card_prod]
 exact ⟨h1,h1.trans (q82 hF)⟩
private theorem tFl {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {n d H K : Subgroup G} (hF : IEF n d) (hH : H ≤ n) (hK : K ≤ d) :
 let _ := fof n; let _ := fof d; let _ := fof H; let _ := fof K; let A := tAl hF
 ∃ (I J : LCS A) (pI pJ : A.Carrier),
  I.IsContainedIn J ∧
  I.dim=Fintype.card d / Fintype.card K ∧
  1 ≤ I.dim ∧
  J.dim=Fintype.card H * Fintype.card d ∧
  J.dim=(Fintype.card H * Fintype.card K) * I.dim ∧
  I.IsHaarProjection pI ∧
  J.IsHaarProjection pJ ∧
  A.haar pI=(I.dim : ℂ)⁻¹ ∧
  A.haar pJ=(J.dim : ℂ)⁻¹ ∧
  A.haar pI / A.haar pJ=((Fintype.card H * Fintype.card K : ℕ) : ℂ) ∧
  ((∃ s ∈ d,∃ k ∈ K,s * k * s⁻¹ ∉ K) → ¬ I.IsSubbialgebra ∧ ¬ I.IsHopfStarSubalgebra) ∧
  ((∃ h ∈ H,∃ s ∈ d,∀ t ∈ d,∀ h' ∈ H,h * s ≠ t * h') →
   ¬ J.IsSubbialgebra ∧ ¬ J.IsHopfStarSubalgebra) := by
 let _:=fof n;let _:=fof d;let _:=fof H;let _:=fof K
 let e : Subgroup d:=K.comap d.subtype;let l : Subgroup n:=H.comap n.subtype
 let _:=fof e;let _:=fof l;let _ : DecidablePred (· ∈ e):=Classical.decPred _
 let _ : DecidablePred (· ∈ l):=Classical.decPred _
 have ac : Fintype.card e=Fintype.card K :=
  fcv
   { toFun := fun x=>⟨x.1.1,x.2⟩,invFun := fun x=>⟨⟨x.1,hK x.2⟩,x.2⟩
     left_inv := fun _=>rfl
     right_inv := fun _=>rfl }
 have a0 : Fintype.card l=Fintype.card H :=
  fcv
   { toFun := fun x=>⟨x.1.1,x.2⟩,invFun := fun x=>⟨⟨x.1,hH x.2⟩,x.2⟩
     left_inv := fun _=>rfl
     right_inv := fun _=>rfl }
 let A:=tAl hF;let eA : n × d → A.Carrier:=tkE hF
 have P : ∀ ad ae a3 a4,eA (ad,ae) * eA (a3,a4) =
  if ae=q59 hF a3 a4 then eA (ad * a3,a4) else 0 :=
  fun ad ae a3 a4=>q75 hF ad a3 ae a4
 have W : ∀ u t,star (eA (u,t))=eA (u⁻¹,q59 hF u t):=q76 hF
 have Q : ∀ a : A.Carrier,a=∑ p : n × d,a.coeff p • eA p:=q74 hF
 have B : ∀ {ι : Type} (s : Finset ι) (f : ι → A.Carrier) (p : n × d),
  (∑ i ∈ s,f i).coeff p=∑ i ∈ s,(f i).coeff p := fun s f p=>q73 hF s f p
 let a5 : Submodule ℂ (A.Carrier) :=
  { carrier := { a : A.Carrier |
      (∀ u : n,u ≠ 1 → ∀ t : d,a.coeff (u,t)=0) ∧
      (∀ t : d,∀ k : e,a.coeff (1,t * k.1)=a.coeff (1,t)) }
    zero_mem':=⟨fun _ _ _=>rfl,fun _ _=>rfl⟩
    add_mem' := fun ha hb =>
      ⟨fun u hu t => by change _ + _ = 0; rw [ha.1 u hu t, hb.1 u hu t, azr],
       fun t k => by change _ + _ = _ + _; rw [ha.2 t k, hb.2 t k]⟩
    smul_mem' := fun c a ha =>
      ⟨fun u hu t => by change c * _ = 0; rw [ha.1 u hu t, muz],
       fun t k => by change c * _ = c * _; rw [ha.2 t k]⟩ }
 let _ : Fintype (d ⧸ e):=fof (d ⧸ e);let _ : DecidableEq (d ⧸ e):=cdq _
 let eI : (d ⧸ e) → A.Carrier := fun q=>∑ t : d,if (t : d ⧸ e)=q then eA (1,t) else 0
 have D : ∀ (q : d ⧸ e) (u : n) (t : d),
  (eI q).coeff (u,t) = if u=1 ∧ (t : d ⧸ e)=q then 1 else 0 := fun q u t => by
  have : (eI q).coeff (u,t) =
   ∑ r : d,(if (r : d ⧸ e)=q then (if (u,t)=(1,r) then (1 : ℂ) else 0) else 0) := by
   change (∑ r : d,_ : A.Carrier).coeff (u,t)=_
   let _ : DecidableEq d:=cdq _;rw [B]
   refine fsc rfl fun r _ => ?_
   by_cases h1 : (r : d ⧸ e)=q
   · rw [if_pos h1,if_pos h1];rfl
   · rw [if_neg h1,if_neg h1];rfl
  rw [this,Finset.sum_eq_single t]
  · by_cases hu : u=1 <;> by_cases hq : (t : d ⧸ e)=q <;> simp [hu,hq]
  · intro r _ hr;split_ifs with h1 h2
    · exact absurd (Prod.mk.inj h2).2.symm hr
    · rfl
    · rfl
  · intro h;exact absurd (fmu _) h
 have af : ∀ q : d ⧸ e,eI q ∈ a5 := fun q =>
  ⟨fun u hu t => by rw [D]; simp [hu],
   fun t k => by
    simp only [D]
    have hq : ((t * k.1 : d) : d ⧸ e)=(t : d ⧸ e) :=
     QuotientGroup.eq.mpr (by simp [mac, k.2])
    rw [hq]⟩
 have az : ∀ a : A.Carrier,a ∈ a5 →
  a=∑ q : d ⧸ e,a.coeff (1,q.out) • eI q := fun a ha => by
  refine q71 fun ⟨u,t⟩ => ?_
  rw [B];by_cases hu : u=1
  · subst hu;rw [Finset.sum_eq_single (t : d ⧸ e)]
    · change _=a.coeff (1,(t : d ⧸ e).out) * (eI (t : d ⧸ e)).coeff (1,t)
      rw [D,if_pos ⟨rfl,rfl⟩,muo]
      have hk : ((t : d ⧸ e).out)⁻¹ * t ∈ e :=
       QuotientGroup.eq.mp (QuotientGroup.out_eq' (t : d ⧸ e))
      have:=ha.2 (t : d ⧸ e).out ⟨_,hk⟩;rwa [mcl] at this
    · intro q _ hq;change a.coeff (1,q.out) * (eI q).coeff (1,t)=0
      rw [D,if_neg (fun h=>hq h.2.symm),muz]
    · intro h;exact absurd (fmu _) h
  · rw [ha.1 u hu t,fsz];intro q _;change a.coeff (1,q.out) * (eI q).coeff (u,t)=0
    rw [D,if_neg (fun h=>hu h.1),muz]
 have al : ∀ u t,A.comul (eA (u,t)) =
  ∑ s : d,tml ℂ (eA (u,s))
   (eA (q60 hF u s,s⁻¹ * t)):=q79 hF
 have L : ∀ u t,A.counit (eA (u,t)) = if t=1 then 1 else 0:=q80 hF
 have am : ∀ u t,A.haar (eA (u,t)) = if u=1 then (Fintype.card d : ℂ)⁻¹ else 0:=q81 hF
 have O : ∀ {x y : A.Carrier},x ∈ a5 → y ∈ a5 →
  ∀ u t,(x * y).coeff (u,t) = if u=1 then x.coeff (1,t) * y.coeff (1,t) else 0 := by
  intro x y hx hy u t;change ∑ v : n,x.coeff (u * v⁻¹,q59 hF v t) * y.coeff (v,t)=_
  rw [Finset.sum_eq_single (1 : n)]
  · rw [ivo,muo,(q62 hF t).1];by_cases hu : u=1
    · subst hu;rw [if_pos rfl]
    · rw [if_neg hu,hx.1 u hu t,zmu]
  · intro v _ hv;rw [hy.1 v hv t,muz]
  · intro h;exact absurd (fmu _) h
 have R : ∀ q : d ⧸ e,A.comul (eI q) =
  ∑ s : d,tml ℂ (eA (1,s))
   (eI (Quotient.map' (fun t : d=>s⁻¹ * t)
    (fun a b a6 => by
     rw [QuotientGroup.leftRel_apply] at a6 ⊢
     simpa [mac] using a6) q)) := fun q => by
  dsimp only [eI];rw [map_sum]
  have aa : ∀ t : d,
   A.comul (if (t : d ⧸ e)=q then eA (1,t) else 0) =
   ∑ s : d,tml ℂ (eA (1,s))
    (if (t : d ⧸ e)=q then eA (1,s⁻¹ * t) else 0) := fun t => by
   split_ifs
   · simp_rw [al,(q62 hF _).2]
   · simp
  simp_rw [aa];rw [fcm];refine fsc rfl fun s _ => ?_
  rw [← tts];congr 1
  rw [← esc (emu s)];refine fsc rfl fun r _ => ?_
  dsimp only [Equiv.coe_mulLeft];rw [icl]
  have a7 : (((s * r : d) : d ⧸ e)=q) ↔
   ((r : d ⧸ e)=Quotient.map' (fun t : d=>s⁻¹ * t)
    (fun a b a6 => by
     rw [QuotientGroup.leftRel_apply] at a6 ⊢;simpa [mac] using a6) q) := by
   refine Quotient.inductionOn' q fun aA => ?_
   simp only [Quotient.map'_mk'']
   change QuotientGroup.mk (s * r)=QuotientGroup.mk aA ↔
    QuotientGroup.mk r=QuotientGroup.mk (s⁻¹ * aA)
   simp only [QuotientGroup.eq,mir,mac]
  by_cases h : ((s * r : d) : d ⧸ e)=q
  · simp only [h,a7.mp h,↓reduceIte]
  · simp only [h,mt a7.mpr h,↓reduceIte]
 let I : LCS A :=
  { toSubmodule:=a5,one_mem:=⟨fun u hu _=>if_neg hu,fun _ _=>rfl⟩
    mul_mem := fun {x y} hx hy =>
      ⟨fun u hu t => by rw [O hx hy, if_neg hu],
       fun t k => by simp only [O hx hy, hx.2 t k, hy.2 t k]⟩
    star_mem := fun {x} hx =>
      ⟨fun u hu t => by
         change star (x.coeff (u⁻¹,q59 hF u t))=0
         rw [hx.1 u⁻¹ (inv_ne_one.mpr hu),stz],
       fun t k => by
         change star (x.coeff ((1 : n)⁻¹,q59 hF 1 (t * k.1))) =
           star (x.coeff ((1 : n)⁻¹,q59 hF 1 t))
         simp only [ivo,(q62 hF _).1,hx.2 t k]⟩
    left_coideal := fun {b} hb => by
      rw [az b hb,map_sum];refine ssm' _ fun q _ => ?_
      rw [map_smul];refine ssm2 _ _ ?_
      rw [R q]
      exact ssm' _ fun s _=>⟨tml ℂ (eA (1,s)) ⟨_,af _⟩,rfl⟩ }
 have a1 : I.dim=Fintype.card d / Fintype.card K := by
  let bI : Module.Basis (d ⧸ e) ℂ I.toSubmodule :=
   Module.Basis.mk
    (v := fun q=>⟨eI q,af q⟩)
    (by
     rw [Fintype.linearIndependent_iff];intro g hg q
     have h0 : (∑ q',g q' • eI q').coeff (1,q.out)=0 := by
      have:=cga (fun x : I.toSubmodule=>(x.1).coeff (1,q.out)) hg
      rwa [AddSubmonoidClass.coe_finsetSum] at this
     rw [B,Finset.sum_eq_single q] at h0
     · change g q * (eI q).coeff (1,q.out)=0 at h0
       rw [D,if_pos ⟨rfl,QuotientGroup.out_eq' q⟩,muo] at h0;exact h0
     · intro r _ hr;change g r * (eI r).coeff (1,q.out)=0
       rw [D,if_neg (fun h=>hr (h.2.symm.trans (QuotientGroup.out_eq' q))),muz]
     · intro h;exact absurd (fmu _) h)
    (by
     rintro ⟨a,ha⟩ _
     have aB : (⟨a,ha⟩ : I.toSubmodule) =
      ∑ q : d ⧸ e,a.coeff (1,q.out) • (⟨eI q,af q⟩ : I.toSubmodule) :=
      sxt ((az a ha).trans (by push_cast; rfl))
     rw [aB]
     exact ssm' _ fun q _ =>
      ssm2 _ _ (Submodule.subset_span ⟨q,rfl⟩))
  have an : Fintype.card d=Fintype.card (d ⧸ e) * Fintype.card K := by
   rw [← ac, ← ncf, ← ncf, ← ncf]
   exact Subgroup.card_eq_card_quotient_mul_card_subgroup e
  dsimp only [LeftCoidealStarSubalgebra.dim]
  rw [mfe bI,an,Nat.mul_div_cancel _ fcp]
 have ax : 1 ≤ I.dim := by
  rw [a1]
  have an : Fintype.card K ≤ Fintype.card d := by
   rw [← ac];exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  exact Nat.div_pos an fcp
 let JIdx := { p : n × d // q60 hF p.1 p.2 ∈ l };let _:=fof JIdx
 let ag : Submodule ℂ (A.Carrier) :=
  { carrier := { a : A.Carrier | ∀ u t,q60 hF u t ∉ l → a.coeff (u,t)=0 }
    zero_mem' := fun _ _ _=>rfl
    add_mem' := fun ha hb u t h => by
      change _ + _=0;rw [ha u t h,hb u t h,azr]
    smul_mem' := fun c a ha u t h => by
      change c * _=0;rw [ha u t h,muz] }
 have o : ∀ u t,q60 hF u t ∈ l → eA (u,t) ∈ ag := fun u t h u' t' h' => by
  change (if (u',t')=(u,t) then (1 : ℂ) else 0)=0
  exact if_neg fun he => h' (by rcases Prod.mk.inj he with ⟨rfl, rfl⟩; exact h)
 have X : ∀ a : A.Carrier,a ∈ ag →
  a=∑ p : JIdx,a.coeff p.1 • eA p.1 := fun a ha => by
  conv_lhs=>rw [Q a]
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : n × d=>q60 hF p.1 p.2 ∈ l)
   (fun p => by simp) (fun p => a.coeff p • eA p)]
  symm;refine Finset.sum_subset (Finset.subset_univ _) fun ⟨u,t⟩ _ S => ?_
  simp only [fmf,fmu,true_and] at S;rw [ha u t S,zsm]
 let J : LCS A :=
  { toSubmodule:=ag
    one_mem := fun u t h => by
      change (if u=1 then (1 : ℂ) else 0)=0
      exact if_neg fun hu : u = 1 => h (by rw [hu, (q62 hF t).2]; exact l.one_mem)
    mul_mem := fun {x y} hx hy => by
      rw [X x hx,X y hy];simp only [fsm,fms,smul_mul_assoc,mul_smul_comm]
      refine ssm' _ fun aI _ =>
        ssm2 _ _ (ssm' _ fun aJ _=>ssm2 _ _ ?_)
      rcases aI with ⟨⟨v,w⟩,hv⟩;rcases aJ with ⟨⟨u,t⟩,hu⟩;rw [P]
      split_ifs with he
      · refine o _ _ ?_
        rw [(q64 hF u v w).2, ← he];exact l.mul_mem hu hv
      · exact ag.zero_mem
    star_mem := fun {x} hx => by
      rw [X x hx,ssm];refine ssm' _ fun ⟨⟨u,t⟩,hu⟩ _ => ?_
      rw [sts,W];refine ssm2 _ _ (o _ _ ?_)
      rw [(q67 hF u t).2];exact l.inv_mem hu
    left_coideal := fun {b} hb => by
      rw [X b hb,map_sum];refine ssm' _ fun p _ => ?_
      rcases p with ⟨⟨u,t⟩,hu⟩;rw [map_smul];refine ssm2 _ _ ?_
      rw [al];refine ssm' _ fun s _ => ?_
      have ao : q60 hF (q60 hF u s) (s⁻¹ * t) ∈ l := by
        have:=(q65 hF u s (s⁻¹ * t)).2;rw [mcl] at this;rwa [← this]
      exact ⟨tml ℂ (eA (u,s)) ⟨_,o _ _ ao⟩,rfl⟩ }
 have aR : I.IsContainedIn J := fun a ha u t h =>
  ha.1 u (fun hu=>h (hu ▸ (q62 hF t).2.symm ▸ l.one_mem)) t
 have aK : Fintype.card JIdx=Fintype.card H * Fintype.card d := by
  rw [← a0, ← Fintype.card_prod]
  symm;refine fcv
   { toFun := fun p : l × d =>
       (⟨(q60 hF p.1.1 p.2⁻¹,p.2),by
         have:=(q65 hF p.1.1 p.2⁻¹ p.2).2;rw [imc,(q63 hF p.1.1).2] at this
         rw [← this];exact p.1.2⟩ : JIdx)
     invFun := fun q : JIdx=>(⟨q60 hF q.1.1 q.1.2,q.2⟩,q.1.2)
     left_inv := fun ⟨h,t⟩ => by
       refine pex (sxt ?_) rfl;dsimp;have:=(q65 hF h.1 t⁻¹ t).2
       rw [imc,(q63 hF h.1).2] at this;exact this.symm
     right_inv := fun ⟨⟨u,t⟩,_⟩ => by
       refine sxt (pex ?_ rfl);dsimp
       have:=(q65 hF u t t⁻¹).2;rw [mic,(q63 hF u).2] at this
       exact this.symm }
 have a2 : J.dim=Fintype.card H * Fintype.card d := by
  let bJ : Module.Basis JIdx ℂ J.toSubmodule :=
   Module.Basis.mk
    (v := fun p=>⟨eA p.1,o p.1.1 p.1.2 p.2⟩)
    (by
     rw [Fintype.linearIndependent_iff];intro g hg p
     have h0:=cga (fun x : J.toSubmodule=>x.1.coeff p.1) hg
     rw [AddSubmonoidClass.coe_finsetSum] at h0;
      rw [B,Finset.sum_eq_single p] at h0
     · change g p * (if p.1=p.1 then (1 : ℂ) else 0)=0 at h0;simpa using h0
     · intro r _ hr;change g r * (if p.1=r.1 then (1 : ℂ) else 0)=0
       rw [if_neg (fun he=>hr (sxt he.symm)),muz]
     · intro h;exact absurd (fmu _) h)
    (by
     rintro ⟨a,ha⟩ _
     have aB : (⟨a,ha⟩ : J.toSubmodule) =
      ∑ p : JIdx,a.coeff p.1 • (⟨eA p.1,o p.1.1 p.1.2 p.2⟩ : J.toSubmodule) :=
      sxt ((X a ha).trans (by push_cast; rfl))
     rw [aB]
     exact ssm' _ fun p _ =>
      ssm2 _ _ (Submodule.subset_span ⟨p,rfl⟩))
  dsimp only [LeftCoidealStarSubalgebra.dim];rw [mfe bJ,aK]
 have ap : Fintype.card d=I.dim * Fintype.card K := by
  rw [a1]
  have aL : Fintype.card K ∣ Fintype.card d := by
   rw [← ac, ← ncf, ← ncf]
   exact Subgroup.card_subgroup_dvd_card e
  exact (Nat.div_mul_cancel aL).symm
 have Y : J.dim = (Fintype.card H * Fintype.card K) * I.dim := by rw [a2, ap]; ring
 let pI : A.Carrier:=eI ((1 : d) : d ⧸ e);have C : pI ∈ I.toSubmodule:=af _
 have T : ∀ b : A.Carrier,b ∈ I.toSubmodule →
  A.counit b=b.coeff (1,1) := fun b hb => by
  conv_lhs=>rw [Q b]
  simp only [map_sum,map_smul,L,sem];
   rw [Finset.sum_eq_single ((1 : n),(1 : d))]
  · simp
  · rintro ⟨u,t⟩ _ a8;by_cases ht : t=1
    · subst ht
      have hu : u ≠ 1 := fun hu=>a8 (pex hu rfl)
      rw [hb.1 u hu 1,zmu]
    · simp [ht]
  · intro h;exact absurd (fmu _) h
 have aj : I.IsHaarProjection pI := by
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · refine q71 fun ⟨u,t⟩ => ?_
    rw [O C C];by_cases hu : u=1
    · subst hu;simp only [pI,D]
      split_ifs <;> ring
    · rw [if_neg hu,D,if_neg (fun h=>hu h.1)]
  · refine q71 fun ⟨u,t⟩ => ?_
    change star (pI.coeff (u⁻¹,q59 hF u t))=pI.coeff (u,t);by_cases hu : u=1
    · subst hu;simp only [ivo,(q62 hF t).1,pI,D]
      split_ifs <;> simp
    · simp only [pI,D,if_neg (fun h : u⁻¹ = 1 ∧ _=>hu (inv_eq_one.mp h.1)),
        if_neg (fun h : u=1 ∧ _=>hu h.1),stz]
  · rw [T pI C,D,if_pos ⟨rfl,rfl⟩]
  · intro b hb;rw [T b hb]
    have aq : b * pI=b.coeff (1,1) • pI := by
     refine q71 fun ⟨u,t⟩ => ?_
     rw [O hb C];change _=b.coeff (1,1) * pI.coeff (u,t);by_cases hu : u=1
     · subst hu;simp only [pI,D];by_cases hq : (t : d ⧸ e)=((1 : d) : d ⧸ e)
       · have hk : t ∈ e := by simpa using QuotientGroup.eq.mp hq.symm
         have aM:=hb.2 1 ⟨t,hk⟩;rw [omu] at aM;simp [hq,aM]
       · simp [hq]
     · simp [hu,pI,D]
    have ay : pI * b=b.coeff (1,1) • pI := by
     rw [← aq];refine q71 fun ⟨u,t⟩ => ?_
     rw [O C hb,O hb C]
     split_ifs <;> ring
    exact ⟨aq,ay⟩
 have ah : A.haar pI=(I.dim : ℂ)⁻¹ := by
  dsimp only [pI,eI];rw [map_sum]
  have aa : ∀ t : d,
   A.haar (if (t : d ⧸ e)=((1 : d) : d ⧸ e) then eA (1,t) else 0) =
   if t ∈ e then (Fintype.card d : ℂ)⁻¹ else 0 := fun t => by
   have a7 : ((t : d ⧸ e)=((1 : d) : d ⧸ e)) ↔ t ∈ e := by
    rw [eq_comm,QuotientGroup.eq,ivo,omu]
   by_cases ht : t ∈ e
   · rw [if_pos (a7.mpr ht),if_pos ht,am,if_pos rfl]
   · rw [if_neg (mt a7.mp ht),if_neg ht,map_zero]
  simp_rw [aa, ← Finset.sum_filter,fcs,nsmul_eq_mul]
  have aS : (Finset.filter (· ∈ e) Finset.univ).card=Fintype.card K := by
   rw [← ac];exact (Fintype.card_of_finset' _ fun _ =>
    fmf.trans (and_iff_right (fmu _))).symm
  change ((Finset.filter (· ∈ e) Finset.univ).card : ℂ) * (Fintype.card d : ℂ)⁻¹ = _
  rw [aS,ap,ncm,mul_inv];
   have aT : (Fintype.card K : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
  rw [← mac,mcm (Fintype.card K : ℂ) _,mac,mul_inv_cancel₀ aT,muo]
 let pJ : A.Carrier:=((Fintype.card H : ℂ)⁻¹) • ∑ h : l,eA (h.1,1)
 have aN : (Fintype.card H : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
 have ar : pJ ∈ J.toSubmodule :=
  ssm2 _ _ (ssm' _ fun h _ =>
   o h.1 1 (by rw [(q63 hF h.1).2]; exact h.2))
 have U : ∀ V : l,
  ∑ h : l,eA (V.1 * h.1,1)=∑ h : l,eA (h.1,1) := fun V =>
  esc (emu V) (fun h : l=>eA (h.1,1))
 have a9 : ∀ V : l,
  ∑ h : l,eA (h.1 * V.1,1)=∑ h : l,eA (h.1,1) := fun V =>
  esc (emr V) (fun h : l=>eA (h.1,1))
 have ak : J.IsHaarProjection pJ := by
  refine ⟨ar, ?_, ?_, ?_, ?_⟩
  · dsimp only [pJ];rw [smul_mul_smul_comm,fsm]
    have h1 : ∀ z : l,eA (z.1,1) * (∑ Z : l,eA (Z.1,1)) =
     ∑ h : l,eA (h.1,1) := fun z => by
     rw [fms]
     have hs : ∀ Z : l,eA (z.1,1) * eA (Z.1,1)=eA (z.1 * Z.1,1) := fun Z => by
      rw [P,(q63 hF Z.1).1,if_pos rfl]
     simp_rw [hs];exact U z
    simp_rw [h1,fcs,fcu,a0]
    have : ((Fintype.card H : ℂ)⁻¹ * (Fintype.card H : ℂ)⁻¹) •
     (Fintype.card H • ∑ h : l,eA (h.1,1)) =
     (Fintype.card H : ℂ)⁻¹ • ∑ h : l,eA (h.1,1) := by
     rw [← Nat.cast_smul_eq_nsmul ℂ,sms,mac,inv_mul_cancel₀ aN,muo]
    simpa [sms] using this
  · dsimp only [pJ];rw [sts,ssm,star_inv₀,star_natCast];congr 1
    simp_rw [W,(q63 hF _).1];exact esc (Equiv.inv l) (fun h : l=>eA (h.1,1))
  · dsimp only [pJ];simp [map_sum,L,a0,aN]
  · intro b hb;rw [X b hb]
    simp only [fsm,fms,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,Finset.sum_smul]
    refine ⟨fsc rfl fun p _ => ?_,fsc rfl fun p _ => ?_⟩
    · rcases p with ⟨⟨u,t⟩,hu⟩
      change b.coeff (u,t) • (eA (u,t) * pJ)=(b.coeff (u,t) * A.counit (eA (u,t))) • pJ
      rw [mul_smul];refine cga (b.coeff (u,t) • ·) ?_
      rw [L];dsimp only [pJ];rw [mul_smul_comm,fms]
      simp_rw [P,(q63 hF _).1];by_cases ht : t=1
      · subst ht;rw [(q63 hF u).2] at hu;simp only [if_true,osm]
        exact cga ((Fintype.card H : ℂ)⁻¹ • ·) (U ⟨u,hu⟩)
      · simp [ht]
    · rcases p with ⟨⟨u,t⟩,hu⟩
      change b.coeff (u,t) • (pJ * eA (u,t))=(b.coeff (u,t) * A.counit (eA (u,t))) • pJ
      rw [mul_smul];refine cga (b.coeff (u,t) • ·) ?_
      rw [L];dsimp only [pJ];rw [smul_mul_assoc,fsm]
      simp_rw [P];by_cases ht : t=1
      · subst ht;rw [(q63 hF u).2] at hu;simp only [(q63 hF u).1,if_true,osm]
        exact cga ((Fintype.card H : ℂ)⁻¹ • ·) (a9 ⟨u,hu⟩)
      · have a8 : (1 : d) ≠ q59 hF u t :=
          fun he=>ht ((q70 hF u t).mp he.symm)
        simp [ht,a8]
 have ai : A.haar pJ=(J.dim : ℂ)⁻¹ := by
  dsimp only [pJ];rw [map_smul,map_sum,sem,Finset.sum_eq_single (1 : l)]
  · rw [am,sco,if_pos rfl,a2,ncm,mul_inv]
  · intro h _ hh
    have a8 : h.1 ≠ (1 : n) := fun he=>hh (sxt he)
    simp only [am,a8,↓reduceIte]
  · intro h;exact absurd (fmu _) h
 have ab : A.haar pI / A.haar pJ =
  ((Fintype.card H * Fintype.card K : ℕ) : ℂ) := by
  rw [ah,ai,Y,ncm,inv_div_inv]
  have aO : (I.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel_right₀ _ aO]
 let ev : n × d → (A.Carrier →ₗ[ℂ] ℂ) := fun p =>
  { toFun := fun a=>a.coeff p,map_add' := fun _ _=>rfl,map_smul' := fun _ _=>rfl }
 have as : ∀ p q : n × d,ev p (eA q) = if p=q then 1 else 0 := fun _ _=>rfl
 have aC : (∃ s ∈ d,∃ k ∈ K,s * k * s⁻¹ ∉ K) →
  ¬ I.IsSubbialgebra ∧ ¬ I.IsHopfStarSubalgebra := by
  rintro ⟨s,hs,k,hk,S⟩
  have au : ¬ I.IsSubbialgebra := by
   intro av;obtain ⟨w,hw⟩:=av C;let j : d:=⟨s,hs⟩;let E : d:=⟨k,hK hk⟩
   have aD : E ∈ e:=hk
   let F : TensorProduct ℂ A.Carrier A.Carrier →ₗ[ℂ] ℂ :=
    (TensorProduct.lid ℂ ℂ).toLinearMap.comp
     (TensorProduct.map (ev (1,j * E) - ev (1,j)) (ev (1,j⁻¹)))
   have aw : F (TensorProduct.map I.toSubmodule.subtype I.toSubmodule.subtype w)=0 := by
    refine w.induction_on (map_zero F) (fun x y => ?_) (fun _ _ hx hy => by
     rw [map_add,map_add,hx,hy,azr])
    change (x.1.coeff (1,j * E) - x.1.coeff (1,j)) * y.1.coeff (1,j⁻¹)=0
    rw [x.2.2 j ⟨E,aD⟩,sub_self,zmu]
   rw [hw] at aw
   have aE : F (A.comul pI) = -1 := by
    dsimp only [pI];rw [R,map_sum]
    simp only [F,LinearMap.coe_comp,Function.comp_apply,LinearEquiv.coe_toLinearMap,
     tmt,TensorProduct.lid_tmul,LinearMap.sub_apply,sem]
    have a8 : j ≠ j * E := fun he=>S <| by
     have aU : E=1:=mlc (he.symm.trans (muo j).symm);have : k=1:=cga sbv aU
     rw [this,muo,mic];exact K.one_mem
    have aP : ∀ r : d,
     (ev (1,j * E) (eA (1,r)) - ev (1,j) (eA (1,r))) *
      (ev (1,j⁻¹)) (eI (Quotient.map' (fun t : d=>r⁻¹ * t)
       (fun a b a6 => by
        rw [QuotientGroup.leftRel_apply] at a6 ⊢;simpa [mac] using a6)
       ((1 : d) : d ⧸ e))) =
     if r=j then -1 else 0 := fun r => by
     change (ev (1,j * E) (eA (1,r)) - ev (1,j) (eA (1,r))) *
      (eI _).coeff (1,j⁻¹)=_
     simp only [as,D,pmi,true_and,Quotient.map'_mk'',muo]
     by_cases aF : j * E=r
     · subst aF
       have aV : ((j⁻¹ : d) : d ⧸ e) ≠ (((j * E)⁻¹ : d) : d ⧸ e) := fun hq => by
        have hm : (j⁻¹)⁻¹ * (j * E)⁻¹ ∈ e:=QuotientGroup.eq.mp hq
        rw [ivv,mir, ← mac] at hm;have aQ : s * k⁻¹ * s⁻¹ ∈ K:=hm
        have : (s * k⁻¹ * s⁻¹)⁻¹ ∈ K:=K.inv_mem aQ;simp only [mir,ivv,mac] at this
        exact S (by simpa [mac] using this)
       rw [if_pos rfl,if_neg a8,if_neg aV,if_neg a8.symm];ring
     · by_cases aG : j=r
       · subst aG;rw [if_neg aF,if_pos rfl,if_pos rfl,if_pos rfl];ring
       · rw [if_neg aF,if_neg aG,if_neg (Ne.symm aG)];ring
    simp_rw [aP];simp
   exact neg_ne_zero.mpr one_ne_zero (aE.symm.trans aw)
  exact ⟨au,fun hh=>au hh.1⟩
 have aH : (∃ h ∈ H,∃ s ∈ d,∀ t ∈ d,∀ h' ∈ H,h * s ≠ t * h') →
  ¬ J.IsSubbialgebra ∧ ¬ J.IsHopfStarSubalgebra := by
  rintro ⟨h,hh,s,hs,S⟩
  have au : ¬ J.IsSubbialgebra := by
   intro av;let z : n:=⟨h,hH hh⟩;let j : d:=⟨s,hs⟩
   have ao : eA (z, 1) ∈ J.toSubmodule := o z 1 (by rw [(q63 hF z).2]; exact hh)
   have hβnot : q60 hF z j ∉ l := fun hβ =>
    S (q59 hF z j).1 (q59 hF z j).2 (q60 hF z j).1 hβ
     (q61 hF z j).symm
   obtain ⟨w,hw⟩:=av ao
   let F : TensorProduct ℂ A.Carrier A.Carrier →ₗ[ℂ] ℂ :=
    (TensorProduct.lid ℂ ℂ).toLinearMap.comp
     (TensorProduct.map (ev (z,j)) (ev (q60 hF z j,j⁻¹)))
   have aw : F (TensorProduct.map J.toSubmodule.subtype J.toSubmodule.subtype w)=0 := by
    refine w.induction_on (map_zero F) (fun x y => ?_)
     (fun _ _ hx hy => by rw [map_add, map_add, hx, hy, azr])
    change x.1.coeff (z,j) * y.1.coeff (q60 hF z j,j⁻¹)=0;rw [x.2 z j hβnot,zmu]
   rw [hw] at aw
   have aE : F (A.comul (eA (z,1)))=1 := by
    rw [al,map_sum,Finset.sum_eq_single j]
    · simp [F,as]
    · intro r _ hr
      simp only [F,LinearMap.coe_comp,Function.comp_apply,LinearEquiv.coe_toLinearMap,
       tmt,TensorProduct.lid_tmul,as,sem]
      rw [if_neg (fun he=>hr (Prod.mk.inj he).2.symm),zmu]
    · intro hc;exact absurd (fmu _) hc
   exact one_ne_zero (aE.symm.trans aw)
  exact ⟨au,fun aW=>au aW.1⟩
 exact ⟨I,J,pI,pJ,aR,a1,ax,a2,Y,aj,ak,
  ah,ai,ab,aC,aH⟩
end TakeuchiProofs
section Part4All
private abbrev A5 := alternatingGroup (Fin 5)
private structure RegExt (G : Type) where
 vec : G → ZMod 2
 grp : G
private theorem q83 {G : Type} {x y : RegExt G}
 (hv : x.vec = y.vec) (hg : x.grp = y.grp) : x = y := by
 cases x;cases y;simp only [RegExt.mk.injEq];exact ⟨hv,hg⟩
private abbrev q84 (G : Type) [Fintype G] [DecidableEq G] : Fintype (RegExt G) :=
 Fintype.ofEquiv ((G → ZMod 2) × G)
  { toFun := fun p=>⟨p.1,p.2⟩
    invFun := fun x=>(x.vec,x.grp)
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
private abbrev regExtDecEq (G : Type) [Fintype G] [DecidableEq G] : DecidableEq (RegExt G) :=
 fun x y =>
  let _ : Decidable (x.vec=y.vec ∧ x.grp=y.grp):=inferInstance
  decidable_of_iff (x.vec=y.vec ∧ x.grp=y.grp)
   ⟨fun h => q83 h.1 h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
private abbrev q85 (G : Type) [Group G] : Group (RegExt G) where
 one:=⟨0,1⟩
 mul x y:=⟨fun a=>x.vec a + y.vec (x.grp⁻¹ * a),x.grp * y.grp⟩
 inv x:=⟨fun a => -x.vec (x.grp * a),x.grp⁻¹⟩
 mul_assoc x y z:=q83
  (funext fun a => by
   change (x.vec a + y.vec (x.grp⁻¹ * a)) + z.vec ((x.grp * y.grp)⁻¹ * a) =
    x.vec a + (y.vec (x.grp⁻¹ * a) + z.vec (y.grp⁻¹ * (x.grp⁻¹ * a)))
   rw [add_assoc,mul_inv_rev,mul_assoc])
  (mul_assoc x.grp y.grp z.grp)
 one_mul x:=q83 (funext fun a => by
  change 0 + x.vec ((1 : G)⁻¹ * a)=x.vec a;rw [zero_add,inv_one,one_mul])
  (one_mul x.grp)
 mul_one x := q83 (funext fun a => by change x.vec a + 0 = x.vec a; rw [add_zero])
  (mul_one x.grp)
 inv_mul_cancel x:=q83
  (funext fun a => by
   change -x.vec (x.grp * a) + x.vec (x.grp⁻¹⁻¹ * a)=0;rw [inv_inv,neg_add_cancel])
  (inv_mul_cancel x.grp)
private def q86 (G : Type) [Group G] :
 let _ := q85 G
 G →* RegExt G :=
 let _:=q85 G
 { toFun := fun g=>⟨0,g⟩
   map_one':=rfl
   map_mul' := fun c d => q83 (funext fun _ => by change (0 : ZMod 2) + 0 = 0; simp) rfl }
private theorem q87 (G : Type) [Group G] : Function.Injective (q86 G) :=
 fun _ _ h=>congrArg RegExt.grp h
private theorem ov_of_cd {G : Type} [Group G] [Finite G] {H K : Subgroup G}
 (a6 : AreConjugateDisjoint H K) :
 AdmitsOvergroupExactFactorization H K := by
 let _:=fof G;let _ : DecidableEq G:=Classical.decEq G
 let _ : Group (RegExt G):=q85 G;let _ : Fintype (RegExt G):=q84 G
 let _ : DecidableEq (RegExt G):=regExtDecEq G;let j : G →* RegExt G:=q86 G
 let H' : Subgroup (RegExt G):=H.map j;let K' : Subgroup (RegExt G):=K.map j
 have P : ∀ x : RegExt G,(∀ y : RegExt G,y * x * y⁻¹ ∈ K') → x=1 := by
  intro x hx;obtain ⟨k,hk,A⟩:=hx 1;rw [one_mul,inv_one,mul_one] at A
  let d : RegExt G:=⟨Pi.single (M := fun _ : G=>ZMod 2) 1 1,1⟩
  obtain ⟨a0,_,B⟩:=hx d;rw [← A] at B
  have C:=congrFun (congrArg RegExt.vec B) 1
  have hcomp : (d * j k * d⁻¹).vec 1 =
   (1 : ZMod 2) - Pi.single (M := fun _ : G=>ZMod 2) 1 1 k⁻¹ := by
   have h1 : (d * j k).vec 1 = d.vec 1 := by change d.vec 1 + (0 : ZMod 2) = _; simp
   have h2 : (d * j k).grp = k := by change (1 : G) * k = k; exact one_mul k
   change (d * j k).vec 1 + (d⁻¹).vec ((d * j k).grp⁻¹ * 1)=_
   rw [h1,h2,mul_one];change d.vec 1 + -d.vec (1 * k⁻¹)=_
   rw [one_mul,sub_eq_add_neg];simp [d]
  have Q : (j a0).vec 1=0:=rfl;rw [Q,hcomp] at C
  have R : k=1 := by
   by_contra hne
   have a1 : k⁻¹ ≠ 1:=inv_ne_one.mpr hne;rw [Pi.single_eq_of_ne a1,sub_zero] at C
   exact zero_ne_one C
  rw [← A,R,map_one]
 let Ω := RegExt G ⧸ K';let _:=fof Ω
 let _ : DecidableEq Ω := Classical.decEq Ω
 let φ : RegExt G →* Equiv.Perm Ω := MulAction.toPermHom (RegExt G) Ω
 have hφ_inj : Function.Injective φ := by
  rw [injective_iff_map_eq_one];intro x hx;apply P x;intro y
  obtain ⟨k,hk,A⟩ : y * x * y⁻¹ ∈ K' := by
   have a7 : φ x⁻¹ = 1 := by rw [map_inv, hx, inv_one]
   have S : x⁻¹ • ((y⁻¹ : RegExt G) : Ω)=((y⁻¹ : RegExt G) : Ω) :=
    Equiv.Perm.ext_iff.mp a7 (y⁻¹ : RegExt G)
   change ((x⁻¹ * y⁻¹ : RegExt G) : Ω)=((y⁻¹ : RegExt G) : Ω) at S
   rw [QuotientGroup.eq] at S;simpa [mul_assoc] using S
  exact ⟨k,hk,A⟩
 have U : ∀ (h : H') (ω : Ω),(h : RegExt G) • ω = ω → h=1 := by
  intro ⟨x,hx⟩ ω hfix
  induction ω using Quotient.inductionOn' with
  | h y =>
    change ((x * y : RegExt G) : Ω)=(y : Ω) at hfix;rw [QuotientGroup.eq] at hfix
    rcases hx with ⟨u,V,rfl⟩;rcases hfix with ⟨n,W,a2⟩
    have a3 : n=y.grp⁻¹ * u⁻¹ * y.grp := by
     have h0 : ((j u * y)⁻¹ * y).grp=(j n).grp:=(congrArg RegExt.grp a2).symm
     change (j u * y).grp⁻¹ * y.grp=n at h0;change (u * y.grp)⁻¹ * y.grp=n at h0
     rw [mul_inv_rev] at h0;exact h0.symm
    have D : y.grp * n * y.grp⁻¹ = u⁻¹ := by rw [a3]; group
    have R : n=1:=a6 y.grp n W (D ▸ H.inv_mem V)
    have a8 : u = 1 := inv_eq_one.mp (by rw [← D, R, mul_one, mul_inv_cancel])
    apply sxt
    subst a8;exact map_one j
 let orbitRel : Setoid Ω := MulAction.orbitRel H' Ω;let T:=Quotient orbitRel
 let _:=fof T;let _ : DecidableEq T:=Classical.decEq T
 let l : T → Ω := fun t=>Classical.choose (Quotient.exists_rep t)
 have E : ∀ t : T,Quotient.mk orbitRel (l t)=t :=
  fun t=>Classical.choose_spec (Quotient.exists_rep t)
 have a4 : Function.Bijective (fun p : H' × T=>(p.1 : RegExt G) • l p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g,o⟩ ⟨i,w⟩ heq
    have ht : o=w := by
     rw [← E o, ← E w];apply Quotient.sound;change _ ∈ MulAction.orbit H' _
     exact ⟨g⁻¹ * i,by
      change ((g⁻¹ * i : H') : RegExt G) • l w=l o
      change (g : RegExt G) • l o=(i : RegExt G) • l w at heq
      rw [Subgroup.coe_mul,mul_smul, ← heq,Subgroup.coe_inv,inv_smul_smul]⟩
    subst ht
    have hh : i⁻¹ * g=1:=U (i⁻¹ * g) (l o)
     (by change (g : RegExt G) • l o = (i : RegExt G) • l o at heq
         rw [Subgroup.coe_mul,mul_smul,heq,Subgroup.coe_inv,inv_smul_smul])
    exact Prod.ext (inv_mul_eq_one.mp hh).symm rfl
  · intro ω;let t : T:=Quotient.mk orbitRel ω
    have a5 : ω ∈ MulAction.orbit H' (l t):=Quotient.exact ((E t).symm)
    rcases a5 with ⟨h,hh⟩;exact ⟨(h,t),hh⟩
 let e : H' × T ≃ Ω := Equiv.ofBijective _ a4
 have F : ∀ (a : H') (p : H' × T), φ a (e p)=e (a * p.1,p.2) := fun a p => by
  change (a : RegExt G) • ((p.1 : RegExt G) • l p.2)=((a * p.1 : H') : RegExt G) • l p.2
  rw [Subgroup.coe_mul,mul_smul]
 have X : 0 < Fintype.card T :=
  Fintype.card_pos_iff.mpr ⟨Quotient.mk orbitRel ((1 : RegExt G) : Ω)⟩
 have _ : NeZero (Fintype.card T):=⟨X.ne'⟩
 let eT : T ≃ ZMod (Fintype.card T) := Fintype.equivOfCardEq (by rw [ZMod.card])
 let c : H' × Multiplicative (ZMod (Fintype.card T)) →* Equiv.Perm Ω :=
  { toFun := fun q=>e.symm.trans ((Equiv.mk
        (fun p : H' × T=>(q.1 * p.1,eT.symm (Multiplicative.toAdd q.2 + eT p.2)))
        (fun p : H' × T=>(q.1⁻¹ * p.1,eT.symm (-Multiplicative.toAdd q.2 + eT p.2)))
        (fun p => by simp)
        (fun p => by simp)).trans e)
    map_one' := by ext ω; simp
    map_mul' := fun ab ac => by
      ext ω
      simp [Equiv.Perm.mul_apply,mul_assoc,add_assoc] }
 let I : Subgroup (Equiv.Perm Ω):=c.range;let ω₀ : Ω := ((1 : RegExt G) : Ω)
 let J : Subgroup (Equiv.Perm Ω) :=
  { carrier := {σ : Equiv.Perm Ω | σ ω₀ = ω₀}
    one_mem':=rfl
    mul_mem' := fun {σ₁ σ₂} g i => by change σ₁ (σ₂ ω₀) = ω₀; rw [i, g]
    inv_mem' := fun {σ} h => by
      have h1 : σ.symm (σ ω₀) = σ.symm ω₀:=congrArg σ.symm h
      rw [σ.symm_apply_apply] at h1;exact h1.symm }
 have L : IEF I J := by
  refine ⟨?_, ?_⟩
  · rw [Subgroup.eq_bot_iff_forall];rintro σ ⟨⟨q,rfl⟩,hfix⟩;change c q ω₀ = ω₀ at hfix
    have hp : (q.1 * (e.symm ω₀).1,eT.symm (Multiplicative.toAdd q.2 + eT (e.symm ω₀).2)) =
     e.symm ω₀ :=
     e.injective (by simpa [c] using hfix)
    have a9 : q.1=1:=mul_right_cancel (b:=(e.symm ω₀).1)
     ((congrArg Prod.fst hp).trans (one_mul _).symm)
    have aa : Multiplicative.toAdd q.2=0:=add_right_cancel (b:=eT (e.symm ω₀).2)
     (by have h2 := congrArg eT (congrArg Prod.snd hp); simpa using h2)
    have hq : q=1:=Prod.ext a9 (Multiplicative.toAdd.injective aa);rw [hq,map_one]
  · intro σ;let z:=e.symm ω₀;let O:=e.symm (σ ω₀)
    let q : H' × Multiplicative (ZMod (Fintype.card T)) :=
     (O.1 * z.1⁻¹,Multiplicative.ofAdd (eT O.2 - eT z.2))
    have hqω : c q ω₀ = σ ω₀ := by
     change e (q.1 * z.1,eT.symm (Multiplicative.toAdd q.2 + eT z.2)) = σ ω₀
     simp only [q,inv_mul_cancel_right,toAdd_ofAdd,sub_add_cancel,Equiv.symm_apply_apply]
     exact e.apply_symm_apply (σ ω₀)
    refine ⟨c q,⟨q,rfl⟩,(c q)⁻¹ * σ, ?_,mul_inv_cancel_left _ _⟩
    change (c q)⁻¹ (σ ω₀) = ω₀;rw [← hqω];exact (c q).symm_apply_apply ω₀
 let ι : G →* Equiv.Perm Ω := φ.comp j
 have hι_inj : Function.Injective ι := hφ_inj.comp (q87 G)
 have Y : H.map ι ≤ I := by
  rintro _ ⟨h,hh,rfl⟩;let h' : H':=⟨j h,⟨h,hh,rfl⟩⟩;refine ⟨(h',1), ?_⟩;ext ω
  obtain ⟨p,rfl⟩:=e.surjective ω;change (c (h',1)) (e p)=_
  simp only [c,MonoidHom.coe_mk,OneHom.coe_mk,Equiv.trans_apply,
   Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  have h0 : Multiplicative.toAdd (1 : Multiplicative (ZMod (Fintype.card T)))=0:=rfl
  rw [h0,zero_add,Equiv.symm_apply_apply, ← F];rfl
 have Z : K.map ι ≤ J := by
  rintro _ ⟨k,hk,rfl⟩;change ((j k * 1 : RegExt G) : Ω)=((1 : RegExt G) : Ω)
  rw [mul_one,QuotientGroup.eq,mul_one];exact K'.inv_mem ⟨k,hk,rfl⟩
 exact ⟨Equiv.Perm Ω,inferInstance,inferInstance,inferInstance, ι,I,J,
  hι_inj,L,fun h hh=>Y ⟨h,hh,rfl⟩,fun k hk=>Z ⟨k,hk,rfl⟩⟩
private structure CycShiftGroup (q m : ℕ) where
 vec : ZMod m → ZMod q
 rot : ZMod m
private theorem q88 {q m : ℕ} {x y : CycShiftGroup q m}
 (hv : x.vec = y.vec) (hr : x.rot = y.rot) : x = y := by
 cases x;cases y;simp only [CycShiftGroup.mk.injEq];exact ⟨hv,hr⟩
private abbrev csgFintype (q m : ℕ) [NeZero q] [NeZero m] : Fintype (CycShiftGroup q m) :=
 Fintype.ofEquiv ((ZMod m → ZMod q) × ZMod m)
  { toFun := fun p=>⟨p.1,p.2⟩
    invFun := fun x=>(x.vec,x.rot)
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
private abbrev csgDecEq (q m : ℕ) [NeZero m] : DecidableEq (CycShiftGroup q m) :=
 fun x y=>decidable_of_iff (x.vec=y.vec ∧ x.rot=y.rot)
  ⟨fun h => q88 h.1 h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
private abbrev csgGroup (q m : ℕ) : Group (CycShiftGroup q m) where
 one:=⟨0,0⟩
 mul x y:=⟨fun i=>x.vec i + y.vec (i - x.rot),x.rot + y.rot⟩
 inv x:=⟨fun i => -x.vec (i + x.rot), -x.rot⟩
 mul_assoc x y z:=q88
  (funext fun i => by
   change (x.vec i + y.vec (i - x.rot)) + z.vec (i - (x.rot + y.rot)) =
    x.vec i + (y.vec (i - x.rot) + z.vec (i - x.rot - y.rot))
   rw [add_assoc,sub_sub]) (add_assoc x.rot y.rot z.rot)
 one_mul x:=q88 (funext fun i => by
  change 0 + x.vec (i - 0)=x.vec i;rw [zero_add,sub_zero]) (zero_add x.rot)
 mul_one x := q88 (funext fun i => by change x.vec i + 0 = x.vec i; rw [add_zero])
  (add_zero x.rot)
 inv_mul_cancel x:=q88 (funext fun i => by
  change -x.vec (i + x.rot) + x.vec (i - -x.rot)=0
  rw [sub_neg_eq_add,neg_add_cancel]) (neg_add_cancel x.rot)
private theorem ncd_of_nsq {n : ℕ} (hn : 1 ≤ n) (ai : ¬ Squarefree n) :
 ∃ (G : Type) (iG : Group G) (_ : Fintype G) (_ : DecidableEq G)
  (H K : @Subgroup G iG),
  H ⊔ K = ⊤ ∧ H ⊓ K = ⊥ ∧
  @Fintype.card H (fof H) * @Fintype.card K (fof K) = n ∧
  ¬ @AreConjugateDisjoint G iG H K := by
 rw [Nat.squarefree_iff_prime_squarefree] at ai;obtain ⟨p,aE⟩:=Classical.not_forall.mp ai
 obtain ⟨hp,B⟩:=Classical.not_imp.mp aE;obtain ⟨r,hnpr⟩:=cnn.mp B
 have a5 : 2 ≤ p:=hp.two_le
 have o : 1 ≤ r := by
  by_contra h0; have aF : r = 0 := by omega
  rw [aF,mul_zero] at hnpr;omega
 let m : ℕ := p * r;have aC : 2 ≤ m:=le_trans a5 (Nat.le_mul_of_pos_right p o)
 let q : ℕ := if p=2 then 3 else 2
 have aD : 2 ≤ q := by dsimp [q]; split_ifs <;> omega
 have _ : NeZero m := ⟨by omega⟩; have _ : NeZero q := ⟨by omega⟩
 let _ : Group (CycShiftGroup q m):=csgGroup q m
 let _ : Fintype (CycShiftGroup q m):=csgFintype q m
 let _ : DecidableEq (CycShiftGroup q m):=csgDecEq q m;let g : CycShiftGroup q m:=⟨0,1⟩
 let w : CycShiftGroup q m:=⟨Pi.single 0 1,0⟩;let kr : CycShiftGroup q m:=⟨0,(r : ZMod m)⟩
 let A : CycShiftGroup q m:=w * kr * w⁻¹
 have e : ∀ t : ℕ,g ^ t=⟨0,(t : ZMod m)⟩ := fun t => by
  induction t with
  | zero => simp; rfl
  | succ t ih =>
    rw [pow_succ,ih]
    refine q88 (funext fun _ => by change (0 : ZMod q) + 0 = 0; simp) ?_
    change (t : ZMod m) + 1=((t + 1 : ℕ) : ZMod m);push_cast;rfl
 have L : kr=g ^ r:=(e r).symm
 have j : ∀ t : ℕ,A ^ t =
  ⟨fun i=>Pi.single (M := fun _ : ZMod m=>ZMod q) 0 1 i -
   Pi.single (M := fun _ : ZMod m=>ZMod q) 0 1 (i - ((t * r : ℕ) : ZMod m)),
   ((t * r : ℕ) : ZMod m)⟩ := fun t => by
  have Q : A ^ t=w * g ^ (t * r) * w⁻¹ := by
   dsimp only [A]
   rw [L];change (MulAut.conj w (g ^ r)) ^ t=MulAut.conj w (g ^ (t * r))
   rw [← map_pow, ← pow_mul,mul_comm r t]
  rw [Q,e]
  have aG : w * ⟨(0 : ZMod m → ZMod q),((t * r : ℕ) : ZMod m)⟩ =
   ⟨w.vec,((t * r : ℕ) : ZMod m)⟩ :=
   q88 (funext fun _=>add_zero _) (zero_add _)
  rw [aG]; refine q88 (funext fun i => ?_) (by change ((t * r : ℕ) : ZMod m) + -0 = _; simp)
  change w.vec i + -w.vec (i - ((t * r : ℕ) : ZMod m) + 0)=_;rw [add_zero, ← sub_eq_add_neg]
 let C : Subgroup (CycShiftGroup q m):=Subgroup.zpowers g
 let D : Subgroup (CycShiftGroup q m):=Subgroup.zpowers A
 have a6 : orderOf g=m := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) ?_ ?_
  · rw [e m,ZMod.natCast_self];rfl
  · intro l hl hlm hpow
    have P : ((m / l : ℕ) : ZMod m)=0 := by
     rw [e] at hpow;exact congrArg CycShiftGroup.rot hpow
    have B : m ∣ m / l:=(ZMod.natCast_eq_zero_iff _ _).mp P
    have Y : 0 < m / l := Nat.div_pos (Nat.le_of_dvd (by omega) hlm) hl.pos
    have ak : m / l < m := Nat.div_lt_self (by omega) hl.one_lt
    exact not_le_of_gt ak (Nat.le_of_dvd Y B)
 have S : orderOf A=p := by
  refine orderOf_eq_of_pow_and_pow_div_prime hp.pos ?_ ?_
  · rw [j p,show p * r=m from rfl,ZMod.natCast_self]
    exact q88 (funext fun i => by dsimp; rw [sub_zero, sub_self]; rfl) rfl
  · intro l hl hlp hpow
    have aH : p / l=1 := by
     rcases hp.eq_one_or_self_of_dvd l hlp with rfl | rfl
     · exact absurd rfl hl.ne_one
     · exact Nat.div_self hp.pos
    rw [aH,j 1,one_mul] at hpow
    have P : (r : ZMod m)=0:=congrArg CycShiftGroup.rot hpow
    have B : m ∣ r:=(ZMod.natCast_eq_zero_iff r m).mp P
    have al : r < m := by
     have a5 := hp.two_le; change r < p * r; exact lt_mul_of_one_lt_left o (by omega)
    exact not_le_of_gt al (Nat.le_of_dvd o B)
 have am : D ⊓ C = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall];rintro x ⟨an,ao⟩
  have ar : ∃ t < p,A ^ t=x := by
   rcases Subgroup.mem_zpowers_iff.mp an with ⟨z,rfl⟩;refine ⟨(z % (p : ℤ)).toNat, ?_, ?_⟩
   · have h1 := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < p)
     have h2 := Int.emod_nonneg z (by omega : (p : ℤ) ≠ 0); omega
   · rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega)),
       ← S,zpow_mod_orderOf]
  rcases ar with ⟨t,a7,rfl⟩;by_cases aI : t=0
  · rw [aI,pow_zero]
  · exfalso
    have O : (A ^ t).vec 0=0 := by
     rcases Subgroup.mem_zpowers_iff.mp ao with ⟨z,hz⟩
     have ap : (g ^ z).vec=0 := by
      have : ∃ s : ℕ,g ^ s=g ^ z :=
       ⟨(z % (m : ℤ)).toNat,by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))]
        conv_rhs=>rw [← Int.emod_add_mul_ediv z (m : ℤ)]
        have aJ : g ^ m = 1 := by rw [e m, ZMod.natCast_self]; rfl
        rw [zpow_add,zpow_mul,zpow_natCast,aJ,one_zpow,mul_one]⟩
      rcases this with ⟨s,hs⟩;rw [← hs,e]
     rw [← hz,ap];rfl
    rw [j t] at O;dsimp at O
    have a8 : ((t * r : ℕ) : ZMod m) ≠ 0 := fun h0 => by
     have B : m ∣ t * r:=(ZMod.natCast_eq_zero_iff _ _).mp h0
     have Y : 0 < t * r := Nat.mul_pos (by omega) o
     have ak : t * r < m:=Nat.mul_lt_mul_of_pos_right a7 o
     exact not_le_of_gt ak (Nat.le_of_dvd Y B)
    have Z : -(↑(t * r) : ZMod m) ≠ 0:=neg_ne_zero.mpr a8
    rw [zero_sub,Pi.single_eq_same,Pi.single_eq_of_ne Z,sub_zero] at O
    have aK : (1 : ZMod q) ≠ 0 := fun aL =>
     absurd (Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using aL)))
       (by by_cases a5 : p = 2 <;> simp [q, a5])
    exact aK O
 let d : Subgroup (CycShiftGroup q m):=D ⊔ C
 have a9 : ∀ t : ℕ,
  (⟨fun i=>Pi.single (M := fun _ : ZMod m=>ZMod q) ((t * r : ℕ) : ZMod m) 1 i -
   Pi.single (M := fun _ : ZMod m=>ZMod q) (((t + 1) * r : ℕ) : ZMod m) 1 i,0⟩ :
   CycShiftGroup q m) ∈ d := fun t => by
  have aM : (⟨fun i=>Pi.single (M := fun _ : ZMod m=>ZMod q) 0 1 i -
   Pi.single (M := fun _ : ZMod m=>ZMod q) (r : ZMod m) 1 i,0⟩ :
    CycShiftGroup q m) ∈ d := by
   have aN : A * kr⁻¹ ∈ d:=d.mul_mem
    (Subgroup.mem_sup_left (Subgroup.mem_zpowers A))
    (Subgroup.mem_sup_right (C.inv_mem (L ▸ pow_mem (Subgroup.mem_zpowers g) r)))
   convert aN using 1
   have aa : A=⟨fun i=>Pi.single (M := fun _ : ZMod m=>ZMod q) 0 1 i -
    Pi.single (M := fun _ : ZMod m=>ZMod q) 0 1 (i - (r : ZMod m)),(r : ZMod m)⟩ := by
    simpa only [pow_one,one_mul] using j 1
   rw [aa];refine q88 (funext fun i => ?_) ?_
   · symm
     change (Pi.single (M := fun _ : ZMod m=>ZMod q) 0 1 i -
      Pi.single (M := fun _ : ZMod m=>ZMod q) 0 1 (i - (r : ZMod m))) + -(0 : ZMod q)=_
     rw [neg_zero,add_zero];congr 1;by_cases aq : i=(r : ZMod m)
     · subst aq;simp
     · rw [Pi.single_eq_of_ne (sub_ne_zero.mpr aq),Pi.single_eq_of_ne aq]
   · symm;change (r : ZMod m) + -(r : ZMod m)=0;simp
  have as : g ^ (t * r) ∈ d :=
   Subgroup.mem_sup_right (pow_mem (Subgroup.mem_zpowers g) (t * r))
  have Q:=d.mul_mem (d.mul_mem as aM) (d.inv_mem as)
  convert Q using 1
  rw [e];refine q88 (funext fun i => ?_) ?_
  · symm
    change ((0 : ZMod q) + (Pi.single (M := fun _ : ZMod m=>ZMod q) 0 1 (i - ↑(t * r)) -
     Pi.single (M := fun _ : ZMod m=>ZMod q) (r : ZMod m) 1 (i - ↑(t * r)))) +
      -(0 : ZMod q)=_
    rw [zero_add,neg_zero,add_zero]
    have hs : ∀ (a b x : ZMod m),
     Pi.single (M := fun _ : ZMod m=>ZMod q) a 1 (x - b) =
      Pi.single (M := fun _ : ZMod m=>ZMod q) (a + b) 1 x := fun a b x => by
     by_cases h : x=a + b
     · subst h;simp
     · have h' : x - b ≠ a := fun he => h (by rw [← he, sub_add_cancel])
       rw [Pi.single_eq_of_ne h',Pi.single_eq_of_ne h]
    rw [hs,hs,zero_add];congr 2;push_cast;ring
  · symm;change ((↑(t * r) : ZMod m) + 0) + -↑(t * r)=0;simp
 have ab : ∃ c : ℕ,((c * p : ℕ) : ZMod q)=1 := by
  by_cases a0 : p=2
  · subst a0;refine ⟨2, ?_⟩;change ((4 : ℕ) : ZMod 3)=1
    rw [show (4 : ℕ)=3 + 1 from rfl,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
  · have au : p % 2=1 :=
      (hp.eq_two_or_odd).resolve_left a0
    refine ⟨1, ?_⟩
    rw [one_mul]
    suffices ∀ (q' : ℕ),q'=2 → ((p : ℕ) : ZMod q')=1 from this q (if_neg a0)
    rintro _ rfl;rw [← Nat.div_add_mod p 2,au];push_cast
    rw [show (2 : ZMod 2)=((2 : ℕ) : ZMod 2) from rfl,ZMod.natCast_self,zero_mul,zero_add]
 rcases ab with ⟨c,aO⟩
 let T : ∀ u v : ZMod m → ZMod q,
  (⟨u,0⟩ : CycShiftGroup q m) * ⟨v,0⟩=⟨u + v,0⟩ := fun u v =>
  q88 (funext fun i => by change u i + v (i - 0) = u i + v i; rw [sub_zero]) (zero_add 0)
 have W : ∀ (u : ZMod m → ZMod q) (s : ℕ),
  (⟨u,0⟩ : CycShiftGroup q m) ^ s=⟨fun i=>(s : ZMod q) * u i,0⟩ := fun u s => by
  induction s with
  | zero => exact q88 (funext fun _ => by rw [pow_zero]; simp; rfl) rfl
  | succ s ih =>
    rw [pow_succ,ih,T]
    exact q88 (funext fun i => by change (s : ZMod q) * u i + u i = _; push_cast; ring) rfl
 let U : ℕ → (ZMod m → ZMod q) := fun t i =>
  (((c * (p - 1 - t) : ℕ) : ZMod q)) *
   (Pi.single (M := fun _ : ZMod m=>ZMod q) (((t * r : ℕ) : ZMod m)) 1 i -
    Pi.single (M := fun _ : ZMod m=>ZMod q) ((((t + 1) * r : ℕ) : ZMod m)) 1 i)
 have X : ∀ s : Finset ℕ,
  (⟨fun i=>∑ t ∈ s,U t i,0⟩ : CycShiftGroup q m) ∈ d := fun s => by
  induction s using Finset.cons_induction with
  | empty => exact d.one_mem
  | cons t s ht ih =>
    have ac : (⟨U t,0⟩ : CycShiftGroup q m) ∈ d := by
     rw [← W _ (c * (p - 1 - t))];exact d.pow_mem (a9 t) _
    have V:=d.mul_mem ac ih;rw [T] at V
    convert V using 2
    ext i;exact Finset.sum_cons ht
 let E : ZMod m → ZMod q := fun i=>∑ t ∈ Finset.range p,U t i
 let I : CycShiftGroup q m:=⟨E,0⟩;have R : I ∈ d:=X (Finset.range p)
 have J : ∀ i : ZMod m,
  E i=Pi.single (M := fun _ : ZMod m=>ZMod q) 0 1 i -
   (c : ZMod q) * ∑ t ∈ Finset.range p,
    Pi.single (M := fun _ : ZMod m=>ZMod q) ((t * r : ℕ) : ZMod m) 1 i := by
  intro i
  let f : ℕ → ZMod q := fun t =>
   Pi.single (M := fun _ : ZMod m=>ZMod q) ((t * r : ℕ) : ZMod m) 1 i
  have av : ∀ k ≤ p,
   ∑ t ∈ Finset.range k,(((p - 1 - t : ℕ) : ZMod q)) * (f t - f (t + 1)) =
    ((p : ZMod q)) * f 0 - (((p - k : ℕ) : ZMod q)) * f k -
     ∑ t ∈ Finset.range k,f t := by
   intro k hk
   induction k with
   | zero => simp
   | succ k ih =>
     rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
     have h1 : ((p - k : ℕ) : ZMod q)=((p - 1 - k : ℕ) : ZMod q) + 1 := by
      have : p - k = (p - 1 - k) + 1 := by omega
      rw [this,Nat.cast_add,Nat.cast_one]
     have h2 : ((p - (k + 1) : ℕ) : ZMod q)=((p - 1 - k : ℕ) : ZMod q) := by
      congr 1;omega
     rw [h1,h2];ring
  have a7:=av p le_rfl;rw [Nat.sub_self,Nat.cast_zero,zero_mul,sub_zero] at a7
  have aw:=congrArg ((c : ZMod q) * ·) a7
  have ax : (c : ZMod q) * (p : ZMod q) = 1 := by exact_mod_cast aO
  calc E i = (c : ZMod q) *
        ∑ t ∈ Finset.range p,(((p - 1 - t : ℕ) : ZMod q)) * (f t - f (t + 1)) := by
          dsimp only [E,U,f];rw [Finset.mul_sum]
          refine fsc rfl fun t _ => by push_cast; ring
    _ = (c : ZMod q) * ((p : ZMod q) * f 0 - ∑ t ∈ Finset.range p, f t) := aw
    _ = f 0 - (c : ZMod q) * ∑ t ∈ Finset.range p, f t := by
          rw [mul_sub, ← mul_assoc,ax,one_mul]
    _ = _ := by simp [f]
 have ad : ∀ i : ZMod m,
  ∑ t ∈ Finset.range p,
   Pi.single (M := fun _ : ZMod m=>ZMod q) ((t * r : ℕ) : ZMod m) 1 (i - (r : ZMod m)) =
  ∑ t ∈ Finset.range p,
   Pi.single (M := fun _ : ZMod m=>ZMod q) ((t * r : ℕ) : ZMod m) 1 i := by
  intro i
  let F : ℕ → ZMod q := fun t =>
   Pi.single (M := fun _ : ZMod m=>ZMod q) ((t * r : ℕ) : ZMod m) 1 i
  have ae : ∀ t : ℕ,
   Pi.single (M := fun _ : ZMod m=>ZMod q) ((t * r : ℕ) : ZMod m) 1
    (i - (r : ZMod m))=F (t + 1) := by
   intro t;dsimp only [F]
   have ay : (((t + 1) * r : ℕ) : ZMod m)=((t * r : ℕ) : ZMod m) + (r : ZMod m) := by
    push_cast;ring
   rw [ay];by_cases h : i=((t * r : ℕ) : ZMod m) + (r : ZMod m)
   · subst h;simp
   · have h' : i - (r : ZMod m) ≠ ((t * r : ℕ) : ZMod m) :=
       fun he => h (by rw [← he, sub_add_cancel])
     rw [Pi.single_eq_of_ne h',Pi.single_eq_of_ne h]
  have aP : F p=F 0 := by
   dsimp only [F];rw [show p * r=m from rfl,ZMod.natCast_self,zero_mul,Nat.cast_zero]
  simp_rw [ae]
  have h1 : ∑ t ∈ Finset.range p,F (t + 1) + F 0=∑ t ∈ Finset.range (p + 1),F t := by
   rw [Finset.sum_range_succ',add_comm]
  have h2 : ∑ t ∈ Finset.range (p + 1),F t=∑ t ∈ Finset.range p,F t + F 0 := by
   rw [Finset.sum_range_succ,aP]
  exact add_right_cancel (h1.trans h2)
 have a1 : I * kr * I⁻¹ = A := by
  have aa:=j 1;rw [pow_one,one_mul] at aa;rw [aa]
  refine q88 (funext fun i => ?_) ?_
  · change (E i + 0) + (-E (i - (0 + (r : ZMod m)) + 0))=_
    rw [zero_add,add_zero,add_zero, ← sub_eq_add_neg,J i,
     J (i - (r : ZMod m)),ad];ring
  · change (0 : ZMod m) + (r : ZMod m) + -0=_;simp
 let H : Subgroup d:=D.comap d.subtype;let K : Subgroup d:=C.comap d.subtype
 have az : H ⊔ K = ⊤ := by
  rw [eq_top_iff];rintro ⟨x,hx⟩ _
  have aA : D ⊔ C ≤ (H ⊔ K).map d.subtype := by
   rw [sup_le_iff]
   refine ⟨fun a ha=>⟨⟨a,Subgroup.mem_sup_left ha⟩,Subgroup.mem_sup_left ha,rfl⟩,
    fun b hb=>⟨⟨b,Subgroup.mem_sup_right hb⟩,Subgroup.mem_sup_right hb,rfl⟩⟩
  rcases aA hx with ⟨⟨y,hy⟩,hmem,hyeq⟩;cases hyeq;exact hmem
 have aB : H ⊓ K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall];rintro ⟨x,_⟩ ⟨an,ao⟩;apply sxt
  have : x ∈ D ⊓ C:=⟨an,ao⟩;rwa [am,Subgroup.mem_bot] at this
 have af : @Fintype.card H (fof H)=p := by
  let eH : H ≃ D :=
   { toFun := fun x=>⟨x.1.1,x.2⟩
     invFun := fun y=>⟨⟨y.1,Subgroup.mem_sup_left y.2⟩,y.2⟩
     left_inv := fun _=>rfl
     right_inv := fun _=>rfl }
  let _:=fof H;let _:=fof D
  rw [Fintype.card_congr eH, ← Nat.card_eq_fintype_card,Nat.card_zpowers,S]
 have ag : @Fintype.card K (fof K)=m := by
  let eK : K ≃ C :=
   { toFun := fun x=>⟨x.1.1,x.2⟩
     invFun := fun y=>⟨⟨y.1,Subgroup.mem_sup_right y.2⟩,y.2⟩
     left_inv := fun _=>rfl
     right_inv := fun _=>rfl }
  let _:=fof K;let _:=fof C
  rw [Fintype.card_congr eK, ← Nat.card_eq_fintype_card,Nat.card_zpowers,a6]
 have a2 : ¬ AreConjugateDisjoint H K := by
  intro aQ;have aj : kr ∈ C:=L ▸ pow_mem (Subgroup.mem_zpowers g) r
  let a3 : d:=⟨kr,Subgroup.mem_sup_right aj⟩;let a4 : d:=⟨I,R⟩
  have ah : a4 * a3 * a4⁻¹ ∈ H := by
   change I * kr * I⁻¹ ∈ D;rw [a1];exact Subgroup.mem_zpowers A
  have aR : a3=1:=aQ a4 a3 aj ah
  have P : (r : ZMod m)=0:=congrArg CycShiftGroup.rot (congrArg Subtype.val aR)
  have B : m ∣ r:=(ZMod.natCast_eq_zero_iff r m).mp P
  have al : r < m := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt o
  exact not_le_of_gt al (Nat.le_of_dvd o B)
 exact ⟨d,inferInstance,fof d,inferInstance,H,K,
  az, aB, by rw [af, ag]; dsimp [m]; rw [← mul_assoc, hnpr], a2⟩
private theorem q89 {m : ℕ} (i x : ZMod m) :
 DihedralGroup.sr x ∈ Subgroup.zpowers (DihedralGroup.sr i) ↔ x = i := by
 constructor
 · rintro ⟨z,hz⟩
   have c : ∀ n : ℕ,(DihedralGroup.sr i) ^ n =
    if Even n then DihedralGroup.r 0 else DihedralGroup.sr i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih];by_cases hn : Even n
      · have d : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
        rw [if_pos hn,if_neg d,DihedralGroup.r_mul_sr,sub_zero]
      · have d : Even (n + 1):=Nat.even_add_one.mpr hn
        rw [if_neg hn,if_pos d,DihedralGroup.sr_mul_sr,sub_self]
   have e : (DihedralGroup.sr i) ^ z =
    if Even z then DihedralGroup.r 0 else DihedralGroup.sr i := by
    cases z with
    | ofNat n => simpa [Int.even_coe_nat] using c n
    | negSucc n =>
      rw [zpow_negSucc,c (n + 1)]
      have : Even (Int.negSucc n) ↔ Even (n + 1) := by
       rw [Int.negSucc_eq,even_neg, ← Nat.cast_one, ← Nat.cast_add,Int.even_coe_nat]
      by_cases hn : Even (n + 1) <;> simp [this,hn]
   change DihedralGroup.sr i ^ z=_ at hz;rw [e] at hz;by_cases he : Even z
   · rw [if_pos he] at hz;nomatch hz
   · rw [if_neg he] at hz;exact (DihedralGroup.sr.inj hz).symm
 · rintro rfl;exact ⟨1,zpow_one _⟩
private theorem q90 {m : ℕ} (i x : ZMod m) :
 DihedralGroup.r x ∈ Subgroup.zpowers (DihedralGroup.sr i) ↔ x = 0 := by
 constructor
 · rintro ⟨z,hz⟩
   have c : ∀ n : ℕ,(DihedralGroup.sr i) ^ n =
    if Even n then DihedralGroup.r 0 else DihedralGroup.sr i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih];by_cases hn : Even n
      · have d : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
        rw [if_pos hn,if_neg d,DihedralGroup.r_mul_sr,sub_zero]
      · have d : Even (n + 1):=Nat.even_add_one.mpr hn
        rw [if_neg hn,if_pos d,DihedralGroup.sr_mul_sr,sub_self]
   have e : (DihedralGroup.sr i) ^ z =
    if Even z then DihedralGroup.r 0 else DihedralGroup.sr i := by
    cases z with
    | ofNat n => simpa [Int.even_coe_nat] using c n
    | negSucc n =>
      rw [zpow_negSucc,c (n + 1)]
      have : Even (Int.negSucc n) ↔ Even (n + 1) := by
       rw [Int.negSucc_eq,even_neg, ← Nat.cast_one, ← Nat.cast_add,Int.even_coe_nat]
      by_cases hn : Even (n + 1) <;> simp [this,hn]
   change DihedralGroup.sr i ^ z=_ at hz;rw [e] at hz;by_cases he : Even z
   · rw [if_pos he] at hz;exact (DihedralGroup.r.inj hz).symm
   · rw [if_neg he] at hz;nomatch hz
 · rintro rfl;exact ⟨0,rfl⟩
private theorem dih_bas {m : ℕ} (hm : 2 ≤ m) :
 have _ : NeZero m := ⟨by omega⟩; let H := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod m))
 let K:=Subgroup.zpowers (DihedralGroup.sr (1 : ZMod m))
 H ⊔ K = ⊤ ∧ H ⊓ K = ⊥ ∧
 @Fintype.card H (fof H)=2 ∧
 @Fintype.card K (fof K)=2 ∧
 (AreConjugateDisjoint H K ↔ Even m) := by
 have _ : NeZero m := ⟨by omega⟩
 have D : (1 : ZMod m) ≠ 0 := by
  intro h0; have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h0))
  omega
 let H:=Subgroup.zpowers (DihedralGroup.sr (0 : ZMod m))
 let K:=Subgroup.zpowers (DihedralGroup.sr (1 : ZMod m))
 have E : DihedralGroup.r (1 : ZMod m) ∈ H ⊔ K := by
  have : DihedralGroup.sr (0 : ZMod m) * DihedralGroup.sr 1 = DihedralGroup.r 1 := by simp
  rw [← this]
  exact (H ⊔ K).mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
   (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
 have c : ∀ n : ℕ,DihedralGroup.r (n : ZMod m) ∈ H ⊔ K := fun n => by
  induction n with
  | zero => simp
  | succ n ih =>
    have:=(H ⊔ K).mul_mem ih E;simpa [Nat.cast_add] using this
 have l : H ⊔ K = ⊤ := by
  rw [eq_top_iff];intro g _
  cases g with
  | r x => simpa [ZMod.natCast_zmod_val x] using c x.val
  | sr x =>
    have : DihedralGroup.sr (0 : ZMod m) * DihedralGroup.r x = DihedralGroup.sr x := by simp
    rw [← this]
    exact (H ⊔ K).mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
     (by simpa [ZMod.natCast_zmod_val x] using c x.val)
 have o : H ⊓ K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall];rintro g ⟨q,F⟩
  cases g with
  | r x =>
    rw [(q90 0 x).mp q];rfl
  | sr x =>
    have G:=(q89 0 x).mp q
    have I:=(q89 1 x).mp F;exact absurd (I.symm.trans G) D
 have d : ∀ i : ZMod m,
  @Fintype.card (Subgroup.zpowers (DihedralGroup.sr i)) (fof _)=2 := fun i => by
  let _ : Fintype (Subgroup.zpowers (DihedralGroup.sr i)):=fof _
  rw [← Nat.card_eq_fintype_card,Nat.card_zpowers,DihedralGroup.orderOf_sr]
 have J : AreConjugateDisjoint H K ↔ Even m := by
  constructor
  · intro h;by_contra u;obtain ⟨k,rfl⟩:=Nat.not_even_iff_odd.mp u
    let g : DihedralGroup (2 * k + 1):=DihedralGroup.r (((k + 1 : ℕ) : ZMod (2 * k + 1)))
    have e : g * DihedralGroup.sr 1 * g⁻¹ = DihedralGroup.sr 0 := by
     simp only [g,DihedralGroup.r_mul_sr,DihedralGroup.inv_r,DihedralGroup.sr_mul_r];congr 1
     have w : (((2 * k + 1 : ℕ) : ZMod (2 * k + 1)))=0:=ZMod.natCast_self _
     have A : (1 : ZMod (2 * k + 1)) - ↑(k + 1) + -↑(k + 1) =
      -(((2 * k + 1 : ℕ) : ZMod (2 * k + 1))) := by push_cast; ring
     rw [A,w,neg_zero]
    have B : DihedralGroup.sr (1 : ZMod (2 * k + 1))=1 :=
     h g (DihedralGroup.sr 1) (Subgroup.mem_zpowers _) (e ▸ Subgroup.mem_zpowers _)
    nomatch B
  · rintro ⟨k,rfl⟩ g x hxK hgxH
    cases x with
    | r y => rw [(q90 1 y).mp hxK]; rfl
    | sr y =>
      exfalso
      have L:=(q89 1 y).mp hxK;subst L
      have O : ∃ a : ZMod (k + k),(1 : ZMod (k + k))=2 * a := by
       cases g with
       | r a =>
         simp only [DihedralGroup.r_mul_sr,DihedralGroup.inv_r,DihedralGroup.sr_mul_r] at hgxH
         have h0 := (q89 0 _).mp hgxH; exact ⟨a, by linear_combination h0⟩
       | sr a =>
         simp only [DihedralGroup.sr_mul_sr,DihedralGroup.inv_sr,
          DihedralGroup.r_mul_sr] at hgxH
         have h0 := (q89 0 _).mp hgxH; exact ⟨a, by linear_combination -h0⟩
      rcases O with ⟨a,ha⟩;have C:=congrArg (fun z : ZMod (k + k)=>z.val % 2) ha
      have j : (1 : ZMod (k + k)).val = 1 := ZMod.val_one'' (by omega)
      have P : (2 * a).val % 2=0 := by
       rw [ZMod.val_mul]; have Q : 2 ∣ k + k := ⟨k, by omega⟩
       rw [Nat.mod_mod_of_dvd _ Q];by_cases R : k=1
       · subst R;have : (2 : ZMod 2)=0:=ZMod.natCast_self 2;simp [this]
       · have : (2 : ZMod (k + k)).val=2 := by
           change ((2 : ℕ) : ZMod (k + k)).val = 2; exact ZMod.val_natCast_of_lt (by omega)
         rw [this,Nat.mul_mod_right]
      rw [j] at C;omega
 exact ⟨l,o,d 0,d 1,J⟩
private def dihF1 (k : ℕ) [NeZero (2 * k)] : Subgroup (DihedralGroup (2 * k)) where
 carrier := {g | match g with
   | DihedralGroup.r x => Even x.val
   | DihedralGroup.sr x => Even x.val}
 one_mem' := by change Even (0 : ZMod (2 * k)).val; simp
 mul_mem' := fun {a b} ha hb => by
  have c : ∀ x y : ZMod (2 * k),Even x.val → Even y.val → Even (x + y).val := by
   intro x y hx hy
   exact Nat.even_iff.mpr (by
    rw [ZMod.val_add,Nat.mod_mod_of_dvd _ ⟨k,rfl⟩,Nat.add_mod,
     Nat.even_iff.mp hx,Nat.even_iff.mp hy])
  have d : ∀ x y : ZMod (2 * k),Even x.val → Even y.val → Even (x - y).val := by
   intro x y hx hy
   have e : Even (-y).val := by
    by_cases h : y=0
    · subst h;simp
    · rw [ZMod.neg_val,if_neg h]
      exact Nat.even_iff.mpr (by
       have i:=y.val_lt;have he:=Nat.even_iff.mp hy;omega)
   simpa [sub_eq_add_neg] using c x (-y) hx e
  cases a <;> cases b <;> dsimp at ha hb ⊢
  · exact c _ _ ha hb
  · exact d _ _ hb ha
  · exact c _ _ ha hb
  · exact d _ _ hb ha
 inv_mem' := fun {a} ha => by
  cases a with
  | r x =>
    dsimp at ha ⊢;by_cases hx : x=0
    · simp [hx]
    · rw [ZMod.neg_val,if_neg hx]
      exact Nat.even_iff.mpr (by have := x.val_lt; have := Nat.even_iff.mp ha; omega)
  | sr x => exact ha
private theorem dih_fac {k : ℕ} (hk : 1 ≤ k) :
 have _ : NeZero (2 * k) := ⟨by omega⟩; let d := dihF1 k
 let c:=Subgroup.zpowers (DihedralGroup.sr (1 : ZMod (2 * k)))
 let H:=Subgroup.zpowers (DihedralGroup.sr (0 : ZMod (2 * k)))
 IEF d c ∧ H ≤ d ∧
 @Fintype.card d (fof d)=2 * k ∧
 @Fintype.card c (fof c)=2 ∧
 (2 ≤ k → (DihedralGroup.sr (1 : ZMod (2 * k)))⁻¹ * DihedralGroup.sr 0 *
  DihedralGroup.sr 1 ∉ H) := by
 have _ : NeZero (2 * k) := ⟨by omega⟩; let d := dihF1 k
 let c:=Subgroup.zpowers (DihedralGroup.sr (1 : ZMod (2 * k)))
 let H:=Subgroup.zpowers (DihedralGroup.sr (0 : ZMod (2 * k)))
 have A : ¬ Even (1 : ZMod (2 * k)).val := by
  rw [ZMod.val_one'' (by omega), Nat.even_iff]; omega
 have h : IEF d c := by
  refine ⟨?_, ?_⟩
  · rw [Subgroup.eq_bot_iff_forall];rintro g ⟨J,K⟩
    cases g with
    | r x => rw [(q90 1 x).mp K]; rfl
    | sr x =>
      rw [(q89 1 x).mp K] at J;exact absurd J A
  · intro g
    have i : ∀ x : ZMod (2 * k),¬ Even x.val → Even (x - 1).val := fun x y => by
     have B : 1 ≤ x.val := by
      by_contra h0; have : x.val = 0 := by omega
      exact y ⟨0,this⟩
     have V : x.val % 2 = 1 := by rw [Nat.even_iff] at y; omega
     have C : x=((x.val - 1 : ℕ) : ZMod (2 * k)) + 1 := by
      have : ((x.val - 1 + 1 : ℕ) : ZMod (2 * k))=x := by
       rw [Nat.sub_add_cancel B,ZMod.natCast_zmod_val]
      simpa [Nat.cast_add] using this.symm
     have L : x - 1=((x.val - 1 : ℕ) : ZMod (2 * k)) := by
      have O : 1 ≤ x.val := by omega
      rw [Nat.cast_sub O,ZMod.natCast_zmod_val,Nat.cast_one]
     rw [L, ZMod.val_natCast_of_lt (by have := x.val_lt; omega), Nat.even_iff]; omega
    have e : ∀ x : ZMod (2 * k),¬ Even x.val → Even (1 - x).val := fun x y => by
     have he:=i x y
     have P : (1 - x) = -(x - 1) := by ring
     rw [P];by_cases h0 : x - 1=0
     · simp [h0]
     · rw [ZMod.neg_val,if_neg h0,Nat.even_iff]
       have:=(x - 1).val_lt;have:=Nat.even_iff.mp he;omega
    cases g with
    | r x =>
      by_cases hx : Even x.val
      · exact ⟨DihedralGroup.r x,hx,1,c.one_mem,mul_one _⟩
      · refine ⟨DihedralGroup.sr (1 - x),e x hx,DihedralGroup.sr 1,
          Subgroup.mem_zpowers _, ?_⟩
        simp
    | sr x =>
      by_cases hx : Even x.val
      · exact ⟨DihedralGroup.sr x,hx,1,c.one_mem,mul_one _⟩
      · refine ⟨DihedralGroup.r (1 - x),e x hx,DihedralGroup.sr 1,
          Subgroup.mem_zpowers _, ?_⟩
        simp
 have Q : H ≤ d := by
  intro g hg
  cases g with
  | r x => rw [(q90 0 x).mp hg]; exact ⟨0, by simp⟩
  | sr x => rw [(q89 0 x).mp hg]; exact ⟨0, by simp⟩
 have j : @Fintype.card c (fof c)=2 := by
  let _:=fof c
  rw [← Nat.card_eq_fintype_card,Nat.card_zpowers,DihedralGroup.orderOf_sr]
 have o : @Fintype.card d (fof d)=2 * k := by
  let _:=fof d;let _:=fof c
  have R : Function.Bijective (fun p : d × c=>p.1.1 * p.2.1) := by
   refine ⟨?_,fun g => by
    rcases h.2 g with ⟨u,hu,s,hs,T⟩
    exact ⟨(⟨u,hu⟩,⟨s,hs⟩),T⟩⟩
   rintro ⟨⟨q,D⟩,⟨w,E⟩⟩ ⟨⟨n,F⟩,⟨z,G⟩⟩ C
   have l : n⁻¹ * q ∈ d ⊓ c :=
    ⟨d.mul_mem (d.inv_mem F) D,by
     have : n⁻¹ * q=z * w⁻¹ := by
      apply mul_left_cancel (a:=n)
      apply mul_right_cancel (b:=w)
      simp [mul_assoc,C]
     rw [this];exact c.mul_mem G (c.inv_mem E)⟩
   rw [h.1,Subgroup.mem_bot] at l;have hu : q=n:=(inv_mul_eq_one.mp l).symm
   subst hu;have hs : w=z:=mul_left_cancel C;subst hs;rfl
  have I:=Fintype.card_congr (Equiv.ofBijective _ R)
  rw [Fintype.card_prod,j,DihedralGroup.card] at I;omega
 refine ⟨h,Q,o,j,fun W l => ?_⟩
 simp only [DihedralGroup.inv_sr,DihedralGroup.sr_mul_sr,DihedralGroup.r_mul_sr] at l
 have U : ((2 : ℕ) : ZMod (2 * k))=0 := by
  have h0:=(q89 0 _).mp l
  have h1 : (1 + 1 : ZMod (2 * k)) = 0 := by simpa [sub_eq_add_neg] using h0
  simpa only [Nat.cast_ofNat,one_add_one_eq_two] using h1
 have S := (ZMod.natCast_eq_zero_iff 2 (2 * k)).mp U; have := Nat.le_of_dvd (by omega) S
 omega
private theorem a5_strict :
 let G := A5
 ∃ H K : Subgroup G,
  H ⊔ K = ⊤ ∧ H ⊓ K = ⊥ ∧
  @Fintype.card H (fof H)=4 ∧
  @Fintype.card K (fof K)=3 ∧
  AreConjugateDisjoint H K ∧
  ¬ ∃ l n : Subgroup G,IEF l n ∧ H ≤ l ∧ K ≤ n := by
 let G:=A5
 have F : Fintype.card G=60 := by
  have h2 : 2 * Fintype.card G=120 := by
   simpa [G,Fintype.card_perm,Nat.factorial] using two_mul_card_alternatingGroup (α := Fin 5)
  omega
 let A : Equiv.Perm (Fin 5):=Equiv.swap 0 1 * Equiv.swap 2 3
 let e : Equiv.Perm (Fin 5):=Equiv.swap 0 2 * Equiv.swap 1 3
 let a5 : Equiv.Perm (Fin 5):=Equiv.swap 0 3 * Equiv.swap 1 2
 let d : Equiv.Perm (Fin 5):=Equiv.swap 2 3 * Equiv.swap 3 4
 have a7 : (0 : Fin 5) ≠ 1 := by omega
 have U : (2 : Fin 5) ≠ 3 := by omega
 have a8 : (0 : Fin 5) ≠ 2 := by omega
 have a9 : (1 : Fin 5) ≠ 3 := by omega
 have aa : (0 : Fin 5) ≠ 3 := by omega
 have ab : (1 : Fin 5) ≠ 2 := by omega
 have ac : (3 : Fin 5) ≠ 4 := by omega
 have X : A ∈ G := by
  rw [Equiv.Perm.mem_alternatingGroup,map_mul,Equiv.Perm.sign_swap a7,
   Equiv.Perm.sign_swap U];norm_num
 have Y : e ∈ G := by
  rw [Equiv.Perm.mem_alternatingGroup,map_mul,Equiv.Perm.sign_swap a8,
   Equiv.Perm.sign_swap a9];norm_num
 have Z : a5 ∈ G := by
  rw [Equiv.Perm.mem_alternatingGroup,map_mul,Equiv.Perm.sign_swap aa,
   Equiv.Perm.sign_swap ab];norm_num
 have a0 : d ∈ G := by
  rw [Equiv.Perm.mem_alternatingGroup,map_mul,Equiv.Perm.sign_swap U,
   Equiv.Perm.sign_swap ac];norm_num
 let C : G:=⟨A,X⟩;let B : G:=⟨e,Y⟩
 let E : G:=⟨a5,Z⟩;let q : G:=⟨d,a0⟩
 have c : ∀ {σ τ : Equiv.Perm (Fin 5)},
  σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ 3 = τ 3 → σ 4 = τ 4 → σ = τ := by
  intro σ τ h0 h1 h2 h3 h4;refine Equiv.ext fun x => ?_
  fin_cases x <;> assumption
 let Vset : Set G := {1,C,B,E}
 have ad : ∀ {a b : G},a ∈ Vset → b ∈ Vset → a * b ∈ Vset := by
  rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
  · exact Or.inl (one_mul 1)
  · exact Or.inr (Or.inl (one_mul C))
  · exact Or.inr (Or.inr (Or.inl (one_mul B)))
  · exact Or.inr (Or.inr (Or.inr (one_mul E)))
  · exact Or.inr (Or.inl (mul_one C))
  · exact Or.inl (sxt (c rfl
      rfl rfl
      rfl rfl))
  · exact Or.inr (Or.inr (Or.inr (sxt
      (c rfl
       rfl
       rfl
       rfl
       rfl))))
  · exact Or.inr (Or.inr (Or.inl (sxt
      (c rfl
       rfl
       rfl
       rfl
       rfl))))
  · exact Or.inr (Or.inr (Or.inl (mul_one B)))
  · exact Or.inr (Or.inr (Or.inr (sxt
      (c rfl
       rfl
       rfl
       rfl
       rfl))))
  · exact Or.inl (sxt (c rfl
      rfl rfl
      rfl rfl))
  · exact Or.inr (Or.inl (sxt
      (c rfl
       rfl
       rfl
       rfl
       rfl)))
  · exact Or.inr (Or.inr (Or.inr (mul_one E)))
  · exact Or.inr (Or.inr (Or.inl (sxt
      (c rfl
       rfl
       rfl
       rfl
       rfl))))
  · exact Or.inr (Or.inl (sxt
      (c rfl
       rfl
       rfl
       rfl
       rfl)))
  · exact Or.inl (sxt (c rfl
      rfl rfl
      rfl rfl))
 let H : Subgroup G :=
  { carrier:=Vset
    one_mem':=Or.inl rfl
    mul_mem':=ad
    inv_mem' := fun {a} ha => by
      rcases ha with rfl | rfl | rfl | rfl
      · exact Or.inl inv_one
      · have : C * C=1:=sxt (c
          rfl rfl
          rfl rfl
          rfl)
        rw [inv_eq_of_mul_eq_one_right this];exact Or.inr (Or.inl rfl)
      · have : B * B=1:=sxt (c
          rfl rfl
          rfl rfl
          rfl)
        rw [inv_eq_of_mul_eq_one_right this];exact Or.inr (Or.inr (Or.inl rfl))
      · have : E * E=1:=sxt (c
          rfl rfl
          rfl rfl
          rfl)
        rw [inv_eq_of_mul_eq_one_right this];exact Or.inr (Or.inr (Or.inr rfl)) }
 let K : Subgroup G:=Subgroup.zpowers q
 have I : @Fintype.card H (fof H)=4 := by
  let _:=fof H
  have an : (1 : G) ≠ C := fun h => by
   have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0
   nomatch this
  have ao : (1 : G) ≠ B := fun h => by
   have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0
   nomatch this
  have ap : (1 : G) ≠ E := fun h => by
   have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0
   nomatch this
  have a1 : C ≠ B := fun h => by
   have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0
   nomatch this
  have aq : C ≠ E := fun h => by
   have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0
   nomatch this
  have a6 : B ≠ E := fun h => by
   have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0
   nomatch this
  let f : Fin 4 → H
   | ⟨0, _⟩ => ⟨1, Or.inl rfl⟩
   | ⟨1, _⟩ => ⟨C, Or.inr (Or.inl rfl)⟩
   | ⟨2, _⟩ => ⟨B, Or.inr (Or.inr (Or.inl rfl))⟩
   | ⟨3, _⟩ => ⟨E, Or.inr (Or.inr (Or.inr rfl))⟩
  have V : Function.Bijective f := by
   refine ⟨?_, ?_⟩
   · rintro ⟨i,hi⟩ ⟨j,hj⟩ heq;have hv:=congrArg Subtype.val heq
     rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
     rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
     (first
      | rfl
      | exact absurd hv an | exact absurd hv ao | exact absurd hv ap
      | exact absurd hv.symm an | exact absurd hv.symm ao | exact absurd hv.symm ap
      | exact absurd hv a1 | exact absurd hv aq | exact absurd hv a6
      | exact absurd hv.symm a1 | exact absurd hv.symm aq | exact absurd hv.symm a6)
   · rintro ⟨x,rfl | rfl | rfl | rfl⟩
     exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩]
  simpa using (Fintype.card_congr (Equiv.ofBijective f V)).symm
 have ae : orderOf q=3 := by
  refine @orderOf_eq_prime _ _ q 3 ⟨Nat.prime_three⟩ ?_ ?_
  · apply sxt;change d * (d * d)=1
    apply c <;> simp [d,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
  · intro h1;have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h1) 2
    simp [q,d,Equiv.Perm.mul_apply,Equiv.swap_apply_def] at this
 have J : @Fintype.card K (fof K)=3 := by
  let _:=fof K
  rw [← Nat.card_eq_fintype_card];exact (Nat.card_zpowers q).trans ae
 have ar : AreConjugateDisjoint H K := by
  intro g k hk hgk
  have h1 : orderOf k ∣ 3 := by
   let _:=fof K;have:=orderOf_dvd_card (x:=(⟨k,hk⟩ : K))
   rwa [Subgroup.orderOf_mk,J] at this
  have h2 : orderOf k ∣ 4 := by
   let _:=fof H
   have:=orderOf_dvd_card (x:=(⟨g * k * g⁻¹,hgk⟩ : H))
   rw [Subgroup.orderOf_mk,I] at this
   have aG : orderOf (g * k * g⁻¹)=orderOf k:=MulEquiv.orderOf_eq (MulAut.conj g) k
   rwa [aG] at this
  have aH : orderOf k ∣ Nat.gcd 3 4:=Nat.dvd_gcd h1 h2
  have aI : orderOf k=1:=Nat.dvd_one.mp aH;exact orderOf_eq_one_iff.mp aI
 have as : H ⊓ K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; rintro x ⟨aJ, aK⟩; exact ar 1 x aK (by simpa using aJ)
 have au : H ⊔ K = ⊤ := by
  let M:=H ⊔ K;let _:=fof M
  let _:=fof H;let _:=fof K
  have h4 : 4 ∣ Fintype.card M := by
   rw [← I]
   simpa only [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le (le_sup_left : H ≤ M)
  have h3 : 3 ∣ Fintype.card M := by
   rw [← J]
   simpa only [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le (le_sup_right : K ≤ M)
  have h5 : 5 ∣ Fintype.card M := by
   have av : q ∈ M:=Subgroup.mem_sup_right (Subgroup.mem_zpowers q)
   let w : G:=C * (q * B * q⁻¹)
   have aL : w ∈ M:=M.mul_mem (Subgroup.mem_sup_left (Or.inr (Or.inl rfl)))
    (M.mul_mem (M.mul_mem av (Subgroup.mem_sup_left (Or.inr (Or.inr (Or.inl rfl)))))
     (M.inv_mem av))
   have af : orderOf w=5 := by
    have y : d⁻¹ = Equiv.swap 3 4 * Equiv.swap 2 3 := by
     simp only [d,mul_inv_rev,Equiv.swap_inv]
    have O : w.1=A * (d * e * d⁻¹) := by
     simp only [w,Subgroup.coe_mul,Subgroup.coe_inv];rfl
    have aw : ∀ (pw : Equiv.Perm (Fin 5)),
     pw 0=2 → pw 2=3 → pw 3=1 → pw 1=4 → pw 4=0 → pw ^ 5=1 := by
     intro pw e0 e2 e3 e1 e4;rw [pow_succ,pow_succ,pow_succ,pow_succ,pow_one]
     apply c <;> (simp only [Equiv.Perm.mul_apply,e0,e1,e2,e3,e4];rfl)
    refine @orderOf_eq_prime _ _ w 5 ⟨Nat.prime_five⟩ ?_ ?_
    · apply sxt;rw [Subgroup.coe_pow]
      exact aw w.1
       (by rw [O]; simp [y, A, e, d, Equiv.Perm.mul_apply, Equiv.swap_apply_def])
       (by rw [O]; simp [y, A, e, d, Equiv.Perm.mul_apply, Equiv.swap_apply_def])
       (by rw [O]; simp [y, A, e, d, Equiv.Perm.mul_apply, Equiv.swap_apply_def])
       (by rw [O]; simp [y, A, e, d, Equiv.Perm.mul_apply, Equiv.swap_apply_def])
       (by rw [O]; simp [y, A, e, d, Equiv.Perm.mul_apply, Equiv.swap_apply_def])
    · intro h1;have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h1) 0
      simp [w,C,B,q,A,e,d,mul_inv_rev,
       Equiv.Perm.mul_apply,Equiv.swap_apply_def] at this
   have ax:=orderOf_dvd_card (x:=(⟨w,aL⟩ : M));rwa [Subgroup.orderOf_mk,af] at ax
  have aM : 60 ∣ Fintype.card M := by
   have a1 : 12 ∣ Fintype.card M := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h4 h3
   exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a1 h5
  have aN : Fintype.card M ≤ 60 :=
   F ▸ Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have ay : 0 < Fintype.card M:=Fintype.card_pos
  have aO : Fintype.card M=60:=le_antisymm aN (Nat.le_of_dvd ay aM)
  exact Subgroup.eq_top_of_card_eq M (by simp only [Nat.card_eq_fintype_card]; omega)
 have T : ¬ ∃ l n : Subgroup G,IEF l n ∧ H ≤ l ∧ K ≤ n := by
  rintro ⟨l,n,az,a2,a3⟩;let _:=fof l
  let _:=fof n;let _:=fof H
  let _:=fof K
  have h4 : 4 ∣ Fintype.card l :=
   I ▸ (by simpa only [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le a2)
  have h3 : 3 ∣ Fintype.card n :=
   J ▸ (by simpa only [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le a3)
  have aP : Fintype.card l * Fintype.card n=60 := by
   have V : Function.Bijective (fun p : l × n=>p.1.1 * p.2.1) := by
    refine ⟨?_,fun g => by
     rcases az.2 g with ⟨u,hu,s,hs,aQ⟩
     exact ⟨(⟨u,hu⟩,⟨s,hs⟩),aQ⟩⟩
    rintro ⟨⟨R,ag⟩,⟨S,ah⟩⟩ ⟨⟨o,ai⟩,⟨W,aj⟩⟩ heq
    have hm : o⁻¹ * R ∈ l ⊓ n :=
     ⟨l.mul_mem (l.inv_mem ai) ag,by
      have : o⁻¹ * R=W * S⁻¹ := mul_right_cancel (b:=S) (by
       change R * S=o * W at heq
       rw [inv_mul_cancel_right,mul_assoc,heq,inv_mul_cancel_left])
      rw [this];exact n.mul_mem aj (n.inv_mem ah)⟩
    rw [az.1,Subgroup.mem_bot] at hm;have hu : R=o:=(inv_mul_eq_one.mp hm).symm
    subst hu;have hs : S=W:=mul_left_cancel heq;subst hs;rfl
   rw [← Fintype.card_prod,Fintype.card_congr (Equiv.ofBijective _ V),F]
  have ak : Fintype.card n=15 ∨ Fintype.card l=20 := by
   rcases h4 with ⟨a,ha⟩;rcases h3 with ⟨b,hb⟩
   have aR : a * b = 5 := by nlinarith
   have aA : a=1 ∨ a=5:=Nat.prime_five.eq_one_or_self_of_dvd a ⟨b,aR.symm⟩
   rcases aA with rfl | rfl
   · exact Or.inl (by omega)
   · exact Or.inr (by omega)
  have Q : ∀ (L : Subgroup G) [Fintype L] [Fintype (G ⧸ L)],
   Fintype.card (G ⧸ L) ≤ 4 → 30 ∣ Fintype.card L := by
   intro L _ _ aB;let _ : DecidableEq (G ⧸ L):=Classical.decEq _
   let a4 : G →* Equiv.Perm (G ⧸ L):=MulAction.toPermHom G (G ⧸ L)
   have y : d⁻¹ = Equiv.swap 3 4 * Equiv.swap 2 3 := by
    simp only [d,mul_inv_rev,Equiv.swap_inv]
   obtain ⟨w,hw_eq⟩ : ∃ w : G,w=C * (q * B * q⁻¹):=⟨_,rfl⟩
   have O : w.1=A * (d * e * d⁻¹) := by
    rw [hw_eq,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
   have e0 : w.1 0 = 2 := by rw [O]; simp [y, A, e, d, Equiv.swap_apply_def]
   have e1 : w.1 1 = 4 := by rw [O]; simp [y, A, e, d, Equiv.swap_apply_def]
   have e2 : w.1 2 = 3 := by rw [O]; simp [y, A, e, d, Equiv.swap_apply_def]
   have e3 : w.1 3 = 1 := by rw [O]; simp [y, A, e, d, Equiv.swap_apply_def]
   have e4 : w.1 4 = 0 := by rw [O]; simp [y, A, e, d, Equiv.swap_apply_def]
   have aC : orderOf w=5:=@orderOf_eq_prime _ _ w 5 ⟨Nat.prime_five⟩
    (sxt (by
     rw [Subgroup.coe_pow,pow_succ,pow_succ,pow_succ,pow_succ,pow_one]
     apply c <;> (simp only [Equiv.Perm.mul_apply,e0,e1,e2,e3,e4];rfl)))
    (fun h1 => by
     have h0 : w.1 0=0:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h1) 0
     rw [e0] at h0; exact absurd (congrArg Fin.val h0) (by norm_num))
   have P : ∀ g : G,g * w * g⁻¹ ∈ L := fun g => by
    obtain ⟨z,hz⟩ : ∃ z : G,z=g * w * g⁻¹ := ⟨_,rfl⟩;rw [← hz]
    have ho : orderOf z=5:=hz ▸ ((MulAut.conj g).orderOf_eq w).trans aC
    have aS : orderOf (a4 z) ∣ 5 := by have h := orderOf_map_dvd a4 z; rwa [ho] at h
    have al : orderOf (a4 z) ∣ 24:=dvd_trans orderOf_dvd_card (by
     rw [Fintype.card_perm]
     exact dvd_trans (Nat.factorial_dvd_factorial aB) (by norm_num [Nat.factorial]))
    have h1 : a4 z=1:=orderOf_eq_one_iff.mp (by
     rcases Nat.prime_five.eq_one_or_self_of_dvd _ aS with h | h
     · exact h
     · rw [h] at al;omega)
    have hf:=Equiv.Perm.ext_iff.mp h1 ((1 : G) : G ⧸ L)
    change ((z * 1 : G) : G ⧸ L)=((1 : G) : G ⧸ L) at hf
    simpa only [inv_one,one_mul,mul_one] using QuotientGroup.eq.mp hf.symm
   have am : w ∈ L := by simpa using P 1
   have aT : 5 ∣ Fintype.card L := by
    have:=orderOf_dvd_card (x:=(⟨w,am⟩ : L));rwa [Subgroup.orderOf_mk,aC] at this
   have aD : e⁻¹ = e := by apply c <;> simp [e, Equiv.swap_apply_def]
   have aU : 3 ∣ Fintype.card L := by
    obtain ⟨D,aE⟩ : ∃ D : G,D=w * (B * w * B⁻¹):=⟨_,rfl⟩
    have hv : D.1=w.1 * (e * w.1 * e) := by
     rw [aE,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
     exact congrArg (fun x=>w.1 * (e * w.1 * x)) aD
    have f0 : D.1 0 = 4 := by rw [hv]; simp [e, Equiv.swap_apply_def, e1, e2]
    have f1 : D.1 1 = 1 := by rw [hv]; simp [e, Equiv.swap_apply_def, e3]
    have f2 : D.1 2 = 2 := by rw [hv]; simp [e, Equiv.swap_apply_def, e0]
    have f3 : D.1 3 = 0 := by rw [hv]; simp [e, Equiv.swap_apply_def, e1, e4]
    have f4 : D.1 4 = 3 := by rw [hv]; simp [e, Equiv.swap_apply_def, e2, e4]
    have aV : orderOf D=3:=@orderOf_eq_prime _ _ D 3 ⟨Nat.prime_three⟩
     (sxt (by
      rw [Subgroup.coe_pow,pow_succ,pow_succ,pow_one]
      apply c <;> (simp only [Equiv.Perm.mul_apply,f0,f1,f2,f3,f4];rfl)))
     (fun h1 => by
      have h0 : D.1 0=0:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h1) 0
      rw [f0] at h0; exact absurd (congrArg Fin.val h0) (by norm_num))
    have:=orderOf_dvd_card (x:=(⟨D,aE ▸ L.mul_mem am (P B)⟩ : L))
    rwa [Subgroup.orderOf_mk,aV] at this
   have al : 2 ∣ Fintype.card L := by
    obtain ⟨o,aF⟩ : ∃ o : G,o=w * (q * w * q⁻¹) ^ 2:=⟨_,rfl⟩
    have hv : o.1=w.1 * (d * (w.1 * (w.1 * d⁻¹))) := by
     have hk : q.1=d:=rfl
     rw [aF,Subgroup.coe_mul,Subgroup.coe_pow,sq,Subgroup.coe_mul,Subgroup.coe_mul,
      Subgroup.coe_inv,hk];simp only [mul_assoc,inv_mul_cancel_left]
    have d0 : o.1 0 = 0 := by rw [hv]; simp [y, d, Equiv.swap_apply_def, e0, e2, e4]
    have d1 : o.1 1 = 2 := by rw [hv]; simp [y, d, Equiv.swap_apply_def, e0, e1, e4]
    have d2 : o.1 2 = 1 := by rw [hv]; simp [y, d, Equiv.swap_apply_def, e0, e3, e4]
    have d3 : o.1 3 = 4 := by rw [hv]; simp [y, d, Equiv.swap_apply_def, e1, e2, e3]
    have d4 : o.1 4 = 3 := by rw [hv]; simp [y, d, Equiv.swap_apply_def, e1, e2, e3]
    have aW : orderOf o=2:=@orderOf_eq_prime _ _ o 2 ⟨Nat.prime_two⟩
     (sxt (by
      rw [Subgroup.coe_pow,sq]
      apply c <;> (simp only [Equiv.Perm.mul_apply,d0,d1,d2,d3,d4];rfl)))
     (fun h1 => by
      have h0 : o.1 1=1:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h1) 1
      rw [d1] at h0; exact absurd (congrArg Fin.val h0) (by norm_num))
    have:=orderOf_dvd_card (x:=(⟨o,aF ▸ L.mul_mem am (pow_mem (P q) 2)⟩ : L))
    rwa [Subgroup.orderOf_mk,aW] at this
   exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) al
     (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) aU aT)
  rcases ak with h15 | h20
  · let _ : Fintype (G ⧸ n):=fof (G ⧸ n)
    have hq:=Subgroup.card_eq_card_quotient_mul_card_subgroup n
    simp only [Nat.card_eq_fintype_card] at hq;rw [F,h15] at hq
    have := Q n (by omega); omega
  · let _ : Fintype (G ⧸ l):=fof (G ⧸ l)
    have hq:=Subgroup.card_eq_card_quotient_mul_card_subgroup l
    simp only [Nat.card_eq_fintype_card] at hq;rw [F,h20] at hq
    have := Q l (by omega); omega
 exact ⟨H,K,au,as,I,J,ar,T⟩
private theorem dih_nhopf (k : ℕ) (hk : 2 ≤ k) :
 have _ : NeZero (2 * k) := ⟨by omega⟩
 let H:=Subgroup.zpowers (DihedralGroup.sr (0 : ZMod (2 * k)))
 let d:=Subgroup.zpowers (DihedralGroup.sr (1 : ZMod (2 * k)))
 ∃ h ∈ H,∃ s ∈ d,∀ t ∈ d,∀ h' ∈ H,h * s ≠ t * h' := by
 have _ : NeZero (2 * k) := ⟨by omega⟩
 refine ⟨DihedralGroup.sr 0,Subgroup.mem_zpowers _,
  DihedralGroup.sr 1,Subgroup.mem_zpowers _, ?_⟩
 intro t ht h' g c;rw [DihedralGroup.sr_mul_sr,sub_zero] at c
 have j : t=1 ∨ t=DihedralGroup.sr 1 := by
  cases t with
  | r x => left; rw [(q90 1 x).mp ht]; rfl
  | sr x => right; rw [(q89 1 x).mp ht]
 have l : h'=1 ∨ h'=DihedralGroup.sr 0 := by
  cases h' with
  | r x => left; rw [(q90 0 x).mp g]; rfl
  | sr x => right; rw [(q89 0 x).mp g]
 have e : (1 : ZMod (2 * k)) ≠ 0 := by
  intro h0;have:=congrArg ZMod.val h0
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
 rcases j with rfl | rfl <;> rcases l with rfl | rfl
 · rw [mul_one] at c;exact e (DihedralGroup.r.inj c)
 · rw [one_mul] at c;nomatch c
 · rw [mul_one] at c;nomatch c
 · rw [DihedralGroup.sr_mul_sr,zero_sub] at c
   have h1 : (1 : ZMod (2 * k)) + 1=0 := by
    have:=congrArg (· + 1) (DihedralGroup.r.inj c);simpa using this
   have h2 : ((2 : ℕ) : ZMod (2 * k)) = 0 := by simpa [one_add_one_eq_two] using h1
   have i : 2 * k ∣ 2:=(ZMod.natCast_eq_zero_iff 2 (2 * k)).mp h2
   have n : 2 * k ≤ 2 := Nat.le_of_dvd (by omega) i; omega
end Part4All
/-- A unitary `G`-graded `(L₁, L₂)`-equivariant finite-dimensional complex Hilbert bundle,
represented as the range of a grade-preserving biequivariant orthogonal projection `proj` on
`Idx → ℂ` with commuting permutation actions `actL` of `L₁` and `actR` of `L₂`. -/
structure GroupGradedBimod (G : Type) [Group G] (L₁ L₂ : Subgroup G) where
  /-- Finite orthonormal basis index type of the ambient Hilbert space. -/
  Idx : Type
  /-- Finiteness of `Idx`. -/
  instFintype : Fintype Idx
  /-- Decidable equality on `Idx`. -/
  instDecidableEq : DecidableEq Idx
  /-- `G`-grading of ambient basis vectors. -/
  grade : Idx → G
  /-- Left unitary permutation action of `L₁` on `Idx`. -/
  actL : L₁ → Idx → Idx
  /-- Identity law for `actL`. -/
  actL_one : ∀ i, actL 1 i = i
  /-- Multiplicativity of `actL`. -/
  actL_mul : ∀ a₁ a₂ i, actL (a₁ * a₂) i = actL a₁ (actL a₂ i)
  /-- Left-covariant grading under `actL`. -/
  actL_grade : ∀ a i, grade (actL a i) = a.1 * grade i
  /-- Right unitary permutation action of `L₂` on `Idx`. -/
  actR : L₂ → Idx → Idx
  /-- Identity law for `actR`. -/
  actR_one : ∀ i, actR 1 i = i
  /-- Multiplicativity of `actR`. -/
  actR_mul : ∀ b₁ b₂ i, actR (b₁ * b₂) i = actR b₂ (actR b₁ i)
  /-- Right-covariant grading under `actR`. -/
  actR_grade : ∀ b i, grade (actR b i) = grade i * b.1
  /-- Commutativity of `actL` and `actR`. -/
  actL_actR : ∀ a b i, actL a (actR b i) = actR b (actL a i)
  /-- Matrix entries of the orthogonal projection defining the bundle subspace. -/
  proj : Idx → Idx → ℂ
  /-- Idempotency `P² = P`. -/
  proj_idem : let _ := instFintype; ∀ i k, ∑ j : Idx, proj i j * proj j k = proj i k
  /-- Self-adjointness `P⋆ = P`. -/
  proj_adj : ∀ i j, star (proj i j) = proj j i
  /-- Preservation of `G`-grading by `proj`. -/
  proj_grade : ∀ i j, proj i j ≠ 0 → grade i = grade j
  /-- `L₁`-equivariance of `proj`. -/
  proj_actL : ∀ a i j, proj (actL a i) (actL a j) = proj i j
  /-- `L₂`-equivariance of `proj`. -/
  proj_actR : ∀ b i j, proj (actR b i) (actR b j) = proj i j

/-- A grade-preserving `(L₁, L₂)`-biequivariant bounded linear intertwiner between unitary
`G`-graded equivariant Hilbert bundles (`mat = P₂ · mat = mat · P₁`). -/
structure GroupGradedHom {G : Type} [Group G] {L₁ L₂ : Subgroup G}
    (E₁ E₂ : GroupGradedBimod G L₁ L₂) where
  /-- Matrix entries `mat j i` from `E₁` to `E₂`. -/
  mat : E₂.Idx → E₁.Idx → ℂ
  /-- Support on the range of `E₁.proj`. -/
  mat_proj_right : let _ := E₁.instFintype; ∀ j i, ∑ k : E₁.Idx, mat j k * E₁.proj k i = mat j i
  /-- Image in the range of `E₂.proj`. -/
  proj_mat_left : let _ := E₂.instFintype; ∀ j i, ∑ k : E₂.Idx, E₂.proj j k * mat k i = mat j i
  /-- Preservation of `G`-grading. -/
  mat_grade : ∀ j i, mat j i ≠ 0 → E₂.grade j = E₁.grade i
  /-- Left `L₁`-equivariance. -/
  mat_actL : ∀ a j i, mat (E₂.actL a j) (E₁.actL a i) = mat j i
  /-- Right `L₂`-equivariance. -/
  mat_actR : ∀ b j i, mat (E₂.actR b j) (E₁.actR b i) = mat j i

/-- The `(H, K)` double coset `H g K = { h g k | h ∈ H, k ∈ K }` in a group `G`. -/
def doubleCosetSet {G : Type} [Group G] (H K : Subgroup G) (g : G) : Set G :=
  { y : G | ∃ h ∈ H, ∃ k ∈ K, h * g * k = y }

/-- The conjugate-intersection subgroup `H ∩ g K g⁻¹ ≤ G`. -/
def conjInterSubgroup {G : Type} [Group G] (H K : Subgroup G) (g : G) : Subgroup G :=
  H ⊓ K.map (MulEquiv.toMonoidHom (MulAut.conj g))

/-- A canonical spherical rigid `C⋆`-2-category of finite-dimensional unitary `G`-graded
biequivariant Hilbert bundles over subgroups of a finite group `G` (uniquely determined up to
unitary 2-equivalence), equipped with subgroup restriction and induction 1-morphisms and trivial
double-coset 1-morphisms. -/
structure GroupSubgroup2Cat (G : Type) [Group G] [Fintype G] where
  /-- Underlying spherical rigid `C⋆`-2-category. -/
  cat : RigidCStar2Cat
  /-- Subgroup object assignment `L ↦ R^L`. -/
  obj : Subgroup G → cat.Obj
  /-- Embedding of finite-dimensional unitary `G`-graded `L₁`-`L₂` bundles as 1-morphisms. -/
  bimod : {L₁ L₂ : Subgroup G} → GroupGradedBimod G L₁ L₂ → cat.Hom1 (obj L₁) (obj L₂)
  /-- Embedding of `G`-graded bundle intertwiners as 2-morphisms. -/
  hom : {L₁ L₂ : Subgroup G} → {E₁ E₂ : GroupGradedBimod G L₁ L₂} →
    GroupGradedHom E₁ E₂ → cat.Hom2 (bimod E₁) (bimod E₂)
  /-- Bijectivity on 0-cells. -/
  obj_bijective : Function.Bijective obj
  /-- Essential surjectivity on 1-morphisms. -/
  bimod_surjective : ∀ {L₁ L₂ : Subgroup G} (X : cat.Hom1 (obj L₁) (obj L₂)),
    ∃ E : GroupGradedBimod G L₁ L₂, cat.UnitarilyIso (bimod E) X
  /-- Fullness and faithfulness on 2-morphisms. -/
  hom_bijective : ∀ {L₁ L₂ : Subgroup G} (E₁ E₂ : GroupGradedBimod G L₁ L₂),
    Function.Bijective (@hom L₁ L₂ E₁ E₂)
  /-- Preservation of identity 2-morphisms. -/
  hom_id2 : ∀ {L₁ L₂ : Subgroup G} (E : GroupGradedBimod G L₁ L₂) (e : GroupGradedHom E E),
    (∀ j i, e.mat j i = E.proj j i) → hom e = cat.id2 (bimod E)
  /-- Preservation of vertical composition. -/
  hom_vcomp : ∀ {L₁ L₂ : Subgroup G} {E₁ E₂ E₃ : GroupGradedBimod G L₁ L₂}
    (f : GroupGradedHom E₁ E₂) (g : GroupGradedHom E₂ E₃) (fg : GroupGradedHom E₁ E₃),
    (let _ := E₂.instFintype; ∀ k i, fg.mat k i = ∑ j : E₂.Idx, g.mat k j * f.mat j i) →
    hom fg = cat.vcomp (hom f) (hom g)
  /-- Preservation of dagger adjoints. -/
  hom_dag : ∀ {L₁ L₂ : Subgroup G} {E₁ E₂ : GroupGradedBimod G L₁ L₂}
    (f : GroupGradedHom E₁ E₂) (fd : GroupGradedHom E₂ E₁),
    (∀ i j, fd.mat i j = star (f.mat j i)) → hom fd = cat.dag (hom f)
  /-- Additivity on 2-morphisms. -/
  hom_add : ∀ {L₁ L₂ : Subgroup G} {E₁ E₂ : GroupGradedBimod G L₁ L₂}
    (f g fg : GroupGradedHom E₁ E₂),
    (∀ j i, fg.mat j i = f.mat j i + g.mat j i) → hom fg = hom f + hom g
  /-- Complex linearity on 2-morphisms. -/
  hom_smul : ∀ {L₁ L₂ : Subgroup G} {E₁ E₂ : GroupGradedBimod G L₁ L₂}
    (z : ℂ) (f zf : GroupGradedHom E₁ E₂),
    (∀ j i, zf.mat j i = z * f.mat j i) → hom zf = z • hom f
  /-- Exact Longo-Roberts dimension `d(bimod E) = (∑_i Re P_{i,i}) / √(|L₁| · |L₂|)`. -/
  qdim_bimod : ∀ {L₁ L₂ : Subgroup G} (E : GroupGradedBimod G L₁ L₂)
    (i₁ : Fintype L₁) (i₂ : Fintype L₂),
    let _ := E.instFintype; let _ := i₁; let _ := i₂
    cat.qdim (bimod E) = (∑ i : E.Idx, (E.proj i i).re) /
        Real.sqrt ((Fintype.card L₁ : ℝ) * (Fintype.card L₂ : ℝ))
  /-- Unitary characterization of unit 1-morphisms as regular `L`-bundles. -/
  one1_iso : ∀ (L : Subgroup G) (E : GroupGradedBimod G L L) (e : E.Idx ≃ L),
    (∀ i, E.grade i = (e i).1) →
    (∀ a i, e (E.actL a i) = a * e i) →
    (∀ b i, e (E.actR b i) = e i * b) →
    (∀ i j, (i = j → E.proj i j = 1) ∧ (i ≠ j → E.proj i j = 0)) →
    cat.UnitarilyIso (cat.one1 (obj L)) (bimod E)
  /-- Unitary characterization of balanced horizontal composition over `L₂`. -/
  comp1_iso : ∀ {L₁ L₂ L₃ : Subgroup G} (E₁ : GroupGradedBimod G L₁ L₂)
    (E₂ : GroupGradedBimod G L₂ L₃) (E₁₂ : GroupGradedBimod G L₁ L₃)
    (i₂ : Fintype L₂) (e : E₁₂.Idx ≃ E₁.Idx × E₂.Idx),
    (∀ p, E₁₂.grade p = E₁.grade (e p).1 * E₂.grade (e p).2) →
    (∀ a p, e (E₁₂.actL a p) = (E₁.actL a (e p).1, (e p).2)) →
    (∀ c p, e (E₁₂.actR c p) = ((e p).1, E₂.actR c (e p).2)) →
    (let _ := i₂; ∀ p q, E₁₂.proj p q = (Fintype.card L₂ : ℂ)⁻¹ *
      ∑ l : L₂, E₁.proj (e p).1 (E₁.actR l⁻¹ (e q).1) * E₂.proj (e p).2 (E₂.actL l (e q).2)) →
    cat.UnitarilyIso (cat.comp1 (bimod E₁) (bimod E₂)) (bimod E₁₂)
  /-- Unitary characterization of conjugate 1-morphisms. -/
  conj1_iso : ∀ {L₁ L₂ : Subgroup G} (E : GroupGradedBimod G L₁ L₂)
    (Ec : GroupGradedBimod G L₂ L₁) (e : Ec.Idx ≃ E.Idx),
    (∀ i, Ec.grade i = (E.grade (e i))⁻¹) →
    (∀ b i, e (Ec.actL b i) = E.actR b⁻¹ (e i)) →
    (∀ a i, e (Ec.actR a i) = E.actL a⁻¹ (e i)) →
    (∀ i j, Ec.proj i j = star (E.proj (e i) (e j))) →
    cat.UnitarilyIso (cat.conj1 (bimod E)) (bimod Ec)
  /-- Canonical subgroup restriction 1-morphism `R^{L₁} → R^{L₂}` for `L₂ ≤ L₁`. -/
  res : {L₁ L₂ : Subgroup G} → L₂ ≤ L₁ → cat.Hom1 (obj L₁) (obj L₂)
  /-- Characterization of `res hL` as the regular `L₁`-bundle with restricted right `L₂`-action. -/
  res_spec : ∀ {L₁ L₂ : Subgroup G} (hL : L₂ ≤ L₁) (E : GroupGradedBimod G L₁ L₂) (e : E.Idx ≃ L₁),
    (∀ i, E.grade i = (e i).1) →
    (∀ a i, e (E.actL a i) = a * e i) →
    (∀ b i, (e (E.actR b i)).1 = (e i).1 * b.1) →
    (∀ i j, (i = j → E.proj i j = 1) ∧ (i ≠ j → E.proj i j = 0)) →
    cat.UnitarilyIso (bimod E) (res hL)
  /-- Canonical subgroup induction 1-morphism `R^{L₁} → R^{L₂}` for `L₁ ≤ L₂`. -/
  ind : {L₁ L₂ : Subgroup G} → L₁ ≤ L₂ → cat.Hom1 (obj L₁) (obj L₂)
  /-- Characterization of `ind hL` as the regular `L₂`-bundle with restricted left `L₁`-action. -/
  ind_spec : ∀ {L₁ L₂ : Subgroup G} (hL : L₁ ≤ L₂) (E : GroupGradedBimod G L₁ L₂) (e : E.Idx ≃ L₂),
    (∀ i, E.grade i = (e i).1) →
    (∀ a i, (e (E.actL a i)).1 = a.1 * (e i).1) →
    (∀ b i, e (E.actR b i) = e i * b) →
    (∀ i j, (i = j → E.proj i j = 1) ∧ (i ≠ j → E.proj i j = 0)) →
    cat.UnitarilyIso (bimod E) (ind hL)
  /-- Nonvanishing of the Bisch-Haagerup generating 1-morphism `res (⊥ ≤ H) ⊗ ind (⊥ ≤ K)`. -/
  bh_nonzero : ∀ (H K : Subgroup G),
    cat.IsNonzero1 (cat.comp1 (res (bot_le : ⊥ ≤ H)) (ind (bot_le : ⊥ ≤ K)))
  /-- Canonical trivial double-coset `H`-`K` 1-morphism supported on `doubleCosetSet H K g`. -/
  bhTrivOdd : (H K : Subgroup G) → G → cat.Hom1 (obj H) (obj K)
  /-- Characterization of `bhTrivOdd H K g` as the trivial bundle on `doubleCosetSet H K g`. -/
  bhTrivOdd_spec : ∀ (H K : Subgroup G) (g : G) (E : GroupGradedBimod G H K)
    (e : E.Idx ≃ { y : G // y ∈ doubleCosetSet H K g }),
    (∀ i, E.grade i = (e i).1) →
    (∀ a i, (e (E.actL a i)).1 = a.1 * (e i).1) →
    (∀ b i, (e (E.actR b i)).1 = (e i).1 * b.1) →
    (∀ i j, (i = j → E.proj i j = 1) ∧ (i ≠ j → E.proj i j = 0)) →
    cat.UnitarilyIso (bimod E) (bhTrivOdd H K g)

/-- The Bisch-Haagerup subfactor inclusion `R^H ⊂ R ⋊ K` (realized inside `U.cat` by the
generating 1-morphism `res (⊥ ≤ H) ⊗ ind (⊥ ≤ K)` of statistical dimension `√(|H| · |K|)`). -/
def GroupSubgroup2Cat.bischHaagerupSubfactor {G : Type} [Group G] [Fintype G]
    (U : GroupSubgroup2Cat G) (H K : Subgroup G) : SubfactorInclusion U.cat :=
  ⟨U.obj H, U.obj K, U.cat.comp1 (U.res bot_le) (U.ind bot_le), U.bh_nonzero H K⟩

/-- The `D₅^{(1)}` Bisch-Haagerup subfactor inclusion `R^{⟨(0 1)⟩} ⊂ R ⋊ ⟨(1 2)⟩` associated to
`S₃ = Equiv.Perm (Fin 3)` (irreducible, exact depth `3`, integer index `4`, not Kac-coideal). -/
def GroupSubgroup2Cat.s3D5Subfactor (U : GroupSubgroup2Cat (Equiv.Perm (Fin 3))) :
    SubfactorInclusion U.cat :=
  U.bischHaagerupSubfactor (Subgroup.zpowers (Equiv.swap 0 1)) (Subgroup.zpowers (Equiv.swap 1 2))

/-- The index-4 dihedral Bisch-Haagerup subfactor inclusion `R^{⟨sr 0⟩} ⊂ R ⋊ ⟨sr 1⟩` associated
to `DihedralGroup m`. -/
def GroupSubgroup2Cat.dihedralBischHaagerup {m : ℕ} [NeZero m]
    (U : GroupSubgroup2Cat (DihedralGroup m)) : SubfactorInclusion U.cat :=
  U.bischHaagerupSubfactor (Subgroup.zpowers (DihedralGroup.sr 0))
    (Subgroup.zpowers (DihedralGroup.sr 1))
section Group2Cat
private abbrev GGB := GroupGradedBimod
private abbrev GGH := @GroupGradedHom
private theorem q91 {G : Type} [Group G] {c d : Subgroup G}
 {E₁ E₂ : GGB G c d} {f g : GGH E₁ E₂}
 (h : ∀ j i, f.mat j i = g.mat j i) : f = g := by
 cases f;cases g;simp only [GroupGradedHom.mk.injEq];funext j i;exact h j i
private theorem ggALi {G : Type} [Group G] {c d : Subgroup G}
 (E : GGB G c d) (a : c) (i : E.Idx) :
 E.actL a⁻¹ (E.actL a i) = i ∧ E.actL a (E.actL a⁻¹ i) = i :=
 ⟨by rw [← E.actL_mul, imc, E.actL_one],
  by rw [← E.actL_mul, mic, E.actL_one]⟩
private theorem ggARi {G : Type} [Group G] {d c : Subgroup G}
 (E : GGB G d c) (b : c) (i : E.Idx) :
 E.actR b⁻¹ (E.actR b i) = i ∧ E.actR b (E.actR b⁻¹ i) = i :=
 ⟨by rw [← E.actR_mul, mic, E.actR_one],
  by rw [← E.actR_mul, imc, E.actR_one]⟩
private def ggALE {G : Type} [Group G] {c d : Subgroup G}
 (E : GGB G c d) (a : c) : E.Idx ≃ E.Idx where
 toFun:=E.actL a
 invFun:=E.actL a⁻¹
 left_inv i:=(ggALi E a i).1
 right_inv i:=(ggALi E a i).2
private def ggARE {G : Type} [Group G] {d c : Subgroup G}
 (E : GGB G d c) (b : c) : E.Idx ≃ E.Idx where
 toFun:=E.actR b
 invFun:=E.actR b⁻¹
 left_inv i:=(ggARi E b i).1
 right_inv i:=(ggARi E b i).2
private instance ggACG {G : Type} [Group G] {c d : Subgroup G}
 (E₁ E₂ : GGB G c d) : AddCommGroup (GGH E₁ E₂) where
 zero := ⟨fun _ _ => 0, fun _ _ => by simp, fun _ _ => by simp,
  fun _ _ h=>absurd rfl h,fun _ _ _=>rfl,fun _ _ _=>rfl⟩
 add f g :=
  { mat := fun j i=>f.mat j i + g.mat j i
    mat_proj_right := fun j i => by
      let _:=E₁.instFintype;simp only [add_mul,fsa,f.mat_proj_right,g.mat_proj_right]
    proj_mat_left := fun j i => by
      let _:=E₂.instFintype;simp only [mul_add,fsa,f.proj_mat_left,g.proj_mat_left]
    mat_grade := fun j i h => by
      by_cases hf : f.mat j i=0
      · exact g.mat_grade j i fun hg => h (by simp [hf, hg])
      · exact f.mat_grade j i hf
    mat_actL := fun a j i => by rw [f.mat_actL, g.mat_actL]
    mat_actR := fun b j i => by rw [f.mat_actR, g.mat_actR] }
 neg f :=
  { mat := fun j i => -f.mat j i
    mat_proj_right := fun j i => by
      let _:=E₁.instFintype;simp only [neg_mul,Finset.sum_neg_distrib,f.mat_proj_right]
    proj_mat_left := fun j i => by
      let _:=E₂.instFintype;simp only [mul_neg,Finset.sum_neg_distrib,f.proj_mat_left]
    mat_grade := fun j i h=>f.mat_grade j i (neg_ne_zero.mp h)
    mat_actL := fun a j i => by rw [f.mat_actL]
    mat_actR := fun b j i => by rw [f.mat_actR] }
 nsmul n f:=⟨fun j i=>n • f.mat j i,fun j i => by
  let _:=E₁.instFintype;simp [nsmul_eq_mul,mac, ← fms,f.mat_proj_right],
  fun j i => by
   let _:=E₂.instFintype
   simp [nsmul_eq_mul,mul_left_comm, ← fms,f.proj_mat_left],
  fun j i h => f.mat_grade j i fun h0 => h (by simp [h0]),
  fun a j i => by simp [f.mat_actL], fun b j i => by simp [f.mat_actR]⟩
 nsmul_zero _:=q91 fun _ _=>zero_nsmul _
 nsmul_succ n _:=q91 fun _ _=>succ_nsmul _ n
 zsmul n f:=⟨fun j i=>n • f.mat j i,fun j i => by
  let _:=E₁.instFintype;simp [zsmul_eq_mul,mac, ← fms,f.mat_proj_right],
  fun j i => by
   let _:=E₂.instFintype
   simp [zsmul_eq_mul,mul_left_comm, ← fms,f.proj_mat_left],
  fun j i h => f.mat_grade j i fun h0 => h (by simp [h0]),
  fun a j i => by simp [f.mat_actL], fun b j i => by simp [f.mat_actR]⟩
 zsmul_zero' _:=q91 fun _ _=>zero_zsmul _
 zsmul_succ' n _:=q91 fun _ _=>SubNegMonoid.zsmul_succ' n _
 zsmul_neg' n _:=q91 fun _ _=>SubNegMonoid.zsmul_neg' n _
 add_assoc _ _ _:=q91 fun _ _=>aac _ _ _
 zero_add _:=q91 fun _ _=>zad _
 add_zero _:=q91 fun _ _=>azr _
 neg_add_cancel _:=q91 fun _ _=>neg_add_cancel _
 add_comm _ _:=q91 fun _ _=>acm _ _
private noncomputable instance ggMod {G : Type} [Group G] {d e : Subgroup G}
 (E₁ E₂ : GGB G d e) : Module ℂ (GGH E₁ E₂) :=
 { smul := fun c f =>
     { mat := fun j i=>c * f.mat j i
       mat_proj_right := fun j i => by
         let _:=E₁.instFintype
         simp_rw [mac, ← fms,f.mat_proj_right]
       proj_mat_left := fun j i => by
         let _:=E₂.instFintype
         simp_rw [mul_left_comm (E₂.proj j _) c _, ← fms,f.proj_mat_left]
       mat_grade := fun j i h=>f.mat_grade j i (right_ne_zero_of_mul h)
       mat_actL := fun a j i => by rw [f.mat_actL]
       mat_actR := fun b j i => by rw [f.mat_actR] }
   one_smul := fun _=>q91 fun _ _=>omu _
   mul_smul := fun _ _ _=>q91 fun _ _=>mac _ _ _
   smul_zero := fun _=>q91 fun _ _=>muz _
   smul_add := fun _ _ _=>q91 fun _ _=>mul_add _ _ _
   add_smul := fun _ _ _=>q91 fun _ _=>add_mul _ _ _
   zero_smul := fun _=>q91 fun _ _=>zmu _ }
private theorem ggFD {G : Type} [Group G] {d e : Subgroup G} (E₁ E₂ : GGB G d e) :
 @FiniteDimensional ℂ (GGH E₁ E₂) _
  (ggACG E₁ E₂) (ggMod E₁ E₂) := by
 let _:=ggACG E₁ E₂;let _:=ggMod E₁ E₂;let _:=E₁.instFintype;let _:=E₂.instFintype
 let c : GGH E₁ E₂ →ₗ[ℂ] (E₂.Idx → E₁.Idx → ℂ) :=
  { toFun:=GroupGradedHom.mat,map_add' := fun _ _=>rfl,map_smul' := fun _ _=>rfl }
 exact FiniteDimensional.of_injective c fun _ _ h=>q91 fun j i=>congrFun (congrFun h j) i
private def ggId {G : Type} [Group G] {c d : Subgroup G} (E : GGB G c d) : GGH E E :=
 ⟨E.proj,E.proj_idem,E.proj_idem,E.proj_grade,E.proj_actL,E.proj_actR⟩
private def ggVc {G : Type} [Group G] {d e : Subgroup G}
 {E₁ E₂ c : GGB G d e}
 (f : GGH E₁ E₂) (g : GGH E₂ c) : GGH E₁ c :=
 let _:=E₂.instFintype
 { mat := fun k i=>∑ j : E₂.Idx,g.mat k j * f.mat j i
   mat_proj_right := fun k i => by
     let _:=E₁.instFintype
     calc ∑ m : E₁.Idx, (∑ j : E₂.Idx, g.mat k j * f.mat j m) * E₁.proj m i
         = ∑ j : E₂.Idx,g.mat k j * (∑ m : E₁.Idx,f.mat j m * E₁.proj m i) := by
           simp_rw [fsm,mac,fms];exact fcm
       _ = ∑ j : E₂.Idx, g.mat k j * f.mat j i := by simp_rw [f.mat_proj_right]
   proj_mat_left := fun k i => by
     let _:=c.instFintype
     calc ∑ m : c.Idx, c.proj k m * (∑ j : E₂.Idx, g.mat m j * f.mat j i)
         = ∑ j : E₂.Idx,(∑ m : c.Idx,c.proj k m * g.mat m j) * f.mat j i := by
           simp_rw [fms, ← mac,fsm];exact fcm
       _ = ∑ j : E₂.Idx, g.mat k j * f.mat j i := by simp_rw [g.proj_mat_left]
   mat_grade := fun k i h => by
     obtain ⟨j,_,hj⟩:=fez h
     exact (g.mat_grade k j (left_ne_zero_of_mul hj)).trans
       (f.mat_grade j i (right_ne_zero_of_mul hj))
   mat_actL := fun a k i => by
     rw [← esc (ggALE E₂ a)]
     exact fsc rfl fun j _ => by
       dsimp [ggALE];rw [g.mat_actL,f.mat_actL]
   mat_actR := fun b k i => by
     rw [← esc (ggARE E₂ b)]
     exact fsc rfl fun j _ => by
       dsimp [ggARE];rw [g.mat_actR,f.mat_actR] }
private def ggDg {G : Type} [Group G] {c d : Subgroup G}
 {E₁ E₂ : GGB G c d} (f : GGH E₁ E₂) : GGH E₂ E₁ where
 mat i j:=star (f.mat j i)
 mat_proj_right i j := by
  let _:=E₂.instFintype;have:=cga star (f.proj_mat_left j i)
  simp only [ssm,smu,E₂.proj_adj] at this;simpa only [mcm] using this
 proj_mat_left i j := by
  let _:=E₁.instFintype;have:=cga star (f.mat_proj_right j i)
  simp only [ssm,smu,E₁.proj_adj] at this;simpa only [mcm] using this
 mat_grade i j h:=(f.mat_grade j i (star_ne_zero.mp h)).symm
 mat_actL a i j := by rw [f.mat_actL]
 mat_actR b i j := by rw [f.mat_actR]
private theorem q92 {G : Type} [Group G] {d e : Subgroup G} (E : GGB G d e) :
 let _ := E.instFintype
 (∀ i,0 ≤ (E.proj i i).re) ∧
 (0 ≤ ∑ i : E.Idx,(E.proj i i).re) ∧
 (∑ i : E.Idx,E.proj i i=((∑ i : E.Idx,(E.proj i i).re : ℝ) : ℂ)) := by
 let _:=E.instFintype
 have c : ∀ i : E.Idx,E.proj i i=((∑ j : E.Idx,Complex.normSq (E.proj i j) : ℝ) : ℂ) := by
  intro i;rw [← E.proj_idem i i,Complex.ofReal_sum];refine fsc rfl fun j _ => ?_
  rw [← E.proj_adj i j,csd,Complex.mul_conj]
 have g : ∀ i : E.Idx,0 ≤ (E.proj i i).re := fun i => by
  rw [c i,cre];exact Finset.sum_nonneg fun j _=>Complex.normSq_nonneg _
 refine ⟨g,Finset.sum_nonneg fun i _=>g i, ?_⟩
 rw [Complex.ofReal_sum];refine fsc rfl fun i _ => ?_
 rw [c i,cre]
private abbrev ggZero {G : Type} [Group G] (L₁ L₂ : Subgroup G) : GGB G L₁ L₂ where
 Idx:=Empty
 instFintype:=inferInstance
 instDecidableEq:=instDecidableEqEmpty
 grade:=Empty.elim
 actL _:=Empty.elim
 actL_one i:=i.elim
 actL_mul _ _ i:=i.elim
 actL_grade _ i:=i.elim
 actR _:=Empty.elim
 actR_one i:=i.elim
 actR_mul _ _ i:=i.elim
 actR_grade _ i:=i.elim
 actL_actR _ _ i:=i.elim
 proj:=Empty.elim
 proj_idem i:=i.elim
 proj_adj i:=i.elim
 proj_grade i:=i.elim
 proj_actL _ i:=i.elim
 proj_actR _ i:=i.elim
private noncomputable abbrev ggOne {G : Type} [Group G] [Fintype G] [DecidableEq G]
 (L : Subgroup G) : GGB G L L where
 Idx:=L
 instFintype:=fof L
 instDecidableEq:=inferInstance
 grade l:=l.1
 actL a l:=a * l
 actL_one:=omu
 actL_mul:=mac
 actL_grade _ _:=rfl
 actR b l:=l * b
 actR_one:=muo
 actR_mul a b l:=(mac l a b).symm
 actR_grade _ _:=rfl
 actL_actR a b l:=(mac a l b).symm
 proj l₁ l₂:=if l₁=l₂ then 1 else 0
 proj_idem l₁ l₂ := by simp
 proj_adj l₁ l₂ := by by_cases h : l₁ = l₂ <;> simp [h, eq_comm]
 proj_grade l₁ l₂ h:=cga sbv (cnn.mp fun he=>h (if_neg he))
 proj_actL a l₁ l₂ := by simp
 proj_actR b l₁ l₂ := by simp
private abbrev q93 {G : Type} [Group G] {L₁ L₂ : Subgroup G} (E₁ E₂ : GGB G L₁ L₂) : GGB G L₁ L₂ :=
 { Idx:=E₁.Idx ⊕ E₂.Idx,instFintype:=@instFintypeSum _ _ E₁.instFintype E₂.instFintype
   instDecidableEq:=@instDecidableEqSum _ _ E₁.instDecidableEq E₂.instDecidableEq
   grade:=Sum.elim E₁.grade E₂.grade
   actL := fun a=>Sum.map (E₁.actL a) (E₂.actL a)
   actL_one := fun i => by cases i <;> simp [E₁.actL_one, E₂.actL_one]
   actL_mul := fun a b i => by cases i <;> simp [E₁.actL_mul, E₂.actL_mul]
   actL_grade := fun a i => by cases i <;> simp [E₁.actL_grade, E₂.actL_grade]
   actR := fun b=>Sum.map (E₁.actR b) (E₂.actR b)
   actR_one := fun i => by cases i <;> simp [E₁.actR_one, E₂.actR_one]
   actR_mul := fun a b i => by cases i <;> simp [E₁.actR_mul, E₂.actR_mul]
   actR_grade := fun b i => by cases i <;> simp [E₁.actR_grade, E₂.actR_grade]
   actL_actR := fun a b i => by cases i <;> simp [E₁.actL_actR, E₂.actL_actR]
   proj := fun i j => match i, j with
     | Sum.inl i₁, Sum.inl j₁ => E₁.proj i₁ j₁
     | Sum.inr i₂, Sum.inr j₂ => E₂.proj i₂ j₂
     | _, _ => 0
   proj_idem := fun i k => by
     let _:=E₁.instFintype;let _:=E₂.instFintype;rw [Fintype.sum_sum_type]
     cases i <;> cases k <;> simp [E₁.proj_idem,E₂.proj_idem]
   proj_adj := fun i j => by cases i <;> cases j <;> simp [E₁.proj_adj, E₂.proj_adj]
   proj_grade := fun i j h => by
     cases i <;> cases j
     · exact E₁.proj_grade _ _ h
     · exact absurd rfl h
     · exact absurd rfl h
     · exact E₂.proj_grade _ _ h
   proj_actL := fun a i j => by cases i <;> cases j <;> simp [E₁.proj_actL, E₂.proj_actL]
   proj_actR := fun b i j => by cases i <;> cases j <;> simp [E₁.proj_actR, E₂.proj_actR] }
private noncomputable def ggCP {G : Type} [Group G] [Fintype G]
 {d c e : Subgroup G} (E₁ : GGB G d c) (E₂ : GGB G c e)
 (p q : E₁.Idx × E₂.Idx) : ℂ :=
 let _:=fof c
 (Fintype.card c : ℂ)⁻¹ * ∑ l : c,E₁.proj p.1 (E₁.actR l⁻¹ q.1) * E₂.proj p.2 (E₂.actL l q.2)
private noncomputable abbrev q94 {G : Type} [Group G] [Fintype G]
 {L₁ L₂ L₃ : Subgroup G} (E₁ : GGB G L₁ L₂) (E₂ : GGB G L₂ L₃) :
 GGB G L₁ L₃ :=
 { Idx:=E₁.Idx × E₂.Idx,instFintype:=@instFintypeProd _ _ E₁.instFintype E₂.instFintype
   instDecidableEq:=@instDecidableEqProd _ _ E₁.instDecidableEq E₂.instDecidableEq
   grade := fun p=>E₁.grade p.1 * E₂.grade p.2
   actL := fun a p=>(E₁.actL a p.1,p.2)
   actL_one := fun p=>pex (E₁.actL_one p.1) rfl
   actL_mul := fun a b p=>pex (E₁.actL_mul a b p.1) rfl
   actL_grade := fun a p => by dsimp; rw [E₁.actL_grade, mac]
   actR := fun c p=>(p.1,E₂.actR c p.2)
   actR_one := fun p=>pex rfl (E₂.actR_one p.2)
   actR_mul := fun a b p=>pex rfl (E₂.actR_mul a b p.2)
   actR_grade := fun c p => by dsimp; rw [E₂.actR_grade, mac]
   actL_actR := fun _ _ _=>rfl
   proj:=ggCP E₁ E₂
   proj_idem := fun p r => by
     let _:=E₁.instFintype;let _:=E₂.instFintype;let _:=fof L₂;dsimp only [ggCP]
     have hc : (Fintype.card L₂ : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
     simp_rw [mul_mul_mul_comm ((Fintype.card L₂ : ℂ)⁻¹) _ ((Fintype.card L₂ : ℂ)⁻¹) _, ← fms,
       fsp]
     have hbody : ∑ q₁ : E₁.Idx,∑ q₂ : E₂.Idx,
         (∑ l₁ : L₂,E₁.proj p.1 (E₁.actR l₁⁻¹ q₁) * E₂.proj p.2 (E₂.actL l₁ q₂)) *
         (∑ l₂ : L₂,E₁.proj q₁ (E₁.actR l₂⁻¹ r.1) * E₂.proj q₂ (E₂.actL l₂ r.2)) =
         (Fintype.card L₂ : ℂ) *
         ∑ l : L₂,E₁.proj p.1 (E₁.actR l⁻¹ r.1) * E₂.proj p.2 (E₂.actL l r.2) := by
       simp_rw [fsm,fms];rw [fcm (s:=Finset.univ) (t:=Finset.univ)]
       trans ∑ l₁ : L₂,∑ l₂ : L₂,
         (∑ q₁ : E₁.Idx,E₁.proj p.1 (E₁.actR l₁⁻¹ q₁) * E₁.proj q₁ (E₁.actR l₂⁻¹ r.1)) *
         (∑ q₂ : E₂.Idx,E₂.proj p.2 (E₂.actL l₁ q₂) * E₂.proj q₂ (E₂.actL l₂ r.2))
       · simp_rw [← Fintype.sum_prod_type']
         refine (esc
           { toFun := fun y : (L₂ × L₂) × (E₁.Idx × E₂.Idx)=>(y.2.2,(y.2.1,(y.1.1,y.1.2)))
             invFun := fun x : E₂.Idx × (E₁.Idx × (L₂ × L₂))=>((x.2.2.1,x.2.2.2),(x.2.1,x.1))
             left_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩=>rfl
             right_inv := fun ⟨_,⟨_,⟨_,_⟩⟩⟩=>rfl } _).symm.trans ?_
         dsimp only [Equiv.coe_fn_mk]
         simp_rw [fsp,fsm,fms]
         exact fsc rfl fun l₁ _=>fsc rfl fun l₂ _ =>
           fsc rfl fun q₁ _ => fsc rfl fun q₂ _ => by ring
       have h1 : ∀ l₁ l₂ : L₂,
           ∑ q₁ : E₁.Idx,E₁.proj p.1 (E₁.actR l₁⁻¹ q₁) * E₁.proj q₁ (E₁.actR l₂⁻¹ r.1) =
             E₁.proj p.1 (E₁.actR (l₁ * l₂)⁻¹ r.1) := fun l₁ l₂ => by
         calc _ = ∑ q₁ : E₁.Idx, E₁.proj p.1 (E₁.actR l₁⁻¹ q₁) *
               E₁.proj (E₁.actR l₁⁻¹ q₁) (E₁.actR l₁⁻¹ (E₁.actR l₂⁻¹ r.1)) :=
               fsc rfl fun q₁ _ => by rw [E₁.proj_actR]
           _ = ∑ q₁ : E₁.Idx, E₁.proj p.1 q₁ *
               E₁.proj q₁ (E₁.actR l₁⁻¹ (E₁.actR l₂⁻¹ r.1)) :=
               esc (ggARE E₁ l₁⁻¹)
                 (fun k=>E₁.proj p.1 k * E₁.proj k (E₁.actR l₁⁻¹ (E₁.actR l₂⁻¹ r.1)))
           _ = _ := by rw [E₁.proj_idem, ← E₁.actR_mul, mir]
       have h2 : ∀ l₁ l₂ : L₂,
           ∑ q₂ : E₂.Idx,E₂.proj p.2 (E₂.actL l₁ q₂) * E₂.proj q₂ (E₂.actL l₂ r.2) =
             E₂.proj p.2 (E₂.actL (l₁ * l₂) r.2) := fun l₁ l₂ => by
         calc _ = ∑ q₂ : E₂.Idx, E₂.proj p.2 (E₂.actL l₁ q₂) *
               E₂.proj (E₂.actL l₁ q₂) (E₂.actL l₁ (E₂.actL l₂ r.2)) :=
               fsc rfl fun q₂ _ => by rw [E₂.proj_actL]
           _ = ∑ q₂ : E₂.Idx, E₂.proj p.2 q₂ *
               E₂.proj q₂ (E₂.actL l₁ (E₂.actL l₂ r.2)) :=
               esc (ggALE E₂ l₁)
                 (fun k=>E₂.proj p.2 k * E₂.proj k (E₂.actL l₁ (E₂.actL l₂ r.2)))
           _ = _ := by rw [E₂.proj_idem, ← E₂.actL_mul]
       simp_rw [h1,h2]
       have hconst : ∀ l₁ : L₂,
           ∑ l₂ : L₂,E₁.proj p.1 (E₁.actR (l₁ * l₂)⁻¹ r.1) *
             E₂.proj p.2 (E₂.actL (l₁ * l₂) r.2) =
           ∑ l : L₂,E₁.proj p.1 (E₁.actR l⁻¹ r.1) * E₂.proj p.2 (E₂.actL l r.2) :=
         fun l₁=>esc (emu l₁)
           (fun l=>E₁.proj p.1 (E₁.actR l⁻¹ r.1) * E₂.proj p.2 (E₂.actL l r.2))
       simp_rw [hconst,fcs,fcu,nsmul_eq_mul, ← fms]
     rw [hbody, ← mac,mac ((Fintype.card L₂ : ℂ)⁻¹),inv_mul_cancel₀ hc,muo]
   proj_adj := fun p q => by
     let _:=fof L₂
     simp only [ggCP,smu,star_inv₀,star_natCast,ssm,E₁.proj_adj,E₂.proj_adj]
     rw [mcm _ ((Fintype.card L₂ : ℂ)⁻¹)];congr 1
     refine (esc (Equiv.inv L₂) fun l =>
       E₂.proj (E₂.actL l q.2) p.2 * E₁.proj (E₁.actR l⁻¹ q.1) p.1).symm.trans ?_
     refine fsc rfl fun l _ => ?_
     change E₂.proj (E₂.actL l⁻¹ q.2) p.2 * E₁.proj (E₁.actR l⁻¹⁻¹ q.1) p.1=_
     rw [mcm,ivv, ← E₁.proj_actR l⁻¹ (E₁.actR l q.1) p.1,(ggARi E₁ l q.1).1,
       ← E₂.proj_actL l (E₂.actL l⁻¹ q.2) p.2,(ggALi E₂ l q.2).2]
   proj_grade := fun p q h => by
     let _:=fof L₂;dsimp only [ggCP] at h;obtain ⟨l,_,hl⟩:=fez (right_ne_zero_of_mul h)
     have h1:=E₁.proj_grade _ _ (left_ne_zero_of_mul hl)
     have h2:=E₂.proj_grade _ _ (right_ne_zero_of_mul hl)
     rw [h1,h2,E₁.actR_grade,E₂.actL_grade,mac, ← mac (l⁻¹ : L₂).1,sci,imc,omu]
   proj_actL := fun a p q => by
     let _:=fof L₂;dsimp only [ggCP];congr 1
     exact fsc rfl fun l _ => by rw [← E₁.actL_actR, E₁.proj_actL]
   proj_actR := fun c p q => by
     let _:=fof L₂;dsimp only [ggCP];congr 1
     exact fsc rfl fun l _ => by rw [E₂.actL_actR, E₂.proj_actR] }
private abbrev q95 {G : Type} [Group G] {L₁ L₂ : Subgroup G} (E : GGB G L₁ L₂) : GGB G L₂ L₁ where
 Idx:=E.Idx
 instFintype:=E.instFintype
 instDecidableEq:=E.instDecidableEq
 grade i:=(E.grade i)⁻¹
 actL b i:=E.actR b⁻¹ i
 actL_one i := by rw [ivo, E.actR_one]
 actL_mul b₁ b₂ i := by rw [mir, E.actR_mul]
 actL_grade b i := by rw [E.actR_grade, mir, sci, ivv]
 actR a i:=E.actL a⁻¹ i
 actR_one i := by rw [ivo, E.actL_one]
 actR_mul a₁ a₂ i := by rw [mir, E.actL_mul]
 actR_grade a i := by rw [E.actL_grade, mir, sci, ivv]
 actL_actR b a i:=(E.actL_actR a⁻¹ b⁻¹ i).symm
 proj i j:=star (E.proj i j)
 proj_idem i k := by
  let _:=E.instFintype;simpa only [ssm,smu,mcm] using cga star (E.proj_idem i k)
 proj_adj i j := by rw [E.proj_adj]
 proj_grade i j h:=cga Inv.inv (E.proj_grade i j (star_ne_zero.mp h))
 proj_actL b i j:=cga star (E.proj_actR b⁻¹ i j)
 proj_actR a i j:=cga star (E.proj_actL a⁻¹ i j)
private noncomputable def ggQd {G : Type} [Group G] [Fintype G]
 {c d : Subgroup G} (E : GGB G c d) : ℝ :=
 let _:=E.instFintype;let _:=fof c;let _:=fof d
 (∑ i : E.Idx,(E.proj i i).re) / Real.sqrt ((Fintype.card c : ℝ) * (Fintype.card d : ℝ))
private theorem q96 {G : Type} [Group G] [Fintype G]
 {k c n : Subgroup G} (E₁ : GGB G k c) (E₂ : GGB G c n) :
 let _ := E₁.instFintype; let _ := E₂.instFintype; let _ := fof c
 let _:=(q94 E₁ E₂).instFintype
 ∑ p : (q94 E₁ E₂).Idx,((q94 E₁ E₂).proj p p).re =
  (∑ i : E₁.Idx,(E₁.proj i i).re) * (∑ j : E₂.Idx,(E₂.proj j j).re) /
   (Fintype.card c : ℝ) := by
 let _:=E₁.instFintype;let _:=E₂.instFintype;let _:=fof c
 have e : ∀ (i : E₁.Idx) (l : c),l ≠ 1 → E₁.proj i (E₁.actR l⁻¹ i)=0 := by
  intro i l hl;by_contra hne
  have hg:=E₁.proj_grade i (E₁.actR l⁻¹ i) hne;rw [E₁.actR_grade] at hg
  have o : (l⁻¹ : c).1=1:=mlc (hg.symm.trans (muo (E₁.grade i)).symm)
  exact hl (inv_eq_one.mp (sxt o))
 have g : ∀ p : E₁.Idx × E₂.Idx,
  (q94 E₁ E₂).proj p p =
   ((Fintype.card c : ℂ)⁻¹) * (E₁.proj p.1 p.1 * E₂.proj p.2 p.2) := fun p => by
  change ((Fintype.card c : ℂ)⁻¹) * ∑ l : c,_=_;congr 1;rw [Finset.sum_eq_single (1 : c)]
  · rw [ivo,E₁.actR_one,E₂.actL_one]
  · intro l _ hl;rw [e p.1 l hl,zmu]
  · intro h;exact absurd (fmu _) h
 have d : ∑ p : E₁.Idx × E₂.Idx,(q94 E₁ E₂).proj p p =
  ((Fintype.card c : ℂ)⁻¹) *
   ((∑ i : E₁.Idx,E₁.proj i i) * (∑ j : E₂.Idx,E₂.proj j j)) := by
  rw [fsp]
  refine (fsc rfl fun i _=>fsc rfl fun j _=>g (i,j)).trans ?_
  simp_rw [← fms];rw [fsm]
 have q : ∑ p : E₁.Idx × E₂.Idx,(q94 E₁ E₂).proj p p =
  ((∑ p : E₁.Idx × E₂.Idx,((q94 E₁ E₂).proj p p).re : ℝ) : ℂ) :=
  (q92 (q94 E₁ E₂)).2.2
 rw [(q92 E₁).2.2,(q92 E₂).2.2] at d
 replace d:=q.symm.trans d
 apply clm
 exact d.trans (by push_cast; ring)
private theorem ggQd_c {G : Type} [Group G] [Fintype G]
 {d c e : Subgroup G} (E₁ : GGB G d c) (E₂ : GGB G c e) :
 ggQd (q94 E₁ E₂) = ggQd E₁ * ggQd E₂ := by
 let _:=E₁.instFintype;let _:=E₂.instFintype;let _:=fof d
 let _:=fof c;let _:=fof e;have h1 : (0 : ℝ) < Fintype.card d:=ncp.mpr fcp
 have h2 : (0 : ℝ) < Fintype.card c:=ncp.mpr fcp
 have h3 : (0 : ℝ) < Fintype.card e:=ncp.mpr fcp;dsimp only [ggQd]
 rw [q96, div_div, div_mul_div_comm, ← rmp (by positivity)]; congr 2
 rw [show (Fintype.card d : ℝ) * Fintype.card c * (Fintype.card c * Fintype.card e) =
  (Fintype.card c : ℝ) ^ 2 * (Fintype.card d * Fintype.card e) by ring,
  rmp (sq_nonneg _),Real.sqrt_sq (le_of_lt h2)]
private def ggInl {G : Type} [Group G] {c d : Subgroup G}
 (E₁ E₂ : GGB G c d) : GGH E₁ (q93 E₁ E₂) where
 mat s i := match s with | Sum.inl i' => E₁.proj i' i | Sum.inr _ => 0
 mat_proj_right s i := by
  let _:=E₁.instFintype
  cases s with
  | inl i' => exact E₁.proj_idem i' i
  | inr _ => simp
 proj_mat_left s i := by
  let _:=E₁.instFintype;let _:=E₂.instFintype;let _:=(q93 E₁ E₂).instFintype
  change ∑ k : E₁.Idx ⊕ E₂.Idx,(q93 E₁ E₂).proj s k * _=_;rw [Fintype.sum_sum_type]
  cases s with
  | inl i' => simpa [q93] using E₁.proj_idem i' i
  | inr j' => simp
 mat_grade s i h := by
  cases s with
  | inl i' => exact E₁.proj_grade i' i h
  | inr _ => exact absurd rfl h
 mat_actL a s i := by cases s with | inl i' => exact E₁.proj_actL a i' i | inr _ => rfl
 mat_actR b s i := by cases s with | inl i' => exact E₁.proj_actR b i' i | inr _ => rfl
private def ggInr {G : Type} [Group G] {c d : Subgroup G}
 (E₁ E₂ : GGB G c d) : GGH E₂ (q93 E₁ E₂) where
 mat s j := match s with | Sum.inl _ => 0 | Sum.inr j' => E₂.proj j' j
 mat_proj_right s j := by
  let _:=E₂.instFintype
  cases s with
  | inl _ => simp
  | inr j' => exact E₂.proj_idem j' j
 proj_mat_left s j := by
  let _:=E₁.instFintype;let _:=E₂.instFintype
  change ∑ k : E₁.Idx ⊕ E₂.Idx,(q93 E₁ E₂).proj s k * _=_;rw [Fintype.sum_sum_type]
  cases s with
  | inl _ => simp
  | inr j' => simpa [q93] using E₂.proj_idem j' j
 mat_grade s j h := by
  cases s with
  | inl _ => exact absurd rfl h
  | inr j' => exact E₂.proj_grade j' j h
 mat_actL a s j := by cases s with | inl _ => rfl | inr j' => exact E₂.proj_actL a j' j
 mat_actR b s j := by cases s with | inl _ => rfl | inr j' => exact E₂.proj_actR b j' j
private noncomputable def ggHc {G : Type} [Group G] [Fintype G] {L e O : Subgroup G}
 {E₁ E₂ : GGB G L e} {E H : GGB G e O}
 (f : GGH E₁ E₂) (g : GGH E H) :
 GGH (q94 E₁ E) (q94 E₂ H) :=
 let _:=fof e;have hc : (Fintype.card e : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
 have F : ∀ {o j I : GGB G L e}
  {u n J : GGB G e O}
  (w : GGH o j) (A : GGH j I)
  (z : GGH u n) (B : GGH n J)
  (p : I.Idx × J.Idx) (r : o.Idx × u.Idx),
  let _:=j.instFintype;let _:=n.instFintype
  ∑ q : j.Idx × n.Idx,
   ((Fintype.card e : ℂ)⁻¹ * ∑ d : e,
    A.mat p.1 (j.actR d⁻¹ q.1) * B.mat p.2 (n.actL d q.2)) *
   ((Fintype.card e : ℂ)⁻¹ * ∑ i : e,
    w.mat q.1 (o.actR i⁻¹ r.1) * z.mat q.2 (u.actL i r.2)) =
  (Fintype.card e : ℂ)⁻¹ * ∑ l : e,
   (ggVc w A).mat p.1 (o.actR l⁻¹ r.1) *
   (ggVc z B).mat p.2 (u.actL l r.2) := by
  intro o j I u n J w A z B p r;let _:=j.instFintype;let _:=n.instFintype
  have P : ∑ q : j.Idx × n.Idx,
   ((Fintype.card e : ℂ)⁻¹ * ∑ d : e,
    A.mat p.1 (j.actR d⁻¹ q.1) * B.mat p.2 (n.actL d q.2)) *
   ((Fintype.card e : ℂ)⁻¹ * ∑ i : e,
    w.mat q.1 (o.actR i⁻¹ r.1) * z.mat q.2 (u.actL i r.2)) =
   ((Fintype.card e : ℂ)⁻¹ * (Fintype.card e : ℂ)⁻¹) *
    ∑ d : e,∑ i : e,
     (∑ C : j.Idx,A.mat p.1 (j.actR d⁻¹ C) * w.mat C (o.actR i⁻¹ r.1)) *
     (∑ D : n.Idx,B.mat p.2 (n.actL d D) * z.mat D (u.actL i r.2)) := by
   have Q : ∀ x y : ℂ,((Fintype.card e : ℂ)⁻¹ * x) * ((Fintype.card e : ℂ)⁻¹ * y) =
    ((Fintype.card e : ℂ)⁻¹ * (Fintype.card e : ℂ)⁻¹) * (x * y) := fun _ _ => by ring
   simp_rw [Q];rw [← fms];congr 1
   calc ∑ q : j.Idx × n.Idx,
         (∑ d : e,A.mat p.1 (j.actR d⁻¹ q.1) * B.mat p.2 (n.actL d q.2)) *
         (∑ i : e,w.mat q.1 (o.actR i⁻¹ r.1) * z.mat q.2 (u.actL i r.2))
       = ∑ d : e,∑ i : e,∑ q : j.Idx × n.Idx,
           (A.mat p.1 (j.actR d⁻¹ q.1) * w.mat q.1 (o.actR i⁻¹ r.1)) *
           (B.mat p.2 (n.actL d q.2) * z.mat q.2 (u.actL i r.2)) := by
         simp_rw [fsm,fms];rw [fcm]
         refine fsc rfl fun d _ => ?_
         rw [fcm]
         exact fsc rfl fun i _ =>
           fsc rfl fun q _ => by ring
     _ = _ := by
         refine fsc rfl fun d _=>fsc rfl fun i _ => ?_
         rw [fsp]
         simp_rw [← fms];rw [← fsm]
  refine P.trans ?_
  have h1 : ∀ d i : e,
   ∑ C : j.Idx,A.mat p.1 (j.actR d⁻¹ C) * w.mat C (o.actR i⁻¹ r.1) =
    (ggVc w A).mat p.1 (o.actR (d * i)⁻¹ r.1) := fun d i => by
   calc ∑ C : j.Idx, A.mat p.1 (j.actR d⁻¹ C) * w.mat C (o.actR i⁻¹ r.1)
       = ∑ C : j.Idx,A.mat p.1 (j.actR d⁻¹ C) *
           w.mat (j.actR d⁻¹ C) (o.actR d⁻¹ (o.actR i⁻¹ r.1)) :=
         fsc rfl fun C _ => by rw [w.mat_actR]
     _ = ∑ C : j.Idx, A.mat p.1 C * w.mat C (o.actR d⁻¹ (o.actR i⁻¹ r.1)) :=
         esc (ggARE j d⁻¹)
           (fun k=>A.mat p.1 k * w.mat k (o.actR d⁻¹ (o.actR i⁻¹ r.1)))
     _ = _ := by rw [← o.actR_mul, ← mir]; rfl
  have h2 : ∀ d i : e,
   ∑ D : n.Idx,B.mat p.2 (n.actL d D) * z.mat D (u.actL i r.2) =
    (ggVc z B).mat p.2 (u.actL (d * i) r.2) := fun d i => by
   calc ∑ D : n.Idx, B.mat p.2 (n.actL d D) * z.mat D (u.actL i r.2)
       = ∑ D : n.Idx,B.mat p.2 (n.actL d D) *
           z.mat (n.actL d D) (u.actL d (u.actL i r.2)) :=
         fsc rfl fun D _ => by rw [z.mat_actL]
     _ = ∑ D : n.Idx, B.mat p.2 D * z.mat D (u.actL d (u.actL i r.2)) :=
         esc (ggALE n d)
           (fun k=>B.mat p.2 k * z.mat k (u.actL d (u.actL i r.2)))
     _ = _ := by rw [← u.actL_mul]; rfl
  simp_rw [h1,h2]
  have K : ∀ d : e,
   ∑ i : e,(ggVc w A).mat p.1 (o.actR (d * i)⁻¹ r.1) *
    (ggVc z B).mat p.2 (u.actL (d * i) r.2) =
   ∑ l : e,(ggVc w A).mat p.1 (o.actR l⁻¹ r.1) * (ggVc z B).mat p.2 (u.actL l r.2) :=
   fun d=>esc (emu d) fun l =>
    (ggVc w A).mat p.1 (o.actR l⁻¹ r.1) * (ggVc z B).mat p.2 (u.actL l r.2)
  simp_rw [K,fcs,fcu,nsmul_eq_mul]
  rw [← mac,mac ((Fintype.card e : ℂ)⁻¹),inv_mul_cancel₀ hc,muo]
 { mat := fun p q=>(Fintype.card e : ℂ)⁻¹ *
     ∑ l : e,f.mat p.1 (E₁.actR l⁻¹ q.1) * g.mat p.2 (E.actL l q.2)
   mat_proj_right := fun p q => by
     have h:=F (ggId E₁) f (ggId E) g p q
     rw [show ggVc (ggId E₁) f=f from q91 f.mat_proj_right,
       show ggVc (ggId E) g=g from q91 g.mat_proj_right] at h
     exact h
   proj_mat_left := fun p q => by
     have h:=F f (ggId E₂) g (ggId H) p q
     rw [show ggVc f (ggId E₂)=f from q91 f.proj_mat_left,
       show ggVc g (ggId H)=g from q91 g.proj_mat_left] at h
     exact h
   mat_grade := fun p q h => by
     obtain ⟨l,_,hl⟩:=fez (right_ne_zero_of_mul h)
     have h1:=f.mat_grade _ _ (left_ne_zero_of_mul hl)
     have h2:=g.mat_grade _ _ (right_ne_zero_of_mul hl)
     change E₂.grade p.1 * H.grade p.2=E₁.grade q.1 * E.grade q.2
     rw [h1,h2,E₁.actR_grade,E.actL_grade,mac, ← mac (l⁻¹ : e).1,sci,imc,omu]
   mat_actL := fun a p q => by
     congr 1;exact fsc rfl fun l _ => by
       change f.mat (E₂.actL a p.1) (E₁.actR l⁻¹ (E₁.actL a q.1)) * g.mat p.2 (E.actL l q.2) =
         f.mat p.1 (E₁.actR l⁻¹ q.1) * g.mat p.2 (E.actL l q.2)
       rw [← E₁.actL_actR,f.mat_actL]
   mat_actR := fun c p q => by
     congr 1;exact fsc rfl fun l _ => by
       change f.mat p.1 (E₁.actR l⁻¹ q.1) * g.mat (H.actR c p.2) (E.actL l (E.actR c q.2)) =
         f.mat p.1 (E₁.actR l⁻¹ q.1) * g.mat p.2 (E.actL l q.2)
       rw [E.actL_actR,g.mat_actR] }
private theorem q97 {G : Type} [Group G] [Fintype G] {y d z : Subgroup G}
 {E₁ E₂ A : GGB G y d} {h g B : GGB G d z}
 (i : GGH E₁ E₂) (n : GGH E₂ A)
 (j : GGH h g) (o : GGH g B) :
 ggVc (ggHc i j) (ggHc n o) =
  ggHc (ggVc i n) (ggVc j o) := by
 let _:=fof d;let _:=E₂.instFintype;let _:=g.instFintype
 have hc : (Fintype.card d : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
 refine q91 fun p r => ?_
 change ∑ q : E₂.Idx × g.Idx,
  ((Fintype.card d : ℂ)⁻¹ * ∑ c : d,
   n.mat p.1 (E₂.actR c⁻¹ q.1) * o.mat p.2 (g.actL c q.2)) *
  ((Fintype.card d : ℂ)⁻¹ * ∑ e : d,
   i.mat q.1 (E₁.actR e⁻¹ r.1) * j.mat q.2 (h.actL e r.2)) =
  (Fintype.card d : ℂ)⁻¹ * ∑ l : d,
   (ggVc i n).mat p.1 (E₁.actR l⁻¹ r.1) * (ggVc j o).mat p.2 (h.actL l r.2)
 have C : ∑ q : E₂.Idx × g.Idx,
  ((Fintype.card d : ℂ)⁻¹ * ∑ c : d,
   n.mat p.1 (E₂.actR c⁻¹ q.1) * o.mat p.2 (g.actL c q.2)) *
  ((Fintype.card d : ℂ)⁻¹ * ∑ e : d,
   i.mat q.1 (E₁.actR e⁻¹ r.1) * j.mat q.2 (h.actL e r.2)) =
  ((Fintype.card d : ℂ)⁻¹ * (Fintype.card d : ℂ)⁻¹) *
   ∑ c : d,∑ e : d,
    (∑ u : E₂.Idx,n.mat p.1 (E₂.actR c⁻¹ u) * i.mat u (E₁.actR e⁻¹ r.1)) *
    (∑ w : g.Idx,o.mat p.2 (g.actL c w) * j.mat w (h.actL e r.2)) := by
  simp_rw [mul_mul_mul_comm ((Fintype.card d : ℂ)⁻¹), ← fms];congr 1
  calc ∑ q : E₂.Idx × g.Idx, _
      = ∑ c : d,∑ e : d,∑ q : E₂.Idx × g.Idx,
          (n.mat p.1 (E₂.actR c⁻¹ q.1) * i.mat q.1 (E₁.actR e⁻¹ r.1)) *
          (o.mat p.2 (g.actL c q.2) * j.mat q.2 (h.actL e r.2)) := by
        simp_rw [fsm,fms]
        rw [fcm];refine fsc rfl fun c _ => ?_
        rw [fcm];exact fsc rfl fun e _ =>
          fsc rfl fun q _ => by ring
    _ = _ := fsc rfl fun _ _ => fsc rfl fun _ _ => by
        rw [fsp];simp_rw [← fms];rw [← fsm]
 rw [C]
 have h1 : ∀ c e : d,
  ∑ u : E₂.Idx,n.mat p.1 (E₂.actR c⁻¹ u) * i.mat u (E₁.actR e⁻¹ r.1) =
   (ggVc i n).mat p.1 (E₁.actR (c * e)⁻¹ r.1) := fun c e => by
  trans ∑ u : E₂.Idx,n.mat p.1 (E₂.actR c⁻¹ u) *
   i.mat (E₂.actR c⁻¹ u) (E₁.actR c⁻¹ (E₁.actR e⁻¹ r.1))
  · exact fsc rfl fun _ _ => by rw [i.mat_actR]
  · exact (esc (ggARE E₂ c⁻¹)
      (fun k=>n.mat p.1 k * i.mat k (E₁.actR c⁻¹ (E₁.actR e⁻¹ r.1)))).trans
      (by rw [← E₁.actR_mul, ← mir]; rfl)
 have h2 : ∀ c e : d,
  ∑ w : g.Idx,o.mat p.2 (g.actL c w) * j.mat w (h.actL e r.2) =
   (ggVc j o).mat p.2 (h.actL (c * e) r.2) := fun c e => by
  trans ∑ w : g.Idx,o.mat p.2 (g.actL c w) *
   j.mat (g.actL c w) (h.actL c (h.actL e r.2))
  · exact fsc rfl fun _ _ => by rw [j.mat_actL]
  · exact (esc (ggALE g c)
      (fun k=>o.mat p.2 k * j.mat k (h.actL c (h.actL e r.2)))).trans
      (by rw [← h.actL_mul]; rfl)
 simp_rw [h1,h2,show ∀ c : d,∑ e : d,(ggVc i n).mat p.1 (E₁.actR (c * e)⁻¹ r.1) *
  (ggVc j o).mat p.2 (h.actL (c * e) r.2) =
  ∑ l : d,(ggVc i n).mat p.1 (E₁.actR l⁻¹ r.1) * (ggVc j o).mat p.2 (h.actL l r.2) from
  fun c=>esc (emu c) (fun l=>(ggVc i n).mat p.1 (E₁.actR l⁻¹ r.1) *
   (ggVc j o).mat p.2 (h.actL l r.2)),
  fcs,fcu,nsmul_eq_mul]
 rw [← mac,mac ((Fintype.card d : ℂ)⁻¹),inv_mul_cancel₀ hc,muo]
private theorem q98 {G : Type} [Group G] [Fintype G] {q c d u : Subgroup G}
 (E₁ : GGB G q c) (E₂ : GGB G c d)
 (e : GGB G d u)
 (i j : E₁.Idx) (k l : E₂.Idx) (n o : e.Idx) :
 (q94 (q94 E₁ E₂) e).proj ((i, k), n) ((j, l), o) =
  (q94 E₁ (q94 E₂ e)).proj (i, (k, n)) (j, (l, o)) := by
 let _:=fof c;let _:=fof d
 change (Fintype.card d : ℂ)⁻¹ * ∑ g : d,
  ((Fintype.card c : ℂ)⁻¹ * ∑ h : c,
   E₁.proj i (E₁.actR h⁻¹ j) * E₂.proj k (E₂.actL h (E₂.actR g⁻¹ l))) *
  e.proj n (e.actL g o) =
  (Fintype.card c : ℂ)⁻¹ * ∑ h : c,
   E₁.proj i (E₁.actR h⁻¹ j) *
   ((Fintype.card d : ℂ)⁻¹ * ∑ g : d,
    E₂.proj k (E₂.actR g⁻¹ (E₂.actL h l)) * e.proj n (e.actL g o))
 simp_rw [E₂.actL_actR,fms,fsm, ← fms];rw [fcm]
 simp_rw [fms]
 exact fsc rfl fun h _ => fsc rfl fun g _ => by ring
private noncomputable def ggAs {G : Type} [Group G] [Fintype G] {l e g n : Subgroup G}
 (E₁ : GGB G l e) (E₂ : GGB G e g)
 (c : GGB G g n) :
 GGH (q94 (q94 E₁ E₂) c) (q94 E₁ (q94 E₂ c)) where
 mat p q:=(q94 E₁ (q94 E₂ c)).proj p (q.1.1,(q.1.2,q.2))
 mat_proj_right p q := by
  let _:=E₁.instFintype;let _:=E₂.instFintype;let _:=c.instFintype
  have i:=(q94 E₁ (q94 E₂ c)).proj_idem p (q.1.1,(q.1.2,q.2))
  change ∑ j : E₁.Idx × (E₂.Idx × c.Idx),_=_ at i
  rw [← esc (Equiv.prodAssoc E₁.Idx E₂.Idx c.Idx)] at i
  refine (fsc rfl fun k _ => ?_).trans i
  exact cga ((q94 E₁ (q94 E₂ c)).proj p (k.1.1,(k.1.2,k.2)) * ·)
   (q98 E₁ E₂ c k.1.1 q.1.1 k.1.2 q.1.2 k.2 q.2)
 proj_mat_left p q:=(q94 E₁ (q94 E₂ c)).proj_idem p (q.1.1,(q.1.2,q.2))
 mat_grade p q h:=((q94 E₁ (q94 E₂ c)).proj_grade _ _ h).trans (mac _ _ _).symm
 mat_actL a p q:=(q94 E₁ (q94 E₂ c)).proj_actL a p (q.1.1,(q.1.2,q.2))
 mat_actR d p q:=(q94 E₁ (q94 E₂ c)).proj_actR d p (q.1.1,(q.1.2,q.2))
private theorem q99 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (E : GGB G c d) (a' a : c) (i' i : E.Idx) :
 let _ := fof c
 (q94 (ggOne c) E).proj (a',i') (a,i) =
  (Fintype.card c : ℂ)⁻¹ * E.proj (E.actL a' i') (E.actL a i) := by
 let _:=fof c
 change (Fintype.card c : ℂ)⁻¹ * ∑ l : c,
  (if a'=a * l⁻¹ then (1 : ℂ) else 0) * E.proj i' (E.actL l i)=_
 congr 1;rw [Finset.sum_eq_single (a'⁻¹ * a)]
 · rw [mir,ivv,mcl,if_pos rfl,omu, ← E.proj_actL a' i', ← E.actL_mul,mcl]
 · intro l _ hl
   have e : a' ≠ a * l⁻¹ := fun he => hl (by rw [he]; group)
   rw [if_neg e,zmu]
 · intro h;exact absurd (fmu _) h
private theorem q100 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d c : Subgroup G} (E : GGB G d c) (i' i : E.Idx) (b' b : c) :
 let _ := fof c
 (q94 E (ggOne c)).proj (i',b') (i,b) =
  (Fintype.card c : ℂ)⁻¹ * E.proj (E.actR b' i') (E.actR b i) := by
 let _:=fof c
 change (Fintype.card c : ℂ)⁻¹ * ∑ l : c,
  E.proj i' (E.actR l⁻¹ i) * (if b'=l * b then (1 : ℂ) else 0)=_
 congr 1;rw [Finset.sum_eq_single (b' * b⁻¹)]
 · rw [icr,if_pos rfl,muo, ← E.proj_actR b' i', ← E.actR_mul,mir,ivv,icr]
 · intro l _ hl
   have e : b' ≠ l * b := fun he => hl (by rw [he, mcr])
   rw [if_neg e,muz]
 · intro h;exact absurd (fmu _) h
private noncomputable def ggLU {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {d e : Subgroup G} (E : GGB G d e) :
 GGH (q94 (ggOne d) E) E :=
 let _:=fof d;let c : ℂ := (((Real.sqrt (Fintype.card d : ℝ))⁻¹ : ℝ) : ℂ)
 { mat := fun j p=>c * E.proj j (E.actL p.1 p.2)
   mat_proj_right := fun j p => by
     let _:=E.instFintype;have hc : (Fintype.card d : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
     change ∑ q : d × E.Idx,(c * E.proj j (E.actL q.1 q.2)) * (q94 (ggOne d) E).proj q p=_
     rw [fsp]
     have g : ∀ x y : ℂ,(c * x) * ((Fintype.card d : ℂ)⁻¹ * y) =
         c * ((Fintype.card d : ℂ)⁻¹ * (x * y)) := fun _ _ => by ring
     refine (fsc rfl fun a' _=>fsc rfl fun i' _ =>
       (cga ((c * E.proj j (E.actL a' i')) * ·) (q99 E a' p.1 i' p.2)).trans (g _ _)).trans ?_
     simp_rw [← fms]
     have h1 : ∀ a' : d,∑ i' : E.Idx,
         E.proj j (E.actL a' i') * E.proj (E.actL a' i') (E.actL p.1 p.2) =
         E.proj j (E.actL p.1 p.2) := fun a' =>
       (esc (ggALE E a')
         (fun k=>E.proj j k * E.proj k (E.actL p.1 p.2))).trans (E.proj_idem _ _)
     simp_rw [h1,fcs,fcu,nsmul_eq_mul]
     rw [← mac ((Fintype.card d : ℂ)⁻¹),inv_mul_cancel₀ hc,omu]
   proj_mat_left := fun j p => by
     let _:=E.instFintype
     simp_rw [mul_left_comm _ c, ← fms,E.proj_idem]
   mat_grade := fun j p h =>
     (E.proj_grade _ _ (right_ne_zero_of_mul h)).trans (E.actL_grade p.1 p.2)
   mat_actL := fun a j (p : d × E.Idx) => by
     change c * E.proj (E.actL a j) (E.actL (a * p.1) p.2)=c * E.proj j (E.actL p.1 p.2)
     rw [E.actL_mul,E.proj_actL]
   mat_actR := fun b j (p : d × E.Idx) => by
     change c * E.proj (E.actR b j) (E.actL p.1 (E.actR b p.2))=c * E.proj j (E.actL p.1 p.2)
     rw [E.actL_actR,E.proj_actR] }
private noncomputable def ggRU {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {e d : Subgroup G} (E : GGB G e d) :
 GGH (q94 E (ggOne d)) E :=
 let _:=fof d;let c : ℂ := (((Real.sqrt (Fintype.card d : ℝ))⁻¹ : ℝ) : ℂ)
 { mat := fun j p=>c * E.proj j (E.actR p.2 p.1)
   mat_proj_right := fun j p => by
     let _:=E.instFintype;have hc : (Fintype.card d : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
     change ∑ q : E.Idx × d,(c * E.proj j (E.actR q.2 q.1)) * (q94 E (ggOne d)).proj q p=_
     rw [fsp]
     have g : ∀ x y : ℂ,(c * x) * ((Fintype.card d : ℂ)⁻¹ * y) =
         c * ((Fintype.card d : ℂ)⁻¹ * (x * y)) := fun _ _ => by ring
     refine (fsc rfl fun i' _=>fsc rfl fun b' _ =>
       (cga ((c * E.proj j (E.actR b' i')) * ·) (q100 E i' p.1 b' p.2)).trans (g _ _)).trans ?_
     simp_rw [← fms];rw [fcm]
     have h1 : ∀ b' : d,∑ i' : E.Idx,
         E.proj j (E.actR b' i') * E.proj (E.actR b' i') (E.actR p.2 p.1) =
         E.proj j (E.actR p.2 p.1) := fun b' =>
       (esc (ggARE E b')
         (fun k=>E.proj j k * E.proj k (E.actR p.2 p.1))).trans (E.proj_idem _ _)
     simp_rw [h1,fcs,fcu,nsmul_eq_mul]
     rw [← mac ((Fintype.card d : ℂ)⁻¹),inv_mul_cancel₀ hc,omu]
   proj_mat_left := fun j p => by
     let _:=E.instFintype
     simp_rw [mul_left_comm _ c, ← fms,E.proj_idem]
   mat_grade := fun j p h =>
     (E.proj_grade _ _ (right_ne_zero_of_mul h)).trans (E.actR_grade p.2 p.1)
   mat_actL := fun a j (p : E.Idx × d) => by
     change c * E.proj (E.actL a j) (E.actR p.2 (E.actL a p.1))=c * E.proj j (E.actR p.2 p.1)
     rw [← E.actL_actR,E.proj_actL]
   mat_actR := fun b j (p : E.Idx × d) => by
     change c * E.proj (E.actR b j) (E.actR (p.2 * b) p.1)=c * E.proj j (E.actR p.2 p.1)
     rw [E.actR_mul,E.proj_actR] }
private noncomputable def q101 {G : Type} [Group G] [Fintype G] (c d : Subgroup G) : ℝ :=
 let _:=fof c;let _:=fof d
 (Real.sqrt (Real.sqrt ((Fintype.card c : ℝ) * (Fintype.card d : ℝ))))⁻¹
private theorem q102 {G : Type} [Group G] [Fintype G] (c d : Subgroup G) :
 let _ := fof c; let _ := fof d
 q101 c d * q101 c d =
  (Real.sqrt ((Fintype.card c : ℝ) * (Fintype.card d : ℝ)))⁻¹ := by
 let _:=fof c;let _:=fof d;dsimp only [q101];rw [← mul_inv,rms (rsn _)]
private noncomputable def ggCR {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {g c : Subgroup G} (E : GGB G g c) :
 GGH (ggOne g) (q94 E (q95 E)) :=
 let _:=fof g;let _:=fof c;let α : ℂ := (q101 g c : ℂ)
 { mat := fun p a => α * E.proj p.1 (E.actL a p.2)
   mat_proj_right := fun p (a : g) => by
     change ∑ k : g,(α * E.proj p.1 (E.actL k p.2)) * (if k=a then (1 : ℂ) else 0)=_
     rw [Finset.sum_eq_single a]
     · simp
     · intro k _ hk;simp [hk]
     · intro h;exact absurd (fmu _) h
   proj_mat_left := fun p a => by
     let _:=E.instFintype;have hc : (Fintype.card c : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
     change ∑ q : E.Idx × E.Idx,
       ((Fintype.card c : ℂ)⁻¹ * ∑ b : c,
         E.proj p.1 (E.actR b⁻¹ q.1) * star (E.proj p.2 (E.actR b⁻¹ q.2))) *
       (α * E.proj q.1 (E.actL a q.2))=_
     have l : ∑ q : E.Idx × E.Idx,
         ((Fintype.card c : ℂ)⁻¹ * ∑ b : c,
           E.proj p.1 (E.actR b⁻¹ q.1) * star (E.proj p.2 (E.actR b⁻¹ q.2))) *
         (α * E.proj q.1 (E.actL a q.2)) =
         α * (Fintype.card c : ℂ)⁻¹ * ∑ b : c,
           ∑ d : E.Idx,E.proj p.1 (E.actR b⁻¹ d) *
             (∑ e : E.Idx,E.proj d (E.actL a e) * E.proj (E.actR b⁻¹ e) p.2) := by
       have n : ∀ x y : ℂ,((Fintype.card c : ℂ)⁻¹ * x) * (α * y) =
           (α * (Fintype.card c : ℂ)⁻¹) * (x * y) := fun _ _ => by ring
       simp_rw [E.proj_adj,n, ← fms,fsm];congr 1
       rw [fcm];refine fsc rfl fun b _ => ?_
       rw [fsp];refine fsc rfl fun d _ => ?_
       rw [fms]; exact fsc rfl fun e _ => by ring
     rw [l]
     have o : ∀ (b : c) (d : E.Idx),
         ∑ e : E.Idx,E.proj d (E.actL a e) * E.proj (E.actR b⁻¹ e) p.2 =
           E.proj (E.actR b⁻¹ d) (E.actL a p.2) := fun b d => by
       trans ∑ e : E.Idx,E.proj (E.actR b⁻¹ d) (E.actR b⁻¹ (E.actL a e)) *
           E.proj (E.actR b⁻¹ (E.actL a e)) (E.actL a p.2)
       · exact fsc rfl fun e _ => by
           rw [E.proj_actR b⁻¹, ← E.actL_actR a b⁻¹ e,E.proj_actL a (E.actR b⁻¹ e) p.2]
       · exact (esc ((ggALE E a).trans (ggARE E b⁻¹))
           (fun k=>E.proj (E.actR b⁻¹ d) k * E.proj k (E.actL a p.2))).trans
           (E.proj_idem _ _)
     have u : ∀ b : c,
         ∑ d : E.Idx,E.proj p.1 (E.actR b⁻¹ d) * E.proj (E.actR b⁻¹ d) (E.actL a p.2) =
           E.proj p.1 (E.actL a p.2) := fun b =>
       (esc (ggARE E b⁻¹) _).trans (E.proj_idem _ _)
     simp_rw [o,u,fcs,fcu,nsmul_eq_mul]
     rw [mac α, ← mac ((Fintype.card c : ℂ)⁻¹),inv_mul_cancel₀ hc,omu]
   mat_grade := fun p (a : g) h => by
     have hg : E.grade p.1=E.grade (E.actL a p.2):=E.proj_grade _ _ (right_ne_zero_of_mul h)
     rw [E.actL_grade] at hg;change E.grade p.1 * (E.grade p.2)⁻¹ = a.1
     rw [hg,mcr]
   mat_actL := fun j p (a : g) => by
     change α * E.proj (E.actL j p.1) (E.actL (j * a) p.2) = α * E.proj p.1 (E.actL a p.2)
     rw [E.actL_mul j a p.2,E.proj_actL]
   mat_actR := fun i p (a : g) => by
     change α * E.proj p.1 (E.actL (a * i) (E.actL i⁻¹ p.2)) = α * E.proj p.1 (E.actL a p.2)
     rw [E.actL_mul a i, ← E.actL_mul i i⁻¹ p.2,mic,E.actL_one p.2] }
private noncomputable def ggCL {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (E : GGB G c d) :
 GGH (ggOne d) (q94 (q95 E) E) :=
 let _:=fof c;let _:=E.instFintype;let u:=ggCR (q95 E)
 { mat:=u.mat,mat_proj_right:=u.mat_proj_right
   proj_mat_left := fun p b => by
     have hp : ∀ q r,(q94 (q95 E) E).proj q r =
         (q94 (q95 E) (q95 (q95 E))).proj q r := fun q r => by
       change (Fintype.card c : ℂ)⁻¹ * ∑ l : c,_=(Fintype.card c : ℂ)⁻¹ * ∑ l : c,_
       congr 1;exact fsc rfl fun l _ => by
         change _ * E.proj q.2 (E.actL l r.2)=_ * star (star (E.proj q.2 (E.actL l⁻¹⁻¹ r.2)))
         rw [ssr,ivv]
     change ∑ r : E.Idx × E.Idx,(q94 (q95 E) E).proj p r * u.mat r b=u.mat p b
     exact (fsc rfl fun r _ => by rw [hp]).trans (u.proj_mat_left p b)
   mat_grade := fun p b h => by
     have hg:=u.mat_grade p b h;change (E.grade p.1)⁻¹ * ((E.grade p.2)⁻¹)⁻¹ = b.1 at hg
     rwa [ivv] at hg
   mat_actL:=u.mat_actL
   mat_actR := fun e p (b : d) => by
     have hr:=u.mat_actR e p b
     change u.mat (p.1,E.actR e⁻¹⁻¹ p.2) (b * e)=u.mat p b at hr
     rwa [ivv] at hr }
private theorem gZR {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {i g : Subgroup G} (E : GGB G i g) :
 ggVc (ggVc (ggVc (ggDg (ggLU E)) (ggHc (ggCR E) (ggId E))) (ggAs E (q95 E) E))
  (ggVc (ggHc (ggId E) (ggDg (ggCL E))) (ggRU E)) =
  ggId E := by
 let _:=fof i;let _:=fof g
 let _:=E.instFintype;let w : ℂ := (((Real.sqrt (Fintype.card i : ℝ))⁻¹ : ℝ) : ℂ)
 let y : ℂ := (((Real.sqrt (Fintype.card g : ℝ))⁻¹ : ℝ) : ℂ);let α : ℂ := (q101 i g : ℂ)
 have F : (Fintype.card i : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
 have H : (Fintype.card g : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
 let z:=ggVc (ggDg (ggLU E)) (ggHc (ggCR E) (ggId E))
 have I : ∀ (e c d n : E.Idx),
  z.mat ((e,c),d) n =
   w * α * ∑ m : i,E.proj e (E.actL m c) * E.proj (E.actL m d) n := by
  intro e c d n
  change ∑ p : i × E.Idx,
   ((Fintype.card i : ℂ)⁻¹ * ∑ l : i,
    (α * E.proj e (E.actL (p.1 * l⁻¹) c)) * E.proj d (E.actL l p.2)) *
   star (w * E.proj n (E.actL p.1 p.2))=_
  have O : star w=w:=cjr _
  simp_rw [smu,O,E.proj_adj,fsp]
  calc ∑ a : i, ∑ k : E.Idx,
        ((Fintype.card i : ℂ)⁻¹ * ∑ l : i,
          α * E.proj e (E.actL (a * l⁻¹) c) * E.proj d (E.actL l k)) *
        (E.proj (E.actL a k) n * w)
      = w * α * (Fintype.card i : ℂ)⁻¹ * ∑ l : i,∑ a : i,
          E.proj e (E.actL (a * l⁻¹) c) *
            (∑ k : E.Idx,E.proj d (E.actL l k) * E.proj (E.actL a k) n) := by
        simp_rw [fms,fsm];rw [fcm]
        conv_lhs=>arg 2;ext k;rw [fcm]
        rw [fcm];refine fsc rfl fun l _ => ?_
        rw [fcm]
        exact fsc rfl fun a _ => fsc rfl fun k _ => by ring
    _ = _ := by
        have hk : ∀ l a : i,
            ∑ k : E.Idx,E.proj d (E.actL l k) * E.proj (E.actL a k) n =
              E.proj (E.actL (a * l⁻¹) d) n := fun l a => by
          trans ∑ k : E.Idx,E.proj (E.actL (a * l⁻¹) d) (E.actL a k) * E.proj (E.actL a k) n
          · refine fsc rfl fun k _ => ?_
            rw [← E.proj_actL (a * l⁻¹) d (E.actL l k), ← E.actL_mul,icr]
          · exact (esc (ggALE E a) _).trans (E.proj_idem _ _)
        simp_rw [hk,show ∀ l : i,∑ a : i,
          E.proj e (E.actL (a * l⁻¹) c) * E.proj (E.actL (a * l⁻¹) d) n =
          ∑ m : i,E.proj e (E.actL m c) * E.proj (E.actL m d) n from
          fun l=>esc (emr l⁻¹)
            (fun m=>E.proj e (E.actL m c) * E.proj (E.actL m d) n),
          fcs,fcu,nsmul_eq_mul]
        rw [mac (w * α), ← mac ((Fintype.card i : ℂ)⁻¹),inv_mul_cancel₀ F,omu]
 let C:=ggVc z (ggAs E (q95 E) E)
 have J : ∀ e c d n : E.Idx,
  C.mat (e,(c,d)) n=z.mat ((e,c),d) n := fun e c d n => by
  change ∑ q : (E.Idx × E.Idx) × E.Idx,
   (q94 E (q94 (q95 E) E)).proj (e,(c,d)) (q.1.1,(q.1.2,q.2)) *
   z.mat q n=_
  exact (fsc rfl fun q _=>cga (· * _) (q98 E (q95 E) E e q.1.1 c q.1.2 d q.2).symm).trans
   (z.proj_mat_left ((e,c),d) n)
 let D:=ggVc (ggHc (ggId E) (ggDg (ggCL E))) (ggRU E);have hαs : star α = α := cjr _
 have K : ∀ o e c d : E.Idx,
  D.mat o (e,(c,d)) =
   y * α * ∑ b : g,E.proj o (E.actR b e) * E.proj (E.actR b c) d := by
  intro o e c d
  have B : ∀ (j k : E.Idx) (b : g),
   star ((ggCL E).mat (j,k) b) = α * E.proj (E.actR b j) k := fun j k b => by
   have hm : (ggCL E).mat (j,k) b = α * star (E.proj j (E.actR b⁻¹ k)) := by
    change (q101 g i : ℂ) * star (E.proj j (E.actR b⁻¹ k))=_
    rw [show q101 g i=q101 i g from by
     dsimp [q101];rw [mcm (Fintype.card g : ℝ)]]
   rw [hm,smu,ssr,hαs,mcm _ α, ← E.proj_actR b j,(ggARi E b k).2]
  change ∑ p : E.Idx × g,
   (y * E.proj o (E.actR p.2 p.1)) *
   ((Fintype.card g : ℂ)⁻¹ * ∑ l : g,
    E.proj p.1 (E.actR l⁻¹ e) * star ((ggCL E).mat (E.actR l⁻¹ c,d) p.2))=_
  have A : ∀ l u : g,
   star ((ggCL E).mat (E.actR l⁻¹ c,d) u) = α * E.proj (E.actR (l⁻¹ * u) c) d := by
   intro l u;rw [B,E.actR_mul]
  simp_rw [A,fsp]
  calc ∑ q : E.Idx, ∑ u : g,
        (y * E.proj o (E.actR u q)) *
        ((Fintype.card g : ℂ)⁻¹ * ∑ l : g,
          E.proj q (E.actR l⁻¹ e) * (α * E.proj (E.actR (l⁻¹ * u) c) d))
      = y * α * (Fintype.card g : ℂ)⁻¹ * ∑ l : g,∑ u : g,
          (∑ q : E.Idx,E.proj o (E.actR u q) * E.proj q (E.actR l⁻¹ e)) *
          E.proj (E.actR (l⁻¹ * u) c) d := by
        simp_rw [fms,fsm];rw [fcm]
        (conv_lhs=>arg 2;ext u;rw [fcm]);rw [fcm]
        refine fsc rfl fun l _=>fsc rfl fun u _ => ?_
        rw [fms]
        exact fsc rfl fun q _ => by ring
    _ = _ := by
        have hq : ∀ l u : g,
            ∑ q : E.Idx,E.proj o (E.actR u q) * E.proj q (E.actR l⁻¹ e) =
              E.proj o (E.actR (l⁻¹ * u) e) := fun l u => by
          trans ∑ q : E.Idx,E.proj o (E.actR u q) *
            E.proj (E.actR u q) (E.actR u (E.actR l⁻¹ e))
          · exact fsc rfl fun _ _ => by rw [E.proj_actR]
          · exact (esc (ggARE E u)
              (fun k=>E.proj o k * E.proj k (E.actR u (E.actR l⁻¹ e)))).trans
              (by rw [E.proj_idem, ← E.actR_mul])
        simp_rw [hq,show ∀ l : g,∑ u : g,
          E.proj o (E.actR (l⁻¹ * u) e) * E.proj (E.actR (l⁻¹ * u) c) d =
          ∑ b : g,E.proj o (E.actR b e) * E.proj (E.actR b c) d from
          fun l=>esc (emu l⁻¹)
            (fun b=>E.proj o (E.actR b e) * E.proj (E.actR b c) d),
          fcs,fcu,nsmul_eq_mul]
        rw [mac (y * α), ← mac ((Fintype.card g : ℂ)⁻¹),inv_mul_cancel₀ H,omu]
 refine q91 fun o n => ?_
 change ∑ t : E.Idx × (E.Idx × E.Idx),D.mat o t * C.mat t n=E.proj o n
 simp_rw [fsp,J,I,K]
 have P : ∑ e : E.Idx,∑ c : E.Idx,∑ d : E.Idx,
  (y * α * ∑ b : g,E.proj o (E.actR b e) * E.proj (E.actR b c) d) *
  (w * α * ∑ m : i,E.proj e (E.actL m c) * E.proj (E.actL m d) n) =
  (w * y * (α * α)) * ∑ b : g,∑ m : i,
   ∑ c : E.Idx,
    (∑ e : E.Idx,E.proj o (E.actR b e) * E.proj e (E.actL m c)) *
    (∑ d : E.Idx,E.proj (E.actR b c) d * E.proj (E.actL m d) n) := by
  simp_rw [mul_mul_mul_comm (y * α) _ (w * α),
   show y * α * (w * α) = w * y * (α * α) by ring, ← fms]
  congr 1
  simp_rw [fsm,fms]
  trans ∑ b : g,∑ m : i,∑ c : E.Idx,∑ e : E.Idx,∑ d : E.Idx,
   (E.proj o (E.actR b e) * E.proj e (E.actL m c)) *
   (E.proj (E.actR b c) d * E.proj (E.actL m d) n)
  · rw [fcm]
    conv_lhs=>arg 2;ext c;rw [fcm]
    conv_lhs=>arg 2;ext c;arg 2;ext d;rw [fcm]
    conv_lhs=>arg 2;ext c;rw [fcm]
    rw [fcm];refine fsc rfl fun b _ => ?_
    conv_lhs=>arg 2;ext c;arg 2;ext d;rw [fcm]
    (conv_lhs=>arg 2;ext c;rw [fcm]);rw [fcm]
    refine fsc rfl fun m _=>fsc rfl fun c _ => ?_
    rw [fcm]
    exact fsc rfl fun e _ => fsc rfl fun d _ => by ring
  · rfl
 rw [P]
 have Q : ∀ (b : g) (m : i) (c : E.Idx),
  ∑ e : E.Idx,E.proj o (E.actR b e) * E.proj e (E.actL m c) =
   E.proj o (E.actR b (E.actL m c)) := fun b m c => by
  trans ∑ e : E.Idx,E.proj o (E.actR b e) * E.proj (E.actR b e) (E.actR b (E.actL m c))
  · exact fsc rfl fun _ _ => by rw [E.proj_actR]
  · exact (esc (ggARE E b) _).trans (E.proj_idem _ _)
 have R : ∀ (b : g) (m : i) (c : E.Idx),
  ∑ d : E.Idx,E.proj (E.actR b c) d * E.proj (E.actL m d) n =
   E.proj (E.actR b (E.actL m c)) n := fun b m c => by
  trans ∑ d : E.Idx,E.proj (E.actL m (E.actR b c)) (E.actL m d) * E.proj (E.actL m d) n
  · exact fsc rfl fun _ _ => by rw [E.proj_actL]
  · exact (esc (ggALE E m)
      (fun k=>E.proj (E.actL m (E.actR b c)) k * E.proj k n)).trans
      ((E.proj_idem _ _).trans (by rw [E.actL_actR]))
 have S : ∀ (b : g) (m : i),
  ∑ c : E.Idx,E.proj o (E.actR b (E.actL m c)) * E.proj (E.actR b (E.actL m c)) n =
   E.proj o n := fun b m =>
  (esc ((ggALE E m).trans (ggARE E b)) _).trans (E.proj_idem o n)
 simp_rw [Q,R,S,fcs,fcu,nsmul_eq_mul, ← mac]
 have L : w * y * (α * α) * (Fintype.card g : ℂ) * (Fintype.card i : ℂ)=1 := by
  have h1 : (0 : ℝ) < Fintype.card i:=ncp.mpr fcp;
   have h2 : (0 : ℝ) < Fintype.card g:=ncp.mpr fcp
  have hR : (Real.sqrt (Fintype.card i : ℝ))⁻¹ * (Real.sqrt (Fintype.card g : ℝ))⁻¹ *
   (q101 i g * q101 i g) * (Fintype.card g : ℝ) * (Fintype.card i : ℝ)=1 := by
   rw [q102, ← mul_inv, ← rmp (le_of_lt h1), ← mul_inv,
    rms (by positivity), mac _ (Fintype.card g : ℝ),
    mcm (Fintype.card g : ℝ), inv_mul_cancel₀ (by positivity)]
  dsimp only [w,y, α];exact_mod_cast hR
 rw [mac (w * y) α α,L,omu]
private theorem q103 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {g c : Subgroup G} (E : GGB G g c) (u : GGH E E) (a' a : g) :
 let _ := fof g; let _ := fof c; let _ := E.instFintype
 (ggVc (ggVc (ggCR E) (ggHc u (ggId (q95 E)))) (ggDg (ggCR E))).mat a' a =
  if a'=a then ((q101 g c * q101 g c : ℝ) : ℂ) * ∑ i : E.Idx,u.mat i i else 0 := by
 let _:=fof g;let _:=fof c;let _:=E.instFintype;let α : ℂ := (q101 g c : ℂ)
 have hαs : star α = α := cjr _
 have k : ∀ (p : E.Idx × E.Idx) (x : g),
  (ggVc (ggCR E) (ggHc u (ggId (q95 E)))).mat p x =
   α * u.mat p.1 (E.actL x p.2) := fun p x => by
  have hc : (Fintype.card c : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
  change ∑ q : E.Idx × E.Idx,
   ((Fintype.card c : ℂ)⁻¹ * ∑ b : c,
    u.mat p.1 (E.actR b⁻¹ q.1) * star (E.proj p.2 (E.actR b⁻¹ q.2))) *
   (α * E.proj q.1 (E.actL x q.2))=_
  simp_rw [E.proj_adj,fsp]
  trans α * (Fintype.card c : ℂ)⁻¹ * ∑ b : c,∑ d : E.Idx,
   u.mat p.1 (E.actR b⁻¹ d) *
    (∑ e : E.Idx,E.proj d (E.actL x e) * E.proj (E.actR b⁻¹ e) p.2)
  · simp_rw [fms,fsm];rw [fcm]
    conv_lhs=>arg 2;ext e;rw [fcm]
    rw [fcm];refine fsc rfl fun b _ => ?_
    rw [fcm]
    exact fsc rfl fun d _ => fsc rfl fun e _ => by ring
  · have n : ∀ b d,∑ e : E.Idx,E.proj d (E.actL x e) * E.proj (E.actR b⁻¹ e) p.2 =
        E.proj (E.actR b⁻¹ d) (E.actL x p.2) := fun b d => by
      trans ∑ e : E.Idx,E.proj (E.actR b⁻¹ d) (E.actR b⁻¹ (E.actL x e)) *
       E.proj (E.actR b⁻¹ (E.actL x e)) (E.actL x p.2)
      · exact fsc rfl fun _ _ => by rw [E.proj_actR, ← E.actL_actR, E.proj_actL]
      · exact (esc ((ggALE E x).trans (ggARE E b⁻¹)) _).trans
          (E.proj_idem _ _)
    have o : ∀ b : c,∑ d : E.Idx,u.mat p.1 (E.actR b⁻¹ d) *
     E.proj (E.actR b⁻¹ d) (E.actL x p.2)=u.mat p.1 (E.actL x p.2) := fun b =>
     (esc (ggARE E b⁻¹) _).trans (u.mat_proj_right _ _)
    simp_rw [n,o,fcs,fcu,nsmul_eq_mul]
    rw [mac α, ← mac ((Fintype.card c : ℂ)⁻¹),inv_mul_cancel₀ hc,omu]
 change ∑ p : E.Idx × E.Idx,star (α * E.proj p.1 (E.actL a' p.2)) *
  (ggVc (ggCR E) (ggHc u (ggId (q95 E)))).mat p a=_
 have l : ∀ p : E.Idx × E.Idx,
  star (α * E.proj p.1 (E.actL a' p.2)) * (α * u.mat p.1 (E.actL a p.2)) =
   (α * α) * (E.proj (E.actL a' p.2) p.1 * u.mat p.1 (E.actL a p.2)) := fun p => by
  rw [smu,hαs,E.proj_adj];ring
 simp_rw [k,l, ← fms,fsp];rw [fcm]
 have hi : ∀ j : E.Idx,∑ i : E.Idx,E.proj (E.actL a' j) i * u.mat i (E.actL a j) =
  u.mat (E.actL a' j) (E.actL a j) := fun j=>u.proj_mat_left _ _
 simp_rw [hi];by_cases he : a'=a
 · subst he;rw [if_pos rfl,com];congr 1;simp_rw [u.mat_actL]
 · rw [if_neg he]
   have hz : ∀ j : E.Idx,u.mat (E.actL a' j) (E.actL a j)=0 := fun j => by
    by_contra hne
    have hg:=u.mat_grade _ _ hne;rw [E.actL_grade,E.actL_grade] at hg
    exact he (sxt (mrc hg))
   simp [hz]
private noncomputable def ggCC {G : Type} [Group G] [Fintype G] {n d o : Subgroup G}
 (E₁ : GGB G n d) (E₂ : GGB G d o) :
 GGH (q94 (q95 E₂) (q95 E₁)) (q95 (q94 E₁ E₂)) :=
 have u : ∀ (e g : E₁.Idx) (i l : E₂.Idx),
  (q94 (q95 E₂) (q95 E₁)).proj (i,e) (l,g) =
   (q95 (q94 E₁ E₂)).proj (e,i) (g,l) := fun e g i l => by
  let _:=fof d;simp only [ggCP,smu,star_inv₀,star_natCast,ssm,ivv]
  rw [mcm _ ((Fintype.card d : ℂ)⁻¹)]
 { mat := fun p q=>(q95 (q94 E₁ E₂)).proj p (q.2,q.1)
   mat_proj_right := fun p q => by
     let _:=E₁.instFintype;let _:=E₂.instFintype
     have:=(q95 (q94 E₁ E₂)).proj_idem p (q.2,q.1);change ∑ j : E₁.Idx × E₂.Idx,_=_ at this
     rw [← esc (Equiv.prodComm E₂.Idx E₁.Idx)] at this
     exact (fsc rfl fun (k : E₂.Idx × E₁.Idx) _=>cga (_ * ·) (u k.2 q.2 k.1 q.1)).trans this
   proj_mat_left := fun p q=>(q95 (q94 E₁ E₂)).proj_idem p (q.2,q.1)
   mat_grade := fun p q h=>((q95 (q94 E₁ E₂)).proj_grade _ _ h).trans (mir _ _)
   mat_actL := fun c p q=>(q95 (q94 E₁ E₂)).proj_actL c p (q.2,q.1)
   mat_actR := fun a p q=>(q95 (q94 E₁ E₂)).proj_actR a p (q.2,q.1) }
private def ggCM {G : Type} [Group G] {c d : Subgroup G}
 {E₁ E₂ : GGB G c d} (f : GGH E₁ E₂) :
 GGH (q95 E₁) (q95 E₂) where
 mat j i:=star (f.mat j i)
 mat_proj_right j i := by
  let _:=E₁.instFintype
  refine (fsc rfl fun k _ => ?_).trans
   ((ssm _ _).symm.trans (cga star (f.mat_proj_right j i)))
  change star (f.mat j k) * star (E₁.proj k i)=_;rw [← smu,mcm]
 proj_mat_left j i := by
  let _:=E₂.instFintype
  refine (fsc rfl fun k _ => ?_).trans
   ((ssm _ _).symm.trans (cga star (f.proj_mat_left j i)))
  change star (E₂.proj j k) * star (f.mat k i)=_;rw [← smu,mcm]
 mat_grade j i h:=cga Inv.inv (f.mat_grade j i (star_ne_zero.mp h))
 mat_actL b j i:=cga star (f.mat_actR b⁻¹ j i)
 mat_actR a j i:=cga star (f.mat_actL a⁻¹ j i)
private theorem q104 {G : Type} [Group G] {c d : Subgroup G}
 {X Y Z : GGB G c d}
 (u : GGH X Y) (v : GGH Y Z) :
 ggDg (ggVc u v) = ggVc (ggDg v) (ggDg u) :=
 q91 fun i k => by
  let _:=Y.instFintype
  change star (∑ j : Y.Idx,v.mat k j * u.mat j i) =
   ∑ j : Y.Idx,star (u.mat j i) * star (v.mat k j)
  rw [ssm]; exact fsc rfl fun _ _ => by rw [smu, mcm]
private theorem ggDg_hc {G : Type} [Group G] [Fintype G] {a b c : Subgroup G}
 {d g : GGB G a b} {e h : GGB G b c}
 (u : GGH d g) (v : GGH e h) :
 ggDg (ggHc u v) = ggHc (ggDg u) (ggDg v) :=
 q91 fun p q => by
  let _:=fof b
  change (starRingEnd ℂ) ((Fintype.card b : ℂ)⁻¹ * ∑ l : b,
   _)=(Fintype.card b : ℂ)⁻¹ * ∑ l : b,_
  simp only [map_mul,map_inv₀,map_natCast,map_sum]
  congr 1;refine (esc (Equiv.inv b) fun l =>
   (starRingEnd ℂ) (u.mat q.1 (d.actR l⁻¹ p.1)) *
    (starRingEnd ℂ) (v.mat q.2 (e.actL l p.2))).symm.trans
   (fsc rfl fun l _ => ?_)
  change (starRingEnd ℂ) (u.mat q.1 (d.actR l⁻¹⁻¹ p.1)) *
   (starRingEnd ℂ) (v.mat q.2 (e.actL l⁻¹ p.2))=_
  rw [ivv, ← u.mat_actR l⁻¹ q.1 (d.actR l p.1),(ggARi d l p.1).1,
   ← v.mat_actL l q.2 (e.actL l⁻¹ p.2),(ggALi e l p.2).2];rfl
private theorem ggVc_eq {G : Type} [Group G] {a b : Subgroup G}
 {X Y Z : GGB G a b} (u : GGH X Y) (v : GGH Y Z)
 (k : Z.Idx) (i : X.Idx) :
 (ggVc u v).mat k i =
  @Finset.sum Y.Idx ℂ _ (@Finset.univ Y.Idx Y.instFintype) fun m => v.mat k m * u.mat m i :=
 rfl
private theorem gZL {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (E : GGB G c d) :
 ggVc (ggVc (ggVc (ggDg (ggLU (q95 E))) (ggHc (ggCL E) (ggId (q95 E))))
  (ggAs (q95 E) E (q95 E)))
  (ggVc (ggHc (ggId (q95 E)) (ggDg (ggCR E)))
   (ggRU (q95 E))) = ggId (q95 E) := by
 let E':=q95 E;let E'':=q95 E'
 have k : ∀ {a b : Subgroup G} (X : GGB G a b),
  ggDg (ggId X)=ggId X := fun X=>q91 fun i j=>X.proj_adj j i
 have n : ∀ {a b : Subgroup G} {X Y : GGB G a b} (u : GGH X Y),
  ggDg (ggDg u)=u := fun _=>q91 fun _ _=>ssr _
 have e : ∀ {X : GGB G c d}
  (cL : GGH (ggOne d) (q94 E' X))
  (cR : GGH (ggOne c) (q94 X E')),
  ggDg (ggVc (ggVc (ggVc (ggDg (ggLU E')) (ggHc cL (ggId E'))) (ggAs E' X E'))
   (ggVc (ggHc (ggId E') (ggDg cR)) (ggRU E'))) =
  ggVc (ggVc (ggDg (ggRU E')) (ggHc (ggId E') cR))
   (ggVc (ggDg (ggAs E' X E')) (ggVc (ggHc (ggDg cL) (ggId E')) (ggLU E'))) :=
  fun cL cR => by
   rw [q104,q104,q104,q104,ggDg_hc,ggDg_hc,n,n,k]
 have hz : ggVc (ggVc (ggDg (ggRU E')) (ggHc (ggId E') (ggCL E')))
  (ggVc (ggDg (ggAs E' E'' E')) (ggVc (ggHc (ggDg (ggCR E')) (ggId E')) (ggLU E'))) =
  ggId E' := by
  have h0:=cga ggDg (gZR E');rwa [e,k] at h0
 have w : ∀ (q : E.Idx × (E.Idx × E.Idx)) (s : E.Idx × c),
  (ggHc (ggId E') (ggCR E)).mat q s =
   (ggHc (ggId E') (ggCL E')).mat q s := fun q s => by
  let _:=fof c
  change (Fintype.card c : ℂ)⁻¹ * ∑ l : c,_=(Fintype.card c : ℂ)⁻¹ * ∑ l : c,_
  congr 1;refine fsc rfl fun l _=>cga (_ * ·) ?_
  change _=(q101 c d : ℂ) * star (star (E.proj q.2.1 (E.actL (l * s.2)⁻¹⁻¹ q.2.2)))
  rw [ssr,ivv];rfl
 have z : ∀ (q : (E.Idx × E.Idx) × E.Idx) (r : E.Idx × (E.Idx × E.Idx)),
  (ggDg (ggAs E' E E')).mat q r =
   (ggDg (ggAs E' E'' E')).mat q r := fun q r => by
  let _:=fof c;let _:=fof d
  refine cga star ?_;change _ * ∑ g : c,_=_ * ∑ g : c,_
  congr 1;refine fsc rfl fun g _=>cga (_ * ·) ?_
  change _ * ∑ h : d,_=_ * ∑ h : d,_
  congr 1;refine fsc rfl fun h _=>cga (· * _) ?_
  change _=star (star (E.proj r.2.1 (E.actR h⁻¹⁻¹⁻¹ (E.actL g⁻¹⁻¹ q.1.2))))
  rw [ssr,ivv,ivv]
 have o : ggDg (ggVc (ggVc (ggVc (ggDg (ggLU E')) (ggHc (ggCL E) (ggId E'))) (ggAs E' E E'))
  (ggVc (ggHc (ggId E') (ggDg (ggCR E))) (ggRU E'))) =
  ggId E' := by
  rw [e];refine q91 fun j' j => ?_
  have hm:=congrFun (congrFun (cga GroupGradedHom.mat hz) j') j;simp only [ggVc_eq] at hm ⊢
  have A : ∀ (m : d × E.Idx) (q : (E.Idx × E.Idx) × E.Idx),
   (ggHc (ggDg (ggCL E)) (ggId E')).mat m q =
    (ggHc (ggDg (ggCR E')) (ggId E')).mat m q := fun m q => by
    let _:=fof d
    refine cga ((Fintype.card d : ℂ)⁻¹ * ·) (fsc rfl fun l _=>cga (· * _) ?_)
    exact cga (fun y=>star ((ggCR E').mat (q.1.1,y) m.1))
      (by change E.actR l⁻¹ q.1.2 = E.actR l⁻¹⁻¹⁻¹ q.1.2; rw [ivv])
  simp_rw [w,z,A];exact hm
 rw [← n (ggVc _ _),o,k]
end Group2Cat
private noncomputable abbrev ggCat (G : Type) [Group G] [Fintype G] [DecidableEq G] :
 RC2 :=
 { Obj:=Subgroup G,Hom1:=GGB G,Hom2:=GGH,instAddCommGroup:=ggACG,instModule:=ggMod
   instFiniteDimensional:=ggFD
   id2:=ggId
   vcomp:=ggVc
   vcomp_assoc := fun f g h=>q91 fun k i => by
     simp only [ggVc,fms,fsm,mac];exact fcm
   id2_vcomp := fun f=>q91 f.mat_proj_right
   vcomp_id2 := fun f=>q91 f.proj_mat_left
   add_vcomp := fun {_ _ _ Y _} f₁ f₂ g=>q91 fun _ _ => by
     let _:=Y.instFintype;change ∑ _ : Y.Idx,_ * (_ + _)=(∑ _,_) + ∑ _,_
     simp_rw [mul_add,fsa]
   vcomp_add := fun {_ _ _ Y _} f g₁ g₂=>q91 fun _ _ => by
     let _:=Y.instFintype;change ∑ _ : Y.Idx,(_ + _) * _=(∑ _,_) + ∑ _,_
     simp_rw [add_mul,fsa]
   smul_vcomp := fun {_ _ _ Y _} c f g=>q91 fun _ _ => by
     let _:=Y.instFintype;change ∑ _ : Y.Idx,_ * (c * _)=c * ∑ _,_
     simp_rw [mul_left_comm _ c, ← fms]
   vcomp_smul := fun {_ _ _ Y _} c f g=>q91 fun _ _ => by
     let _:=Y.instFintype;change ∑ _ : Y.Idx,(c * _) * _=c * ∑ _,_
     simp_rw [mac, ← fms]
   dag:=ggDg
   dag_dag := fun _=>q91 fun _ _=>ssr _
   dag_vcomp := fun {_ _ _ Y _} f g=>q91 fun _ _ => by
     let _:=Y.instFintype;change star (∑ _ : Y.Idx,_ * _)=∑ _,star _ * star _
     rw [ssm]; exact fsc rfl fun _ _ => by rw [smu, mcm]
   dag_id2 := fun E=>q91 fun i j=>E.proj_adj j i
   dag_add := fun _ _=>q91 fun _ _=>sta _ _
   dag_smul := fun c f=>q91 fun i j => by
     change star (c * f.mat j i)=star c * star (f.mat j i);rw [smu,mcm]
   vcomp_dag_eq_zero := fun {L₁ L₂ E₁ E₂} f h0 => by
     let _:=E₁.instFintype;let _:=E₂.instFintype;refine q91 fun j i => ?_
     have hd : (∑ k : E₂.Idx,Complex.normSq (f.mat k i))=0 := by
       have:=cga (fun u : GGH E₁ E₁=>(u.mat i i).re) h0
       change (∑ k : E₂.Idx,star (f.mat k i) * f.mat k i).re=0 at this
       have hterm : ∀ k : E₂.Idx,
           star (f.mat k i) * f.mat k i=(Complex.normSq (f.mat k i) : ℂ) := fun k => by
         rw [mcm,csd,Complex.mul_conj]
       simp_rw [hterm, ← Complex.ofReal_sum,cre] at this;exact this
     exact Complex.normSq_eq_zero.mp
       ((Finset.sum_eq_zero_iff_of_nonneg fun _ _=>Complex.normSq_nonneg _).mp hd j (fmu j))
   vcomp_dag_scalar_nonneg := fun {L₁ L₂ E₁ E₂} f c hc hid => by
     let _:=E₁.instFintype;let _:=E₂.instFintype
     obtain ⟨i,hi⟩ : ∃ i : E₁.Idx,0 < (E₁.proj i i).re := by
       by_contra hall
       have h0 : ∑ i : E₁.Idx,(E₁.proj i i).re=0 :=
         fsz fun i _=>le_antisymm (not_lt.mp fun hp=>hall ⟨i,hp⟩) ((q92 E₁).1 i)
       have hP0 : ∀ i j,E₁.proj i j=0 := fun i j => by
         have hd0 : (E₁.proj i i).re=0 :=
           le_antisymm (not_lt.mp fun hp=>hall ⟨i,hp⟩) ((q92 E₁).1 i)
         have hns : ∑ k : E₁.Idx,Complex.normSq (E₁.proj i k)=0 := by
           have h1:=cga Complex.re (E₁.proj_idem i i)
           have h2 : ∑ k : E₁.Idx,E₁.proj i k * E₁.proj k i =
               ((∑ k : E₁.Idx,Complex.normSq (E₁.proj i k) : ℝ) : ℂ) := by
             rw [Complex.ofReal_sum];refine fsc rfl fun k _ => ?_
             rw [← E₁.proj_adj i k,csd,Complex.mul_conj]
           rw [h2,cre] at h1;exact h1.trans hd0
         exact Complex.normSq_eq_zero.mp (le_antisymm
           ((Finset.single_le_sum (fun k _=>Complex.normSq_nonneg _)
             (fmu j)).trans hns.le) (Complex.normSq_nonneg _))
       exact hid (q91 hP0)
     have hre:=cga (fun u : GGH E₁ E₁=>(u.mat i i).re) hc
     change (∑ k : E₂.Idx,star (f.mat k i) * f.mat k i).re=(c * E₁.proj i i).re at hre
     have hPim : (E₁.proj i i).im=0 := by
       have:=cga Complex.im (E₁.proj_adj i i)
       change -(E₁.proj i i).im=(E₁.proj i i).im at this;linarith
     rw [Complex.mul_re,hPim,muz,sub_zero] at hre
     have hnn : 0 ≤ c.re * (E₁.proj i i).re := by
       rw [← hre]
       simp_rw [mcm (star _) _,csd,Complex.mul_conj, ← Complex.ofReal_sum,cre]
       exact Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
     exact nonneg_of_mul_nonneg_left hnn hi
   zero1:=ggZero
   id2_zero1 := fun _ _=>q91 fun i=>Empty.elim i
   dsum:=q93
   inl:=ggInl
   inr:=ggInr
   inl_dag := fun E₁ E₂=>q91 fun i' i => by
     let _:=E₁.instFintype;let _:=E₂.instFintype
     change ∑ s : E₁.Idx ⊕ E₂.Idx,_=E₁.proj i' i;rw [Fintype.sum_sum_type]
     simp only [ggInl,ggDg,E₁.proj_adj,stz,zmu,Finset.sum_const_zero,
       azr];exact E₁.proj_idem i' i
   inr_dag := fun E₁ E₂=>q91 fun j' j => by
     let _:=E₁.instFintype;let _:=E₂.instFintype
     change ∑ s : E₁.Idx ⊕ E₂.Idx,_=E₂.proj j' j;rw [Fintype.sum_sum_type]
     simp only [ggInr,ggDg,E₂.proj_adj,stz,zmu,Finset.sum_const_zero,
       zad];exact E₂.proj_idem j' j
   inl_dag_inr := fun E₁ E₂=>q91 fun j i => by
     let _:=E₁.instFintype;let _:=E₂.instFintype;change ∑ s : E₁.Idx ⊕ E₂.Idx,_=0
     rw [Fintype.sum_sum_type];simp [ggInl,ggInr,ggDg]
   dag_inl_add_dag_inr := fun E₁ E₂=>q91 fun s' s => by
     let _:=E₁.instFintype;let _:=E₂.instFintype
     change (∑ k : E₁.Idx,(ggInl E₁ E₂).mat s' k * star ((ggInl E₁ E₂).mat s k)) +
       (∑ k : E₂.Idx,(ggInr E₁ E₂).mat s' k * star ((ggInr E₁ E₂).mat s k)) =
         (q93 E₁ E₂).proj s' s
     rcases s' with i' | j' <;> rcases s with i | j
     · simp only [ggInl,ggInr,q93,E₁.proj_adj,zmu,Finset.sum_const_zero,azr]
       exact E₁.proj_idem i' i
     · simp [ggInl,ggInr,q93]
     · simp [ggInl,ggInr,q93]
     · simp only [ggInl,ggInr,q93,E₂.proj_adj,zmu,Finset.sum_const_zero,zad]
       exact E₂.proj_idem j' j
   splitProj := fun {L₁ L₂ E} p hp hd => by
     let _:=E.instFintype
     have hp' : ∀ i k,∑ j : E.Idx,p.mat i j * p.mat j k=p.mat i k :=
       fun i k=>congrFun (congrFun (cga GroupGradedHom.mat hp) i) k
     have hd' : ∀ i j,star (p.mat i j)=p.mat j i :=
       fun i j=>congrFun (congrFun (cga GroupGradedHom.mat hd) j) i
     let Y : GGB G L₁ L₂ :=
       { E with proj:=p.mat,proj_idem:=hp',proj_adj:=hd',
                proj_grade:=p.mat_grade,proj_actL:=p.mat_actL,proj_actR:=p.mat_actR }
     let ι : GGH Y E:=⟨p.mat,hp',p.proj_mat_left,p.mat_grade,p.mat_actL,p.mat_actR⟩
     exact ⟨Y, ι,q91 fun i k => by
         change ∑ j,star (p.mat j i) * p.mat j k=p.mat i k;simp_rw [hd',hp'],
       q91 fun i k => by
         change ∑ j,p.mat i j * star (p.mat k j)=p.mat i k;simp_rw [hd',hp']⟩
   one1:=ggOne
   finrank_one1 := fun L => by
     let _:=ggACG (ggOne L) (ggOne L);let _:=ggMod (ggOne L) (ggOne L)
     let e : ℂ ≃ₗ[ℂ] GGH (ggOne L) (ggOne L) :=
       { toFun := fun c=>c • ggId (ggOne L),map_add' := fun a b=>asm a b _
         map_smul' := fun a b => by simp [mul_smul]
         invFun := fun f=>f.mat (1 : L) (1 : L)
         left_inv := fun c => by change c * (if (1 : L) = 1 then 1 else 0) = c; simp
         right_inv := fun f=>q91 fun (a' : L) (a : L) => by
           change f.mat (1 : L) (1 : L) * (if a'=a then 1 else 0)=f.mat a' a
           by_cases h : a'=a
           · subst h;rw [if_pos rfl,muo];have ht:=(f.mat_actL a' (1 : L) (1 : L)).symm
             change f.mat (1 : L) (1 : L)=f.mat (a' * (1 : L)) (a' * (1 : L)) at ht
             simpa using ht
           · rw [if_neg h,muz];by_contra hne
             exact h (sxt (f.mat_grade a' a (Ne.symm hne))) }
     simpa using e.symm.finrank_eq
   comp1:=q94
   hcomp:=ggHc
   hcomp_id2 := fun _ _=>q91 fun _ _=>rfl
   hcomp_vcomp:=q97
   dag_hcomp := fun {L₁ L₂ L₃ E₁ E₂ F₁ F₂} f g=>q91 fun p q => by
     let _:=fof L₂
     change (starRingEnd ℂ) ((Fintype.card L₂ : ℂ)⁻¹ * ∑ l : L₂,
       _)=(Fintype.card L₂ : ℂ)⁻¹ * ∑ l : L₂,_
     simp only [map_mul,map_inv₀,map_natCast,map_sum];congr 1
     refine (esc (Equiv.inv L₂) fun l =>
       (starRingEnd ℂ) (f.mat q.1 (E₁.actR l⁻¹ p.1)) *
         (starRingEnd ℂ) (g.mat q.2 (F₁.actL l p.2))).symm.trans
       (fsc rfl fun l _ => ?_)
     change (starRingEnd ℂ) (f.mat q.1 (E₁.actR l⁻¹⁻¹ p.1)) *
       (starRingEnd ℂ) (g.mat q.2 (F₁.actL l⁻¹ p.2))=_
     rw [ivv, ← f.mat_actR l⁻¹ q.1 (E₁.actR l p.1),(ggARi E₁ l p.1).1,
       ← g.mat_actL l q.2 (F₁.actL l⁻¹ p.2),(ggALi F₁ l p.2).2];rfl
   add_hcomp := fun {_ L₂ _ _ _ _ _} f₁ f₂ g=>q91 fun _ _ => by
     let _:=fof L₂;change _ * ∑ _ : L₂,(_ + _) * _=_ * (∑ _,_) + _ * ∑ _,_
     simp_rw [add_mul,fsa,mul_add]
   hcomp_add := fun {_ L₂ _ _ _ _ _} f g₁ g₂=>q91 fun _ _ => by
     let _:=fof L₂;change _ * ∑ _ : L₂,_ * (_ + _)=_ * (∑ _,_) + _ * ∑ _,_
     simp_rw [mul_add,fsa,mul_add]
   smul_hcomp := fun {_ L₂ _ _ _ _ _} z f g=>q91 fun _ _ => by
     let _:=fof L₂;change _ * ∑ _ : L₂,(z * _) * _=z * (_ * ∑ _,_)
     simp_rw [mac, ← fms];rw [mul_left_comm]
   hcomp_smul := fun {_ L₂ _ _ _ _ _} z f g=>q91 fun _ _ => by
     let _:=fof L₂;change _ * ∑ _ : L₂,_ * (z * _)=z * (_ * ∑ _,_)
     simp_rw [mul_left_comm _ z, ← fms];rw [mul_left_comm]
   assoc:=ggAs
   assoc_dag := fun E₁ E₂ E₃=>q91 fun q' q => by
     let _:=E₁.instFintype;let _:=E₂.instFintype;let _:=E₃.instFintype
     change ∑ p : E₁.Idx × (E₂.Idx × E₃.Idx),
       star ((q94 E₁ (q94 E₂ E₃)).proj p (q'.1.1,(q'.1.2,q'.2))) *
       (q94 E₁ (q94 E₂ E₃)).proj p (q.1.1,(q.1.2,q.2))=_
     simp_rw [(q94 E₁ (q94 E₂ E₃)).proj_adj];rw [(q94 E₁ (q94 E₂ E₃)).proj_idem, ← q98];rfl
   dag_assoc := fun E₁ E₂ E₃=>q91 fun p' p => by
     let _:=E₁.instFintype;let _:=E₂.instFintype;let _:=E₃.instFintype
     change ∑ q : (E₁.Idx × E₂.Idx) × E₃.Idx,
       (q94 E₁ (q94 E₂ E₃)).proj p' (q.1.1,(q.1.2,q.2)) *
       star ((q94 E₁ (q94 E₂ E₃)).proj p (q.1.1,(q.1.2,q.2)))=_
     refine (esc (Equiv.prodAssoc E₁.Idx E₂.Idx E₃.Idx)
       (fun k=>(q94 E₁ (q94 E₂ E₃)).proj p' k * star ((q94 E₁ (q94 E₂ E₃)).proj p k))).trans ?_
     trans ∑ k : E₁.Idx × (E₂.Idx × E₃.Idx),
       (q94 E₁ (q94 E₂ E₃)).proj p' k * (q94 E₁ (q94 E₂ E₃)).proj k p
     · exact fsc rfl fun k _ => by
         exact cga (_ * ·) ((q94 E₁ (q94 E₂ E₃)).proj_adj p k)
     · exact (q94 E₁ (q94 E₂ E₃)).proj_idem p' p
   assoc_natural := fun {L₁ L₂ L₃ L₄ X₁ X₂ Y₁ Y₂ Z₁ Z₂} f g h => by
     have hmat : ∀ (i₁ j₁) (i₂ j₂) (i₃ j₃),
         (ggHc (ggHc f g) h).mat ((i₁,i₂),i₃) ((j₁,j₂),j₃) =
           (ggHc f (ggHc g h)).mat (i₁,(i₂,i₃)) (j₁,(j₂,j₃)) := by
       intro i₁ j₁ i₂ j₂ i₃ j₃;let _:=fof L₂;let _:=fof L₃
       change (Fintype.card L₃ : ℂ)⁻¹ * ∑ l₃ : L₃,
           ((Fintype.card L₂ : ℂ)⁻¹ * ∑ l₂ : L₂,
             f.mat i₁ (X₁.actR l₂⁻¹ j₁) * g.mat i₂ (Y₁.actL l₂ (Y₁.actR l₃⁻¹ j₂))) *
           h.mat i₃ (Z₁.actL l₃ j₃) =
         (Fintype.card L₂ : ℂ)⁻¹ * ∑ l₂ : L₂,
           f.mat i₁ (X₁.actR l₂⁻¹ j₁) *
           ((Fintype.card L₃ : ℂ)⁻¹ * ∑ l₃ : L₃,
             g.mat i₂ (Y₁.actR l₃⁻¹ (Y₁.actL l₂ j₂)) * h.mat i₃ (Z₁.actL l₃ j₃))
       simp_rw [Y₁.actL_actR,fms,fsm, ← fms];rw [fcm];simp_rw [fms]
       exact fsc rfl fun _ _ => fsc rfl fun _ _ => by ring
     refine q91 fun p q => ?_
     let _:=X₁.instFintype;let _:=Y₁.instFintype;let _:=Z₁.instFintype
     let _:=X₂.instFintype;let _:=Y₂.instFintype;let _:=Z₂.instFintype
     have hl : (ggVc (ggHc (ggHc f g) h) (ggAs X₂ Y₂ Z₂)).mat p q =
         (ggHc f (ggHc g h)).mat p (q.1.1,(q.1.2,q.2)) := by
       change ∑ r : (X₂.Idx × Y₂.Idx) × Z₂.Idx,
         (q94 X₂ (q94 Y₂ Z₂)).proj p (r.1.1,(r.1.2,r.2)) *
         (ggHc (ggHc f g) h).mat r q=_
       rw [← esc (Equiv.prodAssoc X₂.Idx Y₂.Idx Z₂.Idx).symm]
       exact (fsc rfl fun k _ => by dsimp; rw [hmat]; rfl).trans
         ((ggHc f (ggHc g h)).proj_mat_left p _)
     have hr : (ggVc (ggAs X₁ Y₁ Z₁) (ggHc f (ggHc g h))).mat p q =
         (ggHc f (ggHc g h)).mat p (q.1.1,(q.1.2,q.2)) :=
       (ggHc f (ggHc g h)).mat_proj_right p (q.1.1,(q.1.2,q.2))
     exact hl.trans hr.symm
   leftUnitor:=ggLU
   leftUnitor_dag := fun {L₁ L₂} E=>q91 fun p' p => by
     let _:=fof L₁;let _:=E.instFintype;have h1 : (0 : ℝ) ≤ Fintype.card L₁:=ncn _
     have hcsq : star (((Real.sqrt (Fintype.card L₁ : ℝ))⁻¹ : ℝ) : ℂ) *
         (((Real.sqrt (Fintype.card L₁ : ℝ))⁻¹ : ℝ) : ℂ)=(Fintype.card L₁ : ℂ)⁻¹ := by
       rw [csd,cjr, ← com, ← mul_inv,rms h1,Complex.ofReal_inv,crn]
     change ∑ j : E.Idx,star (_ * E.proj j (E.actL p'.1 p'.2)) *
       (_ * E.proj j (E.actL p.1 p.2))=(q94 (ggOne L₁) E).proj p' p
     have hmul : ∀ j : E.Idx,
         star ((((Real.sqrt (Fintype.card L₁ : ℝ))⁻¹ : ℝ) : ℂ) * E.proj j (E.actL p'.1 p'.2)) *
           ((((Real.sqrt (Fintype.card L₁ : ℝ))⁻¹ : ℝ) : ℂ) * E.proj j (E.actL p.1 p.2)) =
         (Fintype.card L₁ : ℂ)⁻¹ * (E.proj (E.actL p'.1 p'.2) j * E.proj j (E.actL p.1 p.2)) :=
       fun j => by rw [smu, mcm _ (star _), E.proj_adj, mul_mul_mul_comm, hcsq]
     simp_rw [hmul, ← fms];rw [E.proj_idem];exact (q99 E p'.1 p.1 p'.2 p.2).symm
   dag_leftUnitor := fun {L₁ L₂} E=>q91 fun j' j => by
     let _:=fof L₁;let _:=E.instFintype
     have hc : (Fintype.card L₁ : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
     have hcsq : (((Real.sqrt (Fintype.card L₁ : ℝ))⁻¹ : ℝ) : ℂ) *
         star (((Real.sqrt (Fintype.card L₁ : ℝ))⁻¹ : ℝ) : ℂ)=(Fintype.card L₁ : ℂ)⁻¹ := by
       rw [csd,cjr, ← com, ← mul_inv,
         rms (ncn _),Complex.ofReal_inv,crn]
     let c : ℂ := (((Real.sqrt (Fintype.card L₁ : ℝ))⁻¹ : ℝ) : ℂ)
     change ∑ p : L₁ × E.Idx,(c * E.proj j' (E.actL p.1 p.2)) *
       star (c * E.proj j (E.actL p.1 p.2))=E.proj j' j
     have hf : ∀ p : L₁ × E.Idx,
         (c * E.proj j' (E.actL p.1 p.2)) * star (c * E.proj j (E.actL p.1 p.2)) =
           (Fintype.card L₁ : ℂ)⁻¹ * (E.proj j' (E.actL p.1 p.2) *
             star (E.proj j (E.actL p.1 p.2))) := fun p => by
       rw [smu,mcm (star _) (star c),mul_mul_mul_comm,hcsq]
     simp_rw [hf, ← fms,fsp]
     have h1 : ∀ a : L₁,∑ i : E.Idx,E.proj j' (E.actL a i) * star (E.proj j (E.actL a i)) =
         E.proj j' j := fun a => by
       have hst : ∀ i,star (E.proj j (E.actL a i))=E.proj (E.actL a i) j := fun i => by
         rw [E.proj_adj]
       simp_rw [hst];exact (esc (ggALE E a) _).trans (E.proj_idem j' j)
     simp_rw [h1,fcs,fcu,nsmul_eq_mul];rw [← mac,inv_mul_cancel₀ hc,omu]
   leftUnitor_natural := fun {L₁ L₂ X Y} f=>q91 fun j p => by
     let _:=fof L₁;let _:=X.instFintype;let _:=Y.instFintype
     let c : ℂ := (((Real.sqrt (Fintype.card L₁ : ℝ))⁻¹ : ℝ) : ℂ)
     have hc : (Fintype.card L₁ : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
     have hr : (ggVc (ggLU X) f).mat j p=c * f.mat j (X.actL p.1 p.2) := by
       change ∑ i : X.Idx,f.mat j i * (c * X.proj i (X.actL p.1 p.2))=_
       simp_rw [mul_left_comm _ c, ← fms,f.mat_proj_right]
     have hl : (ggVc (ggHc (ggId (ggOne L₁)) f) (ggLU Y)).mat j p =
         c * f.mat j (X.actL p.1 p.2) := by
       change ∑ q : L₁ × Y.Idx,(c * Y.proj j (Y.actL q.1 q.2)) *
         ((Fintype.card L₁ : ℂ)⁻¹ * ∑ l : L₁,
           (if q.1=(p.1 : L₁) * l⁻¹ then 1 else 0) * f.mat q.2 (X.actL l p.2))=_
       have hstep : ∀ q : L₁ × Y.Idx,
           ∑ l : L₁,(if q.1=p.1 * l⁻¹ then (1 : ℂ) else 0) * f.mat q.2 (X.actL l p.2) =
             f.mat (Y.actL q.1 q.2) (X.actL p.1 p.2) := fun q => by
         rw [Finset.sum_eq_single (q.1⁻¹ * p.1)]
         · rw [mir,ivv,mcl,if_pos rfl,omu,
             ← f.mat_actL q.1 q.2, ← X.actL_mul,mcl]
         · intro l _ hl; rw [if_neg (fun he => hl (by rw [he]; group)), zmu]
         · intro h;exact absurd (fmu _) h
       simp_rw [hstep,mul_mul_mul_comm c _ ((Fintype.card L₁ : ℂ)⁻¹), ← fms,
         mac c ((Fintype.card L₁ : ℂ)⁻¹)];rw [fsp]
       have hy : ∀ a : L₁,
           ∑ y : Y.Idx,Y.proj j (Y.actL a y) * f.mat (Y.actL a y) (X.actL p.1 p.2) =
           f.mat j (X.actL p.1 p.2) := fun a =>
         (esc (ggALE Y a) _).trans (f.proj_mat_left _ _)
       simp_rw [hy,fcs,fcu,nsmul_eq_mul]
       rw [← mac ((Fintype.card L₁ : ℂ)⁻¹),inv_mul_cancel₀ hc,omu]
     exact hl.trans hr.symm
   rightUnitor:=ggRU
   rightUnitor_dag := fun {L₁ L₂} E=>q91 fun p' p => by
     let _:=fof L₂;let _:=E.instFintype
     have hcsq : star (((Real.sqrt (Fintype.card L₂ : ℝ))⁻¹ : ℝ) : ℂ) *
         (((Real.sqrt (Fintype.card L₂ : ℝ))⁻¹ : ℝ) : ℂ)=(Fintype.card L₂ : ℂ)⁻¹ := by
       rw [csd,cjr, ← com, ← mul_inv,
         rms (ncn _),Complex.ofReal_inv,crn]
     change ∑ j : E.Idx,star (_ * E.proj j (E.actR p'.2 p'.1)) *
       (_ * E.proj j (E.actR p.2 p.1))=(q94 E (ggOne L₂)).proj p' p
     have hmul : ∀ j : E.Idx,
         star ((((Real.sqrt (Fintype.card L₂ : ℝ))⁻¹ : ℝ) : ℂ) * E.proj j (E.actR p'.2 p'.1)) *
           ((((Real.sqrt (Fintype.card L₂ : ℝ))⁻¹ : ℝ) : ℂ) * E.proj j (E.actR p.2 p.1)) =
         (Fintype.card L₂ : ℂ)⁻¹ * (E.proj (E.actR p'.2 p'.1) j * E.proj j (E.actR p.2 p.1)) :=
       fun j => by rw [smu, mcm _ (star _), E.proj_adj, mul_mul_mul_comm, hcsq]
     simp_rw [hmul, ← fms];rw [E.proj_idem];exact (q100 E p'.1 p.1 p'.2 p.2).symm
   dag_rightUnitor := fun {L₁ L₂} E=>q91 fun j' j => by
     let _:=fof L₂;let _:=E.instFintype
     have hc : (Fintype.card L₂ : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
     have hcsq : (((Real.sqrt (Fintype.card L₂ : ℝ))⁻¹ : ℝ) : ℂ) *
         star (((Real.sqrt (Fintype.card L₂ : ℝ))⁻¹ : ℝ) : ℂ)=(Fintype.card L₂ : ℂ)⁻¹ := by
       rw [csd,cjr, ← com, ← mul_inv,
         rms (ncn _),Complex.ofReal_inv,crn]
     let c : ℂ := (((Real.sqrt (Fintype.card L₂ : ℝ))⁻¹ : ℝ) : ℂ)
     change ∑ p : E.Idx × L₂,(c * E.proj j' (E.actR p.2 p.1)) *
       star (c * E.proj j (E.actR p.2 p.1))=E.proj j' j
     have hf : ∀ p : E.Idx × L₂,
         (c * E.proj j' (E.actR p.2 p.1)) * star (c * E.proj j (E.actR p.2 p.1)) =
           (Fintype.card L₂ : ℂ)⁻¹ * (E.proj j' (E.actR p.2 p.1) *
             E.proj (E.actR p.2 p.1) j) := fun p => by
       rw [smu,E.proj_adj,mcm _ (star c),mul_mul_mul_comm,hcsq]
     simp_rw [hf, ← fms,fsp];rw [fcm]
     have h1 : ∀ b : L₂,∑ i : E.Idx,E.proj j' (E.actR b i) * E.proj (E.actR b i) j =
         E.proj j' j := fun b =>
       (esc (ggARE E b) _).trans (E.proj_idem j' j)
     simp_rw [h1,fcs,fcu,nsmul_eq_mul];rw [← mac,inv_mul_cancel₀ hc,omu]
   rightUnitor_natural := fun {L₁ L₂ X Y} f=>q91 fun j p => by
     let _:=fof L₂;let _:=X.instFintype;let _:=Y.instFintype
     let c : ℂ := (((Real.sqrt (Fintype.card L₂ : ℝ))⁻¹ : ℝ) : ℂ)
     have hc : (Fintype.card L₂ : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
     have hr : (ggVc (ggRU X) f).mat j p=c * f.mat j (X.actR p.2 p.1) := by
       change ∑ i : X.Idx,f.mat j i * (c * X.proj i (X.actR p.2 p.1))=_
       simp_rw [mul_left_comm _ c, ← fms,f.mat_proj_right]
     have hl : (ggVc (ggHc f (ggId (ggOne L₂))) (ggRU Y)).mat j p =
         c * f.mat j (X.actR p.2 p.1) := by
       change ∑ q : Y.Idx × L₂,(c * Y.proj j (Y.actR q.2 q.1)) *
         ((Fintype.card L₂ : ℂ)⁻¹ * ∑ l : L₂,
           f.mat q.1 (X.actR l⁻¹ p.1) * (if q.2=l * (p.2 : L₂) then 1 else 0))=_
       have hstep : ∀ q : Y.Idx × L₂,
           ∑ l : L₂,f.mat q.1 (X.actR l⁻¹ p.1) * (if q.2=l * p.2 then (1 : ℂ) else 0) =
             f.mat (Y.actR q.2 q.1) (X.actR p.2 p.1) := fun q => by
         rw [Finset.sum_eq_single (q.2 * p.2⁻¹)]
         · rw [icr,if_pos rfl,muo, ← f.mat_actR q.2 q.1, ← X.actR_mul,
             mir,ivv,icr]
         · intro l _ hl; rw [if_neg (fun he => hl (by rw [he, mcr])), muz]
         · intro h;exact absurd (fmu _) h
       simp_rw [hstep,mul_mul_mul_comm c _ ((Fintype.card L₂ : ℂ)⁻¹), ← fms,
         mac c ((Fintype.card L₂ : ℂ)⁻¹)];rw [fsp]
       rw [fcm]
       have hy : ∀ b : L₂,
           ∑ y : Y.Idx,Y.proj j (Y.actR b y) * f.mat (Y.actR b y) (X.actR p.2 p.1) =
           f.mat j (X.actR p.2 p.1) := fun b =>
         (esc (ggARE Y b) _).trans (f.proj_mat_left _ _)
       simp_rw [hy,fcs,fcu,nsmul_eq_mul]
       rw [← mac ((Fintype.card L₂ : ℂ)⁻¹),inv_mul_cancel₀ hc,omu]
     exact hl.trans hr.symm
   pentagon := fun {_ L₂ _ _ _} W X Y Z => by
     let _:=W.instFintype;let _:=X.instFintype
     let _:=Y.instFintype;let _:=Z.instFintype;let T:=q94 W (q94 X (q94 Y Z))
     refine q91 fun p q => ?_
     have hr : (ggVc (ggAs (q94 W X) Y Z) (ggAs W X (q94 Y Z))).mat p q =
         T.proj p (q.1.1.1,(q.1.1.2,(q.1.2,q.2))) := by
       change ∑ r : (W.Idx × X.Idx) × (Y.Idx × Z.Idx),
         T.proj p (r.1.1,(r.1.2,r.2)) *
         (q94 (q94 W X) (q94 Y Z)).proj r (q.1.1,(q.1.2,q.2))=_
       have he1 : ∀ r : (W.Idx × X.Idx) × (Y.Idx × Z.Idx),
           (q94 (q94 W X) (q94 Y Z)).proj r (q.1.1,(q.1.2,q.2)) =
             T.proj (r.1.1,(r.1.2,r.2)) (q.1.1.1,(q.1.1.2,(q.1.2,q.2))) :=
         fun r=>q98 W X (q94 Y Z) r.1.1 q.1.1.1 r.1.2 q.1.1.2 r.2 (q.1.2,q.2)
       refine (fsc rfl fun r _=>cga (_ * ·) (he1 r)).trans ?_
       exact (esc (Equiv.prodAssoc W.Idx X.Idx (Y.Idx × Z.Idx))
         (fun k=>T.proj p k * T.proj k _)).trans (T.proj_idem _ _)
     have ha1 : ∀ (r : (W.Idx × (X.Idx × Y.Idx)) × Z.Idx),
         (ggHc (ggAs W X Y) (ggId Z)).mat r q =
           (q94 (q94 W (q94 X Y)) Z).proj r ((q.1.1.1,(q.1.1.2,q.1.2)),q.2) := by
       intro r;rfl
     have hl1 : ∀ s : W.Idx × ((X.Idx × Y.Idx) × Z.Idx),
         (ggVc (ggHc (ggAs W X Y) (ggId Z)) (ggAs W (q94 X Y) Z)).mat s q =
           (q94 W (q94 (q94 X Y) Z)).proj s (q.1.1.1,((q.1.1.2,q.1.2),q.2)) := by
       intro s;exact (ggAs W (q94 X Y) Z).mat_proj_right s ((q.1.1.1,(q.1.1.2,q.1.2)),q.2)
     have ha2 : ∀ (p' : W.Idx × (X.Idx × (Y.Idx × Z.Idx)))
         (s : W.Idx × ((X.Idx × Y.Idx) × Z.Idx)),
         (ggHc (ggId W) (ggAs X Y Z)).mat p' s =
           T.proj p' (s.1,(s.2.1.1,(s.2.1.2,s.2.2))) := fun _ _=>rfl
     have hl : (ggVc (ggVc (ggHc (ggAs W X Y) (ggId Z))
         (ggAs W (q94 X Y) Z)) (ggHc (ggId W) (ggAs X Y Z))).mat p q =
         T.proj p (q.1.1.1,(q.1.1.2,(q.1.2,q.2))) := by
       change ∑ s : W.Idx × ((X.Idx × Y.Idx) × Z.Idx),
         (ggHc (ggId W) (ggAs X Y Z)).mat p s * _=_
       simp_rw [hl1,ha2]
       have he2 : ∀ s : W.Idx × ((X.Idx × Y.Idx) × Z.Idx),
           (q94 W (q94 (q94 X Y) Z)).proj s (q.1.1.1,((q.1.1.2,q.1.2),q.2)) =
             T.proj (s.1,(s.2.1.1,(s.2.1.2,s.2.2))) (q.1.1.1,(q.1.1.2,(q.1.2,q.2))) := by
         intro s;let _:=fof L₂
         dsimp only [T,ggCP];congr 1;refine fsc rfl fun l _ => ?_
         congr 1;exact q98 X Y Z s.2.1.1 _ s.2.1.2 _ s.2.2 _
       refine (fsc rfl fun s _=>cga (_ * ·) (he2 s)).trans ?_
       let es : (W.Idx × ((X.Idx × Y.Idx) × Z.Idx)) ≃ (W.Idx × (X.Idx × (Y.Idx × Z.Idx))) :=
         epc (eqr W.Idx) (Equiv.prodAssoc X.Idx Y.Idx Z.Idx)
       exact (esc es (fun k=>T.proj p k * T.proj k _)).trans (T.proj_idem _ _)
     exact hl.trans hr.symm
   triangle := fun {L₁ L₂ L₃} X Y=>q91 fun p q => by
     let _:=fof L₂;let c : ℂ := (((Real.sqrt (Fintype.card L₂ : ℝ))⁻¹ : ℝ) : ℂ)
     have hl : (ggVc (ggAs X (ggOne L₂) Y) (ggHc (ggId X) (ggLU Y))).mat p q =
         (ggHc (ggId X) (ggLU Y)).mat p (q.1.1,(q.1.2,q.2)) :=
       (ggHc (ggId X) (ggLU Y)).mat_proj_right p (q.1.1,(q.1.2,q.2))
     rw [hl]
     change (Fintype.card L₂ : ℂ)⁻¹ * ∑ l : L₂,
         X.proj p.1 (X.actR l⁻¹ q.1.1) * (c * Y.proj p.2 (Y.actL (l * (q.1.2 : L₂)) q.2)) =
       (Fintype.card L₂ : ℂ)⁻¹ * ∑ l : L₂,
         (c * X.proj p.1 (X.actR ((q.1.2 : L₂) * l⁻¹) q.1.1)) * Y.proj p.2 (Y.actL l q.2)
     congr 1
     conv_rhs=>rw [← esc (emr q.1.2)]
     refine fsc rfl fun l _ => ?_
     dsimp;rw [mir,mcl];ring
   conj1:=q95
   qdim:=ggQd
   coevR:=ggCR
   coevL:=ggCL
   zigzag_right:=gZR
   zigzag_left:=gZL
   coevR_dag := fun {L₁ L₂} E=>q91 fun (a' : L₁) (a : L₁) => by
     let _:=fof L₁;let _:=fof L₂;let _:=E.instFintype;have ht:=q103 E (ggId E) a' a
     have hid : ggVc (ggCR E) (ggHc (ggId E) (ggId (q95 E))) =
         ggCR E:=q91 (ggCR E).proj_mat_left
     rw [hid] at ht;rw [ht];change _=(ggQd E : ℂ) * (if a'=a then 1 else 0)
     by_cases h : a'=a
     · subst h;rw [if_pos rfl,if_pos rfl,muo,q102]
       change _ * ∑ i : E.Idx,E.proj i i=_;rw [(q92 E).2.2]
       dsimp only [ggQd];push_cast;ring
     · rw [if_neg h,if_neg h,muz]
   coevL_dag := fun {L₁ L₂} E=>q91 fun (b' : L₂) (b : L₂) => by
     let _:=fof L₁;let _:=fof L₂
     let _:=E.instFintype;have ht:=q103 (q95 E) (ggId (q95 E)) b' b
     have hid : ggVc (ggCR (q95 E))
         (ggHc (ggId (q95 E)) (ggId (q95 (q95 E)))) =
         ggCR (q95 E):=q91 (ggCR (q95 E)).proj_mat_left
     rw [hid] at ht
     change (ggVc (ggCR (q95 E)) (ggDg (ggCR (q95 E)))).mat b' b =
       (ggQd E : ℂ) * (if b'=b then 1 else 0)
     rw [ht];by_cases h : b'=b
     · subst h;rw [if_pos rfl,if_pos rfl,muo,q102]
       have htr : ∑ i : E.Idx,(q95 E).proj i i=((∑ i : E.Idx,(E.proj i i).re : ℝ) : ℂ) := by
         change ∑ i : E.Idx,star (E.proj i i)=_
         simp_rw [E.proj_adj];exact (q92 E).2.2
       change _ * ∑ i : E.Idx,(q95 E).proj i i=_
       rw [htr,mcm (Fintype.card L₂ : ℝ)];dsimp only [ggQd];push_cast;ring
     · rw [if_neg h,if_neg h,muz]
   qtrace_comm := fun {L₁ L₂ X Y} f g=>q91 fun (a' : L₁) (a : L₁) => by
     let _:=fof L₁;let _:=fof L₂;let _:=X.instFintype;let _:=Y.instFintype
     rw [q103 X (ggVc f g) a' a,q103 Y (ggVc g f) a' a];by_cases h : a'=a
     · subst h;rw [if_pos rfl,if_pos rfl];congr 1
       change ∑ i : X.Idx,∑ j : Y.Idx,g.mat i j * f.mat j i =
         ∑ j : Y.Idx,∑ i : X.Idx,f.mat j i * g.mat i j
       rw [fcm];exact fsc rfl fun j _=>fsc rfl fun i _=>mcm _ _
     · rw [if_neg h,if_neg h]
   qdim_comp1:=ggQd_c
   qdim_conj1 := fun {L₁ L₂} E => by
     let _:=fof L₁;let _:=fof L₂
     let _:=E.instFintype;dsimp only [ggQd];rw [mcm (Fintype.card L₂ : ℝ)]
     exact cga (· / Real.sqrt ((Fintype.card L₁ : ℝ) * (Fintype.card L₂ : ℝ)))
       (fsc rfl fun i _=>Complex.conj_re (E.proj i i))
   conjComp:=ggCC
   conjComp_dag := fun {L₁ L₂ L₃} E₁ E₂=>q91 fun q' q => by
     let _:=E₁.instFintype;let _:=E₂.instFintype;let _:=fof L₂
     change ∑ p : E₁.Idx × E₂.Idx,
       star ((q95 (q94 E₁ E₂)).proj p (q'.2,q'.1)) *
       (q95 (q94 E₁ E₂)).proj p (q.2,q.1)=_
     have hadj:=(q95 (q94 E₁ E₂)).proj_adj;simp_rw [hadj];rw [(q95 (q94 E₁ E₂)).proj_idem]
     change star ((Fintype.card L₂ : ℂ)⁻¹ * ∑ l : L₂,_)=(Fintype.card L₂ : ℂ)⁻¹ * ∑ l : L₂,_
     simp only [smu,star_inv₀,star_natCast,ssm,ivv];rw [mcm _ ((Fintype.card L₂ : ℂ)⁻¹)]
   dag_conjComp := fun E₁ E₂=>q91 fun p' p => by
     let _:=E₁.instFintype;let _:=E₂.instFintype
     change ∑ q : E₂.Idx × E₁.Idx,
       (q95 (q94 E₁ E₂)).proj p' (q.2,q.1) *
       star ((q95 (q94 E₁ E₂)).proj p (q.2,q.1))=_
     have hadj:=(q95 (q94 E₁ E₂)).proj_adj;simp_rw [hadj]
     exact (esc (Equiv.prodComm E₂.Idx E₁.Idx) (fun k=>(q95 (q94 E₁ E₂)).proj p' k *
         (q95 (q94 E₁ E₂)).proj k p)).trans ((q95 (q94 E₁ E₂)).proj_idem p' p)
   conjMap:=ggCM
   conjMap_id2 := fun _=>q91 fun _ _=>rfl
   conjMap_vcomp := fun {_ _ _ Y _} f g=>q91 fun _ _ => by
     let _:=Y.instFintype;change star (∑ _ : Y.Idx,_ * _)=∑ _ : Y.Idx,star _ * star _
     rw [ssm]; exact fsc rfl fun _ _ => by rw [smu, mcm]
   conjMap_dag := fun _=>q91 fun _ _=>rfl }
section BHDefs
private theorem q105 {α : Type} [Fintype α] [DecidableEq α] :
 (∀ i k : α, ∑ j : α, (if i = j then (1 : ℂ) else 0) * (if j = k then 1 else 0) =
  if i = k then 1 else 0) ∧
 (∀ i j : α, star (if i = j then (1 : ℂ) else 0) = if j = i then 1 else 0) :=
 ⟨fun i k => by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj.symm]
  · intro h;exact absurd (fmu _) h,
  fun i j => by by_cases h : i = j <;> simp [h, eq_comm]⟩
private noncomputable abbrev ggSR (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {L₁ L₂ : Subgroup G} (hL : L₂ ≤ L₁) : GGB G L₁ L₂ :=
 { Idx:=L₁,instFintype:=fof L₁,instDecidableEq:=inferInstance,grade:=sbv
   actL := fun a x=>a * x
   actL_one:=omu
   actL_mul:=mac
   actL_grade := fun _ _=>rfl
   actR := fun b x=>x * ⟨b.1,hL b.2⟩
   actR_one := fun x=>muo x
   actR_mul := fun b₁ b₂ x=>(mac x ⟨b₁.1,hL b₁.2⟩ ⟨b₂.1,hL b₂.2⟩).symm
   actR_grade := fun _ _=>rfl
   actL_actR := fun a b x=>(mac a x ⟨b.1,hL b.2⟩).symm
   proj := fun i j=>if i=j then 1 else 0
   proj_idem:=(@q105 _ (fof _) inferInstance).1
   proj_adj:=(@q105 _ (fof _) inferInstance).2
   proj_grade := fun _ _ h=>cga sbv (cnn.mp fun hn=>h (if_neg hn))
   proj_actL := fun a i j => by simp
   proj_actR := fun b i j => by simp }
private noncomputable abbrev ggSI (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {L₁ L₂ : Subgroup G} (hL : L₁ ≤ L₂) : GGB G L₁ L₂ :=
 { Idx:=L₂,instFintype:=fof L₂,instDecidableEq:=inferInstance,grade:=sbv
   actL := fun a x=>⟨a.1,hL a.2⟩ * x
   actL_one:=omu
   actL_mul := fun a₁ a₂ x=>mac ⟨a₁.1,hL a₁.2⟩ ⟨a₂.1,hL a₂.2⟩ x
   actL_grade := fun _ _=>rfl
   actR := fun b x=>x * b
   actR_one:=muo
   actR_mul := fun b₁ b₂ x=>(mac x b₁ b₂).symm
   actR_grade := fun _ _=>rfl
   actL_actR := fun a b x=>(mac ⟨a.1,hL a.2⟩ x b).symm
   proj := fun i j=>if i=j then 1 else 0
   proj_idem:=(@q105 _ (fof _) inferInstance).1
   proj_adj:=(@q105 _ (fof _) inferInstance).2
   proj_grade := fun _ _ h=>cga sbv (cnn.mp fun hn=>h (if_neg hn))
   proj_actL := fun a i j => by simp
   proj_actR := fun b i j => by simp }
private abbrev ggPt (G : Type) [Group G] (g : G) : GGB G ⊥ ⊥ where
 Idx:=PUnit
 instFintype:=inferInstance
 instDecidableEq:=inferInstance
 grade _:=g
 actL _ x:=x
 actL_one _:=rfl
 actL_mul _ _ _:=rfl
 actL_grade a _ := by rw [smb.mp a.2, omu]
 actR _ x:=x
 actR_one _:=rfl
 actR_mul _ _ _:=rfl
 actR_grade b _ := by rw [smb.mp b.2, muo]
 actL_actR _ _ _:=rfl
 proj _ _:=1
 proj_idem _ _ := by simp
 proj_adj _ _:=sto ℂ
 proj_grade _ _ _:=rfl
 proj_actL _ _ _:=rfl
 proj_actR _ _ _:=rfl
private theorem q106 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hL : d ≤ c) :
 (ggCat G).IsNonzero1 (ggSR G hL) := fun h0 =>
 (one_ne_zero (α := ℂ)) (by
  have:=congrFun (congrFun (cga GroupGradedHom.mat h0) (1 : c)) (1 : c)
  change (if (1 : c)=1 then (1 : ℂ) else 0)=0 at this;simp at this)
private theorem ggSI_nz (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {d c : Subgroup G} (hL : d ≤ c) :
 (ggCat G).IsNonzero1 (ggSI G hL) := fun h0 =>
 (one_ne_zero (α := ℂ)) (by
  have:=congrFun (congrFun (cga GroupGradedHom.mat h0) (1 : c)) (1 : c)
  change (if (1 : c)=1 then (1 : ℂ) else 0)=0 at this;simp at this)
private theorem bh_nz (G : Type) [Group G] [Fintype G] [DecidableEq G] (H K : Subgroup G) :
 (ggCat G).IsNonzero1
  ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H))
   (ggSI G (bot_le : ⊥ ≤ K))) := by
 refine (q33 (ggCat G) _).mp ?_;rw [(ggCat G).qdim_comp1]
 exact mul_pos
  ((q33 (ggCat G) _).mpr (q106 G bot_le))
  ((q33 (ggCat G) _).mpr (ggSI_nz G bot_le))
private noncomputable abbrev mkTOAux (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H K : Subgroup G) (g : G) : GGB G H K :=
 { Idx := { x : G // ∃ h ∈ H,∃ k ∈ K,h * g * k=x },instFintype:=fof _
   instDecidableEq:=inferInstance
   grade:=sbv
   actL := fun a x=>⟨a.1 * x.1,by
     rcases x.2 with ⟨h,hh,k,hk,hx⟩;rw [← hx]
     exact ⟨a.1 * h, H.mul_mem a.2 hh, k, hk, by group⟩⟩
   actL_one := fun x=>sxt (omu x.1)
   actL_mul := fun a₁ a₂ x=>sxt (mac a₁.1 a₂.1 x.1)
   actL_grade := fun _ _=>rfl
   actR := fun b x=>⟨x.1 * b.1,by
     rcases x.2 with ⟨h,hh,k,hk,hx⟩;rw [← hx]
     exact ⟨h, hh, k * b.1, K.mul_mem hk b.2, by group⟩⟩
   actR_one := fun x=>sxt (muo x.1)
   actR_mul := fun b₁ b₂ x=>sxt (mac x.1 b₁.1 b₂.1).symm
   actR_grade := fun _ _=>rfl
   actL_actR := fun a b x=>sxt (mac a.1 x.1 b.1).symm
   proj := fun i j=>if i=j then 1 else 0
   proj_idem:=(@q105 _ (fof _) inferInstance).1
   proj_adj:=(@q105 _ (fof _) inferInstance).2
   proj_grade := fun _ _ h=>cga sbv (cnn.mp fun hn=>h (if_neg hn))
   proj_actL := fun a i j => by
     by_cases h : i=j
     · subst h;simp
     · have hne : a.1 * i.1 ≠ a.1 * j.1 := fun he=>h (sxt (mlc he))
       rw [if_neg (fun he=>hne (cga Subtype.val he)),if_neg h]
   proj_actR := fun b i j => by
     by_cases h : i=j
     · subst h;simp
     · have hne : i.1 * b.1 ≠ j.1 * b.1 := fun he=>h (sxt (mrc he))
       rw [if_neg (fun he=>hne (cga Subtype.val he)),if_neg h] }
end BHDefs
private noncomputable abbrev mkBH (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H K : Subgroup G) : SFI (ggCat G) where
 N:=H
 M:=K
 gen:=(ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H))
  (ggSI G (bot_le : ⊥ ≤ K))
 gen_nonzero:=bh_nz G H K
private noncomputable abbrev mkTO (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H K : Subgroup G) (g : G) : (ggCat G).Hom1 H K :=
 mkTOAux G H K g
private noncomputable abbrev mkGS (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (K : Subgroup G) : SFI (ggCat G) where
 N:=(⊤ : Subgroup G)
 M:=K
 gen:=ggSR G (le_top : K ≤ ⊤)
 gen_nonzero:=q106 G le_top
private noncomputable abbrev mkS3 : SFI (ggCat (eqP (Fin 3))) :=
 mkBH (eqP (Fin 3))
  (Subgroup.zpowers (Equiv.swap 0 1)) (Subgroup.zpowers (Equiv.swap 1 2))
section BHProofs
private theorem q107 (G : Type) [Group G] [Finite G] :
 @Fintype.card (⊥ : Subgroup G) (fof _) = 1 := by
 let _ : Fintype (⊥ : Subgroup G):=fof _
 have _ : Unique (⊥ : Subgroup G) := { default:=1,uniq := fun x=>sxt (smb.mp x.2) }
 exact Fintype.card_unique
private theorem ggSR_qd (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hL : d ≤ c) :
 let _ := fof c; let _ := fof d
 (ggCat G).qdim (ggSR G hL) =
  Real.sqrt ((Fintype.card c : ℝ) / (Fintype.card d : ℝ)) := by
 let _:=fof c;let _:=fof d;have h1 : (0 : ℝ) < Fintype.card c:=ncp.mpr fcp
 have h2 : (0 : ℝ) < Fintype.card d:=ncp.mpr fcp
 change (∑ i : c,((if i=i then (1 : ℂ) else 0)).re) /
  Real.sqrt ((Fintype.card c : ℝ) * (Fintype.card d : ℝ))=_
 simp only [if_pos,Complex.one_re,fcs,fcu,nsmul_eq_mul,muo]
 rw [rmp (le_of_lt h1),Real.sqrt_div (le_of_lt h1), ← div_div]
 have : (Fintype.card c : ℝ) / Real.sqrt (Fintype.card c : ℝ) =
  Real.sqrt (Fintype.card c : ℝ) := by
  rw [div_eq_iff (by positivity), rms (le_of_lt h1)]
 rw [this]
private theorem ggSI_qd (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {d c : Subgroup G} (hL : d ≤ c) :
 let _ := fof d; let _ := fof c
 (ggCat G).qdim (ggSI G hL) =
  Real.sqrt ((Fintype.card c : ℝ) / (Fintype.card d : ℝ)) := by
 let _:=fof d;let _:=fof c;have h1 : (0 : ℝ) < Fintype.card d:=ncp.mpr fcp
 have h2 : (0 : ℝ) < Fintype.card c:=ncp.mpr fcp
 change (∑ i : c,((if i=i then (1 : ℂ) else 0)).re) /
  Real.sqrt ((Fintype.card d : ℝ) * (Fintype.card c : ℝ))=_
 simp only [if_pos,Complex.one_re,fcs,fcu,nsmul_eq_mul,muo]
 rw [rmp (le_of_lt h1),Real.sqrt_div (le_of_lt h2),mcm (Real.sqrt _), ← div_div]
 have : (Fintype.card c : ℝ) / Real.sqrt (Fintype.card c : ℝ) =
  Real.sqrt (Fintype.card c : ℝ) := by
  rw [div_eq_iff (by positivity), rms (le_of_lt h2)]
 rw [this]
private theorem bh_qi (G : Type) [Group G] [Fintype G] [DecidableEq G] (H K : Subgroup G) :
 let _ := fof H; let _ := fof K
 (ggCat G).qdim (mkBH G H K).gen=Real.sqrt ((Fintype.card H : ℝ) * (Fintype.card K : ℝ)) ∧
 (mkBH G H K).index =
  ((Fintype.card H * Fintype.card K : ℕ) : ℝ) := by
 let _:=fof H;let _:=fof K
 have hq : (ggCat G).qdim (mkBH G H K).gen =
  Real.sqrt ((Fintype.card H : ℝ) * (Fintype.card K : ℝ)) := by
  refine (ggQd_c (ggSR G (bot_le : ⊥ ≤ H)) (ggSI G (bot_le : ⊥ ≤ K))).trans ?_
  change (ggCat G).qdim (ggSR G (bot_le : ⊥ ≤ H)) * (ggCat G).qdim (ggSI G (bot_le : ⊥ ≤ K))=_
  rw [ggSR_qd G (bot_le : ⊥ ≤ H),ggSI_qd G (bot_le : ⊥ ≤ K),q107,nco,div_one,
   div_one,rmp (ncn _)]
 refine ⟨hq, ?_⟩
 unfold SubfactorInclusion.index; rw [hq, rsq (by positivity), ncm]
private theorem q108 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H K : Subgroup G) (p q : H × K) :
 (mkBH G H K).gen.proj p q = if p = q then 1 else 0 := by
 let _ : Fintype (⊥ : Subgroup G):=fof _
 change (Fintype.card (⊥ : Subgroup G) : ℂ)⁻¹ * ∑ l : (⊥ : Subgroup G),_=_
 rw [q107,nco,ivo,omu,Finset.sum_eq_single 1]
 · have c : (⟨(1 : G),H.one_mem⟩ : H)=1:=rfl
   have d : (⟨(1 : G),K.one_mem⟩ : K)=1:=rfl;dsimp only [ggSR,ggSI]
   simp only [ivo,sco,c,d,muo,omu]
   by_cases h1 : p.1=q.1 <;> by_cases h2 : p.2=q.2 <;> simp [Prod.ext_iff,h1,h2]
 · intro l _ hl;exact absurd (sxt (smb.mp l.2)) hl
 · intro h;exact absurd (fmu _) h
private theorem q109 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H K : Subgroup G) (g : H ⊓ K = ⊥) :
 (mkBH G H K).IsIrreducible := by
 let C:=ggCat G;let E:=(mkBH G H K).gen
 let e : ℂ ≃ₗ[ℂ] C.Hom2 E E :=
  { toFun := fun c=>c • C.id2 E,map_add' := fun a b=>asm a b _
    map_smul' := fun a b => by simp [mul_smul]
    invFun := fun f=>f.mat ((1 : H),(1 : K)) ((1 : H),(1 : K))
    left_inv := fun c => by
      change c * E.proj ((1 : H),(1 : K)) ((1 : H),(1 : K))=c;rw [q108,if_pos rfl,muo]
    right_inv := fun f=>q91 fun (p : H × K) (q : H × K) => by
      change f.mat ((1 : H),(1 : K)) ((1 : H),(1 : K)) * E.proj p q=f.mat p q;rw [q108]
      by_cases h : p=q
      · subst h;rw [if_pos rfl,muo];have h1:=f.mat_actL p.1 (1,p.2) (1,p.2)
        have h2:=f.mat_actR p.2 (1,1) (1,1)
        change f.mat (p.1 * 1,p.2) (p.1 * 1,p.2)=f.mat (1,p.2) (1,p.2) at h1
        change f.mat (1,1 * p.2) (1,1 * p.2)=f.mat (1,1) (1,1) at h2
        rw [muo] at h1;rw [omu] at h2;exact (h1.trans h2).symm
      · rw [if_neg h,muz];by_contra hne
        have hg : p.1.1 * p.2.1=q.1.1 * q.2.1:=f.mat_grade p q (Ne.symm hne)
        have d : q.1.1⁻¹ * p.1.1 ∈ H ⊓ K := by
          refine ⟨H.mul_mem (H.inv_mem q.1.2) p.1.2, ?_⟩
          have j : q.1.1⁻¹ * p.1.1=q.2.1 * p.2.1⁻¹ := by
            apply mrc (b:=p.2.1)
            rw [icr,mac,hg,icl]
          rw [j];exact K.mul_mem q.2.2 (K.inv_mem p.2.2)
        rw [g,smb] at d
        have i : p.1.1=q.1.1:=(inv_mul_eq_one.mp d).symm;rw [i] at hg
        exact h (pex (sxt i) (sxt (mlc hg))) }
 exact e.finrank_eq.symm.trans (Module.finrank_self ℂ)
private theorem q110 (G : Type) [Group G] [Fintype G] [DecidableEq G] (H K : Subgroup G) (g : G) :
 (ggCat G).IsSimple1 (mkTO G H K g) := by
 let C:=ggCat G;let E:=mkTO G H K g
 let d : E.Idx := ⟨g, 1, H.one_mem, 1, K.one_mem, by simp⟩
 let e : ℂ ≃ₗ[ℂ] C.Hom2 E E :=
  { toFun := fun c=>c • C.id2 E,map_add' := fun a b=>asm a b _
    map_smul' := fun a b => by simp [mul_smul]
    invFun := fun f=>f.mat d d
    left_inv := fun c => by change c * (if d = d then 1 else 0) = c; simp
    right_inv := fun f=>q91 fun (y : { x : G // ∃ h ∈ H,∃ k ∈ K,h * g * k=x })
        (x : { x : G // ∃ h ∈ H,∃ k ∈ K,h * g * k=x }) => by
      change f.mat d d * (if y=x then 1 else 0)=f.mat y x;by_cases h : y=x
      · subst h;rw [if_pos rfl,muo];rcases y.2 with ⟨h,hh,k,hk,j⟩
        have i : E.actL ⟨h,hh⟩ (E.actR ⟨k,hk⟩ d)=y :=
          sxt (by change h * (g * k) = y.1; rwa [← mac])
        rw [← i,f.mat_actL,f.mat_actR]
      · rw [if_neg h,muz];by_contra hne
        exact h (sxt (f.mat_grade y x (Ne.symm hne))) }
 exact e.finrank_eq.symm.trans (Module.finrank_self ℂ)
private theorem to_qdim (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H K : Subgroup G) (g : G) :
 let _ := fof H; let _ := fof K; let _ : Fintype (conjInterSubgroup H K g) := fof _
 (ggCat G).qdim (mkTO G H K g) =
  Real.sqrt ((Fintype.card H : ℝ) * (Fintype.card K : ℝ)) /
   (Fintype.card (conjInterSubgroup H K g) : ℝ) := by
 let _:=fof H;let _:=fof K;let L:=conjInterSubgroup H K g;let _:=fof L
 let E:=mkTO G H K g;let _:=E.instFintype;let _ : DecidableEq E.Idx:=E.instDecidableEq
 let φ : H × K → E.Idx := fun p=>⟨p.1.1 * g * p.2.1,p.1.1,p.1.2,p.2.1,p.2.2,rfl⟩
 have w : ∀ x : E.Idx,
  (Finset.univ.filter fun p : H × K => φ p=x).card=Fintype.card L := by
  intro x;rcases x.2 with ⟨c,e,d,h,j⟩
  refine fsb (fun (p : H × K) _=>(⟨c⁻¹ * p.1.1,H.mul_mem (H.inv_mem e) p.1.2,
   ⟨d * p.2.1⁻¹,K.mul_mem h (K.inv_mem p.2.2), ?_⟩⟩ : L))
   (fun _ _=>fmu _) ?_ ?_
  · simp only [fmf,fmu,true_and] at *
    have hp : p.1.1 * g * p.2.1=c * g * d:=(cga sbv ‹φ p=x›).trans j.symm
    change g * (d * p.2.1⁻¹) * g⁻¹ = c⁻¹ * p.1.1
    have : c * (g * (d * p.2.1⁻¹) * g⁻¹) * g * p.2.1 = p.1.1 * g * p.2.1 := by rw [hp]; group
    have h1 : c * (g * (d * p.2.1⁻¹) * g⁻¹)=p.1.1:=mrc (mrc this);rw [← h1];group
  · intro k n o q he;simp only [fmf,fmu,true_and] at n q
    have hh : k.1=o.1:=sxt (mlc (cga sbv he))
    have z : k.1.1 * g * k.2.1=o.1.1 * g * o.2.1 :=
     (cga sbv n).trans (cga sbv q).symm
    rw [hh] at z;exact pex hh (sxt (mlc z))
  · intro l _;rcases l.2.2 with ⟨k',C,u⟩;change g * k' * g⁻¹ = l.1 at u
    have D : k' = g⁻¹ * l.1 * g := by rw [← u]; group
    refine ⟨(⟨c * l.1,H.mul_mem e l.2.1⟩,
     ⟨k'⁻¹ * d,K.mul_mem (K.inv_mem C) h⟩), ?_, ?_⟩
    · simp only [fmf,fmu,true_and, φ];apply sxt;change c * l.1 * g * (k'⁻¹ * d)=x.1
      rw [← j, ← u];group
    · apply sxt;dsimp;group
 have A : Fintype.card E.Idx * Fintype.card L=Fintype.card H * Fintype.card K := by
  have B : (Finset.univ : Finset (H × K)).card =
   ∑ x : E.Idx,(Finset.filter (fun p : H × K => φ p=x) Finset.univ).card :=
   Finset.card_eq_sum_card_fiberwise (fun _ _=>fmu _)
  simp only [fcu,Fintype.card_prod,w,fcs,sem] at B;exact B.symm
 have h1 : (0 : ℝ) < Fintype.card H:=ncp.mpr fcp;
  have h2 : (0 : ℝ) < Fintype.card K:=ncp.mpr fcp
 have hL : (0 : ℝ) < Fintype.card L:=ncp.mpr fcp
 have y : (Fintype.card E.Idx : ℝ) =
  ((Fintype.card H : ℝ) * (Fintype.card K : ℝ)) / (Fintype.card L : ℝ) := by
  rw [eq_div_iff hL.ne'];exact_mod_cast A
 change (∑ i : E.Idx,((if i=i then (1 : ℂ) else 0)).re) /
  Real.sqrt ((Fintype.card H : ℝ) * (Fintype.card K : ℝ))=_
 simp only [if_pos,Complex.one_re,fcs,fcu,nsmul_eq_mul,muo]
 rw [y, div_right_comm]; congr 1; rw [div_eq_iff (by positivity), rms (by positivity)]
private theorem q111 (G : Type) [Group G] [Fintype G] [DecidableEq G] (H K : Subgroup G) (g : G) :
 let C := ggCat G
 dis C (mkTO G H K g)
  (C.comp1 (C.comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G g))
   (ggSI G (bot_le : ⊥ ≤ K))) := by
 let C:=ggCat G;let E:=mkTO G H K g
 let W:=C.comp1 (C.comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G g))
  (ggSI G (bot_le : ⊥ ≤ K))
 let _:=fof H;let _:=fof K;let _:=E.instFintype
 have d : ∀ p q : (H × PUnit) × K,W.proj p q = if p=q then 1 else 0 := fun p q => by
  let _ : Fintype (⊥ : Subgroup G):=fof _
  change (Fintype.card (⊥ : Subgroup G) : ℂ)⁻¹ * ∑ D : (⊥ : Subgroup G),
   ((Fintype.card (⊥ : Subgroup G) : ℂ)⁻¹ * ∑ F : (⊥ : Subgroup G),_) * _=_
  rw [q107,nco,ivo,omu,Finset.sum_eq_single 1 _ (absurd (fmu _)),omu,
   Finset.sum_eq_single 1 _ (absurd (fmu _))]
  · have A : (⟨(1 : G),H.one_mem⟩ : H)=1:=rfl
    have B : (⟨(1 : G),K.one_mem⟩ : K)=1:=rfl
    rcases p with ⟨⟨e,⟨⟩⟩,i⟩;rcases q with ⟨⟨j,⟨⟩⟩,n⟩
    change ((if e=j * ⟨(1 : (⊥ : Subgroup G))⁻¹.1,_⟩ then (1 : ℂ) else 0) *
     (if (PUnit.unit : PUnit.{1})=PUnit.unit then 1 else 0)) *
     (if i=⟨(1 : (⊥ : Subgroup G)).1,_⟩ * n then 1 else 0)=_
    simp only [ivo,sco,A,B,muo,omu]
    by_cases hh : e=j <;> by_cases hk : i=n <;> simp [hh,hk]
  · intro l _ hl;exact absurd (sxt (smb.mp l.2)) hl
  · intro l _ hl;exact absurd (sxt (smb.mp l.2)) hl
 let f : C.Hom2 E W :=
  { mat := fun (p : (H × PUnit) × K) (x : { y : G // ∃ h ∈ H,∃ k ∈ K,h * g * k=y }) =>
      if p.1.1.1 * g * p.2.1=x.1 then 1 else 0
    mat_proj_right := fun p (x : { y : G // ∃ h ∈ H,∃ k ∈ K,h * g * k=y }) => by
      change ∑ y : E.Idx,_ * (if y=x then 1 else 0)=_;rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy;simp [hy]
      · intro h;exact absurd (fmu _) h
    proj_mat_left := fun p x => by
      change ∑ q : (H × PUnit) × K,W.proj p q * _=_
      simp_rw [d];rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq;simp [hq.symm]
      · intro h;exact absurd (fmu _) h
    mat_grade := fun p x h=>cnn.mp fun hn=>h (if_neg hn)
    mat_actL := fun a p x => by
      change (if (a.1 * p.1.1.1) * g * p.2.1=a.1 * x.1 then (1 : ℂ) else 0)=_
      simp only [mac,mrj]
    mat_actR := fun b p x => by
      change (if p.1.1.1 * g * (p.2.1 * b.1)=x.1 * b.1 then (1 : ℂ) else 0)=_
      simp only [← mac,mlj] }
 have o : f ≠ 0 := fun h0 => by
  let u : E.Idx := ⟨g, 1, H.one_mem, 1, K.one_mem, by simp⟩
  have:=congrFun (congrFun (cga GroupGradedHom.mat h0) (((1 : H),PUnit.unit),(1 : K))) u
  change (if (1 : G) * g * 1=g then (1 : ℂ) else 0)=0 at this;simp at this
 have hE:=q110 G H K g;rcases q22 C hE (C.vcomp f (C.dag f)) with ⟨z,hz⟩
 obtain ⟨w,c⟩:=q24 C (q20 C hE) o hz;refine ⟨(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • f, ?_⟩
 rw [q05 C,q02 C,q03 C,hz,w,sms,sms,cre,csd,cjr]
 have hc : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (z.re : ℂ)=1 := by
  norm_cast;rw [← mul_inv,rms (le_of_lt c),inv_mul_cancel₀ c.ne']
 rw [hc,osm]
private theorem q112 (G : Type) [Group G] [Fintype G] [DecidableEq G] (K : Subgroup G) (d : K) :
 let C := ggCat G; let IK := ggSI G (bot_le : ⊥ ≤ K)
 dis C (ggPt G d.1) (C.comp1 IK (C.conj1 IK)) := by
 let C:=ggCat G;let IK:=ggSI G (bot_le : ⊥ ≤ K);let _:=fof K
 let c : ℂ := (((Real.sqrt (Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ)
 have hc : (Fintype.card K : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
 let ι : C.Hom2 (ggPt G d.1) (C.comp1 IK (C.conj1 IK)) :=
  { mat := fun (p : K × K) _=>if p.1 * p.2⁻¹ = d then c else 0
    mat_proj_right := fun _ _ => by change ∑ _ : PUnit, _ * 1 = _; simp
    proj_mat_left := fun (p : K × K) _ => by
      change ∑ q : K × K,((Fintype.card K : ℂ)⁻¹ * ∑ l : K,
        (if p.1=q.1 * l⁻¹ then 1 else 0) * star (if p.2=q.2 * l⁻¹ then (1 : ℂ) else 0)) *
        (if q.1 * q.2⁻¹ = d then c else 0)=_
      have g : ∀ l : K,∑ q : K × K,
          (if p.1=q.1 * l⁻¹ then (1 : ℂ) else 0) *
          star (if p.2=q.2 * l⁻¹ then (1 : ℂ) else 0) *
          (if q.1 * q.2⁻¹ = d then c else 0) =
          if p.1 * p.2⁻¹ = d then c else 0 := fun l => by
        rw [Finset.sum_eq_single (p.1 * l,p.2 * l)]
        · simp [mac]
        · intro q _ hq;by_cases h1 : p.1=q.1 * l⁻¹
          · have h2 : p.2 ≠ q.2 * l⁻¹ := fun h2=>hq (pex
              (by rw [h1, icr]) (by rw [h2, icr]))
            simp [h2]
          · simp [h1]
        · intro h;exact absurd (fmu _) h
      simp_rw [mac ((Fintype.card K : ℂ)⁻¹),fsm, ← fms];rw [fcm]
      simp_rw [g,fcs,fcu,nsmul_eq_mul, ← mac,inv_mul_cancel₀ hc,omu]
    mat_grade := fun (p : K × K) _ h=>cga sbv (cnn.mp fun hn=>h (if_neg hn))
    mat_actL := fun a (p : K × K) _ => by
      have ha : a=1:=sxt (smb.mp a.2);subst ha
      change (if (1 * p.1) * p.2⁻¹ = d then c else 0)=_;rw [omu]
    mat_actR := fun b (p : K × K) _ => by
      have hb : b=1:=sxt (smb.mp b.2);subst hb
      change (if p.1 * (1⁻¹ * p.2)⁻¹ = d then c else 0)=_;simp }
 refine ⟨ι,q91 fun _ _ => ?_⟩
 change ∑ p : K × K,star (if p.1 * p.2⁻¹ = d then c else 0) *
  (if p.1 * p.2⁻¹ = d then c else 0)=1
 have j : star c * c=(Fintype.card K : ℂ)⁻¹ := by
  dsimp only [c];rw [csd,cjr, ← com, ← mul_inv,rms (ncn _),Complex.ofReal_inv,crn]
 have i : ∀ p : K × K,star (if p.1 * p.2⁻¹ = d then c else 0) *
  (if p.1 * p.2⁻¹ = d then c else 0) =
   if p.1=d * p.2 then (Fintype.card K : ℂ)⁻¹ else 0 := by
  intro p
  have e : p.1 * p.2⁻¹ = d ↔ p.1=d * p.2 :=
   ⟨fun h => by rw [← h, icr], fun h => by rw [h, mcr]⟩
  by_cases h : p.1 * p.2⁻¹ = d
  · rw [if_pos h,if_pos (e.mp h),j]
  · rw [if_neg h,if_neg (mt e.mpr h),stz,zmu]
 simp_rw [i,fsp];rw [fcm];simp
private theorem q113 (G : Type) [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) (d : H) :
 let C := ggCat G; let RH := ggSR G (bot_le : ⊥ ≤ H)
 dis C (ggPt G d.1) (C.comp1 (C.conj1 RH) RH) := by
 let C:=ggCat G;let RH:=ggSR G (bot_le : ⊥ ≤ H);let _:=fof H
 let c : ℂ := (((Real.sqrt (Fintype.card H : ℝ))⁻¹ : ℝ) : ℂ)
 have hc : (Fintype.card H : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
 let ι : C.Hom2 (ggPt G d.1) (C.comp1 (C.conj1 RH) RH) :=
  { mat := fun (p : H × H) _=>if p.1⁻¹ * p.2=d then c else 0
    mat_proj_right := fun _ _ => by change ∑ _ : PUnit, _ * 1 = _; simp
    proj_mat_left := fun (p : H × H) _ => by
      change ∑ q : H × H,((Fintype.card H : ℂ)⁻¹ * ∑ l : H,
        star (if p.1=l⁻¹⁻¹ * q.1 then (1 : ℂ) else 0) * (if p.2=l * q.2 then 1 else 0)) *
        (if q.1⁻¹ * q.2=d then c else 0)=_
      simp_rw [ivv]
      have g : ∀ l : H,∑ q : H × H,
          star (if p.1=l * q.1 then (1 : ℂ) else 0) *
          (if p.2=l * q.2 then (1 : ℂ) else 0) *
          (if q.1⁻¹ * q.2=d then c else 0) =
          if p.1⁻¹ * p.2=d then c else 0 := fun l => by
        rw [Finset.sum_eq_single (l⁻¹ * p.1,l⁻¹ * p.2)]
        · simp [mac]
        · intro q _ hq;by_cases h1 : p.1=l * q.1
          · have h2 : p.2 ≠ l * q.2 := fun h2=>hq (pex
              (by rw [h1, icl]) (by rw [h2, icl]))
            simp [h2]
          · simp [h1]
        · intro h;exact absurd (fmu _) h
      simp_rw [mac ((Fintype.card H : ℂ)⁻¹),fsm, ← fms];rw [fcm]
      simp_rw [g,fcs,fcu,nsmul_eq_mul, ← mac,inv_mul_cancel₀ hc,omu]
    mat_grade := fun (p : H × H) _ h=>cga sbv (cnn.mp fun hn=>h (if_neg hn))
    mat_actL := fun a (p : H × H) _ => by
      have ha : a=1:=sxt (smb.mp a.2);subst ha
      change (if (p.1 * 1⁻¹)⁻¹ * p.2=d then c else 0)=_;simp
    mat_actR := fun b (p : H × H) _ => by
      have hb : b=1:=sxt (smb.mp b.2);subst hb
      change (if p.1⁻¹ * (p.2 * 1)=d then c else 0)=_;rw [muo] }
 refine ⟨ι,q91 fun _ _ => ?_⟩
 change ∑ p : H × H,star (if p.1⁻¹ * p.2=d then c else 0) *
  (if p.1⁻¹ * p.2=d then c else 0)=1
 have j : star c * c=(Fintype.card H : ℂ)⁻¹ := by
  dsimp only [c];rw [csd,cjr, ← com, ← mul_inv,rms (ncn _),Complex.ofReal_inv,crn]
 have i : ∀ p : H × H,star (if p.1⁻¹ * p.2=d then c else 0) *
  (if p.1⁻¹ * p.2=d then c else 0) =
   if p.2=p.1 * d then (Fintype.card H : ℂ)⁻¹ else 0 := by
  intro p
  have e : p.1⁻¹ * p.2=d ↔ p.2=p.1 * d :=
   ⟨fun h => by rw [← h, mcl], fun h => by rw [h, icl]⟩
  by_cases h : p.1⁻¹ * p.2=d
  · rw [if_pos h,if_pos (e.mp h),j]
  · rw [if_neg h,if_neg (mt e.mpr h),stz,zmu]
 simp_rw [i,fsp];simp
private noncomputable def ggPMIso (G : Type) [Group G] [Fintype G] [DecidableEq G] (c d : G) :
 (ggCat G).UnitaryIso2 (ggPt G (c * d))
  ((ggCat G).comp1 (ggPt G c) (ggPt G d)) :=
 have hp : ∀ p q : PUnit × PUnit,
  ((ggCat G).comp1 (ggPt G c) (ggPt G d)).proj p q=1 := fun _ _ => by
  let _ : Fintype (⊥ : Subgroup G):=fof _
  change (Fintype.card (⊥ : Subgroup G) : ℂ)⁻¹ * ∑ _ : (⊥ : Subgroup G),(1 : ℂ) * 1=1
  rw [q107];simp
 { hom :=
     { mat := fun _ _=>1
       mat_proj_right := fun _ _ => by change ∑ _ : PUnit, (1 : ℂ) * 1 = 1; simp
       proj_mat_left := fun (p : PUnit × PUnit) _ => by
         exact (fsc rfl fun q _ => by rw [hp p q, muo]).trans (by simp)
       mat_grade := fun _ _ _=>rfl
       mat_actL := fun _ _ _=>rfl
       mat_actR := fun _ _ _=>rfl }
   hom_dag := q91 fun _ _ => by change ∑ _ : PUnit × PUnit, star (1 : ℂ) * 1 = 1; simp
   dag_hom:=q91 fun (p : PUnit × PUnit) (q : PUnit × PUnit) => by
     exact (by simp : ∑ _ : PUnit, (1 : ℂ) * star 1 = 1).trans (hp p q).symm }
private noncomputable def ggRPIso (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H : Subgroup G) (c : H) :
 (ggCat G).UnitaryIso2
  ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G c.1))
  (ggSR G (bot_le : ⊥ ≤ H)) :=
 let _:=fof H;let _ : Fintype (⊥ : Subgroup G):=fof _
 have hp : ∀ p q : H × PUnit,
  ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G c.1)).proj p q =
   if p.1=q.1 then 1 else 0 := fun p q => by
  change (Fintype.card (⊥ : Subgroup G) : ℂ)⁻¹ * ∑ l : (⊥ : Subgroup G),_=_
  rw [q107,nco,ivo,omu,Finset.sum_eq_single 1]
  · have d : (⟨(1 : G),H.one_mem⟩ : H)=1:=rfl;dsimp only [ggSR,ggPt];simp [d]
  · intro l _ hl;exact absurd (sxt (smb.mp l.2)) hl
  · intro h;exact absurd (fmu _) h
 { hom :=
     { mat := fun (a : H) (p : H × PUnit)=>if a=p.1 * c then 1 else 0
       mat_proj_right := fun (a : H) (p : H × PUnit) => by
         refine (fsc rfl fun q _=>cga (_ * ·) (hp q p)).trans ?_
         rw [fsp];by_cases ha : a=p.1 * c <;> simp [ha]
       proj_mat_left := fun (a : H) (p : H × PUnit) => by
         change ∑ b : H,(if a=b then (1 : ℂ) else 0) * _=_;simp
       mat_grade := fun (a : H) (p : H × PUnit) h=>cga sbv (cnn.mp fun hn=>h (if_neg hn))
       mat_actL := fun (a' : H) (a : H) (p : H × PUnit) => by
         change (if a' * a=(a' * p.1) * c then (1 : ℂ) else 0)=_;simp [mac]
       mat_actR := fun b (a : H) (p : H × PUnit) => by
         have hb : b=1:=sxt (smb.mp b.2);subst hb
         have d : (⟨(1 : G),H.one_mem⟩ : H)=1:=rfl
         dsimp only [ggSR,ggPt];simp [d] }
   hom_dag:=q91 fun (p : H × PUnit) (q : H × PUnit) => by
     refine Eq.trans ?_ (hp p q).symm
     change ∑ a : H,star (if a=p.1 * c then (1 : ℂ) else 0) *
       (if a=q.1 * c then 1 else 0)=_
     rw [Finset.sum_eq_single (p.1 * c)]
     · by_cases h : p.1=q.1 <;> simp [h]
     · intro a _ ha;simp [ha]
     · intro h;exact absurd (fmu _) h
   dag_hom:=q91 fun (a : H) (b : H) => by
     change ∑ p : H × PUnit,(if a=p.1 * c then (1 : ℂ) else 0) *
       star (if b=p.1 * c then 1 else 0) = if a=b then 1 else 0
     rw [fsp,Finset.sum_eq_single (a * c⁻¹)]
     · by_cases h : a=b
       · subst h;simp
       · rw [if_neg h]
         exact fsz fun _ _ => by simp [Ne.symm h]
     · intro x _ hx
       have e : a ≠ x * c := fun he => hx (by rw [he, mcr])
       simp [e]
     · intro h;exact absurd (fmu _) h }
private theorem q114 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H K : Subgroup G) {g : G} {m : ℕ}
 (e : (ggCat G).IsSubobject ((ggCat G).comp1
  ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G g))
  (ggSI G (bot_le : ⊥ ≤ K)))
  ((mkBH G H K).altOdd m))
 (c : K) (d : H) :
 (ggCat G).IsSubobject
  ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G (g * (c.1 * d.1))))
   (ggSI G (bot_le : ⊥ ≤ K)))
  ((mkBH G H K).altOdd (m + 1)) := by
 let C:=ggCat G;let S:=mkBH G H K
 let RH:=ggSR G (bot_le : ⊥ ≤ H);let IK:=ggSI G (bot_le : ⊥ ≤ K)
 have h1 : dis C (ggPt G (c.1 * d.1))
  (C.comp1 (C.comp1 IK (C.conj1 IK)) (C.comp1 (C.conj1 RH) RH)) :=
  q26 C (q27 C (ggPMIso G c.1 d.1))
   (q28 C (q112 G K c) (q113 G H d))
 have h2 : dis C
  (C.comp1 (C.comp1 RH (ggPt G (g * (c.1 * d.1)))) IK)
  (C.comp1 (C.comp1 (C.comp1 (C.comp1 RH (ggPt G g)) IK) (C.conj1 S.gen)) S.gen) := by
  have hA : dis C
   (C.comp1 (C.comp1 RH (ggPt G (g * (c.1 * d.1)))) IK)
   (C.comp1 (C.comp1 (C.comp1 RH (ggPt G g))
    (C.comp1 (C.comp1 IK (C.conj1 IK)) (C.comp1 (C.conj1 RH) RH))) IK) :=
   q28 C
    (q26 C (q27 C (uiTr C (uiHc C (uiRf C RH) (ggPMIso G g (c.1 * d.1)))
     (uiSy C ⟨C.assoc _ _ _,dad C _ _ _,dda C _ _ _⟩)))
     (q28 C (q25 C _) h1))
    (q25 C IK)
  let A:=C.comp1 RH (ggPt G g)
  let uA : dui C
   (C.comp1 (C.comp1 A (C.comp1 (C.comp1 IK (C.conj1 IK)) (C.comp1 (C.conj1 RH) RH))) IK)
   (C.comp1 (C.comp1 (C.comp1 A IK) (C.conj1 S.gen)) S.gen) := by
   have a1 : dui C
    (C.comp1 A (C.comp1 (C.comp1 IK (C.conj1 IK)) (C.comp1 (C.conj1 RH) RH)))
    (C.comp1 (C.comp1 (C.comp1 A IK) (C.comp1 (C.conj1 IK) (C.conj1 RH))) RH) :=
    uiTr C
     (uiSy C ⟨C.assoc _ _ _,dad C _ _ _,dda C _ _ _⟩)
     (uiTr C (uiHc C (uiSy C ⟨C.assoc _ _ _,dad C _ _ _,dda C _ _ _⟩)
      (uiRf C _))
      (uiTr C ⟨C.assoc _ _ _,dad C _ _ _,dda C _ _ _⟩
       (uiTr C (uiHc C (uiRf C _)
        (uiSy C ⟨C.assoc _ _ _,dad C _ _ _,dda C _ _ _⟩))
        (uiSy C ⟨C.assoc _ _ _,dad C _ _ _,dda C _ _ _⟩))))
   exact uiTr C (uiHc C a1 (uiRf C IK))
    (uiTr C ⟨C.assoc _ _ _,dad C _ _ _,dda C _ _ _⟩ (uiHc C
     (uiHc C (uiRf C _) ⟨C.conjComp RH IK,C.conjComp_dag RH IK,C.dag_conjComp RH IK⟩)
     (uiRf C S.gen)))
  exact q26 C hA (q27 C uA)
 have h3 : dis C
  (C.comp1 (C.comp1 (sao S m) (C.conj1 S.gen)) S.gen) (sao S (m + 1)) :=
  q27 C
   (uiHc C ⟨C.assoc (sae S m) S.gen (C.conj1 S.gen),
    dad C _ _ _,dda C _ _ _⟩ (uiRf C S.gen))
 exact q26 C h2
  (q26 C (q28 C (q28 C e (q25 C _)) (q25 C _)) h3)
private theorem q115 (G : Type) [Group G] [Fintype G] [DecidableEq G] (H K : Subgroup G) (c : H) :
 let C := ggCat G
 dis C
  (C.comp1 (C.comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G c.1)) (ggSI G (bot_le : ⊥ ≤ K)))
  ((mkBH G H K).altOdd 0) := by
 let C:=ggCat G;let S:=mkBH G H K
 exact q27 C (uiTr C (uiHc C (ggRPIso G H c) (uiRf C _))
  (uiSy C ⟨dlu C S.gen,dld C S.gen,ddl C S.gen⟩))
private theorem q116 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H K : Subgroup G) {c d : G} (g : c ∈ H) (h : d ∈ H) {e : G} (i : e ∈ K) :
 (ggCat G).IsSubobject
  (mkTO G H K (c * (e * d))) ((mkBH G H K).altOdd 1) :=
 q26 (ggCat G) (q111 G H K _)
  (q114 G H K (q115 G H K ⟨c,g⟩) ⟨e,i⟩ ⟨d,h⟩)
private theorem q117 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (H K : Subgroup G) {g : G} (hg : g ∈ H ⊔ K) :
 ∃ k : ℕ, (ggCat G).IsSubobject
  (mkTO G H K g) ((mkBH G H K).altOdd k) := by
 suffices ∃ k : ℕ,(ggCat G).IsSubobject
  ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G g))
   (ggSI G (bot_le : ⊥ ≤ K)))
  ((mkBH G H K).altOdd k) by
  rcases this with ⟨k,hk⟩;exact ⟨k,q26 _ (q111 G H K g) hk⟩
 rw [Subgroup.sup_eq_closure] at hg
 refine Subgroup.closure_induction
  (p := fun x _=>∃ k : ℕ,(ggCat G).IsSubobject ((ggCat G).comp1
   ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G x))
   (ggSI G (bot_le : ⊥ ≤ K)))
   ((mkBH G H K).altOdd k))
  ?mem ?one ?mul ?inv hg
 · rintro x (hx | hx)
   · exact ⟨0,q115 G H K ⟨x,hx⟩⟩
   · refine ⟨1, ?_⟩
     simpa using q114 G H K (q115 G H K 1) ⟨x,hx⟩ 1
 · exact ⟨0,q115 G H K 1⟩
 · rintro x y _ hymem ⟨kx,d⟩ -
   clear hg
   refine (Subgroup.closure_induction (p := fun y _=>∀ (x : G) (kx : ℕ),(ggCat G).IsSubobject
    ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G x))
     (ggSI G (bot_le : ⊥ ≤ K)))
    ((mkBH G H K).altOdd kx) →
    ∃ k,(ggCat G).IsSubobject
     ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G (x * y)))
      (ggSI G (bot_le : ⊥ ≤ K)))
     ((mkBH G H K).altOdd k))
    ?_ ?_ ?_ ?_ hymem) x kx d
   · rintro z (hz | hz) x kx d
     · exact ⟨kx + 1, by simpa using q114 G H K d 1 ⟨z, hz⟩⟩
     · exact ⟨kx + 1, by simpa using q114 G H K d ⟨z, hz⟩ 1⟩
   · intro x kx d; exact ⟨kx, by simpa using d⟩
   · intro u v _ _ e j x kx d;obtain ⟨ku,l⟩:=e x kx d
     obtain ⟨kv, o⟩ := j (x * u) ku l; exact ⟨kv, by rwa [mac] at o⟩
   · intro u hu e x kx d
     have h : ∀ n : ℕ,∀ (w : G) (kw : ℕ),
      (ggCat G).IsSubobject
       ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G w))
        (ggSI G (bot_le : ⊥ ≤ K)))
       ((mkBH G H K).altOdd kw) →
      ∃ k,(ggCat G).IsSubobject
       ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G (w * u ^ n)))
        (ggSI G (bot_le : ⊥ ≤ K)))
       ((mkBH G H K).altOdd k) := by
      intro n
      induction n with
      | zero => intro w kw c; exact ⟨kw, by simpa using c⟩
      | succ n ihn =>
        intro w kw c;obtain ⟨k1,q⟩:=ihn w kw c
        rw [pow_succ, ← mac];exact e (w * u ^ n) k1 q
     have i : u ^ (Fintype.card G - 1)=u⁻¹ := by
      apply mrc (b:=u)
      rw [imc, ← pow_succ,Nat.sub_add_cancel fcp,pow_card_eq_one]
     rw [← i];exact h (Fintype.card G - 1) x kx d
 · intro x _ ⟨kx,d⟩;have h1:=q115 G H K 1;clear d kx hg
   suffices ∀ z ∈ Subgroup.closure ((H : Set G) ∪ (K : Set G)),
    ∀ (w : G) (kw : ℕ),
     (ggCat G).IsSubobject
      ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G w))
       (ggSI G (bot_le : ⊥ ≤ K)))
      ((mkBH G H K).altOdd kw) →
    ∃ k,(ggCat G).IsSubobject
     ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G (w * z)))
      (ggSI G (bot_le : ⊥ ≤ K)))
     ((mkBH G H K).altOdd k) by
    obtain ⟨k,hk⟩:=this x⁻¹ (Subgroup.inv_mem _ ‹_›) 1 0 h1;rw [omu] at hk;exact ⟨k,hk⟩
   intro z hz;refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
   · rintro y (hy | hy) w kw c
     · exact ⟨kw + 1, by simpa using q114 G H K c 1 ⟨y, hy⟩⟩
     · exact ⟨kw + 1, by simpa using q114 G H K c ⟨y, hy⟩ 1⟩
   · intro w kw c; exact ⟨kw, by simpa using c⟩
   · intro u v _ _ e j w kw c;obtain ⟨ku,l⟩:=e w kw c
     obtain ⟨kv, o⟩ := j (w * u) ku l; exact ⟨kv, by rwa [mac] at o⟩
   · intro u _ e w kw c
     have h : ∀ n w kw,
      (ggCat G).IsSubobject
       ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G w))
        (ggSI G (bot_le : ⊥ ≤ K)))
       ((mkBH G H K).altOdd kw) →
      ∃ k,(ggCat G).IsSubobject
       ((ggCat G).comp1 ((ggCat G).comp1 (ggSR G (bot_le : ⊥ ≤ H)) (ggPt G (w * u ^ n)))
        (ggSI G (bot_le : ⊥ ≤ K)))
       ((mkBH G H K).altOdd k) := fun n => by
      induction n with
      | zero => intro w kw c; exact ⟨kw, by simpa using c⟩
      | succ n ihn =>
        intro w kw c;obtain ⟨k1,q⟩:=ihn w kw c
        rw [pow_succ, ← mac];exact e (w * u ^ n) k1 q
     have i : u ^ (Fintype.card G - 1)=u⁻¹ :=
      mrc (by rw [imc, ← pow_succ, Nat.sub_add_cancel fcp, pow_card_eq_one])
     rw [← i];exact h (Fintype.card G - 1) w kw c
private noncomputable abbrev ggUniv (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (L₁ L₂ : Subgroup G) : GGB G L₁ L₂ :=
 { Idx:=G × L₁ × L₂,instFintype:=fof _,instDecidableEq:=inferInstance
   grade := fun t=>t.2.1.1 * t.1 * t.2.2.1
   actL := fun a t=>(t.1,a * t.2.1,t.2.2)
   actL_one := fun t => by simp
   actL_mul := fun _ _ _ => by simp [mac]
   actL_grade := fun _ _ => by simp [mac]
   actR := fun b t=>(t.1,t.2.1,t.2.2 * b)
   actR_one := fun t => by simp
   actR_mul := fun _ _ _ => by simp [mac]
   actR_grade := fun _ _ => by simp [mac]
   actL_actR := fun _ _ _=>rfl
   proj := fun p q=>if p=q then 1 else 0
   proj_idem:=(@q105 _ (fof _) inferInstance).1
   proj_adj:=(@q105 _ (fof _) inferInstance).2
   proj_grade := fun _ _ h =>
     cga (fun t : G × L₁ × L₂=>t.2.1.1 * t.1 * t.2.2.1)
       (cnn.mp fun hn=>h (if_neg hn))
   proj_actL := fun a p q => by
     by_cases h : p=q
     · subst h;simp
     · rw [if_neg h];exact if_neg fun he=>h (pex (Prod.mk.inj he).1
         (pex (mlc (Prod.mk.inj (Prod.mk.inj he).2).1) (Prod.mk.inj (Prod.mk.inj he).2).2))
   proj_actR := fun b p q => by
     by_cases h : p=q
     · subst h;simp
     · rw [if_neg h];exact if_neg fun he=>h (pex (Prod.mk.inj he).1
         (pex (Prod.mk.inj (Prod.mk.inj he).2).1 (mrc (Prod.mk.inj (Prod.mk.inj he).2).2))) }
private theorem q118 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {d e : Subgroup G} {Y : (ggCat G).Hom1 d e}
 (hY : (ggCat G).IsSimple1 Y) :
 (ggCat G).IsSubobject Y (ggUniv G d e) := by
 let C:=ggCat G;let U:=ggUniv G d e;let _:=fof d;let _:=fof e
 let _:=Y.instFintype
 obtain ⟨c,l⟩ : ∃ c : Y.Idx,Y.proj c c ≠ 0 := by
  by_contra hall
  have n : ∑ i : Y.Idx,(Y.proj i i).re=0 :=
   fsz fun i _ => by
    rw [cnn.mp fun h=>hall ⟨i,h⟩,Complex.zero_re]
  have u : C.qdim Y=0 := by
   change (∑ i : Y.Idx,(Y.proj i i).re) / _=0;rw [n,zero_div]
  exact ((q33 C Y).mpr (q20 C hY)).ne' u
 let g:=Y.grade c
 let f : C.Hom2 Y U :=
  { mat := fun t i=>if t.1=g then Y.proj (Y.actL t.2.1 (Y.actR t.2.2 c)) i else 0
    mat_proj_right := fun t i => by
      change ∑ k : Y.Idx,_ * Y.proj k i=_;by_cases h : t.1=g
      · simp_rw [if_pos h];exact Y.proj_idem _ _
      · simp [h]
    proj_mat_left := fun (t : G × d × e) i => by
      let _ : Fintype (G × d × e):=U.instFintype
      change ∑ s : G × d × e,(if t=s then (1 : ℂ) else 0) * _=_;
        rw [Finset.sum_eq_single t]
      · rw [if_pos rfl,omu]
      · intro s _ hs;rw [if_neg hs.symm,zmu]
      · intro h;exact absurd (fmu _) h
    mat_grade := fun t i h => by
      by_cases ht : t.1=g
      · rw [if_pos ht] at h;have hg:=(Y.proj_grade _ _ h).symm
        rw [Y.actL_grade,Y.actR_grade,show Y.grade c=t.1 from ht.symm, ← mac] at hg
        exact hg.symm
      · exact absurd (if_neg ht) h
    mat_actL := fun a t i => by
      change (if t.1=g then Y.proj (Y.actL (a * t.2.1) (Y.actR t.2.2 c)) (Y.actL a i)
        else 0)=_
      rw [Y.actL_mul,Y.proj_actL]
    mat_actR := fun b t i => by
      change (if t.1=g then Y.proj (Y.actL t.2.1 (Y.actR (t.2.2 * b) c)) (Y.actR b i)
        else 0)=_
      rw [Y.actR_mul,Y.actL_actR,Y.proj_actR] }
 have o : f ≠ 0 := fun h0=>l <| by
  have:=congrFun (congrFun (cga GroupGradedHom.mat h0) (g,(1 : d),(1 : e))) c
  change (if g=g then Y.proj (Y.actL 1 (Y.actR 1 c)) c else 0)=0 at this
  simpa only [if_true,Y.actR_one,Y.actL_one] using this
 rcases q22 C hY (C.vcomp f (C.dag f)) with ⟨z,hz⟩
 obtain ⟨q,j⟩:=q24 C (q20 C hY) o hz;refine ⟨(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • f, ?_⟩
 rw [q05 C,q02 C,q03 C,hz,q,sms,sms,cre,csd,cjr]
 have hc : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (z.re : ℂ)=1 := by
  norm_cast;rw [← mul_inv,rms (le_of_lt j),inv_mul_cancel₀ j.ne']
 rw [hc,osm]
private theorem q119 (C : RC2) {a b : C.Obj} (U : C.Hom1 a b) (F : ℕ → C.Hom1 a b)
 (hU : ∀ Y : C.Hom1 a b, dsp C Y → dis C Y U) :
 ∃ J : ℕ, ∀ (k : ℕ) (Y : C.Hom1 a b), dsp C Y → dis C Y (F k) →
  ∃ j ≤ J, dis C Y (F j) := by
 have q : ∀ (n : ℕ) (Ys : Fin n → C.Hom1 a b),
  (∀ i,dsp C (Ys i)) →
  (∀ i j,i ≠ j → ¬ duo C (Ys i) (Ys j)) →
  n ≤ Module.finrank ℂ (C.Hom2 U U) := by
  intro n Ys hS hne
  have hι : ∀ i,∃ ι : C.Hom2 (Ys i) U,C.vcomp ι (C.dag ι)=C.id2 (Ys i) :=
   fun i=>hU (Ys i) (hS i)
  choose ι hι using hι
  have H : ∀ i j,i ≠ j → C.vcomp (ι i) (C.dag (ι j))=0 := by
   intro i j l;by_contra h0;let f:=C.vcomp (ι i) (C.dag (ι j))
   rcases q22 C (hS i) (C.vcomp f (C.dag f)) with ⟨z,hz⟩
   obtain ⟨I,A⟩:=q24 C (q20 C (hS i)) h0 hz
   let v : C.Hom2 (Ys i) (Ys j):=(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • f
   have hv : C.vcomp v (C.dag v)=C.id2 (Ys i) := by
    dsimp only [v]
    rw [q05 C,q02 C,q03 C,hz,I,sms,sms,cre,csd,cjr]
    have hc : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) *
     (z.re : ℂ)=1 := by
     norm_cast;rw [← mul_inv,rms A.le,inv_mul_cancel₀ A.ne']
    rw [hc,osm]
   exact hne i j l (q45 C (hS i) (hS j) ⟨v,hv⟩)
  let p : Fin n → C.Hom2 U U := fun i=>C.vcomp (C.dag (ι i)) (ι i)
  have O : LinearIndependent ℂ p := by
   rw [Fintype.linearIndependent_iff];intro c hc i
   have w : C.vcomp (ι i) (∑ j, c j • p j) = 0 := by rw [hc, q13]
   have K : ∀ s : Finset (Fin n),C.vcomp (ι i) (∑ j ∈ s,c j • p j) =
    ∑ j ∈ s,c j • C.vcomp (ι i) (p j) :=
    Finset.cons_induction (by simp [q13]) (fun x s hx ih => by
      rw [Finset.sum_cons,Finset.sum_cons,q01 C,q03 C,ih])
   rw [K,Finset.sum_eq_single i] at w
   · dsimp only [p] at w;rw [← dvc C,hι i,did C] at w
     have hιne : ι i ≠ 0 := fun h0 => q20 C (hS i) (by rw [← hι i, h0, q12])
     exact (smul_eq_zero.mp w).resolve_right hιne
   · intro j _ P;dsimp only [p];rw [← dvc C,H i j P.symm,q12,smz']
   · intro h;exact absurd (fmu _) h
  simpa using O.fintype_card_le_finrank
 suffices ∀ D : ℕ,∀ (n : ℕ) (Ys : Fin n → C.Hom1 a b) (ks : Fin n → ℕ),
  Module.finrank ℂ (C.Hom2 U U) - n ≤ D →
  (∀ i,dsp C (Ys i) ∧ dis C (Ys i) (F (ks i))) →
  (∀ i j,i ≠ j → ¬ duo C (Ys i) (Ys j)) →
  ∃ J : ℕ,∀ (k : ℕ) (Y : C.Hom1 a b),dsp C Y → dis C Y (F k) →
   ∃ j ≤ J,dis C Y (F j) from
  this _ 0 Fin.elim0 Fin.elim0 le_rfl (fun i=>i.elim0) (fun i=>i.elim0)
 intro D
 induction D with
 | zero =>
   intro n Ys ks hrem hY hne
   by_cases e : ∀ (k : ℕ) (Y : C.Hom1 a b),dsp C Y → dis C Y (F k) →
    ∃ i : Fin n,duo C Y (Ys i)
   · refine ⟨Finset.univ.sup ks,fun k Y G B => ?_⟩
     obtain ⟨i,⟨u⟩⟩:=e k Y G B
     exact ⟨ks i,Finset.le_sup (fmu i),q26 C (q27 C u) (hY i).2⟩
   · exfalso
     obtain ⟨E,h1⟩:=Classical.not_forall.mp e
     obtain ⟨y,h2⟩:=Classical.not_forall.mp h1;obtain ⟨d,h3⟩:=Classical.not_imp.mp h2
     obtain ⟨g,o⟩:=Classical.not_imp.mp h3
     let Ys' : Fin (n + 1) → C.Hom1 a b:=Fin.snoc Ys y
     have Q : ∀ i,dsp C (Ys' i) :=
      Fin.lastCases (motive := fun i => dsp C (Ys' i)) (by simpa [Ys'] using d)
        (fun i => by simpa [Ys'] using (hY i).1)
     have L : ∀ i j,i ≠ j → ¬ duo C (Ys' i) (Ys' j) := by
      refine Fin.lastCases ?_ (fun i=>Fin.lastCases ?_ (fun j l => ?_))
      · refine Fin.lastCases (fun h=>absurd rfl h) (fun j _ => ?_)
        simp only [Ys',Fin.snoc_last,Fin.snoc_castSucc];exact fun h=>o ⟨j,h⟩
      · intro _ ⟨u⟩;simp only [Ys',Fin.snoc_last,Fin.snoc_castSucc] at u
        exact o ⟨i,⟨uiSy C u⟩⟩
      · simp only [Ys',Fin.snoc_castSucc];exact hne i j fun he=>l (cga Fin.castSucc he)
     have R:=q (n + 1) Ys' Q L;omega
 | succ D ih =>
   intro n Ys ks hrem hY hne
   by_cases e : ∀ (k : ℕ) (Y : C.Hom1 a b),dsp C Y → dis C Y (F k) →
    ∃ i : Fin n,duo C Y (Ys i)
   · refine ⟨Finset.univ.sup ks,fun k Y G B => ?_⟩
     obtain ⟨i,⟨u⟩⟩:=e k Y G B
     exact ⟨ks i,Finset.le_sup (fmu i),q26 C (q27 C u) (hY i).2⟩
   · obtain ⟨E,h1⟩:=Classical.not_forall.mp e
     obtain ⟨y,h2⟩:=Classical.not_forall.mp h1;obtain ⟨d,h3⟩:=Classical.not_imp.mp h2
     obtain ⟨g,o⟩:=Classical.not_imp.mp h3
     refine ih (n + 1) (Fin.snoc Ys y) (Fin.snoc ks E) (by
      have R:=q (n + 1) (Fin.snoc Ys y)
       (fun i => by
        cases i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact d
        | cast j => rw [Fin.snoc_castSucc]; exact (hY j).1)
       (Fin.lastCases
        (Fin.lastCases (fun h=>absurd rfl h) fun j _ => by
         simp only [Fin.snoc_last,Fin.snoc_castSucc];exact fun h=>o ⟨j,h⟩)
        (fun i=>Fin.lastCases
         (fun _ ⟨u⟩ => by
          simp only [Fin.snoc_last,Fin.snoc_castSucc] at u
          exact o ⟨i,⟨uiSy C u⟩⟩)
         (fun j l => by
          simp only [Fin.snoc_castSucc]
          exact hne i j fun he=>l (cga Fin.castSucc he))))
      omega)
      (fun i => by
       cases i using Fin.lastCases with
       | last => simp only [Fin.snoc_last]; exact ⟨d, g⟩
       | cast j => simp only [Fin.snoc_castSucc]; exact hY j)
      (Fin.lastCases
       (Fin.lastCases (fun h=>absurd rfl h) fun j _ => by
        simp only [Fin.snoc_last,Fin.snoc_castSucc];exact fun h=>o ⟨j,h⟩)
       (fun i=>Fin.lastCases
        (fun _ ⟨u⟩ => by
         simp only [Fin.snoc_last,Fin.snoc_castSucc] at u
         exact o ⟨i,⟨uiSy C u⟩⟩)
        (fun j l => by
         simp only [Fin.snoc_castSucc]
         exact hne i j fun he=>l (cga Fin.castSucc he))))
private theorem ggF (G : Type) [Group G] [Fintype G] [DecidableEq G]
 (S : SFI (ggCat G)) : S.IsFiniteDepth := by
 obtain ⟨Je,e⟩:=q119 (ggCat G) (ggUniv G S.N S.N) (sae S) (fun _=>q118 G)
 obtain ⟨Jo,g⟩:=q119 (ggCat G) (ggUniv G S.N S.M) (sao S) (fun _=>q118 G)
 refine ⟨max (2 * Je) (2 * Jo + 1), ?_, ?_⟩
 · intro k Z hZ c; obtain ⟨j, hj, d⟩ := e k Z hZ c; exact ⟨j, by omega, d⟩
 · intro k Y hY c; obtain ⟨j, hj, d⟩ := g k Y hY c; exact ⟨j, by omega, d⟩
private theorem q120 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {d H : Subgroup G} (hH : H ≤ d) :
 (ggCat G).UnitarilyIso
  ((ggCat G).comp1 (ggSR G hH) (ggSR G (bot_le : ⊥ ≤ H)))
  (ggSR G (bot_le : ⊥ ≤ d)) := by
 let _:=fof d;let _:=fof H;let c : ℂ := (((Real.sqrt (Fintype.card H : ℝ))⁻¹ : ℝ) : ℂ)
 have hc : (Fintype.card H : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
 have g : c * star c=(Fintype.card H : ℂ)⁻¹ := by
  dsimp only [c];rw [csd,cjr, ← com, ← mul_inv,rms (ncn _),Complex.ofReal_inv,crn]
 have i : ∀ p q : d × H,
  ((ggCat G).comp1 (ggSR G hH) (ggSR G (bot_le : ⊥ ≤ H))).proj p q =
   if p.1 * ⟨p.2.1,hH p.2.2⟩=q.1 * ⟨q.2.1,hH q.2.2⟩
   then (Fintype.card H : ℂ)⁻¹ else 0 := by
  intro p q
  change (Fintype.card H : ℂ)⁻¹ * ∑ l : H,
   (if p.1=q.1 * ⟨l⁻¹.1,hH l⁻¹.2⟩ then 1 else 0) * (if p.2=l * q.2 then 1 else 0)=_
  rw [Finset.sum_eq_single (p.2 * q.2⁻¹)]
  · simp only [icr,if_true,muo,mir,ivv]
    have j : (p.1=q.1 * ⟨(q.2 * p.2⁻¹).1,hH (q.2 * p.2⁻¹).2⟩) ↔
     p.1 * ⟨p.2.1,hH p.2.2⟩=q.1 * ⟨q.2.1,hH q.2.2⟩ := by
     simp only [sei,scm,sci]
     exact ⟨fun h => by rw [h]; group, fun h => by
      have:=cga (· * p.2.1⁻¹) h;simpa [mac] using this⟩
    by_cases h : p.1 * ⟨p.2.1,hH p.2.2⟩=q.1 * ⟨q.2.1,hH q.2.2⟩
    · rw [if_pos (j.mpr h),if_pos h,muo]
    · rw [if_neg (mt j.mp h),if_neg h,muz]
  · intro l _ hl
    have : p.2 ≠ l * q.2 := fun he => hl (by rw [he, mcr])
    simp [this]
  · intro h;exact absurd (fmu _) h
 refine ⟨
 { hom :=
     { mat := fun (u : d) (p : d × H)=>if u=p.1 * ⟨p.2.1,hH p.2.2⟩ then c else 0
       mat_proj_right := fun (u : d) (p : d × H) => by
         refine (fsc rfl fun q _=>cga (_ * ·) (i q p)).trans ?_
         rw [fsp];rw [fcm]
         have h1 : ∀ h : H,∑ v : d,
             (if u=v * ⟨h.1,hH h.2⟩ then c else 0) *
             (if v * ⟨h.1,hH h.2⟩=p.1 * ⟨p.2.1,hH p.2.2⟩ then (Fintype.card H : ℂ)⁻¹ else 0) =
             (if u=p.1 * ⟨p.2.1,hH p.2.2⟩ then c * (Fintype.card H : ℂ)⁻¹ else 0) := fun h => by
           rw [Finset.sum_eq_single (u * ⟨h.1,hH h.2⟩⁻¹)]
           · simp only [icr,if_true]
             split_ifs <;> simp
           · intro v _ hv
             have : u ≠ v * ⟨h.1, hH h.2⟩ := fun he => hv (by rw [he, mcr])
             simp [this]
           · intro k;exact absurd (fmu _) k
         simp_rw [h1,fcs,fcu,nsmul_eq_mul]
         split_ifs
         · rw [mcm c, ← mac,mul_inv_cancel₀ hc,omu]
         · simp
       proj_mat_left := fun (u : d) (p : d × H) => by
         change ∑ v : d,(if u=v then (1 : ℂ) else 0) * _=_;simp
       mat_grade := fun (u : d) (p : d × H) h=>cga sbv (cnn.mp fun hn=>h (if_neg hn))
       mat_actL := fun (a : d) (u : d) (p : d × H) => by
         change (if a * u=(a * p.1) * _ then c else 0)=_;simp [mac]
       mat_actR := fun b (u : d) (p : d × H) => by
         have hb : b=1:=sxt (smb.mp b.2);subst hb
         change (if u * 1=p.1 * ⟨(p.2 * (1 : H)).1,_⟩ then c else 0)=_;simp }
   hom_dag:=q91 fun (p : d × H) (q : d × H) => by
     refine Eq.trans ?_ (i p q).symm
     change ∑ u : d,star (if u=p.1 * _ then c else 0) * (if u=q.1 * _ then c else 0)=_
     rw [Finset.sum_eq_single (p.1 * ⟨p.2.1,hH p.2.2⟩)]
     · by_cases h : p.1 * ⟨p.2.1,hH p.2.2⟩=q.1 * ⟨q.2.1,hH q.2.2⟩
       · rw [if_pos rfl,if_pos h,if_pos h,mcm,g]
       · rw [if_pos rfl,if_neg h,if_neg h,muz]
     · intro u _ hu;simp [hu]
     · intro h;exact absurd (fmu _) h
   dag_hom:=q91 fun (u : d) (v : d) => by
     change ∑ p : d × H,(if u=p.1 * _ then c else 0) * star (if v=p.1 * _ then c else 0) =
       if u=v then 1 else 0
     rw [fsp,fcm]
     have h1 : ∀ h : H,∑ w : d,
         (if u=w * ⟨h.1,hH h.2⟩ then c else 0) *
         star (if v=w * ⟨h.1,hH h.2⟩ then c else 0) =
         if u=v then (Fintype.card H : ℂ)⁻¹ else 0 := fun h => by
       rw [Finset.sum_eq_single (u * ⟨h.1,hH h.2⟩⁻¹)]
       · simp only [icr,if_true];by_cases e : u=v
         · subst e;simp only [if_true,g]
         · rw [if_neg (Ne.symm e),if_neg e,stz,muz]
       · intro w _ hw
         have : u ≠ w * ⟨h.1, hH h.2⟩ := fun he => hw (by rw [he, mcr])
         simp [this]
       · intro h';exact absurd (fmu _) h'
     simp_rw [h1,fcs,fcu,nsmul_eq_mul];by_cases e : u=v
     · simp [e,hc]
     · simp [e] }⟩
private theorem q121 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {d K : Subgroup G} (hK : K ≤ d) :
 (ggCat G).UnitarilyIso
  ((ggCat G).comp1 (ggSI G (bot_le : ⊥ ≤ K)) (ggSI G hK))
  (ggSI G (bot_le : ⊥ ≤ d)) := by
 let _:=fof d;let _:=fof K;let c : ℂ := (((Real.sqrt (Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ)
 have hc : (Fintype.card K : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr fcp.ne'
 have g : c * star c=(Fintype.card K : ℂ)⁻¹ := by
  dsimp only [c];rw [csd,cjr, ← com, ← mul_inv,rms (ncn _),Complex.ofReal_inv,crn]
 have i : ∀ p q : K × d,
  ((ggCat G).comp1 (ggSI G (bot_le : ⊥ ≤ K)) (ggSI G hK)).proj p q =
   if (⟨p.1.1,hK p.1.2⟩ : d) * p.2=⟨q.1.1,hK q.1.2⟩ * q.2 then
    (Fintype.card K : ℂ)⁻¹ else 0 := by
  intro p q
  change (Fintype.card K : ℂ)⁻¹ * ∑ l : K,
   (if p.1=q.1 * l⁻¹ then 1 else 0) *
   (if p.2=(⟨l.1,hK l.2⟩ : d) * q.2 then 1 else 0)=_
  rw [Finset.sum_eq_single (p.1⁻¹ * q.1)]
  · simp only [mir,ivv,mcl,if_true,omu]
    have j : (p.2=(⟨(p.1⁻¹ * q.1).1,hK (p.1⁻¹ * q.1).2⟩ : d) * q.2) ↔
     (⟨p.1.1,hK p.1.2⟩ : d) * p.2=⟨q.1.1,hK q.1.2⟩ * q.2 := by
     simp only [sei,scm,sci]
     exact ⟨fun h => by rw [h]; group, fun h => by
      have:=cga (p.1.1⁻¹ * ·) h;simpa [mac] using this⟩
    by_cases h : (⟨p.1.1,hK p.1.2⟩ : d) * p.2=⟨q.1.1,hK q.1.2⟩ * q.2
    · rw [if_pos (j.mpr h),if_pos h,muo]
    · rw [if_neg (mt j.mp h),if_neg h,muz]
  · intro l _ hl
    have : p.1 ≠ q.1 * l⁻¹ := fun he=>hl (by
     have:=cga (· * l) he;simp only [icr] at this
     rw [← this,icl])
    simp [this]
  · intro h;exact absurd (fmu _) h
 refine ⟨
 { hom :=
     { mat := fun (s : d) (p : K × d)=>if s=(⟨p.1.1,hK p.1.2⟩ : d) * p.2 then c else 0
       mat_proj_right := fun s p => by
         refine (fsc rfl fun q _=>cga (_ * ·) (i q p)).trans ?_
         rw [fsp]
         have h1 : ∀ k : K,∑ t : d,
             (if s=(⟨k.1,hK k.2⟩ : d) * t then c else 0) *
             (if (⟨k.1,hK k.2⟩ : d) * t=⟨p.1.1,hK p.1.2⟩ * p.2 then
               (Fintype.card K : ℂ)⁻¹ else 0) =
             if s=(⟨p.1.1,hK p.1.2⟩ : d) * p.2 then c * (Fintype.card K : ℂ)⁻¹ else 0 := by
           intro k;rw [Finset.sum_eq_single ((⟨k.1,hK k.2⟩ : d)⁻¹ * s)]
           · simp only [mcl,if_true];split_ifs <;> simp
           · intro t _ ht
             have : s ≠ (⟨k.1, hK k.2⟩ : d) * t := fun he => ht (by rw [he, icl])
             simp [this]
           · intro h';exact absurd (fmu _) h'
         simp_rw [h1,fcs,fcu,nsmul_eq_mul]
         split_ifs
         · rw [mcm c, ← mac,mul_inv_cancel₀ hc,omu]
         · simp
       proj_mat_left := fun (s : d) (p : K × d) => by
         change ∑ t : d,(if s=t then (1 : ℂ) else 0) * _=_;simp
       mat_grade := fun (s : d) (p : K × d) h=>cga sbv (cnn.mp fun hn=>h (if_neg hn))
       mat_actL := fun a (s : d) (p : K × d) => by
         have ha : a=1:=sxt (smb.mp a.2);subst ha
         change (if 1 * s=(⟨((1 : K) * p.1).1,_⟩ : d) * p.2 then c else 0)=_;simp
       mat_actR := fun (b : d) (s : d) (p : K × d) => by
         change (if s * b=(⟨p.1.1,hK p.1.2⟩ : d) * (p.2 * b) then c else 0)=_
         rw [← mac];simp }
   hom_dag:=q91 fun (p : K × d) (q : K × d) => by
     refine Eq.trans ?_ (i p q).symm
     change ∑ s : d,star (if s=_ then c else 0) * (if s=_ then c else 0)=_
     rw [Finset.sum_eq_single ((⟨p.1.1,hK p.1.2⟩ : d) * p.2)]
     · by_cases h : (⟨p.1.1,hK p.1.2⟩ : d) * p.2=⟨q.1.1,hK q.1.2⟩ * q.2
       · rw [if_pos rfl,if_pos h,if_pos h,mcm,g]
       · rw [if_pos rfl,if_neg h,if_neg h,muz]
     · intro s _ hs;simp [hs]
     · intro h;exact absurd (fmu _) h
   dag_hom:=q91 fun (s : d) (t : d) => by
     change ∑ p : K × d,(if s=_ then c else 0) * star (if t=_ then c else 0) =
       if s=t then 1 else 0
     rw [fsp]
     have h1 : ∀ k : K,∑ r : d,
         (if s=(⟨k.1,hK k.2⟩ : d) * r then c else 0) *
         star (if t=(⟨k.1,hK k.2⟩ : d) * r then c else 0) =
         if s=t then (Fintype.card K : ℂ)⁻¹ else 0 := fun k => by
       rw [Finset.sum_eq_single ((⟨k.1,hK k.2⟩ : d)⁻¹ * s)]
       · simp only [mcl,if_true];by_cases e : s=t
         · subst e;simp only [if_true,g]
         · rw [if_neg (Ne.symm e),if_neg e,stz,muz]
       · intro r _ hr
         have : s ≠ (⟨k.1, hK k.2⟩ : d) * r := fun he => hr (by rw [he, icl])
         simp [this]
       · intro h';exact absurd (fmu _) h'
     simp_rw [h1,fcs,fcu,nsmul_eq_mul];by_cases e : s=t
     · simp [e,hc]
     · simp [e] }⟩
private theorem bh_d2 (G : Type) [Group G] [Fintype G] [DecidableEq G]
 {c d : Subgroup G} (hF : IEF c d) :
 (mkBH G c d).IsIrreducible ∧
 (mkBH G c d).IsDepthAtMostTwo := by
 let C:=ggCat G;let T:=mkBH G c d
 have j : T.IsIrreducible:=q109 G c d hF.1;refine ⟨j,fun Y hY _ => ?_⟩
 let _:=Y.instFintype;let _:=fof c;let _:=fof d
 obtain ⟨g,H⟩ : ∃ g : Y.Idx,Y.proj g g ≠ 0 := by
  by_contra hall
  have y : ∑ i : Y.Idx,(Y.proj i i).re=0 :=
   fsz fun i _ => by
    rw [cnn.mp fun h=>hall ⟨i,h⟩,Complex.zero_re]
  have I : C.qdim Y=0 := by
   change (∑ i : Y.Idx,(Y.proj i i).re) / _=0;rw [y,zero_div]
  exact ((q33 C Y).mpr (q20 C hY)).ne' I
 obtain ⟨A,o,B,w,J⟩:=hF.2 (Y.grade g);let Y' : GGB G c d:=Y
 let e : Y'.Idx:=Y'.actL (⟨A,o⟩ : c)⁻¹ (Y'.actR (⟨B,w⟩ : d)⁻¹ g)
 have l : Y.grade e=1 := by
  dsimp only [e];rw [Y.actL_grade,Y.actR_grade, ← J];simp [mac]
 have n : Y.proj e e ≠ 0 := by dsimp only [e]; rwa [Y.proj_actL, Y.proj_actR]
 let f : C.Hom2 T.gen Y :=
  { mat := fun i p=>Y.proj i (Y.actL p.1 (Y.actR p.2 e))
    mat_proj_right := fun i p => by
      refine (fsc rfl fun q _ => cga (_ * ·) (q108 G c d q p)).trans (by simp)
    proj_mat_left := fun i p=>Y.proj_idem i _
    mat_grade := fun i (p : c × d) h => by
      rw [Y.proj_grade _ _ h,Y.actL_grade,Y.actR_grade,l,omu]
    mat_actL := fun (a : c) i (p : c × d) => by
      change Y.proj (Y.actL a i) (Y.actL (a * p.1) (Y.actR p.2 e))=_
      rw [Y.actL_mul,Y.proj_actL]
    mat_actR := fun (b : d) i (p : c × d) => by
      change Y.proj (Y.actR b i) (Y.actL p.1 (Y.actR (p.2 * b) e))=_
      rw [Y.actR_mul,Y.actL_actR,Y.proj_actR] }
 have D : f ≠ 0 := fun h0=>n <| by
  have:=congrFun (congrFun (cga GroupGradedHom.mat h0) e) ((1 : c),(1 : d))
  change Y'.proj e (Y'.actL (1 : c) (Y'.actR (1 : d) e))=0 at this
  simpa only [Y'.actR_one,Y'.actL_one] using this
 rcases q22 C j (C.vcomp f (C.dag f)) with ⟨z,hz⟩
 obtain ⟨E,k⟩:=q24 C T.gen_nonzero D hz
 have F : dis C T.gen Y:=⟨(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • f,by
  rw [q05 C,q02 C,q03 C,hz,E,sms,sms,cre,csd,cjr]
  have hc : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (z.re : ℂ)=1 := by
   norm_cast;rw [← mul_inv,rms k.le,inv_mul_cancel₀ k.ne']
  rw [hc,osm]⟩
 obtain ⟨u⟩:=q45 C j hY F
 exact q27 C (uiTr C (uiSy C u)
  (uiSy C ⟨dlu C T.gen,dld C T.gen,ddl C T.gen⟩))
private theorem q122 (G : Type) [Group G] [Fintype G] [DecidableEq G] {c d H K : Subgroup G}
 (hF : IEF c d) (hH : H ≤ c) (hK : K ≤ d) :
 (mkBH G H K).IsIntermediateOfIrreducibleDepthTwo := by
 let C:=ggCat G;obtain ⟨uR⟩:=q120 G hH
 obtain ⟨uI⟩:=q121 G hK;obtain ⟨hirr,hd2⟩:=bh_d2 G hF
 refine ⟨mkBH G c d,ggSR G hH,ggSI G hK,q106 G hH,ggSI_nz G hK, ?_,hirr,hd2⟩
 let RH:=ggSR G (bot_le : ⊥ ≤ H);let IK:=ggSI G (bot_le : ⊥ ≤ K)
 exact ⟨uiTr C (uiHc C (uiSy C ⟨C.assoc _ RH IK,dad C _ _ _,dda C _ _ _⟩)
  (uiRf C _))
  (uiTr C ⟨C.assoc _ IK _,dad C _ _ _,dda C _ _ _⟩ (uiHc C uR uI))⟩
private theorem q123 (G : Type) [Group G] [Fintype G] [DecidableEq G] (K : Subgroup G) :
 (mkGS G K).IsIntermediateOfIrreducibleDepthTwo := by
 let C:=ggCat G
 have hF : IEF (⊤ : Subgroup G) (⊥ : Subgroup G) :=
  ⟨by simp, fun g => ⟨g, smt g, 1, smb.mpr rfl, muo g⟩⟩
 obtain ⟨c,d⟩:=bh_d2 G hF;obtain ⟨uR⟩:=q120 G (le_top : K ≤ ⊤);let T:=mkBH G ⊤ ⊥
 let W : C.Hom1 K (⊥ : Subgroup G):=C.comp1 (ggSR G (bot_le : ⊥ ≤ K)) (ggSI G (le_refl ⊥))
 have hW : dnz C W := by
  rw [← q33 C,C.qdim_comp1]
  exact mul_pos ((q33 C _).mpr (q106 G bot_le))
   ((q33 C _).mpr (ggSI_nz G le_rfl))
 refine ⟨T,C.one1 (⊤ : Subgroup G),W,q21 C (⊤ : Subgroup G),hW, ?_,c,d⟩
 exact ⟨uiTr C (uiHc C ⟨dlu C _,dld C _,ddl C _⟩ (uiRf C W))
  (uiTr C (uiSy C ⟨C.assoc _ _ _,dad C _ _ _,dda C _ _ _⟩) (uiHc C uR (uiRf C _)))⟩
private noncomputable def mapGG {G G' : Type} [Group G] [Fintype G] [DecidableEq G]
 [Group G'] [Fintype G'] [DecidableEq G'] (ι : G →* G') (hι : fiv ι) :
 U2F (ggCat G) (ggCat G') :=
 let d : ∀ L : Subgroup G,L ≃* L.map ι := fun L=>L.equivMapOfInjective ι hι
 let map1 : ∀ {k e : Subgroup G},
  GGB G k e → GGB G' (k.map ι) (e.map ι) := fun {k e} E =>
  { Idx:=E.Idx,instFintype:=E.instFintype,instDecidableEq:=E.instDecidableEq
    grade := fun i => ι (E.grade i)
    actL := fun a i=>E.actL ((d k).symm a) i
    actL_one := fun i => by rw [map_one, E.actL_one]
    actL_mul := fun o u i => by rw [map_mul, E.actL_mul]
    actL_grade := fun a i => by
      rw [E.actL_grade,map_mul]
      have : ι ((d k).symm a).1=a.1:=cga sbv ((d k).apply_symm_apply a)
      rw [this]
    actR := fun b i=>E.actR ((d e).symm b) i
    actR_one := fun i => by rw [map_one, E.actR_one]
    actR_mul := fun n w i => by rw [map_mul, E.actR_mul]
    actR_grade := fun b i => by
      rw [E.actR_grade,map_mul]
      have : ι ((d e).symm b).1=b.1:=cga sbv ((d e).apply_symm_apply b)
      rw [this]
    actL_actR := fun a b i=>E.actL_actR _ _ i
    proj:=E.proj
    proj_idem:=E.proj_idem
    proj_adj:=E.proj_adj
    proj_grade := fun i j h=>cga ι (E.proj_grade i j h)
    proj_actL := fun a i j=>E.proj_actL _ i j
    proj_actR := fun b i j=>E.proj_actR _ i j }
 let map2 : ∀ {k e : Subgroup G} {E₁ E₂ : GGB G k e},
  GGH E₁ E₂ → GGH (map1 E₁) (map1 E₂) := fun f =>
  ⟨f.mat,f.mat_proj_right,f.proj_mat_left,fun j i h=>cga ι (f.mat_grade j i h),
   fun a j i=>f.mat_actL _ j i,fun b j i=>f.mat_actR _ j i⟩
 { mapObj := fun L=>L.map ι,map1:=map1,map2:=map2,map2_id2 := fun _=>rfl
   map2_vcomp := fun _ _=>rfl
   map2_dag := fun _=>rfl
   map2_add := fun _ _=>rfl
   map2_smul := fun _ _=>rfl
   map2_bijective := fun {k e : Subgroup G} E₁ E₂ =>
     ⟨fun f g h=>q91 fun j i=>congrFun (congrFun (cga GroupGradedHom.mat h) j) i,
      fun g=>⟨⟨g.mat,g.mat_proj_right,g.proj_mat_left,fun j i h=>hι (g.mat_grade j i h),
        fun a j i => by
          have h:=g.mat_actL (d k a) j i
          change g.mat (E₂.actL ((d k).symm (d k a)) j)
            (E₁.actL ((d k).symm (d k a)) i)=_ at h
          rwa [MulEquiv.symm_apply_apply] at h,
        fun b j i => by
          have h:=g.mat_actR (d e b) j i
          change g.mat (E₂.actR ((d e).symm (d e b)) j)
            (E₁.actR ((d e).symm (d e b)) i)=_ at h
          rwa [MulEquiv.symm_apply_apply] at h⟩,rfl⟩⟩
   mapOne := fun (L : Subgroup G) =>
     let _:=fof L;let _ : Fintype (L.map ι):=fof _
     { hom :=
         { mat := fun (a : L) (b : L.map ι)=>if d L a=b then 1 else 0
           mat_proj_right := fun (a : L) (b : L.map ι) => by
             change ∑ c : L.map ι,_ * (if c=b then 1 else 0)=_;simp
           proj_mat_left := fun (a : L) (b : L.map ι) => by
             change ∑ c : L,(if a=c then (1 : ℂ) else 0) * _=_;rw [Finset.sum_eq_single a]
             · rw [if_pos rfl,omu]
             · intro c _ hc;rw [if_neg hc.symm,zmu]
             · intro h;exact absurd (fmu _) h
           mat_grade := fun a b h=>cga sbv (cnn.mp fun hn=>h (if_neg hn))
           mat_actL := fun (x : L.map ι) (a : L) (b : L.map ι) => by
             change (if d L ((d L).symm x * a)=x * b then (1 : ℂ) else 0)=_
             simp
           mat_actR := fun (x : L.map ι) (a : L) (b : L.map ι) => by
             change (if d L (a * (d L).symm x)=b * x then (1 : ℂ) else 0)=_
             simp }
       hom_dag:=q91 fun (n : L.map ι) (w : L.map ι) => by
         change ∑ a : L,star (if d L a=n then (1 : ℂ) else 0) *
           (if d L a=w then 1 else 0) = if n=w then 1 else 0
         rw [Finset.sum_eq_single ((d L).symm n)]
         · by_cases h : n=w <;> simp [h]
         · intro a _ ha
           have : d L a ≠ n := fun he => ha (by rw [← he, MulEquiv.symm_apply_apply])
           simp [this]
         · intro h;exact absurd (fmu _) h
       dag_hom:=q91 fun (o : L) (u : L) => by
         change ∑ b : L.map ι,(if d L o=b then (1 : ℂ) else 0) *
           star (if d L u=b then 1 else 0) = if o=u then 1 else 0
         rw [Finset.sum_eq_single (d L o)]
         · by_cases h : o=u
           · simp [h]
           · simp [h,(d L).injective.ne (Ne.symm h)]
         · intro b _ hb;simp [hb.symm]
         · intro h;exact absurd (fmu _) h }
   mapComp := fun {k e z : Subgroup G} E₁ E₂ =>
     have hp : ∀ p q : E₁.Idx × E₂.Idx,
         (q94 (map1 E₁) (map1 E₂)).proj p q=(map1 (q94 E₁ E₂)).proj p q := fun p q => by
       let _:=fof e;let _ : Fintype (e.map ι):=fof _
       have y : Fintype.card (e.map ι)=Fintype.card e:=fcv (d e).toEquiv.symm
       change (Fintype.card (e.map ι) : ℂ)⁻¹ * ∑ l' : e.map ι,
           E₁.proj p.1 (E₁.actR ((d e).symm l'⁻¹) q.1) *
           E₂.proj p.2 (E₂.actL ((d e).symm l') q.2) =
         (Fintype.card e : ℂ)⁻¹ * ∑ l : e,
           E₁.proj p.1 (E₁.actR l⁻¹ q.1) * E₂.proj p.2 (E₂.actL l q.2)
       rw [y];congr 1
       refine (esc (d e).toEquiv fun l' =>
         E₁.proj p.1 (E₁.actR ((d e).symm l'⁻¹) q.1) *
         E₂.proj p.2 (E₂.actL ((d e).symm l') q.2)).symm.trans
         (fsc rfl fun l _ => ?_)
       change E₁.proj p.1 (E₁.actR ((d e).symm (d e l)⁻¹) q.1) *
         E₂.proj p.2 (E₂.actL ((d e).symm (d e l)) q.2)=_
       rw [← map_inv,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
     { hom :=
         { mat:=(map1 (q94 E₁ E₂)).proj
           mat_proj_right := fun p q => by
             let _:=E₁.instFintype;let _:=E₂.instFintype
             exact (fsc rfl fun r _=>cga (_ * ·) (hp r q)).trans
               ((q94 E₁ E₂).proj_idem p q)
           proj_mat_left:=(q94 E₁ E₂).proj_idem
           mat_grade := fun p q h=>((map1 (q94 E₁ E₂)).proj_grade p q h).trans (map_mul ι _ _)
           mat_actL:=(map1 (q94 E₁ E₂)).proj_actL
           mat_actR:=(map1 (q94 E₁ E₂)).proj_actR }
       hom_dag:=q91 fun p q => by
         let _:=E₁.instFintype;let _:=E₂.instFintype
         change ∑ r : E₁.Idx × E₂.Idx,star ((q94 E₁ E₂).proj r p) * (q94 E₁ E₂).proj r q=_
         simp_rw [(q94 E₁ E₂).proj_adj];exact ((q94 E₁ E₂).proj_idem p q).trans (hp p q).symm
       dag_hom:=q91 fun p q => by
         let _:=E₁.instFintype;let _:=E₂.instFintype
         change ∑ r : E₁.Idx × E₂.Idx,(q94 E₁ E₂).proj p r * star ((q94 E₁ E₂).proj q r)=_
         simp_rw [(q94 E₁ E₂).proj_adj];exact (q94 E₁ E₂).proj_idem p q }
   mapConj := fun {k e : Subgroup G} (E : GGB G k e) =>
     ⟨{ mat:=(q95 E).proj,mat_proj_right:=(q95 E).proj_idem,
        proj_mat_left:=(q95 E).proj_idem
        mat_grade := fun p q h=>((map1 (q95 E)).proj_grade p q h).trans (map_inv ι _)
        mat_actL := fun a p q => by
          change star (E.proj (E.actR ((d e).symm a)⁻¹ p)
            (E.actR ((d e).symm a⁻¹) q))=star (E.proj p q)
          rw [map_inv];exact (q95 E).proj_actL ((d e).symm a) p q
        mat_actR := fun b p q => by
          change star (E.proj (E.actL ((d k).symm b)⁻¹ p)
            (E.actL ((d k).symm b⁻¹) q))=star (E.proj p q)
          rw [map_inv];exact (q95 E).proj_actR ((d k).symm b) p q },
      q91 fun p q => by
        let _:=E.instFintype;change ∑ r : E.Idx,star ((q95 E).proj r p) * (q95 E).proj r q=_
        simp_rw [(q95 E).proj_adj];exact (q95 E).proj_idem p q,
      q91 fun p q => by
        let _:=E.instFintype;change ∑ r : E.Idx,(q95 E).proj p r * star ((q95 E).proj q r)=_
        simp_rw [(q95 E).proj_adj];exact (q95 E).proj_idem p q⟩
   map_qdim := fun {k e : Subgroup G} (E : GGB G k e) => by
     let _:=fof k;let _:=fof e;let _ : Fintype (k.map ι):=fof _
     let _ : Fintype (e.map ι):=fof _;let _:=E.instFintype
     have h1 : Fintype.card (k.map ι)=Fintype.card k:=fcv (d k).toEquiv.symm
     have h2 : Fintype.card (e.map ι)=Fintype.card e:=fcv (d e).toEquiv.symm
     dsimp only [ggCat,ggQd];rw [h1,h2] }
end BHProofs
section S3AndExports
private abbrev P3 := Equiv.Perm (Fin 3)
private theorem q124 (g : P3) : g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨
 g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
 g = Equiv.swap 1 2 * Equiv.swap 0 1 ∨ g = Equiv.swap 0 2 := by
 obtain ⟨a,ha⟩ : ∃ a : Fin 3,g 0=a:=⟨g 0,rfl⟩
 obtain ⟨b,hb⟩ : ∃ b : Fin 3,g 1=b:=⟨g 1,rfl⟩
 obtain ⟨c,hc⟩ : ∃ c : Fin 3,g 2=c:=⟨g 2,rfl⟩
 have d : ∀ h : P3,h 0=a → h 1=b → h 2=c → g=h :=
  fun h h0 h1 h2=>Equiv.ext fun i => by
   fin_cases i
   · exact ha.trans h0.symm
   · exact hb.trans h1.symm
   · exact hc.trans h2.symm
 fin_cases a <;> fin_cases b <;> fin_cases c <;>
 (first
  | exact absurd (congrArg Fin.val (g.injective (ha.trans hb.symm))) (by norm_num)
  | exact absurd (congrArg Fin.val (g.injective (ha.trans hc.symm))) (by norm_num)
  | exact absurd (congrArg Fin.val (g.injective (hb.trans hc.symm))) (by norm_num)
  | exact Or.inl (d 1 rfl rfl rfl)
  | exact Or.inr (Or.inl (d _ rfl rfl rfl))
  | exact Or.inr (Or.inr (Or.inl (d _ rfl rfl rfl)))
  | exact Or.inr (Or.inr (Or.inr (Or.inl (d _ rfl rfl rfl))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (d _ rfl rfl rfl)))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (d _ rfl rfl rfl))))))
private theorem q125 (a b : Fin 3) (d : a ≠ b) :
 @Fintype.card (Subgroup.zpowers (Equiv.swap a b)) (fof _) = 2 := by
 let _ : Fintype (Subgroup.zpowers (Equiv.swap a b)):=fof _
 have c : Equiv.swap a b ≠ 1 := fun h => by
  have:=Equiv.Perm.ext_iff.mp h a;rw [Equiv.swap_apply_left,Equiv.Perm.one_apply] at this
  exact d this.symm
 have e : Equiv.swap a b ^ 2 = 1 := by rw [sq, Equiv.swap_mul_self]
 rw [← Nat.card_eq_fintype_card,Nat.card_zpowers];exact orderOf_eq_prime e c
private theorem q126 (a b : Fin 3) (_ : a ≠ b) (g : P3) :
 g ∈ Subgroup.zpowers (Equiv.swap a b) ↔ g = 1 ∨ g = Equiv.swap a b := by
 constructor
 · rintro ⟨n,rfl⟩;rcases Int.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
   · left
     change Equiv.swap a b ^ (k + k) = 1; rw [show k + k = 2 * k by omega, zpow_mul]
     have : (Equiv.swap a b : P3) ^ (2 : ℤ)=1:=Equiv.swap_mul_self a b
     rw [this,one_zpow]
   · right
     change Equiv.swap a b ^ (2 * k + 1)=Equiv.swap a b;rw [zpow_add,zpow_one,zpow_mul]
     have : (Equiv.swap a b : P3) ^ (2 : ℤ)=1:=Equiv.swap_mul_self a b
     rw [this,one_zpow,one_mul]
 · rintro (rfl | rfl)
   · exact Subgroup.one_mem _
   · exact Subgroup.mem_zpowers _
private theorem q127 :
 (Equiv.swap (0 : Fin 3) 1) * (Equiv.swap 1 2 * Equiv.swap 0 1) = Equiv.swap 0 2 ∧
 (Equiv.swap (0 : Fin 3) 2) * (Equiv.swap 1 2) * (Equiv.swap 0 2)⁻¹ = Equiv.swap 0 1 := by
 refine ⟨Equiv.ext fun x => ?_,Equiv.ext fun x => ?_⟩
 · fin_cases x <;> rfl
 · rw [Equiv.swap_inv];fin_cases x <;> rfl
private noncomputable abbrev s3SignOdd :
 let H := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
 let K:=Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)
 (ggCat (P3)).Hom1 H K :=
 let H:=Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
 let K:=Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)
 let s₃ : P3:=Equiv.swap 0 2
 let S := { x : P3 // x=s₃ ∨ x=Equiv.swap 0 1 * s₃ }
 let _:=fof S
 have hs3_comm : ∀ x : S,x.1 * Equiv.swap 1 2=Equiv.swap 0 1 * x.1 := by
  rintro ⟨x, rfl | rfl⟩ <;> exact Equiv.ext fun i => by fin_cases i <;> rfl
 have hactL : ∀ (a : H) (x : S),a.1 * x.1=s₃ ∨ a.1 * x.1=Equiv.swap 0 1 * s₃ := by
  intro a x; rcases (q126 0 1 (by omega) a.1).mp a.2 with ha | ha
  · rw [ha,one_mul];exact x.2
  · rw [ha];rcases x.2 with hx | hx
    · right;rw [hx]
    · left;rw [hx, ← mul_assoc,Equiv.swap_mul_self,one_mul]
 let _:=fof H;let _:=fof K
 have hcardH : Fintype.card H = 2 := q125 0 1 (by omega)
 have hfib : ∀ p q : H × K,
  p.1.1 * s₃ * p.2.1=q.1.1 * s₃ * q.2.1 ↔
   (p.1=q.1 ∧ p.2=q.2) ∨
   (p.1=q.1 * ⟨Equiv.swap 0 1,Subgroup.mem_zpowers _⟩ ∧
    p.2=⟨Equiv.swap 1 2,Subgroup.mem_zpowers _⟩ * q.2) := by
  intro p q; rcases (q126 0 1 (by omega) p.1.1).mp p.1.2 with hp1 | hp1 <;>
  rcases (q126 1 2 (by omega) p.2.1).mp p.2.2 with hp2 | hp2 <;>
  rcases (q126 0 1 (by omega) q.1.1).mp q.1.2 with hq1 | hq1 <;>
  rcases (q126 1 2 (by omega) q.2.1).mp q.2.2 with hq2 | hq2 <;>
  simp only [Subtype.ext_iff,Subgroup.coe_mul,hp1,hp2,hq1,hq2,Equiv.Perm.ext_iff,
   Fin.forall_fin_succ,Fin.isValue,Fin.succ_zero_eq_one,Fin.succ_one_eq_two] <;>
  simp [s₃,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
 let P : H × K → H × K → ℂ := fun p q =>
  if p.1.1 * s₃ * p.2.1=q.1.1 * s₃ * q.2.1 then
   (if p.1=q.1 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) else 0
 { Idx:=H × K
   instFintype:=inferInstance
   instDecidableEq:=inferInstance
   grade := fun p=>p.1.1 * s₃ * p.2.1
   actL := fun a p=>(a * p.1,p.2)
   actL_one := fun p => by simp
   actL_mul := fun _ _ _ => by simp [mul_assoc]
   actL_grade := fun _ _ => by simp [mul_assoc]
   actR := fun b p=>(p.1,p.2 * b)
   actR_one := fun p => by simp
   actR_mul := fun _ _ _ => by simp [mul_assoc]
   actR_grade := fun _ _ => by simp [mul_assoc]
   actL_actR := fun _ _ _=>rfl
   proj:=P
   proj_idem := fun p r => by
     let u : H:=⟨Equiv.swap 0 1,Subgroup.mem_zpowers _⟩
     let v : K:=⟨Equiv.swap 1 2,Subgroup.mem_zpowers _⟩
     have hu : u ≠ 1 := fun h => by
       have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0;simp [u] at this
     let q₂ : H × K:=(p.1 * u,v * p.2)
     have hne : p ≠ q₂ := fun h =>
       hu (mul_left_cancel ((mul_one p.1).symm.trans (Prod.mk.inj h).1).symm)
     have hsub : ∀ q : H × K,q ≠ p → q ≠ q₂ → P p q=0 := fun q h1 h2 => by
       dsimp only [P];refine if_neg fun hg => ?_
       rcases (hfib q p).mp hg.symm with ⟨ha,hb⟩ | ⟨ha,hb⟩
       · exact h1 (Prod.ext ha hb)
       · exact h2 (Prod.ext ha hb)
     rw [← Finset.add_sum_erase _ _ (fmu p),
       ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm,fmu q₂⟩),
       Finset.sum_eq_zero fun q hq => by
         rw [hsub q (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
           (Finset.mem_erase.mp hq).1,zero_mul],add_zero]
     have hpg : p.1.1 * s₃ * p.2.1=q₂.1.1 * s₃ * q₂.2.1 :=
       ((hfib q₂ p).mpr (Or.inr ⟨rfl,rfl⟩)).symm
     have hp12 : p.1 ≠ q₂.1 := fun h=>hu (mul_left_cancel ((mul_one p.1).symm.trans h).symm)
     dsimp only [P];by_cases hpr : p.1.1 * s₃ * p.2.1=r.1.1 * s₃ * r.2.1
     · have hqr : q₂.1.1 * s₃ * q₂.2.1=r.1.1 * s₃ * r.2.1:=hpg.symm.trans hpr
       rw [if_pos rfl,if_pos rfl,if_pos hpr,if_pos hpg,if_neg hp12,if_pos hqr]
       rcases (hfib p r).mp hpr with ⟨ha,_⟩ | ⟨ha,_⟩
       · have hqnr : q₂.1 ≠ r.1 := fun h=>hp12 (ha.trans h.symm)
         rw [if_pos ha,if_neg hqnr];norm_num
       · have hqr1 : q₂.1=r.1 := by
           change p.1 * u=r.1;rw [ha,mul_assoc]
           have : u * u=1:=sxt (Equiv.swap_mul_self 0 1);rw [this,mul_one]
         have hpnr : p.1 ≠ r.1 := fun h=>hp12 (h.trans hqr1.symm)
         rw [if_neg hpnr,if_pos hqr1];norm_num
     · have hqr : q₂.1.1 * s₃ * q₂.2.1 ≠ r.1.1 * s₃ * r.2.1 := fun h=>hpr (hpg.trans h)
       rw [if_neg hpr,if_neg hqr];ring
   proj_adj := fun p q => by
     dsimp only [P];by_cases h : p.1.1 * s₃ * p.2.1=q.1.1 * s₃ * q.2.1
     · rw [if_pos h,if_pos h.symm];by_cases h1 : p.1=q.1
       · rw [if_pos h1,if_pos h1.symm];norm_num
       · rw [if_neg h1,if_neg (Ne.symm h1)];norm_num
     · rw [if_neg h,if_neg (Ne.symm h),star_zero]
   proj_grade := fun p q h=>cnn.mp fun hn=>h (if_neg hn)
   proj_actL := fun a p q => by
     dsimp only [P];simp only [Subgroup.coe_mul,mul_assoc,mul_right_inj]
   proj_actR := fun b p q => by
     dsimp only [P];simp only [Subgroup.coe_mul, ← mul_assoc,mul_left_inj] }
private theorem s3D5_full :
 let C := ggCat (P3); let S := mkS3
 let H:=Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
 let K:=Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)
 let Y:=mkTO (P3) H K (Equiv.swap 0 2)
 S.IsIrreducible ∧
 S.HasDepthAtMost 3 ∧
 ¬ S.HasDepthAtMost 2 ∧
 S.index=4 ∧
 C.IsSimple1 Y ∧
 C.IsSubobject Y (S.altOdd 1) ∧
 C.qdim Y=1 := by
 let C:=ggCat (P3)
 let H : Subgroup (P3):=Subgroup.zpowers (Equiv.swap 0 1)
 let K : Subgroup (P3):=Subgroup.zpowers (Equiv.swap 1 2)
 let S : SFI C:=mkS3;let o : P3:=Equiv.swap 0 1
 let B : P3:=Equiv.swap 1 2;let d : P3:=Equiv.swap 0 2
 let Y:=mkTO (P3) H K d;let _:=fof H
 let _:=fof K
 have au : Fintype.card H = 2 := q125 0 1 (by omega)
 have aD : Fintype.card K = 2 := q125 1 2 (by omega)
 have a9 : H ⊓ K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall];rintro g ⟨aE,ba⟩
  rcases (q126 0 1 (by omega) g).mp aE with rfl | rfl
  · rfl
  · rcases (q126 1 2 (by omega) o).mp ba with h | h
    · exact h
    · exfalso;have:=Equiv.Perm.ext_iff.mp h 0;simp [o,Equiv.swap_apply_def] at this
 have aa : S.IsIrreducible:=q109 _ H K a9
 obtain ⟨ab,aB⟩:=bh_qi (P3) H K;rw [au,aD] at ab aB
 have av : C.qdim S.gen=2 := by
  exact ab.trans (by
   rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)])
 have aF : S.index = 4 := by dsimp [S, mkS3]; rw [aB]; norm_num
 have L : C.IsSimple1 Y:=q110 _ H K d
 have V : C.IsSubobject Y (S.altOdd 1) := by
  have:=q116 (P3) H K
   (Subgroup.mem_zpowers o) (Subgroup.mem_zpowers o) (Subgroup.mem_zpowers B)
  rwa [q127.1] at this
 have a1 : C.qdim Y=1 := by
  let _ : Fintype (conjInterSubgroup H K d):=fof _
  have aG : conjInterSubgroup H K d=H:=le_antisymm inf_le_left <| by
   intro g hg; refine ⟨hg, ?_⟩; rcases (q126 0 1 (by omega) g).mp hg with rfl | rfl
   · exact Subgroup.one_mem _
   · exact ⟨B,Subgroup.mem_zpowers B,q127.2⟩
  have bb : Fintype.card (conjInterSubgroup H K d)=2 := by
   rw [← au]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by rw [aG])
  rw [to_qdim,au,aD,bb,
   show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 from by norm_num,
   Real.sqrt_sq (by norm_num)]; norm_num
 have bc : C.qdim Y < C.qdim S.gen := by linarith
 let Ym:=s3SignOdd
 have R : Ym.proj (1,1) (1,1)=(2 : ℂ)⁻¹ := by
  change (if (1 : P3) * d * 1=1 * d * 1 then
   (if (1 : H)=1 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) else 0)=_
  simp
 have b2 : C.qdim Ym=1 := by
  change (∑ p : H × K,(Ym.proj p p).re) / Real.sqrt ((Fintype.card H : ℝ) * Fintype.card K)=1
  have hd : ∀ p : H × K,(Ym.proj p p).re=(2 : ℝ)⁻¹ := fun p => by
   change (if p.1.1 * d * p.2.1=p.1.1 * d * p.2.1 then
    (if p.1=p.1 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) else 0).re=_
   norm_num
  simp_rw [hd,Finset.sum_const,Finset.card_univ,Fintype.card_prod,au,aD,nsmul_eq_mul]
  rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 from by norm_num,
   Real.sqrt_sq (by norm_num)]; norm_num
 have a5 : C.IsNonzero1 Ym := (q33 C Ym).mp (by linarith)
 have U : C.IsSimple1 Ym := by
  let e : ℂ ≃ₗ[ℂ] C.Hom2 Ym Ym :=
   { toFun := fun c=>c • C.id2 Ym
     map_add' := fun a b=>add_smul a b _
     map_smul' := fun a b => by simp [mul_smul]
     invFun := fun f=>2 * f.mat (1,1) (1,1)
     left_inv := fun c => by
       change 2 * (c * Ym.proj (1,1) (1,1))=c
       have : Ym.proj (1,1) (1,1)=(2 : ℂ)⁻¹ := by
         exact R
       rw [this];ring
     right_inv := fun f=>q91 fun p q => by
       let u : H:=⟨o,Subgroup.mem_zpowers o⟩;let v : K:=⟨B,Subgroup.mem_zpowers B⟩
       have aH : f.mat (u,v) (1,1) = -f.mat (1,1) (1,1) := by
         have bd:=f.proj_mat_left (u,v) (1,1)
         change ∑ r : H × K,Ym.proj (u,v) r * f.mat r (1,1)=_ at bd
         have be : f.mat (1,1) (1,1) + (-f.mat (u,v) (1,1))=2 * f.mat (1,1) (1,1) := by
           have h0:=f.proj_mat_left (1,1) (1,1)
           change ∑ r : H × K,Ym.proj (1,1) r * f.mat r (1,1)=f.mat (1,1) (1,1) at h0
           have Q : u ≠ 1 := fun h => by
             have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0;simp [u,o] at this
           have a4 : ((1 : H),(1 : K)) ≠ (u,v) := fun h=>Q (Prod.mk.inj h).1.symm
           rw [← Finset.add_sum_erase _ _ (fmu ((1 : H),(1 : K))), ← Finset.add_sum_erase _ _
               (Finset.mem_erase.mpr ⟨a4.symm,fmu (u,v)⟩),
             Finset.sum_eq_zero fun r hr => by
               have ac : r ≠ (1,1):=(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
               have ad : r ≠ (u,v):=(Finset.mem_erase.mp hr).1
               have hz : Ym.proj (1,1) r=0 := by
                 rcases (q126 0 1 (by omega) r.1.1).mp r.1.2 with ha | ha <;>
                 rcases (q126 1 2 (by omega) r.2.1).mp r.2.2 with hb | hb
                 · exact absurd (Prod.ext (sxt ha) (sxt hb)) ac
                 · change (if (1 : P3) * d * 1=r.1.1 * d * r.2.1
                     then _ else 0)=0
                   rw [ha,hb,if_neg];intro he;have:=Equiv.Perm.ext_iff.mp he 1
                   simp [d,Equiv.swap_apply_def] at this
                 · change (if (1 : P3) * d * 1=r.1.1 * d * r.2.1
                     then _ else 0)=0
                   rw [ha,hb,if_neg];intro he;have:=Equiv.Perm.ext_iff.mp he 1
                   simp [d,Equiv.swap_apply_def] at this
                 · exact absurd (Prod.ext (sxt ha) (sxt hb)) ad
               rw [hz,zero_mul],add_zero] at h0
           have O : Ym.proj (1,1) (1,1)=(2 : ℂ)⁻¹ := R
           have P : Ym.proj (1,1) (u,v) = -(2 : ℂ)⁻¹ := by
             have hg : (1 : P3) * d * 1=o * d * B :=
               Equiv.ext fun x => by fin_cases x <;> rfl
             change (if (1 : P3) * d * 1=o * d * B then
               (if (1 : H)=u then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) else 0)=_
             rw [if_pos hg,if_neg Q.symm]
           rw [O,P] at h0;linear_combination 2 * h0
         linear_combination -be
       change 2 * f.mat (1,1) (1,1) * Ym.proj p q=f.mat p q
       have aI:=f.mat_actL p.1⁻¹ (p.1,p.2) (q.1,q.2)
       have ae:=f.mat_actR q.2⁻¹ (1,p.2) (p.1⁻¹ * q.1,q.2)
       change f.mat (p.1⁻¹ * p.1,p.2) (p.1⁻¹ * q.1,q.2)=f.mat p q at aI
       change f.mat (1,p.2 * q.2⁻¹) (p.1⁻¹ * q.1,q.2 * q.2⁻¹)=_ at ae
       rw [inv_mul_cancel] at aI;rw [mul_inv_cancel] at ae;rw [← aI, ← ae]
       have hP : Ym.proj p q=Ym.proj (1,p.2 * q.2⁻¹) (p.1⁻¹ * q.1,1) := by
         rw [← Ym.proj_actL p.1⁻¹ p q, ← Ym.proj_actR q.2⁻¹]
         change Ym.proj (p.1⁻¹ * p.1,p.2 * q.2⁻¹) (p.1⁻¹ * q.1,q.2 * q.2⁻¹)=_
         rw [inv_mul_cancel,mul_inv_cancel]
       rw [hP];set a : H:=p.1⁻¹ * q.1;set b : K:=p.2 * q.2⁻¹
       rcases (q126 0 1 (by omega) a.1).mp a.2 with ha | ha <;>
       rcases (q126 1 2 (by omega) b.1).mp b.2 with hb | hb
       · have aJ : a=1:=sxt ha;have aK : b=1:=sxt hb;rw [aJ,aK]
         have : Ym.proj (1,1) (1,1)=(2 : ℂ)⁻¹ := R;rw [this];ring
       · have aJ : a=1:=sxt ha;have aL : b=v:=sxt hb;rw [aJ,aL]
         have af : (1 : P3) * d * B ≠ 1 * d * 1 := fun he => by
           have:=Equiv.Perm.ext_iff.mp he 1;simp [B,d,Equiv.swap_apply_def] at this
         have ag : Ym.proj (1,v) (1,1)=0 :=
           cnn.mp fun hn=>af (Ym.proj_grade _ _ hn)
         have aM : f.mat (1,v) (1,1)=0 :=
           cnn.mp fun hn=>af (f.mat_grade _ _ hn)
         rw [ag,aM,mul_zero]
       · have aN : a=u:=sxt ha;have aK : b=1:=sxt hb;rw [aN,aK]
         have af : (1 : P3) * d * 1 ≠ o * d * 1 := fun he => by
           have:=Equiv.Perm.ext_iff.mp he 1;simp [o,d,Equiv.swap_apply_def] at this
         have ag : Ym.proj (1,1) (u,1)=0 :=
           cnn.mp fun hn=>af (Ym.proj_grade _ _ hn)
         have aM : f.mat (1,1) (u,1)=0 :=
           cnn.mp fun hn=>af (f.mat_grade _ _ hn)
         rw [ag,aM,mul_zero]
       · have aN : a=u:=sxt ha;have aL : b=v:=sxt hb;rw [aN,aL]
         have hg : (1 : P3) * d * B=o * d * 1 :=
           Equiv.ext fun x => by fin_cases x <;> rfl
         have Q : (1 : H) ≠ u := fun h => by
           have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0;simp [u,o] at this
         have ag : Ym.proj (1,v) (u,1) = -(2 : ℂ)⁻¹ := by
           change (if (1 : P3) * d * B=o * d * 1 then
             (if (1 : H)=u then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) else 0)=_
           rw [if_pos hg,if_neg Q]
         have bf : f.mat (1,v) (u,1)=f.mat (u,v) (1,1) := by
           have:=f.mat_actL u (1,v) (u,1)
           have aO : u * u=1:=sxt (Equiv.swap_mul_self 0 1)
           change f.mat (u * 1,v) (u * u,1)=_ at this
           rw [mul_one,aO] at this;exact this.symm
         rw [ag,bf,aH];ring }
  exact e.finrank_eq.symm.trans (Module.finrank_self ℂ)
 have aP : ¬ C.UnitarilyIso Ym Y := by
  rintro ⟨u⟩;let w : H:=⟨o,Subgroup.mem_zpowers o⟩
  let D : K:=⟨B,Subgroup.mem_zpowers B⟩
  have aQ : ∀ x : Y.Idx,∀ p : H × K,u.hom.mat x p=0 := fun x p => by
   have h1:=u.hom.mat_proj_right x p
   change ∑ q : H × K,u.hom.mat x q * Ym.proj q p=u.hom.mat x p at h1
   let E : H × K:=(p.1 * w,D * p.2)
   have aR : u.hom.mat x E=u.hom.mat x p := by
    have hq : E=Ym.actL w (Ym.actR D p) := by
     apply Prod.ext
     · apply sxt
       rcases (q126 0 1 (by omega) p.1.1).mp p.1.2 with hp | hp <;>
         simp [E,Ym,w,o,hp]
     · apply sxt
       rcases (q126 1 2 (by omega) p.2.1).mp p.2.2 with hp | hp <;>
         simp [E,Ym,D,B,hp]
    have hx : Y.actL w (Y.actR D x)=x := by
     apply sxt
     change o * (x.1 * B)=x.1;rcases x.2 with ⟨h,hh,k,hk,hx⟩;rw [← hx]
     rcases (q126 0 1 (by omega) h).mp hh with rfl | rfl <;>
     rcases (q126 1 2 (by omega) k).mp hk with rfl | rfl <;>
     exact Equiv.ext fun i => by fin_cases i <;> rfl
    exact (congrArg (fun y=>u.hom.mat y E) hx.symm).trans
     (by rw [hq, u.hom.mat_actL, u.hom.mat_actR])
   have aS : ∑ q : H × K,Ym.proj q p=0 := by
    have Q : w ≠ 1 := fun h => by
     have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0;simp [w,o] at this
    have a4 : p ≠ E := fun h =>
     Q (mul_left_cancel ((mul_one p.1).symm.trans (Prod.mk.inj h).1).symm)
    rw [← Finset.add_sum_erase _ _ (fmu p),
     ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨a4.symm,fmu E⟩),
     Finset.sum_eq_zero fun q hq => by
      have a7 : q ≠ p:=(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      have aw : q ≠ E:=(Finset.mem_erase.mp hq).1
      change (if q.1.1 * d * q.2.1=p.1.1 * d * p.2.1 then _ else (0 : ℂ))=0
      refine if_neg fun hg => ?_
      rcases (q126 0 1 (by omega) p.1.1).mp p.1.2 with O | O <;>
      rcases (q126 1 2 (by omega) p.2.1).mp p.2.2 with P | P <;>
      rcases (q126 0 1 (by omega) q.1.1).mp q.1.2 with hq1 | hq1 <;>
      rcases (q126 1 2 (by omega) q.2.1).mp q.2.2 with hq2 | hq2 <;>
      first
      | exact a7 (Prod.ext (sxt (hq1.trans O.symm))
          (sxt (hq2.trans P.symm)))
      | (exfalso; apply aw; refine Prod.ext (sxt ?_) (sxt ?_)
         · simp [E,w,O,hq1,o]
         · simp [E,D,P,hq2,B];done)
      | (rw [O, P, hq1, hq2] at hg; exfalso
         have h0:=congrArg Fin.val (Equiv.Perm.ext_iff.mp hg 0)
         have ah:=congrArg Fin.val (Equiv.Perm.ext_iff.mp hg 1)
         have aT:=congrArg Fin.val (Equiv.Perm.ext_iff.mp hg 2)
         simp [d,Equiv.swap_apply_def] at h0 ah aT),add_zero]
    have hg : E.1.1 * d * E.2.1=p.1.1 * d * p.2.1 := by
     change (p.1.1 * o) * d * (B * p.2.1)=p.1.1 * d * p.2.1
     have : o * d * B = d := Equiv.ext fun i => by fin_cases i <;> rfl
     calc (p.1.1 * o) * d * (B * p.2.1) = p.1.1 * (o * d * B) * p.2.1 := by group
       _ = p.1.1 * d * p.2.1 := by rw [this]
    have b3 : E.1 ≠ p.1 := fun h =>
     Q (mul_left_cancel ((mul_one p.1).symm.trans h.symm).symm)
    have bg : Ym.proj p p=(2 : ℂ)⁻¹ := by
     change (if p.1.1 * d * p.2.1=p.1.1 * d * p.2.1 then
      (if p.1=p.1 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) else 0)=_;simp
    have a7 : Ym.proj E p = -(2 : ℂ)⁻¹ := by
     change (if E.1.1 * d * E.2.1=p.1.1 * d * p.2.1 then
      (if E.1=p.1 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) else 0)=_
     rw [if_pos hg,if_neg b3]
    rw [bg,a7];ring
   have aU : ∀ q : H × K,u.hom.mat x q * Ym.proj q p=u.hom.mat x p * Ym.proj q p := by
    intro q;by_cases a7 : q=p
    · rw [a7]
    · by_cases aw : q=E
      · rw [aw,aR]
      · have hz : Ym.proj q p=0 := by
          change (if q.1.1 * d * q.2.1=p.1.1 * d * p.2.1 then _ else (0 : ℂ))=0
          refine if_neg fun hg => ?_
          rcases (q126 0 1 (by omega) p.1.1).mp p.1.2 with O | O <;>
          rcases (q126 1 2 (by omega) p.2.1).mp p.2.2 with P | P <;>
          rcases (q126 0 1 (by omega) q.1.1).mp q.1.2 with hq1 | hq1 <;>
          rcases (q126 1 2 (by omega) q.2.1).mp q.2.2 with hq2 | hq2 <;>
          first
          | exact a7 (Prod.ext (sxt (hq1.trans O.symm))
              (sxt (hq2.trans P.symm)))
          | (exfalso; apply aw; refine Prod.ext (sxt ?_) (sxt ?_)
             · simp [E,w,O,hq1,o]
             · simp [E,D,P,hq2,B];done)
          | (rw [O, P, hq1, hq2] at hg; exfalso
             have h0:=congrArg Fin.val (Equiv.Perm.ext_iff.mp hg 0)
             have ah:=congrArg Fin.val (Equiv.Perm.ext_iff.mp hg 1)
             have aT:=congrArg Fin.val (Equiv.Perm.ext_iff.mp hg 2)
             simp [d,Equiv.swap_apply_def] at h0 ah aT)
        rw [hz,mul_zero,mul_zero]
   simp_rw [aU, ← Finset.mul_sum,aS,mul_zero] at h1;exact h1.symm
  have bh : u.hom=0:=q91 aQ;apply a5;rw [← u.hom_dag,bh,q12]
 have ai : C.IsSubobject Ym (S.altOdd 1) := by
  let RH:=ggSR (P3) (bot_le : ⊥ ≤ H)
  let IK:=ggSI (P3) (bot_le : ⊥ ≤ K)
  let W:=C.comp1 (C.comp1 RH (ggPt _ (1 * (B * o)))) IK
  have aV : C.IsSubobject W (S.altOdd 1) :=
   q114 _ H K (q115 _ H K 1)
    ⟨B,Subgroup.mem_zpowers B⟩ ⟨o,Subgroup.mem_zpowers o⟩
  let w : H:=⟨o,Subgroup.mem_zpowers o⟩
  have ax : ∀ p q : (H × PUnit) × K,W.proj p q = if p=q then 1 else 0 := fun p q => by
   let _ : Fintype (⊥ : Subgroup (P3)):=fof _
   change (Fintype.card (⊥ : Subgroup (P3)) : ℂ)⁻¹ * ∑ b4,
    ((Fintype.card (⊥ : Subgroup (P3)) : ℂ)⁻¹ * ∑ b5,_) * _=_
   rw [q107,Nat.cast_one,inv_one,one_mul,
    Finset.sum_eq_single 1 (fun l _ hl=>absurd (sxt (Subgroup.mem_bot.mp l.2)) hl)
     (fun h=>absurd (fmu _) h),one_mul,
    Finset.sum_eq_single 1 (fun l _ hl=>absurd (sxt (Subgroup.mem_bot.mp l.2)) hl)
     (fun h=>absurd (fmu _) h)]
   change ((if p.1.1=q.1.1 * 1 then (1 : ℂ) else 0) * 1) *
    (if p.2=1 * q.2 then 1 else 0)=_
   rcases p with ⟨⟨aj,⟨⟩⟩,ak⟩;rcases q with ⟨⟨al,⟨⟩⟩,am⟩
   by_cases ha : aj=al <;> by_cases hb : ak=am <;> simp [ha,hb]
  have b6 : (1 : P3) * (B * o)=o * d :=
   Equiv.ext fun i => by fin_cases i <;> rfl
  let f : C.Hom2 Ym W :=
   { mat := fun (p : (H × PUnit) × K) (q : H × K)=>Ym.proj (p.1.1 * w,p.2) q
     mat_proj_right := fun p q=>Ym.proj_idem _ q
     proj_mat_left := fun p q => by
       change ∑ r : (H × PUnit) × K,W.proj p r * _=_;simp_rw [ax];simp
     mat_grade := fun p q h => by
       have hg:=Ym.proj_grade _ _ h
       change p.1.1.1 * (1 * (B * o)) * p.2.1=q.1.1 * d * q.2.1
       rw [b6, ← mul_assoc];exact hg
     mat_actL := fun (a : H) (p : (H × PUnit) × K) (q : H × K) => by
       change Ym.proj ((a * p.1.1) * w,p.2) (a * q.1,q.2)=_
       rw [mul_assoc];exact Ym.proj_actL a (p.1.1 * w,p.2) q
     mat_actR := fun (b : K) (p : (H × PUnit) × K) (q : H × K) =>
       Ym.proj_actR b (p.1.1 * w,p.2) q }
  have an : f ≠ 0 := fun h0 => by
   have:=congrFun (congrFun (congrArg GroupGradedHom.mat h0)
    ((w,PUnit.unit),(1 : K))) ((1 : H),(1 : K))
   have aO : w * w=1:=sxt (Equiv.swap_mul_self 0 1)
   change Ym.proj (w * w,1) (1,1)=0 at this;rw [aO] at this
   have hp : Ym.proj (1,1) (1,1)=(2 : ℂ)⁻¹ := R;rw [hp] at this;norm_num at this
  rcases q22 C U (C.vcomp f (C.dag f)) with ⟨z,hz⟩
  obtain ⟨a2,I⟩:=q24 C a5 an hz
  have aW : C.IsSubobject Ym W:=⟨(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • f,by
   rw [q05 C,q02 C,q03 C,hz,a2,smul_smul,smul_smul,
    Complex.ofReal_re,Complex.star_def,Complex.conj_ofReal]
   have hc : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) *
    (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (z.re : ℂ)=1 := by
    norm_cast;rw [← mul_inv,Real.mul_self_sqrt I.le,inv_mul_cancel₀ I.ne']
   rw [hc,one_smul]⟩
  exact q26 C aW aV
 have a3 : ∀ Z : C.Hom1 H K,C.IsSimple1 Z →
  C.UnitarilyIso Z S.gen ∨ C.UnitarilyIso Z Y ∨ C.UnitarilyIso Z Ym := by
  intro Z hZ;let _:=Z.instFintype
  obtain ⟨F,ao⟩ : ∃ F : Z.Idx,Z.proj F F ≠ 0 := by
   by_contra hall
   have ap : ∑ i : Z.Idx,(Z.proj i i).re=0 :=
    Finset.sum_eq_zero fun i _ => by
     rw [cnn.mp fun h=>hall ⟨i,h⟩,Complex.zero_re]
   have aX : C.qdim Z=0 := by
    change (∑ i : Z.Idx,(Z.proj i i).re) / _=0;rw [ap,zero_div]
   exact ((q33 C Z).mpr (q20 C hZ)).ne' aX
  have ay : (∃ h : H,∃ k : K,Z.grade F=h.1 * k.1) ∨
   (∃ h : H,∃ k : K,Z.grade F=h.1 * d * k.1) := by
   set g:=Z.grade F
   have az : g=1 ∨ g=o ∨ g=B ∨ g=o * B ∨ g=o * d ∨ g=d := by
    have bi : B * o = o * d := Equiv.ext fun i => by fin_cases i <;> rfl
    simpa only [o,B,d,bi] using q124 g
   let w : H:=⟨o,Subgroup.mem_zpowers o⟩;let D : K:=⟨B,Subgroup.mem_zpowers B⟩
   rcases az with h | h | h | h | h | h
   · left; exact ⟨1, 1, by simp [h]⟩
   · left; exact ⟨w, 1, by simp [h, w]⟩
   · left; exact ⟨1, D, by simp [h, D]⟩
   · left;exact ⟨w,D,h⟩
   · right; exact ⟨w, 1, by simp [h, w]⟩
   · right; exact ⟨1, 1, by simp [h]⟩
  have J : ∀ {A : C.Hom1 H K},C.IsSimple1 A → (∃ f : C.Hom2 A Z,f ≠ 0) →
   C.UnitarilyIso Z A := by
   intro A hA ⟨f,hf⟩;rcases q22 C hA (C.vcomp f (C.dag f)) with ⟨z,hz⟩
   obtain ⟨a2,I⟩:=q24 C (q20 C hA) hf hz
   have aq : C.IsSubobject A Z:=⟨(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • f,by
    rw [q05 C,q02 C,q03 C,hz,a2,smul_smul,smul_smul,
     Complex.ofReal_re,Complex.star_def,Complex.conj_ofReal]
    have hc : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) *
     (z.re : ℂ)=1 := by
     norm_cast;rw [← mul_inv,Real.mul_self_sqrt I.le,inv_mul_cancel₀ I.ne']
    rw [hc,one_smul]⟩
   obtain ⟨u⟩:=q45 C hA hZ aq;exact ⟨uiSy C u⟩
  rcases ay with ⟨ar,G,aY⟩ | ⟨ar,G,aY⟩
  · left
    let n:=Z.actL ar⁻¹ (Z.actR G⁻¹ F)
    have a8 : Z.grade n=1 := by
     dsimp [n];rw [Z.actL_grade,Z.actR_grade,aY,Subgroup.coe_inv,Subgroup.coe_inv];group
    refine J aa ⟨{
      mat := fun i p=>Z.proj i (Z.actL p.1 (Z.actR p.2 n))
      mat_proj_right := fun i p => by
        exact (fsc rfl fun q _ =>
          congrArg (_ * ·) (q108 _ H K q p)).trans (by simp)
      proj_mat_left := fun i p=>Z.proj_idem i _
      mat_grade := fun i p h => by
        rw [Z.proj_grade _ _ h,Z.actL_grade,Z.actR_grade,a8,one_mul]
      mat_actL := fun a i p => by
        change Z.proj (Z.actL a i) (Z.actL (a * p.1) _)=_;rw [Z.actL_mul,Z.proj_actL]
      mat_actR := fun b i p => by
        change Z.proj (Z.actR b i) (Z.actL p.1 (Z.actR (p.2 * b) n))=_
        rw [Z.actR_mul,Z.actL_actR,Z.proj_actR] },fun h0=>ao <| by
      have:=congrFun (congrFun (congrArg GroupGradedHom.mat h0) n) (1,1)
      simp only [Z.actL_one,Z.actR_one] at this
      dsimp [n] at this;rwa [Z.proj_actL,Z.proj_actR] at this⟩
  · right
    let n:=Z.actL ar⁻¹ (Z.actR G⁻¹ F)
    have a8 : Z.grade n=d := by
     dsimp [n];rw [Z.actL_grade,Z.actR_grade,aY,Subgroup.coe_inv,Subgroup.coe_inv];group
    have aZ : Z.proj n n ≠ 0 := by dsimp [n]; rwa [Z.proj_actL, Z.proj_actR]
    let w : H:=⟨o,Subgroup.mem_zpowers o⟩;let D : K:=⟨B,Subgroup.mem_zpowers B⟩
    let a6:=Z.actL w (Z.actR D n);by_cases aC : Z.proj n n + Z.proj n a6 ≠ 0
    · left
      refine J L ⟨{
        mat := fun i x=>∑ p : H × K,
          if p.1.1 * d * p.2.1=x.1 then Z.proj i (Z.actL p.1 (Z.actR p.2 n)) else 0
        mat_proj_right := fun i x => by
          let _ : Fintype Y.Idx:=Y.instFintype
          change ∑ y : Y.Idx,_ * (if y=x then 1 else 0)=_;simp
        proj_mat_left := fun i x => by
          change ∑ j : Z.Idx,Z.proj i j * ∑ p : H × K,_=_
          simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
          refine fsc rfl fun p _ => ?_
          split_ifs <;> simp [Z.proj_idem]
        mat_grade := fun i x h => by
          obtain ⟨p,_,hp⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
          by_cases he : p.1.1 * d * p.2.1=x.1
          · rw [if_pos he] at hp
            rw [Z.proj_grade _ _ hp,Z.actL_grade,Z.actR_grade,a8, ← mul_assoc,he]
          · exact absurd (if_neg he) hp
        mat_actL := fun a i x => by
          change ∑ p : H × K,(if p.1.1 * d * p.2.1=a.1 * x.1 then
            Z.proj (Z.actL a i) (Z.actL p.1 (Z.actR p.2 n)) else 0)=_
          rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.mulLeft a) (Equiv.refl K))]
          refine fsc rfl fun p _ => ?_
          change (if (a * p.1).1 * d * p.2.1=a.1 * x.1 then
            Z.proj (Z.actL a i) (Z.actL (a * p.1) (Z.actR p.2 n)) else 0)=_
          simp only [Subgroup.coe_mul,mul_assoc,mul_right_inj,Z.actL_mul,Z.proj_actL]
        mat_actR := fun b i x => by
          change ∑ p : H × K,(if p.1.1 * d * p.2.1=x.1 * b.1 then
            Z.proj (Z.actR b i) (Z.actL p.1 (Z.actR p.2 n)) else 0)=_
          rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl H) (Equiv.mulRight b))]
          refine fsc rfl fun p _ => ?_
          change (if p.1.1 * d * (p.2 * b).1=x.1 * b.1 then
            Z.proj (Z.actR b i) (Z.actL p.1 (Z.actR (p.2 * b) n)) else 0)=_
          simp only [Subgroup.coe_mul, ← mul_assoc,mul_left_inj,Z.actR_mul,
            Z.actL_actR,Z.proj_actR] },fun h0=>aC <| by
        let b7 : Y.Idx := ⟨d, 1, H.one_mem, 1, K.one_mem, by simp⟩
        have hv:=congrFun (congrFun (congrArg GroupGradedHom.mat h0) n) b7
        change ∑ p : H × K,(if p.1.1 * d * p.2.1=d then
          Z.proj n (Z.actL p.1 (Z.actR p.2 n)) else 0)=0 at hv
        have Q : w ≠ 1 := fun h => by
          have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0;simp [w,o] at this
        have a4 : ((1 : H),(1 : K)) ≠ (w,D) := fun h=>Q (Prod.mk.inj h).1.symm
        rw [← Finset.add_sum_erase _ _ (fmu ((1 : H),(1 : K))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨a4.symm,fmu (w,D)⟩),
          Finset.sum_eq_zero fun r hr => by
            have ac : r ≠ (1,1):=(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have ad : r ≠ (w,D):=(Finset.mem_erase.mp hr).1;refine if_neg fun hg => ?_
            rcases (q126 0 1 (by omega) r.1.1).mp r.1.2 with ha | ha <;>
            rcases (q126 1 2 (by omega) r.2.1).mp r.2.2 with hb | hb
            · exact ac (Prod.ext (sxt ha) (sxt hb))
            · rw [ha,hb] at hg;have:=Equiv.Perm.ext_iff.mp hg 1
              simp [d,Equiv.swap_apply_def] at this
            · rw [ha,hb] at hg;have:=Equiv.Perm.ext_iff.mp hg 1
              simp [d,Equiv.swap_apply_def] at this
            · exact ad (Prod.ext (sxt ha) (sxt hb)),add_zero] at hv
        have b8 : o * d * B = d := Equiv.ext fun i => by fin_cases i <;> rfl
        simpa [Z.actL_one,Z.actR_one,b8,a6,w,D] using hv⟩
    · right
      have b0 : Z.proj n n - Z.proj n a6 ≠ 0 := fun hd=>aZ <| by
       have bj : Z.proj n n + Z.proj n a6=0:=cnn.mp aC
       linear_combination (bj + hd) / 2
      refine J U ⟨{
        mat := fun i p=>∑ q : H × K,Z.proj i (Z.actL q.1 (Z.actR q.2 n)) * Ym.proj q p
        mat_proj_right := fun i p => by
          change ∑ r : H × K,(∑ q,_) * Ym.proj r p=_
          simp_rw [Finset.sum_mul,mul_assoc];rw [Finset.sum_comm]
          refine fsc rfl fun q _ => ?_
          rw [← Finset.mul_sum,Ym.proj_idem q p]
        proj_mat_left := fun i p => by
          change ∑ j : Z.Idx,Z.proj i j * ∑ q,_=_
          simp_rw [Finset.mul_sum, ← mul_assoc];rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul,Z.proj_idem]
        mat_grade := fun i p h => by
          obtain ⟨q,_,hq⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
          rw [Z.proj_grade _ _ (left_ne_zero_of_mul hq),Z.actL_grade,Z.actR_grade,a8,
            ← mul_assoc]
          exact Ym.proj_grade q p (right_ne_zero_of_mul hq)
        mat_actL := fun a i p => by
          change ∑ q : H × K,Z.proj (Z.actL a i) _ * Ym.proj q (a * p.1,p.2)=_
          rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.mulLeft a) (Equiv.refl K))]
          exact fsc rfl fun q _ => by
            change Z.proj (Z.actL a i) (Z.actL (a * q.1) (Z.actR q.2 n)) *
              Ym.proj (a * q.1,q.2) (a * p.1,p.2)=_
            rw [Z.actL_mul,Z.proj_actL,Ym.proj_actL a q p]
        mat_actR := fun b i p => by
          change ∑ q : H × K,Z.proj (Z.actR b i) _ * Ym.proj q (p.1,p.2 * b)=_
          rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl H) (Equiv.mulRight b))]
          exact fsc rfl fun q _ => by
            change Z.proj (Z.actR b i) (Z.actL q.1 (Z.actR (q.2 * b) n)) *
              Ym.proj (q.1,q.2 * b) (p.1,p.2 * b)=_
            rw [Z.actR_mul,Z.actL_actR,Z.proj_actR,Ym.proj_actR b q p] },
        fun h0=>b0 <| by
          have hv:=congrFun (congrFun (congrArg GroupGradedHom.mat h0) n) (1,1)
          change ∑ q : H × K,Z.proj n (Z.actL q.1 (Z.actR q.2 n)) * Ym.proj q (1,1)=0 at hv
          have Q : w ≠ 1 := fun h => by
            have:=Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0;simp [w,o] at this
          have a4 : ((1 : H),(1 : K)) ≠ (w,D) := fun h=>Q (Prod.mk.inj h).1.symm
          rw [← Finset.add_sum_erase _ _ (fmu ((1 : H),(1 : K))), ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨a4.symm,fmu (w,D)⟩),
            Finset.sum_eq_zero fun r hr => by
              have ac : r ≠ (1,1):=(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              have ad : r ≠ (w,D):=(Finset.mem_erase.mp hr).1
              have hz : Ym.proj r (1,1)=0 := by
                change (if r.1.1 * d * r.2.1=1 * d * 1 then _ else (0 : ℂ))=0
                refine if_neg fun hg => ?_
                rcases (q126 0 1 (by omega) r.1.1).mp r.1.2 with ha | ha <;>
                rcases (q126 1 2 (by omega) r.2.1).mp r.2.2 with hb | hb
                · exact ac (Prod.ext (sxt ha) (sxt hb))
                · rw [ha,hb] at hg;have:=Equiv.Perm.ext_iff.mp hg 1
                  simp [d,Equiv.swap_apply_def] at this
                · rw [ha,hb] at hg;have:=Equiv.Perm.ext_iff.mp hg 1
                  simp [d,Equiv.swap_apply_def] at this
                · exact ad (Prod.ext (sxt ha) (sxt hb))
              rw [hz,mul_zero],add_zero] at hv
          have O : Ym.proj (1,1) (1,1)=(2 : ℂ)⁻¹ := R
          have P : Ym.proj (w,D) (1,1) = -(2 : ℂ)⁻¹ := by
            have hg : o * d * B = 1 * d * 1 := Equiv.ext fun i => by fin_cases i <;> rfl
            change (if o * d * B=1 * d * 1 then
              (if w=1 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) else 0)=_
            rw [if_pos hg,if_neg Q]
          rw [O,P,Z.actL_one,Z.actR_one] at hv
          linear_combination 2 * hv⟩
 have X : ∀ (k : ℕ) (Z : C.Hom1 H H),C.IsSimple1 Z → C.IsSubobject Z (S.altEven k) →
  ∃ j,2 * j ≤ 3 ∧ C.IsSubobject Z (S.altEven j) := by
  intro k Z hZ _;by_cases h1 : C.UnitarilyIso Z (C.one1 H)
  · rcases h1 with ⟨u⟩; exact ⟨0, by omega, q27 C u⟩
  · refine ⟨1, by omega, ?_⟩
    let _:=Z.instFintype
    obtain ⟨F,ao⟩ : ∃ F : Z.Idx,Z.proj F F ≠ 0 := by
     by_contra hall
     have ap : ∑ i : Z.Idx,(Z.proj i i).re=0 :=
      Finset.sum_eq_zero fun i _ => by
       rw [cnn.mp fun h=>hall ⟨i,h⟩,Complex.zero_re]
     have aX : C.qdim Z=0 := by
      change (∑ i : Z.Idx,(Z.proj i i).re) / _=0;rw [ap,zero_div]
     exact ((q33 C Z).mpr (q20 C hZ)).ne' aX
    let w : H:=⟨o,Subgroup.mem_zpowers o⟩;let D : K:=⟨B,Subgroup.mem_zpowers B⟩
    have aA : Z.grade F ∈ H ∨
     ∃ a b : H,Z.grade F=a.1 * B * b.1 := by
     set g:=Z.grade F
     have hc : g=1 ∨ g=o ∨ g=B ∨ g=o * B ∨ g=B * o ∨ g=d:=q124 g
     rcases hc with h | h | h | h | h | h
     · left;rw [h];exact H.one_mem
     · left;rw [h];exact w.2
     · right; exact ⟨1, 1, by simp [h]⟩
     · right; exact ⟨w, 1, by simp [h, w]⟩
     · right; exact ⟨1, w, by simp [h, w]⟩
     · right; exact ⟨w, w, by rw [h]; exact Equiv.ext fun i => by fin_cases i <;> rfl⟩
    have b9 : ∀ G : K,C.IsSubobject
     (C.comp1 (C.comp1 (ggSR _ (bot_le : ⊥ ≤ H)) (ggPt _ G.1))
      (C.conj1 (ggSR _ (bot_le : ⊥ ≤ H))))
     (S.altEven 1) := fun G => by
     let RH:=ggSR (P3) (bot_le : ⊥ ≤ H)
     let IK:=ggSI (P3) (bot_le : ⊥ ≤ K)
     have ah : C.IsSubobject (C.comp1 (C.comp1 RH (ggPt _ G.1)) (C.conj1 RH))
      (C.comp1 (C.comp1 RH (C.comp1 IK (C.conj1 IK))) (C.conj1 RH)) :=
      q28 C (q28 C (q25 C RH)
       (q112 _ K G)) (q25 C _)
     have u1 : C.UnitaryIso2
      (C.comp1 (C.comp1 RH (C.comp1 IK (C.conj1 IK))) (C.conj1 RH))
      (S.altEven 1) :=
      uiTr C
       (uiHc C (uiSy C ⟨C.assoc _ _ _,C.assoc_dag _ _ _,C.dag_assoc _ _ _⟩)
        (uiRf C _))
       (uiTr C ⟨C.assoc _ _ _,C.assoc_dag _ _ _,C.dag_assoc _ _ _⟩
        (uiTr C
         (uiHc C (uiRf C S.gen)
          ⟨C.conjComp RH IK,C.conjComp_dag RH IK,C.dag_conjComp RH IK⟩)
         (uiSy C ⟨C.leftUnitor _,C.leftUnitor_dag _,C.dag_leftUnitor _⟩)))
     exact q26 C ah (q27 C u1)
    have T : ∀ (G : K) (n : Z.Idx),Z.grade n=G.1 → Z.proj n n ≠ 0 →
     C.IsSubobject Z (C.comp1 (C.comp1 (ggSR _ (bot_le : ⊥ ≤ H)) (ggPt _ G.1))
      (C.conj1 (ggSR _ (bot_le : ⊥ ≤ H)))) := fun G n a8 aZ => by
     let RH:=ggSR (P3) (bot_le : ⊥ ≤ H)
     let W:=C.comp1 (C.comp1 RH (ggPt _ G.1)) (C.conj1 RH)
     have bk : ∀ p q : (H × PUnit) × H,W.proj p q = if p=q then 1 else 0 := fun p q => by
      let _ : Fintype (⊥ : Subgroup (P3)):=fof _
      change (Fintype.card (⊥ : Subgroup (P3)) : ℂ)⁻¹ * ∑ b4,
       ((Fintype.card (⊥ : Subgroup (P3)) : ℂ)⁻¹ * ∑ b5,_) * _=_
      rw [q107,Nat.cast_one,inv_one,one_mul,
       Finset.sum_eq_single 1 (fun l _ hl=>absurd (sxt (Subgroup.mem_bot.mp l.2)) hl)
        (fun h=>absurd (fmu _) h),one_mul,
       Finset.sum_eq_single 1 (fun l _ hl=>absurd (sxt (Subgroup.mem_bot.mp l.2)) hl)
        (fun h=>absurd (fmu _) h)]
      change ((if p.1.1=q.1.1 * 1 then (1 : ℂ) else 0) * 1) *
       star (if p.2=q.2 * 1 then (1 : ℂ) else 0)=_
      rcases p with ⟨⟨aj,⟨⟩⟩,ak⟩;rcases q with ⟨⟨al,⟨⟩⟩,am⟩
      by_cases ha : aj=al <;> by_cases hb : ak=am <;> simp [ha,hb]
     let f : C.Hom2 Z W :=
      { mat := fun p i=>Z.proj (Z.actL p.1.1 (Z.actR p.2⁻¹ n)) i
        mat_proj_right := fun p i=>Z.proj_idem _ i
        proj_mat_left := fun p i => by
          change ∑ q : (H × PUnit) × H,W.proj p q * _=_;simp_rw [bk];simp
        mat_grade := fun (p : (H × PUnit) × H) i h => by
          rw [← Z.proj_grade _ _ h,Z.actL_grade,Z.actR_grade,a8];rfl
        mat_actL := fun (a : H) (p : (H × PUnit) × H) i => by
          change Z.proj (Z.actL (a * p.1.1) _) (Z.actL a i)=_;rw [Z.actL_mul,Z.proj_actL]
        mat_actR := fun (b : H) (p : (H × PUnit) × H) i => by
          change Z.proj (Z.actL p.1.1 (Z.actR (b⁻¹ * p.2)⁻¹ n)) (Z.actR b i)=_
          rw [mul_inv_rev,inv_inv,Z.actR_mul,Z.actL_actR,Z.proj_actR] }
     have an : f ≠ 0 := fun h0=>aZ <| by
      have:=congrFun (congrFun (congrArg GroupGradedHom.mat h0)
       (((1 : H),PUnit.unit),(1 : H))) n
      change Z.proj (Z.actL 1 (Z.actR (1 : H)⁻¹ n)) n=0 at this
      simpa only [inv_one,Z.actR_one,Z.actL_one] using this
     rcases q22 C hZ (C.vcomp f (C.dag f)) with ⟨z,hz⟩
     obtain ⟨a2,I⟩:=q24 C (q20 C hZ) an hz
     refine ⟨(((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) • f, ?_⟩
     rw [q05 C,q02 C,q03 C,hz,a2,smul_smul,smul_smul,
      Complex.ofReal_re,Complex.star_def,Complex.conj_ofReal]
     have hc : (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) * (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ) *
      (z.re : ℂ)=1 := by
      norm_cast;rw [← mul_inv,Real.mul_self_sqrt I.le,inv_mul_cancel₀ I.ne']
     rw [hc,one_smul]
    rcases aA with aE | ⟨a,b,bl⟩
    · let n:=Z.actL ⟨Z.grade F,aE⟩⁻¹ F
      exact q26 C
       (T 1 n (by dsimp [n]; rw [Z.actL_grade, Subgroup.coe_inv, inv_mul_cancel])
         (by dsimp [n]; rwa [Z.proj_actL])) (b9 1)
    · let n:=Z.actL a⁻¹ (Z.actR b⁻¹ F)
      exact q26 C
       (T D n (by
        dsimp [n];rw [Z.actL_grade,Z.actR_grade,Subgroup.coe_inv,Subgroup.coe_inv,bl]
        simp [mul_assoc];rfl)
        (by dsimp [n]; rwa [Z.proj_actL, Z.proj_actR])) (b9 D)
 have as : S.HasDepthAtMost 3 := by
  refine ⟨X,fun k Z hZ _ => ?_⟩
  rcases a3 Z hZ with h | h | h
  · rcases h with ⟨u⟩
    exact ⟨0, by omega, q27 C (uiTr C u
     (uiSy C ⟨C.leftUnitor S.gen,C.leftUnitor_dag S.gen,C.dag_leftUnitor S.gen⟩))⟩
  · rcases h with ⟨u⟩; exact ⟨1, by omega, q26 C (q27 C u) V⟩
  · rcases h with ⟨u⟩; exact ⟨1, by omega, q26 C (q27 C u) ai⟩
 have a0 : ¬ S.HasDepthAtMost 2 := fun hd => by
  obtain ⟨j,hj,aq⟩:=hd.2 1 Y L V
  have bm : j = 0 := by omega
  subst bm
  have b1 : C.IsSubobject Y S.gen:=q26 C aq
   (q27 C ⟨C.leftUnitor S.gen,C.leftUnitor_dag S.gen,C.dag_leftUnitor S.gen⟩)
  obtain ⟨u⟩:=q45 C L aa b1
  have:=q35 C u;rw [a1,av] at this;linarith
 exact ⟨aa,as,a0,aF,L,V,a1⟩
private theorem idx3_kac : (let G := mkBH (Multiplicative (ZMod 3)) ⊤ ⊥
 G.IsIrreducible ∧ G.IsFiniteDepth ∧ G.index=3 ∧ G.IsDepthAtMostTwo ∧ G.IsKacCoideal) ∧
 (let d:=mkGS P3 (Subgroup.zpowers (Equiv.swap 0 1))
  d.IsIrreducible ∧ d.IsFiniteDepth ∧ d.index=3 ∧
   ¬ d.IsDepthAtMostTwo ∧ d.IsKacCoideal) := by
 refine ⟨?_, ?_⟩
 · let F:=Multiplicative (ZMod 3);let G:=mkBH F ⊤ ⊥
   have hF : IEF (⊤ : Subgroup F) (⊥ : Subgroup F) :=
    ⟨by simp, fun g => ⟨g, Subgroup.mem_top g, 1, Subgroup.mem_bot.mpr rfl, mul_one g⟩⟩
   obtain ⟨J,U⟩:=bh_d2 F hF
   have Z : G.IsIntermediateOfIrreducibleDepthTwo:=q122 F hF le_rfl le_rfl
   have O : G.index=3 := by
    let _ : Fintype (⊤ : Subgroup F):=fof _
    let _ : Fintype (⊥ : Subgroup F):=fof _
    rw [(bh_qi F ⊤ ⊥).2,q107,mul_one]
    have a7 : Fintype.card (⊤ : Subgroup F)=3 := by
     rw [Fintype.card_congr Subgroup.topEquiv.toEquiv,Fintype.card_multiplicative,ZMod.card 3]
    rw [a7];norm_num
   exact ⟨J,ggF F G,O,U,q57 Z⟩
 · let j:=P3;let K : Subgroup j:=Subgroup.zpowers (Equiv.swap 0 1)
   let C:=ggCat j;let d:=mkGS j K;let _ : Fintype (⊤ : Subgroup j):=fof _
   let _:=fof K
   have a8 : Fintype.card (⊤ : Subgroup j)=6 := by
    rw [Fintype.card_congr Subgroup.topEquiv.toEquiv,Fintype.card_perm,Fintype.card_fin];rfl
   have a9 : Fintype.card K = 2 := q125 0 1 (by omega)
   have V : C.qdim d.gen=Real.sqrt 3 := by
    dsimp only [d,mkGS];rw [ggSR_qd j (le_top : K ≤ ⊤),a8,a9];norm_num
   have O : d.index=3 := by
    unfold SubfactorInclusion.index;rw [V];norm_num
   have J : d.IsIrreducible := by
    let e : ℂ ≃ₗ[ℂ] C.Hom2 d.gen d.gen :=
     { toFun := fun c=>c • C.id2 d.gen
       map_add' := fun a b=>add_smul a b _
       map_smul' := fun a b => by simp [mul_smul]
       invFun := fun f=>f.mat (1 : (⊤ : Subgroup j)) (1 : (⊤ : Subgroup j))
       left_inv := fun c => by
         change c * (if (1 : (⊤ : Subgroup j))=1 then (1 : ℂ) else 0)=c;simp
       right_inv := fun f=>q91 fun (a : (⊤ : Subgroup j)) (b : (⊤ : Subgroup j)) => by
         change f.mat (1 : (⊤ : Subgroup j)) (1 : (⊤ : Subgroup j)) *
           (if a=b then 1 else 0)=f.mat a b
         by_cases h : a=b
         · subst h;rw [if_pos rfl,mul_one];have ht:=(f.mat_actL a 1 1).symm
           change f.mat 1 1=f.mat (a * 1) (a * 1) at ht;simpa using ht
         · rw [if_neg h,mul_zero]
           exact (cnn.mp fun hn=>h (sxt (f.mat_grade a b hn))).symm }
    exact e.finrank_eq.symm.trans (Module.finrank_self ℂ)
   have P : ¬ d.IsDepthAtMostTwo := by
    intro U;obtain ⟨m,⟨um⟩⟩:=q46 C d J U 1
    have X : C.qdim (d.altOdd 1)=3 * Real.sqrt 3 := by
     change C.qdim (C.comp1 (C.comp1 (C.one1 d.N) (C.comp1 d.gen (C.conj1 d.gen))) d.gen)=_
     rw [C.qdim_comp1,C.qdim_comp1,C.qdim_comp1,C.qdim_conj1,q37 C,one_mul,V,
      Real.mul_self_sqrt (by norm_num)]
    have aa : ∀ n,C.qdim (nDs C d.gen n)=(n : ℝ) * C.qdim d.gen := fun n => by
     induction n with
     | zero => simp [nDs, qdim_zero1 C]
     | succ n ih => simp [nDs, q36 C, ih]; ring
    have ab : C.qdim (d.altOdd 1)=(m : ℝ) * Real.sqrt 3 := by
     rw [q35 C um,aa,V]
    have ac : m=3 := by
     have ad : (0 : ℝ) < Real.sqrt 3 := by positivity
     have : (m : ℝ)=3:=mul_right_cancel₀ ad.ne' (ab.symm.trans X);exact_mod_cast this
    let W:=C.comp1 (C.comp1 d.gen (C.conj1 d.gen)) d.gen
    have uW : C.UnitaryIso2 (d.altOdd 1) W :=
     uiHc C ⟨C.leftUnitor _,C.leftUnitor_dag _,C.dag_leftUnitor _⟩ (uiRf C d.gen)
    have ae : ∀ n,Module.finrank ℂ (C.Hom2 d.gen (nDs C d.gen n))=n := fun n => by
     induction n with
     | zero =>
       have h0 : ∀ f : C.Hom2 d.gen (C.zero1 _ _),f=0 := fun f =>
        (C.vcomp_id2 f).symm.trans ((congrArg (C.vcomp f) (C.id2_zero1 _ _)).trans
         (q13 C f))
       have af : Subsingleton (C.Hom2 d.gen (C.zero1 d.N d.M)) :=
        subsingleton_of_forall_eq 0 h0
       exact @Module.finrank_eq_zero_of_subsingleton ℂ
        (C.Hom2 d.gen (C.zero1 d.N d.M)) _ _ _ _ _ af
     | succ n ih =>
       change Module.finrank ℂ (C.Hom2 d.gen (C.dsum d.gen (nDs C d.gen n)))=n + 1
       rw [q41 C,ih,J,add_comm]
    have aj : Module.finrank ℂ (C.Hom2 d.gen W)=3 := by
     rw [← q42 C d.gen uW,q42 C d.gen um,ae,ac]
    let B : (⊤ : Subgroup j):=⟨Equiv.swap 1 2,Subgroup.mem_top _⟩
    let D : (⊤ : Subgroup j):=1
    let I : C.Hom2 d.gen W →ₗ[ℂ] (Fin 2 → ℂ) :=
     { toFun := fun f => ![f.mat ((D,D),D) D,f.mat ((D,D),B) B]
       map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
       map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
    have a0 : Function.Injective I := by
     intro Q R he
     have hd : I (Q - R) = 0 := by rw [map_sub, he, sub_self]
     suffices Q - R=0 from sub_eq_zero.mp this
     set f:=Q - R
     have a1 : f.mat ((D, D), D) D = 0 := by simpa [I] using congrFun hd 0
     have S : f.mat ((D, D), B) B = 0 := by simpa [I] using congrFun hd 1
     refine q91 fun (p : ((⊤ : Subgroup j) × (⊤ : Subgroup j)) × (⊤ : Subgroup j))
      (x : (⊤ : Subgroup j)) => ?_
     rcases p with ⟨⟨(a : (⊤ : Subgroup j)),(b : (⊤ : Subgroup j))⟩,(c : (⊤ : Subgroup j))⟩
     have hL:=f.mat_actL a⁻¹ ((a,b),c) x
     change f.mat ((a⁻¹ * a,b),c) (a⁻¹ * x)=f.mat ((a,b),c) x at hL
     rw [inv_mul_cancel] at hL;rw [← hL];set y:=a⁻¹ * x;by_cases a2 : b.1⁻¹ * c.1=y.1
     · have a3 : ∀ (w u v z : (⊤ : Subgroup j)),
           f.mat ((1,w * u),w * v) z=f.mat ((1,u),v) z := fun w u v z => by
         rw [← f.proj_mat_left ((1,w * u),w * v) z, ← f.proj_mat_left ((1,u),v) z]
         refine fsc rfl fun q _=>congrArg (· * _) ?_
         change (Fintype.card (⊤ : Subgroup j) : ℂ)⁻¹ * ∑ A : (⊤ : Subgroup j),_ =
          (Fintype.card (⊤ : Subgroup j) : ℂ)⁻¹ * ∑ A : (⊤ : Subgroup j),_
         congr 1
         rw [← Equiv.sum_comp (Equiv.mulLeft w)];refine fsc rfl fun A _ => ?_
         dsimp;congr 1
         · change (Fintype.card K : ℂ)⁻¹ * ∑ k : K,_=(Fintype.card K : ℂ)⁻¹ * ∑ k : K,_
           congr 1;refine fsc rfl fun k _ => ?_
           refine congrArg (_ * star ·) ?_
           have a4 : (w * u=(w * A) * q.1.2 * ⟨k⁻¹.1,Subgroup.mem_top _⟩) ↔
            (u=A * q.1.2 * ⟨k⁻¹.1,Subgroup.mem_top _⟩) := by
            simp only [mul_assoc,mul_right_inj]
           by_cases h1 : u=A * q.1.2 * ⟨k⁻¹.1,Subgroup.mem_top _⟩
           · exact (if_pos (a4.mpr h1)).trans (if_pos h1).symm
           · exact (if_neg (mt a4.mp h1)).trans (if_neg h1).symm
         · have a5 : (w * v=(w * A) * q.2) ↔ (v=A * q.2) := by
             simp only [mul_assoc,mul_right_inj]
           by_cases h2 : v=A * q.2
           · exact (if_pos (a5.mpr h2)).trans (if_pos h2).symm
           · exact (if_neg (mt a5.mp h2)).trans (if_neg h2).symm
       have ag : c=b * y:=sxt (by
        change c.1=b.1 * y.1;rw [← a2,mul_inv_cancel_left])
       have ah : f.mat ((1,b),b * y) y=f.mat ((1,1),y) y := by
        simpa only [mul_one] using a3 b 1 y y
       rw [ag,ah]
       have Y : ∀ (L : K) (z : (⊤ : Subgroup j)),
        f.mat ((1,1),z * ⟨L.1,Subgroup.mem_top _⟩) (z * ⟨L.1,Subgroup.mem_top _⟩) =
         f.mat ((1,1),z) z := fun L z=>f.mat_actR L ((1,1),z) z
       have a6 : ∀ (o : K) (z : (⊤ : Subgroup j)),
        f.mat ((1,1),⟨o.1,Subgroup.mem_top _⟩ * z) (⟨o.1,Subgroup.mem_top _⟩ * z) =
         f.mat ((1,1),z) z := fun o z => by
        let l : (⊤ : Subgroup j):=⟨o.1,Subgroup.mem_top _⟩
        have h1:=f.mat_actL l ((1,1),z) z
        change f.mat ((l * 1,1),z) (l * z)=f.mat ((1,1),z) z at h1
        rw [mul_one] at h1;rw [← h1]
        have h2 : f.mat ((l,1),z) (l * z)=f.mat ((1,l⁻¹),z) (l * z) := by
         rw [← f.proj_mat_left ((l,1),z), ← f.proj_mat_left ((1,l⁻¹),z)]
         refine fsc rfl fun q _=>congrArg (· * _) ?_
         change _ * ∑ A : (⊤ : Subgroup j),_=_ * ∑ A : (⊤ : Subgroup j),_
         congr 1;refine fsc rfl fun A _=>congrArg (· * _) ?_
         change _ * ∑ k : K,_=_ * ∑ k : K,_;congr 1
         rw [← Equiv.sum_comp (Equiv.mulRight o⁻¹)]
         refine fsc rfl fun k _ => ?_
         dsimp
         have T : o.1 * k.1⁻¹ = k.1⁻¹ * o.1 := by
          obtain ⟨a,ha⟩:=Subgroup.mem_zpowers_iff.mp o.2
          obtain ⟨b,hb⟩:=Subgroup.mem_zpowers_iff.mp k.2
          rw [← ha, ← hb, ← zpow_neg, ← zpow_add, ← zpow_add,add_comm]
         have hA : (l=q.1.1 * ⟨(k * o⁻¹)⁻¹.1,Subgroup.mem_top _⟩) ↔
          ((1 : (⊤ : Subgroup j))=q.1.1 * ⟨k⁻¹.1,Subgroup.mem_top _⟩) := by
          rw [sei,sei];change o.1=q.1.1.1 * (k * o⁻¹)⁻¹.1 ↔ (1 : j)=q.1.1.1 * k.1⁻¹
          rw [Subgroup.coe_inv,Subgroup.coe_mul,Subgroup.coe_inv,mir,ivv,T]
          exact ⟨fun h => mrc (by simpa [mac] using h),
           fun h => by simpa [mac] using cga (· * o.1) h⟩
         have hB : ((1 : (⊤ : Subgroup j)) =
          A * q.1.2 * ⟨(k * o⁻¹)⁻¹.1,Subgroup.mem_top _⟩) ↔
          (l⁻¹ = A * q.1.2 * ⟨k⁻¹.1,Subgroup.mem_top _⟩) := by
          rw [sei,sei]
          change (1 : j)=(A * q.1.2).1 * (k * o⁻¹)⁻¹.1 ↔ o.1⁻¹ = (A * q.1.2).1 * k.1⁻¹
          simp only [Subgroup.coe_mul,Subgroup.coe_inv,mir,ivv,T]
          exact ⟨fun h => by simpa [mac] using cga (· * o.1⁻¹) h,
           fun h => by simpa [mac] using cga (· * o.1) h⟩
         change (if l=q.1.1 * ⟨(k * o⁻¹)⁻¹.1,_⟩ then (1 : ℂ) else 0) *
          star (if (1 : (⊤ : Subgroup j))=A * q.1.2 * ⟨(k * o⁻¹)⁻¹.1,_⟩
           then (1 : ℂ) else 0) =
          (if (1 : (⊤ : Subgroup j))=q.1.1 * ⟨k⁻¹.1,_⟩ then 1 else 0) *
           star (if l⁻¹ = A * q.1.2 * ⟨k⁻¹.1,_⟩ then (1 : ℂ) else 0)
         by_cases ha : (1 : (⊤ : Subgroup j))=q.1.1 * ⟨k⁻¹.1,Subgroup.mem_top _⟩ <;>
         by_cases hb : l⁻¹ = A * q.1.2 * ⟨k⁻¹.1,Subgroup.mem_top _⟩
         · rw [if_pos (hA.mpr ha),if_pos (hB.mpr hb),if_pos ha,if_pos hb]
         · rw [if_neg (mt hB.mp hb),if_neg hb,star_zero,mul_zero,mul_zero]
         · rw [if_neg (mt hA.mp ha),if_neg ha,zero_mul,zero_mul]
         · rw [if_neg (mt hA.mp ha),if_neg ha,zero_mul,zero_mul]
        rw [h2, ← a3 l l⁻¹ z (l * z),mul_inv_cancel]
       let H : K:=⟨Equiv.swap 0 1,Subgroup.mem_zpowers _⟩
       let E : (⊤ : Subgroup j):=⟨H.1,Subgroup.mem_top _⟩
       have ai : y=1 ∨ y=E ∨ y=B ∨ y=E * B ∨
        y=B * E ∨ y=E * (B * E) := by
        rcases q124 y.1 with h | h | h | h | h | h
        · exact Or.inl (sxt h)
        · exact Or.inr (Or.inl (sxt h))
        · exact Or.inr (Or.inr (Or.inl (sxt h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (sxt h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sxt h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (sxt
            (h.trans (Equiv.ext fun i => by fin_cases i <;> rfl)))))))
       rcases ai with hy | hy | hy | hy | hy | hy <;> rw [hy]
       · exact a1
       · exact (by simpa only [omu, muo] using Y H 1 : f.mat ((1, 1), E) E = _).trans a1
       · exact S
       · exact (a6 H B).trans S
       · exact (Y H B).trans S
       · exact (a6 H (B * E)).trans ((Y H B).trans S)
     · refine cnn.mp fun hn=>a2 ?_
       have hg:=f.mat_grade ((1,b),c) y hn;change ((1 : j) * b.1⁻¹) * c.1=y.1 at hg
       simpa using hg
    have hle : Module.finrank ℂ (C.Hom2 d.gen W) ≤ 2 := by
     simpa using LinearMap.finrank_le_finrank_of_injective a0
    omega
   exact ⟨J,ggF j d,O,P,
    q57 (q123 j K)⟩
end S3AndExports
section GroupSubgroup2CatBridge
private noncomputable def q128 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 {g l : Subgroup G} {E₁ E₂ : GGB G g l} (e : E₂.Idx ≃ E₁.Idx)
 (hg : ∀ i, E₂.grade i = E₁.grade (e i))
 (hL : ∀ a i, e (E₂.actL a i) = E₁.actL a (e i))
 (hR : ∀ b i, e (E₂.actR b i) = E₁.actR b (e i))
 (hp : ∀ i j, E₂.proj i j = E₁.proj (e i) (e j)) :
 (ggCat G).UnitaryIso2 E₁ E₂ := by
 let _:=E₁.instFintype;let _:=E₂.instFintype
 refine
  { hom :=
      { mat := fun j i=>E₁.proj (e j) i,mat_proj_right := fun j i=>E₁.proj_idem (e j) i
        proj_mat_left := fun j i => by
          simp_rw [hp]
          exact (esc e fun k=>E₁.proj (e j) k * E₁.proj k i).trans
            (E₁.proj_idem (e j) i)
        mat_grade := fun j i h=>(hg j).trans (E₁.proj_grade (e j) i h)
        mat_actL := fun a j i => by rw [hL, E₁.proj_actL]
        mat_actR := fun b j i => by rw [hR, E₁.proj_actR] }
    hom_dag:=q91 fun i k => by
      change ∑ j : E₂.Idx,star (E₁.proj (e j) i) * E₁.proj (e j) k=E₁.proj i k
      simp_rw [E₁.proj_adj]
      exact (esc e fun j=>E₁.proj i j * E₁.proj j k).trans (E₁.proj_idem i k)
    dag_hom:=q91 fun c d => by
      change ∑ i : E₁.Idx,E₁.proj (e c) i * star (E₁.proj (e d) i)=E₂.proj c d
      simp_rw [E₁.proj_adj]
      exact (E₁.proj_idem (e c) (e d)).trans (hp c d).symm }
private theorem q129 {α β : Type} [DecidableEq β] (e : α ≃ β) (P : α → α → ℂ)
 (hp : ∀ i j, (i = j → P i j = 1) ∧ (i ≠ j → P i j = 0)) (i j : α) :
 P i j = if e i = e j then 1 else 0 := by
 by_cases h : i=j
 · exact ((hp i j).1 h).trans (if_pos (cga e h)).symm
 · exact ((hp i j).2 h).trans (if_neg fun he=>h (e.injective he)).symm
private noncomputable def q130 (G : Type) [Group G] [Fintype G] : GroupSubgroup2Cat G :=
 let _ : DecidableEq G:=cdq G
 { cat:=ggCat G,obj:=id,bimod:=id,hom:=id,obj_bijective:=Function.bijective_id
   bimod_surjective := fun X=>⟨X,⟨uiRf (ggCat G) X⟩⟩
   hom_bijective := fun _ _=>Function.bijective_id
   hom_id2 := fun _ _ he=>q91 he
   hom_vcomp := fun _ _ _ he=>q91 he
   hom_dag := fun _ _ he=>q91 he
   hom_add := fun _ _ _ he=>q91 he
   hom_smul := fun _ _ _ he=>q91 he
   qdim_bimod := fun {k c} E l d => by
     cases Subsingleton.elim l (fof k)
     cases Subsingleton.elim d (fof c)
     rfl
   one1_iso := fun L E e hg hL hR hp=>⟨q128 e hg hL hR (q129 e E.proj hp)⟩
   comp1_iso := fun {_ c _} E₁ E₂ n d e hg hL hR hp =>
     ⟨q128 e hg hL hR fun p q => by
       cases Subsingleton.elim d (fof c);exact hp p q⟩
   conj1_iso := fun E Ec e hg hL hR hp=>⟨q128 e hg hL hR hp⟩
   res := fun hL=>ggSR G hL
   res_spec := fun hL E e hg h j hp =>
     ⟨uiSy (ggCat G) (q128 e hg h (fun b i=>sxt (j b i)) (q129 e E.proj hp))⟩
   ind := fun hL=>ggSI G hL
   ind_spec := fun hL E e hg h j hp =>
     ⟨uiSy (ggCat G) (q128 e hg (fun a i=>sxt (h a i)) j (q129 e E.proj hp))⟩
   bh_nonzero := fun H K=>bh_nz G H K
   bhTrivOdd := fun H K g=>mkTO G H K g
   bhTrivOdd_spec := fun H K g E e hg h j hp =>
     ⟨uiSy (ggCat G) (q128 e hg (fun a i=>sxt (h a i))
       (fun b i=>sxt (j b i)) (q129 e E.proj hp))⟩ }
private noncomputable def toGG {G : Type} [Group G] [Fintype G] [DecidableEq G]
 (U : GroupSubgroup2Cat G) : U2F (ggCat G) U.cat where
 mapObj:=U.obj
 map1:=U.bimod
 map2:=U.hom
 map2_id2 E:=U.hom_id2 E (ggId E) fun _ _=>rfl
 map2_vcomp f g:=U.hom_vcomp f g (ggVc f g) fun _ _=>rfl
 map2_dag f:=U.hom_dag f (ggDg f) fun _ _=>rfl
 map2_add f g:=U.hom_add f g (f + g) fun _ _=>rfl
 map2_smul z f:=U.hom_smul z f (z • f) fun _ _=>rfl
 map2_bijective E₁ E₂:=U.hom_bijective E₁ E₂
 mapOne L:=cch (U.one1_iso L (ggOne L) (eqr L) (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  fun _ _=>⟨fun h=>if_pos h,fun h=>if_neg h⟩)
 mapComp E₁ E₂:=cch (U.comp1_iso E₁ E₂ (q94 E₁ E₂) (fof _)
  (eqr _) (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) fun _ _=>rfl)
 mapConj E:=cch (U.conj1_iso E (q95 E) (eqr _)
  (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) fun _ _=>rfl)
 map_qdim E:=U.qdim_bimod E (fof _) (fof _)
private noncomputable def q131 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 (U : GroupSubgroup2Cat G) (H K : Subgroup G) :
 U.cat.UnitaryIso2 ((toGG U).map1 (mkBH G H K).gen) (U.bischHaagerupSubfactor H K).gen :=
 let ur:=cch (U.res_spec (bot_le : ⊥ ≤ H) (ggSR G bot_le) (eqr H)
  (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  fun _ _=>⟨fun h=>if_pos h,fun h=>if_neg h⟩)
 let ui:=cch (U.ind_spec (bot_le : ⊥ ≤ K) (ggSI G bot_le) (eqr K)
  (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  fun _ _=>⟨fun h=>if_pos h,fun h=>if_neg h⟩)
 uiTr U.cat (uiSy U.cat ((toGG U).mapComp _ _)) (uiHc U.cat ur ui)
private noncomputable def q132 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 (U : GroupSubgroup2Cat G) (H K : Subgroup G) (g : G) :
 U.cat.UnitaryIso2 ((toGG U).map1 (mkTO G H K g)) (U.bhTrivOdd H K g) :=
 cch (U.bhTrivOdd_spec H K g (mkTO G H K g) (eqr _)
  (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  fun _ _=>⟨fun h=>if_pos h,fun h=>if_neg h⟩)
private noncomputable def q133 {C D : RC2} (F : U2F C D) {a b : C.Obj}
 (X Y : C.Hom1 a b) : C.Hom2 X Y ≃ₗ[ℂ] D.Hom2 (F.map1 X) (F.map1 Y) :=
 LinearEquiv.ofBijective
  { toFun:=F.map2,map_add':=F.map2_add,map_smul':=F.map2_smul }
  (F.map2_bijective X Y)
private theorem q134 {C D : RC2} (F : U2F C D) {a b : C.Obj}
 (X : C.Hom1 a b) : D.IsNonzero1 (F.map1 X) ↔ dnz C X := by
 unfold RigidCStar2Cat.IsNonzero1;rw [← F.map2_id2, ← map_zero (q133 F X X)]
 exact (q133 F X X).injective.ne_iff
private theorem q135 {C D : RC2} (F : U2F C D) {a b : C.Obj}
 (X : C.Hom1 a b) : D.IsSimple1 (F.map1 X) ↔ dsp C X := by
 change Module.finrank ℂ _=1 ↔ Module.finrank ℂ _=1;rw [(q133 F X X).finrank_eq]
private theorem q136 {C D : RC2} (F : U2F C D) {a b : C.Obj}
 {X A : C.Hom1 a b} {X' A' : D.Hom1 (F.mapObj a) (F.mapObj b)}
 (uX : D.UnitaryIso2 (F.map1 X) X') (uA : D.UnitaryIso2 (F.map1 A) A') :
 D.IsSubobject X' A' ↔ dis C X A := by
 constructor
 · rintro ⟨ι',hι'⟩
   let j : D.Hom2 (F.map1 X) (F.map1 A):=D.vcomp uX.hom (D.vcomp ι' (D.dag uA.hom))
   obtain ⟨ι,hι⟩:=(F.map2_bijective X A).2 j;refine ⟨ι,(F.map2_bijective X X).1 ?_⟩
   rw [F.map2_vcomp,F.map2_dag,F.map2_id2,hι];dsimp only [j]
   simp only [D.dag_vcomp,D.dag_dag, ← D.vcomp_assoc]
   rw [D.vcomp_assoc (D.vcomp uX.hom ι') (D.dag uA.hom) uA.hom,uA.dag_hom,D.vcomp_id2,
    D.vcomp_assoc uX.hom ι' (D.dag ι'),hι',D.vcomp_id2,uX.hom_dag]
 · rintro ⟨ι,hι⟩
   refine q26 D ⟨D.dag uX.hom, by rw [D.dag_dag]; exact uX.dag_hom⟩
    (q26 D ⟨F.map2 ι, ?_⟩ ⟨uA.hom,uA.hom_dag⟩)
   rw [← F.map2_dag, ← F.map2_vcomp,hι,F.map2_id2]
private theorem q137 {C D : RC2} (F : U2F C D) {a b : C.Obj}
 {X : C.Hom1 a b} {X' : D.Hom1 (F.mapObj a) (F.mapObj b)}
 (uX : D.UnitaryIso2 (F.map1 X) X') : D.qdim X' = C.qdim X :=
 (q35 D uX).symm.trans (F.map_qdim X)
private theorem q138 {C D : RC2} (F : U2F C D) (S : SFI C) {S' : SFI D}
 (hN : F.mapObj S.N = S'.N) (hM : F.mapObj S.M = S'.M)
 (uG : D.UnitaryIso2 (hN ▸ hM ▸ F.map1 S.gen) S'.gen) : S'.index = S.index := by
 rcases S' with ⟨N',M',c,d⟩;dsimp only at hN hM uG;subst hN;subst hM
 unfold SubfactorInclusion.index;rw [q137 F uG]
private theorem q139 {C D : RC2} (F : U2F C D) (S : SFI C) {S' : SFI D}
 (hN : F.mapObj S.N = S'.N) (hM : F.mapObj S.M = S'.M)
 (uG : D.UnitaryIso2 (hN ▸ hM ▸ F.map1 S.gen) S'.gen) :
 S'.IsIrreducible ↔ S.IsIrreducible := by
 rcases S' with ⟨N',M',c,d⟩;dsimp only at hN hM uG;subst hN;subst hM
 unfold SubfactorInclusion.IsIrreducible RigidCStar2Cat.IsSimple1
 rw [← q43 D uG];exact q135 F S.gen
private theorem q140 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 (U : GroupSubgroup2Cat G) (S : SFI (ggCat G))
 {S' : SFI U.cat}
 (hN : U.obj S.N = S'.N) (hM : U.obj S.M = S'.M)
 (uG : U.cat.UnitaryIso2 (hN ▸ hM ▸ (toGG U).map1 S.gen) S'.gen) (d : ℕ) :
 S'.HasDepthAtMost d ↔ S.HasDepthAtMost d := by
 rcases S' with ⟨N',M',e,g⟩;dsimp only at hN hM uG;subst hN;subst hM;let F:=toGG U
 have he : ∀ k,U.cat.UnitaryIso2 (F.map1 (sae S k))
  (SubfactorInclusion.altEven ⟨U.obj S.N,U.obj S.M,e,g⟩ k) :=
  q51 F S (S':=⟨U.obj S.N,U.obj S.M,e,g⟩) rfl rfl uG
 have ho : ∀ k,U.cat.UnitaryIso2 (F.map1 (sao S k))
  (SubfactorInclusion.altOdd ⟨U.obj S.N,U.obj S.M,e,g⟩ k) :=
  q52 F S (S':=⟨U.obj S.N,U.obj S.M,e,g⟩) rfl rfl uG
 have i : ∀ {o q : Subgroup G} {X : (ggCat G).Hom1 o q}
  {X' : U.cat.Hom1 (U.obj o) (U.obj q)} (u : U.cat.UnitaryIso2 (F.map1 X) X'),
  U.cat.IsSimple1 X' ↔ (ggCat G).IsSimple1 X := fun u =>
  ⟨fun h=>(q135 F _).mp ((q43 U.cat u).trans h),
   fun h=>(q43 U.cat u).symm.trans ((q135 F _).mpr h)⟩
 refine ⟨fun ⟨h1,h2⟩=>⟨fun k Z B w => ?_,fun k Y C y => ?_⟩,
  fun ⟨h1,h2⟩=>⟨fun k Z' z l => ?_,fun k Y' A n => ?_⟩⟩
 · obtain ⟨j,hj,c⟩:=h1 k (F.map1 Z) ((q135 F Z).mpr B)
     ((q136 F (uiRf U.cat _) (he k)).mpr w)
   exact ⟨j,hj,(q136 F (uiRf U.cat _) (he j)).mp c⟩
 · obtain ⟨j,hj,c⟩:=h2 k (F.map1 Y) ((q135 F Y).mpr C)
     ((q136 F (uiRf U.cat _) (ho k)).mpr y)
   exact ⟨j,hj,(q136 F (uiRf U.cat _) (ho j)).mp c⟩
 · obtain ⟨Z,⟨uZ⟩⟩:=U.bimod_surjective Z'
   obtain ⟨j,hj,c⟩:=h1 k Z ((i uZ).mp z) ((q136 F uZ (he k)).mp l)
   exact ⟨j,hj,(q136 F uZ (he j)).mpr c⟩
 · obtain ⟨Y,⟨uY⟩⟩:=U.bimod_surjective Y'
   obtain ⟨j,hj,c⟩:=h2 k Y ((i uY).mp A) ((q136 F uY (ho k)).mp n)
   exact ⟨j,hj,(q136 F uY (ho j)).mpr c⟩
private theorem toGG_d2_iff {G : Type} [Group G] [Fintype G] [DecidableEq G]
 (U : GroupSubgroup2Cat G) (S : SFI (ggCat G))
 {S' : SFI U.cat}
 (hN : U.obj S.N = S'.N) (hM : U.obj S.M = S'.M)
 (uG : U.cat.UnitaryIso2 (hN ▸ hM ▸ (toGG U).map1 S.gen) S'.gen) :
 S'.IsDepthAtMostTwo ↔ S.IsDepthAtMostTwo := by
 rcases S' with ⟨N',M',g,i⟩;dsimp only at hN hM uG;subst hN;subst hM;let F:=toGG U
 have ho:=q52 F S (S':=⟨U.obj S.N,U.obj S.M,g,i⟩) rfl rfl uG;
  refine ⟨fun h Y d e => ?_,fun h Y' j c => ?_⟩
 · exact (q136 F (uiRf U.cat _) (ho 0)).mp
     (h (F.map1 Y) ((q135 F Y).mpr d) ((q136 F (uiRf U.cat _) (ho 1)).mpr e))
 · obtain ⟨Y,⟨uY⟩⟩:=U.bimod_surjective Y'
   have d : (ggCat G).IsSimple1 Y:=(q135 F Y).mp ((q43 U.cat uY).trans j)
   exact (q136 F uY (ho 0)).mpr (h Y d ((q136 F uY (ho 1)).mp c))
private theorem q141 {G : Type} [Group G] [Fintype G] [DecidableEq G]
 (U : GroupSubgroup2Cat G) {H K : Subgroup G}
 (h : (mkBH G H K).IsIntermediateOfIrreducibleDepthTwo) :
 (U.bischHaagerupSubfactor H K).IsIntermediateOfIrreducibleDepthTwo := by
 let F:=toGG U;rcases h with ⟨T,c,d,e,g,⟨uT⟩,hirrT,hd2T⟩
 let T' : SFI U.cat:=⟨U.obj T.N,U.obj T.M,F.map1 T.gen,(q134 F T.gen).mpr T.gen_nonzero⟩
 have u1 : U.cat.UnitaryIso2
  (U.cat.comp1 (F.map1 c) (U.bischHaagerupSubfactor H K).gen)
  (F.map1 ((ggCat G).comp1 c (mkBH G H K).gen)) :=
  uiTr U.cat (uiHc U.cat (uiRf U.cat _) (uiSy U.cat (q131 U H K)))
   (F.mapComp c (mkBH G H K).gen)
 have u2 : U.cat.UnitaryIso2
  (U.cat.comp1 (U.cat.comp1 (F.map1 c) (U.bischHaagerupSubfactor H K).gen) (F.map1 d))
  T'.gen :=
  uiTr U.cat (uiTr U.cat (uiHc U.cat u1 (uiRf U.cat _)) (F.mapComp _ d))
   { hom:=F.map2 uT.hom
     hom_dag := by rw [← F.map2_dag, ← F.map2_vcomp, uT.hom_dag, F.map2_id2]
     dag_hom := by rw [← F.map2_dag, ← F.map2_vcomp, uT.dag_hom, F.map2_id2] }
 exact ⟨T',F.map1 c,F.map1 d,(q134 F c).mpr e,
  (q134 F d).mpr g,⟨u2⟩,
  (q139 F T (S':=T') rfl rfl (uiRf U.cat _)).mpr hirrT,
  (toGG_d2_iff U T (S':=T') rfl rfl (uiRf U.cat _)).mpr hd2T⟩
private theorem q142 {G : Type} [Group G] [Fintype G]
 (U : GroupSubgroup2Cat G) {H K : Subgroup G}
 (e : AdmitsOvergroupExactFactorization H K) :
 (U.bischHaagerupSubfactor H K).IsKacCoideal := by
 let _ : DecidableEq G:=cdq G
 rcases e with ⟨G',g,i,j, ι,c,d,hι,hF,hH,hK⟩
 let _ : Group G':=g;let _ : Fintype G':=i;let _ : DecidableEq G':=j
 have l : H.map ι ≤ c := by rintro _ ⟨h, hh, rfl⟩; exact hH h hh
 have n : K.map ι ≤ d := by rintro _ ⟨k, hk', rfl⟩; exact hK k hk'
 let S:=mkBH G H K;let S':=mkBH G' (H.map ι) (K.map ι)
 let F':=mapGG ι hι;let eH : H ≃* H.map ι := H.equivMapOfInjective ι hι
 let eK : K ≃* K.map ι := K.equivMapOfInjective ι hι;let _:=fof H
 let _:=fof K;let _ : Fintype (H.map ι):=fof (H.map ι)
 let _ : Fintype (K.map ι):=fof (K.map ι)
 have o : (ggCat G').UnitarilyIso (F'.map1 S.gen) S'.gen :=
  ⟨q128 (E₁:=F'.map1 S.gen) (E₂:=S'.gen) (epc eH.toEquiv eK.toEquiv).symm
   (fun p => by
    change p.1.1 * p.2.1 = ι ((eH.symm p.1).1 * (eK.symm p.2).1);rw [map_mul]
    exact congrArg₂ (· * ·) (cga Subtype.val (eH.apply_symm_apply p.1)).symm
     (cga Subtype.val (eK.apply_symm_apply p.2)).symm)
   (fun a p=>pex (eH.symm.map_mul a p.1) rfl)
   (fun b p=>pex rfl (eK.symm.map_mul p.2 b))
   fun p' q'=>(q108 G' (H.map ι) (K.map ι) p' q').trans
    ((if_congr (Equiv.apply_eq_iff_eq _).symm rfl rfl).trans (q108 G H K _ _).symm)⟩
 exact ⟨ggCat G',S',⟨ggCat G,S,toGG U,F',rfl,rfl,rfl,rfl,⟨q131 U H K⟩,o⟩,
  q122 G' hF l n⟩
private theorem q143 {G : Type} [Group G] [Fintype G]
 (U : GroupSubgroup2Cat G) (H K : Subgroup G) :
 (U.bischHaagerupSubfactor H K).IsFiniteDepth := by
 let _ : DecidableEq G:=cdq G
 obtain ⟨d,hd⟩:=ggF G (mkBH G H K)
 exact ⟨d,(q140 U (mkBH G H K) (S' :=
  U.bischHaagerupSubfactor H K) rfl rfl (q131 U H K) d).mpr hd⟩
end GroupSubgroup2CatBridge
/-- **Odd-sector FPdim, Markov-trace, and global-index quantization for Kac-coideal subfactors.**
Nonzero odd sectors satisfy `d(Y) = m · d(S.gen)` (`m ≥ 1`), nonzero odd projections have trace
`m / S.index ^ k`, and integer-index odd squared-dimension sums are divisible by `S.index`. -/
theorem kacCoideal_odd_fpdim_quantization (C : RigidCStar2Cat) (S : SubfactorInclusion C)
    (hkac : S.IsKacCoideal) :
    (∀ (k : ℕ) (Y : C.Hom1 S.N S.M), C.IsNonzero1 Y → C.IsSubobject Y (S.altOdd k) →
      (∃ m : ℕ, 1 ≤ m ∧ C.qdim Y = (m : ℝ) * C.qdim S.gen) ∧
      C.qdim S.gen ≤ C.qdim Y ∧ S.index ≤ C.qdim Y ^ 2) ∧
    (∀ (k : ℕ) (e : C.Hom2 (S.altOdd k) (S.altOdd k)),
      C.IsOrthogonalProj e → e ≠ 0 →
      ∃ m : ℕ, 1 ≤ m ∧ S.HasOddMarkovTrace k e ((m : ℂ) / (S.index : ℂ) ^ k)) ∧
    (∀ (n D r : ℕ) (ks : Fin r → ℕ) (Ys : Fin r → C.Hom1 S.N S.M),
      S.index = (n : ℝ) →
      (∀ i, C.IsNonzero1 (Ys i) ∧ C.IsSubobject (Ys i) (S.altOdd (ks i))) →
      (∑ i : Fin r, C.qdim (Ys i) ^ 2) = (D : ℝ) →
      n ∣ D ∧ n * r ≤ D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k Y d g;obtain ⟨m,h,hq⟩:=q56 C S hkac k d g
    have c : 0 < C.qdim S.gen:=(q33 C S.gen).mpr S.gen_nonzero
    have j : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    have l : C.qdim S.gen ≤ C.qdim Y := by rw [hq]; exact le_mul_of_one_le_left c.le j
    have o : S.index ≤ C.qdim Y ^ 2 := by unfold SubfactorInclusion.index; nlinarith [c.le]
    exact ⟨⟨m,h,hq⟩,l,o⟩
  · intro k e he d
    obtain ⟨m,hm,q⟩:=omt_q C S hkac k he d
    exact ⟨m, hm, by simpa only [Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_pow] using q⟩
  · intro n D r ks Ys hidx hYs hsum
    exact odG C S hkac hidx Ys ks (fun i=>(hYs i).1) (fun i=>(hYs i).2) hsum

/-- **Even-sector FPdim integrality and index-4 Kac-coideal exclusion.** Nonzero even sectors of
Kac-coideal subfactors have rational (and, when integral, positive integer) dimensions; at index
`4`, any nonzero odd sector of dimension `< 2` or odd sum `2 (mod 4)` excludes `IsKacCoideal`. -/
theorem kacCoideal_even_integrality_and_index_four_exclusion (C : RigidCStar2Cat)
    (S : SubfactorInclusion C) :
    (S.IsKacCoideal → ∀ (k : ℕ) (Z : C.Hom1 S.N S.N),
      C.IsNonzero1 Z → C.IsSubobject Z (S.altEven k) →
      (∃ q : ℚ, 0 < q ∧ C.qdim Z = (q : ℝ)) ∧
      (IsIntegral ℤ (C.qdim Z) → ∃ d : ℕ, 1 ≤ d ∧ C.qdim Z = (d : ℝ))) ∧
    (S.index = 4 →
      ((∃ (k : ℕ) (Y : C.Hom1 S.N S.M),
          C.IsNonzero1 Y ∧ C.IsSubobject Y (S.altOdd k) ∧ C.qdim Y < 2) ∨
       (∃ (k r : ℕ) (ks : Fin r → ℕ) (Ys : Fin r → C.Hom1 S.N S.M),
          (∀ i, C.IsNonzero1 (Ys i) ∧ C.IsSubobject (Ys i) (S.altOdd (ks i))) ∧
          (∑ i : Fin r, C.qdim (Ys i) ^ 2) = ((2 * (2 * k + 1) : ℕ) : ℝ))) →
      ¬ S.IsKacCoideal) := by
  refine ⟨fun hk k Z e c=>evI C S hk k e c,fun g j hk => ?_⟩
  rcases j with ⟨k,Y,e,c,u⟩ | ⟨k,r,ks,Ys,l,h⟩
  · have n:=((kacCoideal_odd_fpdim_quantization C S hk).1 k Y e c).2.2;rw [g] at n
    have w : 0 ≤ C.qdim Y:=((q33 C Y).mpr e).le;nlinarith
  · have o:=((kacCoideal_odd_fpdim_quantization C S hk).2.2 4 (2 * (2 * k + 1)) r ks Ys
      (by simpa using g) l h).1
    omega

/-- **Disproof of Sebastien Palcoux's Question (MathOverflow 179838).** The `S₃` Bisch-Haagerup
subfactor `U.s3D5Subfactor` (`D₅^{(1)}`) is irreducible, of exact depth `3` and integer index `4`,
has an invertible odd sector `d(Y) = 1` and trace-`1/8` projection, and is not Kac-coideal. -/
theorem not_mathoverflow_179838 :
    (Nonempty (GroupSubgroup2Cat (Equiv.Perm (Fin 3))) ∧
     ∀ U : GroupSubgroup2Cat (Equiv.Perm (Fin 3)),
       let S := U.s3D5Subfactor
       S.IsIrreducible ∧ S.HasDepthAtMost 3 ∧ ¬ S.HasDepthAtMost 2 ∧
       S.IsFiniteDepth ∧ S.index = 4 ∧ S.HasIntegerIndex ∧
       (∃ Y : U.cat.Hom1 S.N S.M, U.cat.IsSimple1 Y ∧ U.cat.IsSubobject Y (S.altOdd 1) ∧
         U.cat.qdim Y = 1 ∧
         U.cat.UnitarilyIso (U.cat.comp1 Y (U.cat.conj1 Y)) (U.cat.one1 S.N)) ∧
       (∃ e : U.cat.Hom2 (S.altOdd 1) (S.altOdd 1),
         U.cat.IsOrthogonalProj e ∧ e ≠ 0 ∧ S.HasOddMarkovTrace 1 e ((1 : ℂ) / 8)) ∧
       ¬ S.IsKacCoideal) ∧
    ¬ (∀ (C : RigidCStar2Cat) (S : SubfactorInclusion C),
        S.IsIrreducible → S.IsFiniteDepth → S.HasIntegerIndex → S.IsKacCoideal) := by
  obtain ⟨H,P,I,J,Q,B,R⟩:=s3D5_full
  have l : ∀ U : GroupSubgroup2Cat (Equiv.Perm (Fin 3)),
      U.s3D5Subfactor.IsIrreducible ∧ U.s3D5Subfactor.HasDepthAtMost 3 ∧
      ¬ U.s3D5Subfactor.HasDepthAtMost 2 ∧ U.s3D5Subfactor.IsFiniteDepth ∧
      U.s3D5Subfactor.index=4 ∧ U.s3D5Subfactor.HasIntegerIndex ∧
      (∃ Y : U.cat.Hom1 U.s3D5Subfactor.N U.s3D5Subfactor.M,
        U.cat.IsSimple1 Y ∧ U.cat.IsSubobject Y (U.s3D5Subfactor.altOdd 1) ∧
        U.cat.qdim Y=1 ∧
        U.cat.UnitarilyIso (U.cat.comp1 Y (U.cat.conj1 Y)) (U.cat.one1 U.s3D5Subfactor.N)) ∧
      (∃ e : U.cat.Hom2 (U.s3D5Subfactor.altOdd 1) (U.s3D5Subfactor.altOdd 1),
        U.cat.IsOrthogonalProj e ∧ e ≠ 0 ∧
        U.s3D5Subfactor.HasOddMarkovTrace 1 e ((1 : ℂ) / 8)) ∧
      ¬ U.s3D5Subfactor.IsKacCoideal := fun U => by
    let F:=toGG U
    let uG:=q131 U (Subgroup.zpowers (Equiv.swap 0 1)) (Subgroup.zpowers (Equiv.swap 1 2))
    have D : U.s3D5Subfactor.IsIrreducible:=(q139 F mkS3 (S' :=
      U.s3D5Subfactor) rfl rfl uG).mpr H
    have A : U.s3D5Subfactor.HasDepthAtMost 3:=(q140 U mkS3 (S' :=
      U.s3D5Subfactor) rfl rfl uG 3).mpr P
    have E : ¬ U.s3D5Subfactor.HasDepthAtMost 2:=mt (q140 U mkS3 (S' :=
      U.s3D5Subfactor) rfl rfl uG 2).mp I
    have d : U.s3D5Subfactor.index=4:=(q138 F mkS3 (S' :=
      U.s3D5Subfactor) rfl rfl uG).trans J
    have G : U.s3D5Subfactor.HasIntegerIndex := ⟨4, by omega, by simpa using d⟩
    obtain ⟨c,q,j,u⟩ :
        ∃ c : (ggCat (eqP (Fin 3))).Hom1 mkS3.N mkS3.M,
          (ggCat (eqP (Fin 3))).IsSimple1 c ∧
          (ggCat (eqP (Fin 3))).IsSubobject c (mkS3.altOdd 1) ∧
          (ggCat (eqP (Fin 3))).qdim c=1:=⟨_,Q,B,R⟩
    let Y' : U.cat.Hom1 U.s3D5Subfactor.N U.s3D5Subfactor.M:=F.map1 c
    have n : U.cat.IsSimple1 Y':=(q135 F c).mpr q
    have g : U.cat.IsSubobject Y' (U.s3D5Subfactor.altOdd 1) :=
      (q136 F (uiRf U.cat _) (q52 F mkS3 (S':=U.s3D5Subfactor) rfl rfl uG 1)).mpr j
    have o : U.cat.qdim Y'=1:=(F.map_qdim c).trans u
    obtain ⟨K⟩:=(inv_qdim1 U.cat o).1
    have w : ¬ U.s3D5Subfactor.IsKacCoideal :=
      (kacCoideal_even_integrality_and_index_four_exclusion U.cat U.s3D5Subfactor).2 d
        (Or.inl ⟨1, Y', q20 U.cat n, g, by linarith⟩)
    rcases g with ⟨ι',hι'⟩;let e':=U.cat.vcomp (U.cat.dag ι') ι'
    have k : U.cat.IsOrthogonalProj e' :=
      ⟨by dsimp only [e']; rw [U.cat.vcomp_assoc, ← U.cat.vcomp_assoc ι', hι', U.cat.id2_vcomp],
       by dsimp only [e']; rw [U.cat.dag_vcomp, U.cat.dag_dag]⟩
    have y : e' ≠ 0 := fun h0=>q20 U.cat n <| by
      calc U.cat.id2 Y' = U.cat.vcomp (U.cat.vcomp ι' (U.cat.dag ι'))
              (U.cat.vcomp ι' (U.cat.dag ι')) := by rw [hι', U.cat.id2_vcomp]
        _ = U.cat.vcomp ι' (U.cat.vcomp e' (U.cat.dag ι')) := by simp only [e', U.cat.vcomp_assoc]
        _ = 0 := by rw [h0, q12, q13]
    have L : U.cat.qdim U.s3D5Subfactor.gen=2 := by
      have T : 0 < U.cat.qdim U.s3D5Subfactor.gen :=
        (q33 U.cat _).mpr U.s3D5Subfactor.gen_nonzero
      have V : U.cat.qdim U.s3D5Subfactor.gen ^ 2=4:=d;nlinarith
    have z : U.s3D5Subfactor.HasOddMarkovTrace 1 e' ((1 : ℂ) / 8) := by
      unfold SubfactorInclusion.HasOddMarkovTrace;change q29 U.cat e'=_
      rw [q31 U.cat hι',o,L,smul_smul];norm_num
    exact ⟨D,A,E,⟨3,A⟩,d,G,
      ⟨Y',n,⟨ι',hι'⟩,o,⟨uiSy U.cat K⟩⟩,
      ⟨e',k,y,z⟩,w⟩
  let i:=q130 (eqP (Fin 3));have h0:=l i
  exact ⟨⟨⟨i⟩,l⟩,fun O=>h0.2.2.2.2.2.2.2.2 (O i.cat i.s3D5Subfactor
    h0.1 h0.2.2.2.1 h0.2.2.2.2.2.1)⟩

/-- **Automatic Kac-coideal property at indices `1` and `2`, index-3 models, and index-4
minimality.** Irreducible subfactors of index `1` or `2` have depth `≤ 2` and are Kac-coideal;
both depth-`2` and depth-`> 2` index-`3` models are Kac-coideal; index `4` has a counterexample. -/
theorem small_integer_indices_and_minimality :
    (∀ (C : RigidCStar2Cat) (S : SubfactorInclusion C),
      S.IsIrreducible → (S.index = 1 ∨ S.index = 2) →
      S.IsDepthAtMostTwo ∧ S.IsKacCoideal) ∧
    (∃ (C₁ C₂ : RigidCStar2Cat) (S₁ : SubfactorInclusion C₁) (S₂ : SubfactorInclusion C₂),
      S₁.IsIrreducible ∧ S₁.IsFiniteDepth ∧ S₁.index = 3 ∧
        S₁.IsDepthAtMostTwo ∧ S₁.IsKacCoideal ∧
      S₂.IsIrreducible ∧ S₂.IsFiniteDepth ∧ S₂.index = 3 ∧
        ¬ S₂.IsDepthAtMostTwo ∧ S₂.IsKacCoideal) ∧
    (∃ (C : RigidCStar2Cat) (S : SubfactorInclusion C),
      S.IsIrreducible ∧ S.IsFiniteDepth ∧ S.index = 4 ∧ ¬ S.IsKacCoideal) := by
  obtain ⟨c,d⟩:=idx3_kac
  refine ⟨id2_12,⟨_,_,_,_,c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2,
    d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2⟩, ?_⟩
  · let e:=q130 (eqP (Fin 3));have h0:=not_mathoverflow_179838.1.2 e
    exact ⟨e.cat,e.s3D5Subfactor,h0.1,h0.2.2.2.1,h0.2.2.2.2.1,h0.2.2.2.2.2.2.2.2⟩

/-- **Takeuchi bicrossed-product Kac-algebra and nested left-coideal realization.** For any exact
factorization `G = F₁ · F₂` and `H ≤ F₁`, `K ≤ F₂`, `U.bischHaagerupSubfactor H K` embeds in a
depth-2 subfactor and in nested Takeuchi coideals `I ⊆ J ⊆ A` with non-Hopf criteria. -/
theorem takeuchi_kacCoideal_of_exactFactorization (G : Type) [Group G] [Fintype G]
    (F₁ F₂ H K : Subgroup G) (hF : IsExactFactorization F₁ F₂) (hH : H ≤ F₁) (hK : K ≤ F₂) :
    let _ : Fintype F₁ := Fintype.ofFinite F₁
    let _ : Fintype F₂ := Fintype.ofFinite F₂
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype K := Fintype.ofFinite K
    (Nonempty (GroupSubgroup2Cat G) ∧
     ∀ U : GroupSubgroup2Cat G,
       (U.bischHaagerupSubfactor H K).IsIntermediateOfIrreducibleDepthTwo) ∧
    ∃ (A : KacAlgebra) (I J : LeftCoidealStarSubalgebra A) (pI pJ : A.Carrier),
      A.dim = Fintype.card F₁ * Fintype.card F₂ ∧ A.dim = Fintype.card G ∧
      I.IsContainedIn J ∧ I.dim = Fintype.card F₂ / Fintype.card K ∧ 1 ≤ I.dim ∧
      J.dim = Fintype.card H * Fintype.card F₂ ∧
      J.dim = (Fintype.card H * Fintype.card K) * I.dim ∧
      I.IsHaarProjection pI ∧ J.IsHaarProjection pJ ∧
      A.haar pI = (I.dim : ℂ)⁻¹ ∧ A.haar pJ = (J.dim : ℂ)⁻¹ ∧
      A.haar pI / A.haar pJ = ((Fintype.card H * Fintype.card K : ℕ) : ℂ) ∧
      ((∃ s ∈ F₂, ∃ k ∈ K, s * k * s⁻¹ ∉ K) →
        ¬ I.IsSubbialgebra ∧ ¬ I.IsHopfStarSubalgebra) ∧
      ((∃ h ∈ H, ∃ s ∈ F₂, ∀ t ∈ F₂, ∀ h' ∈ H, h * s ≠ t * h') →
        ¬ J.IsSubbialgebra ∧ ¬ J.IsHopfStarSubalgebra) := by
  let _ : DecidableEq G:=cdq G;obtain ⟨hd1,hd2⟩:=tDm hF
  obtain ⟨I,J,pI,pJ,c⟩:=tFl hF hH hK;have d:=q122 G hF hH hK
  exact ⟨⟨⟨q130 G⟩,fun U=>q141 U d⟩,tAl hF,I,J,pI,pJ,hd1,hd2,c⟩

/-- **Double-coset simple odd sectors of finite-depth Bisch-Haagerup subfactors.** When `H ⊔ K = ⊤`
and `H ⊓ K = ⊥`, `U.bischHaagerupSubfactor H K` is irreducible of finite depth and index `|H|·|K|`,
with simple odd double-coset sectors `U.bhTrivOdd H K g` of dimension `√(|H|·|K|)/|H ∩ gKg⁻¹|`. -/
theorem bischHaagerup_odd_simple_dimensions (G : Type) [Group G] [Fintype G]
    (H K : Subgroup G) (hsup : H ⊔ K = ⊤) (hdisj : H ⊓ K = ⊥) :
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype K := Fintype.ofFinite K
    Nonempty (GroupSubgroup2Cat G) ∧
    ∀ U : GroupSubgroup2Cat G,
      let S := U.bischHaagerupSubfactor H K
      S.IsIrreducible ∧ S.IsFiniteDepth ∧
      S.index = ((Fintype.card H * Fintype.card K : ℕ) : ℝ) ∧
      S.HasIntegerIndex ∧
      ∀ g : G,
        let _ : Fintype (conjInterSubgroup H K g) := Fintype.ofFinite _
        U.cat.IsSimple1 (U.bhTrivOdd H K g) ∧
        (∃ k : ℕ, U.cat.IsSubobject (U.bhTrivOdd H K g) (S.altOdd k)) ∧
        U.cat.qdim (U.bhTrivOdd H K g) =
          Real.sqrt ((Fintype.card H : ℝ) * (Fintype.card K : ℝ)) /
            (Fintype.card (conjInterSubgroup H K g) : ℝ) := by
  let _ : DecidableEq G:=cdq G;let _:=fof H;let _:=fof K;refine ⟨⟨q130 G⟩,fun U => ?_⟩
  let F:=toGG U;let uG:=q131 U H K
  have c : (U.bischHaagerupSubfactor H K).index =
      ((Fintype.card H * Fintype.card K : ℕ) : ℝ) :=
    (q138 F (mkBH G H K) (S':=U.bischHaagerupSubfactor H K) rfl rfl uG).trans (bh_qi G H K).2
  have e : 1 ≤ Fintype.card H * Fintype.card K:=Nat.mul_pos fcp fcp
  refine ⟨(q139 F (mkBH G H K) (S' :=
    U.bischHaagerupSubfactor H K) rfl rfl uG).mpr (q109 G H K hdisj),
    q143 U H K,c,⟨_,e,c⟩,fun g => ?_⟩
  let uT:=q132 U H K g
  have d : U.cat.IsSimple1 (U.bhTrivOdd H K g) := by
    exact (q43 U.cat uT).symm.trans ((q135 F (mkTO G H K g)).mpr (q110 G H K g))
  obtain ⟨k,h⟩:=q117 G H K (hsup.symm ▸ smt g)
  exact ⟨d,⟨k,
    (q136 F uT (q52 F (mkBH G H K) (S':=U.bischHaagerupSubfactor H K) rfl rfl uG k)).mpr h⟩,
    (q137 F uT).trans (to_qdim G H K g)⟩

/-- **Six-way Kac-coideal characterization for finite-depth Bisch-Haagerup subfactors.** When
`H ⊔ K = ⊤`, equates `IsKacCoideal`, odd FPdim quantization, `d(gen) ≤ d(Y)`, conjugate-
disjointness, finite overgroup factorization, and Takeuchi models, implying `|H|·|K| ∣ |G|`. -/
theorem bischHaagerup_kacCoideal_iff (G : Type) [Group G] [Fintype G]
    (H K : Subgroup G) (hsup : H ⊔ K = ⊤) :
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype K := Fintype.ofFinite K
    Nonempty (GroupSubgroup2Cat G) ∧
    ∀ U : GroupSubgroup2Cat G,
      let S := U.bischHaagerupSubfactor H K
      let P_quant := ∀ (k : ℕ) (Y : U.cat.Hom1 S.N S.M),
        U.cat.IsNonzero1 Y → U.cat.IsSubobject Y (S.altOdd k) →
        ∃ m : ℕ, 1 ≤ m ∧ U.cat.qdim Y = (m : ℝ) * U.cat.qdim S.gen
      let P_lb := ∀ (k : ℕ) (Y : U.cat.Hom1 S.N S.M),
        U.cat.IsNonzero1 Y → U.cat.IsSubobject Y (S.altOdd k) → U.cat.qdim S.gen ≤ U.cat.qdim Y
      (S.IsKacCoideal ↔ P_quant) ∧
      (P_quant ↔ P_lb) ∧
      (P_lb ↔ AreConjugateDisjoint H K) ∧
      (AreConjugateDisjoint H K ↔ AdmitsOvergroupExactFactorization H K) ∧
      (AdmitsOvergroupExactFactorization H K ↔ AdmitsTakeuchiKacCoidealModel H K) ∧
      (S.IsKacCoideal → Fintype.card H * Fintype.card K ∣ Fintype.card G) := by
  let _ : DecidableEq G:=cdq G;let _:=fof H;let _:=fof K;refine ⟨⟨q130 G⟩,fun U => ?_⟩
  let F:=toGG U;let uG:=q131 U H K;let S:=U.bischHaagerupSubfactor H K
  have l : S.IsKacCoideal → ∀ (k : ℕ) (Y : U.cat.Hom1 S.N S.M),
      U.cat.IsNonzero1 Y → U.cat.IsSubobject Y (S.altOdd k) →
      ∃ m : ℕ,1 ≤ m ∧ U.cat.qdim Y=(m : ℝ) * U.cat.qdim S.gen :=
    fun hk k _ P e=>q56 U.cat S hk k P e
  have n : (∀ (k : ℕ) (Y : U.cat.Hom1 S.N S.M),
      U.cat.IsNonzero1 Y → U.cat.IsSubobject Y (S.altOdd k) →
      ∃ m : ℕ,1 ≤ m ∧ U.cat.qdim Y=(m : ℝ) * U.cat.qdim S.gen) →
      ∀ (k : ℕ) (Y : U.cat.Hom1 S.N S.M),
      U.cat.IsNonzero1 Y → U.cat.IsSubobject Y (S.altOdd k) →
      U.cat.qdim S.gen ≤ U.cat.qdim Y := fun hq k Y P e => by
    obtain ⟨m,ah,hm⟩:=hq k Y P e
    have hg : 0 < U.cat.qdim S.gen:=(q33 U.cat S.gen).mpr S.gen_nonzero
    have ai : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast ah
    rw [hm];exact le_mul_of_one_le_left hg.le ai
  have o : (∀ (k : ℕ) (Y : U.cat.Hom1 S.N S.M),
      U.cat.IsNonzero1 Y → U.cat.IsSubobject Y (S.altOdd k) →
      U.cat.qdim S.gen ≤ U.cat.qdim Y) → AreConjugateDisjoint H K := fun aj g x ak a3 => by
    let L:=conjInterSubgroup H K g;let _:=fof L;let uT:=q132 U H K g
    obtain ⟨k,e⟩:=q117 G H K (hsup.symm ▸ smt g)
    have R : U.cat.IsSubobject (U.bhTrivOdd H K g) (S.altOdd k) :=
      (q136 F uT (q52 F (mkBH G H K) (S':=U.bischHaagerupSubfactor H K) rfl rfl uG k)).mpr e
    have u : U.cat.IsSimple1 (U.bhTrivOdd H K g) := by
      exact (q43 U.cat uT).symm.trans ((q135 F _).mpr (q110 G H K g))
    have a4 : (ggCat G).qdim (mkBH G H K).gen ≤ (ggCat G).qdim (mkTO G H K g) := by
      exact (q137 F uG).symm.trans_le
        ((aj k (U.bhTrivOdd H K g) (q20 U.cat u) R).trans_eq (q137 F uT))
    rw [(bh_qi G H K).1,to_qdim G H K g] at a4
    have T : 0 < Real.sqrt ((Fintype.card H : ℝ) * (Fintype.card K : ℝ)) := by positivity
    have V : (0 : ℝ) < (Fintype.card L : ℝ):=ncp.mpr fcp
    have W : (Fintype.card L : ℝ) ≤ 1 :=
      le_of_mul_le_mul_left (by simpa [muo] using (le_div_iff₀ V).mp a4) T
    have w : Fintype.card L ≤ 1 := by exact_mod_cast W
    have _ : Subsingleton L:=Fintype.card_le_one_iff_subsingleton.mp w
    have a5 : g * x * g⁻¹ = 1 :=
      cga sbv (Subsingleton.elim (⟨g * x * g⁻¹,a3,⟨x,ak,rfl⟩⟩ : L) 1)
    exact mlc (a := g) (by have := cga (· * g) a5; simpa [mac] using this)
  have z : AreConjugateDisjoint H K → AdmitsOvergroupExactFactorization H K:=ov_of_cd
  have al : AdmitsOvergroupExactFactorization H K → AdmitsTakeuchiKacCoidealModel H K := by
    rintro ⟨G',A,B,C, ι,i,j,hι,hF,hH,hK⟩
    let _ : Group G':=A;let _ : Fintype G':=B;let _ : DecidableEq G':=C
    have am : H.map ι ≤ i := by rintro _ ⟨h, hh, rfl⟩; exact hH h hh
    have an : K.map ι ≤ j := by rintro _ ⟨k, hk, rfl⟩; exact hK k hk
    let _ : Fintype (H.map ι):=fof _;let _ : Fintype (K.map ι):=fof _
    have ao : Fintype.card (H.map ι)=Fintype.card H :=
      fcv (H.equivMapOfInjective ι hι).toEquiv.symm
    have ap : Fintype.card (K.map ι)=Fintype.card K :=
      fcv (K.equivMapOfInjective ι hι).toEquiv.symm
    obtain ⟨_,aq⟩:=tDm hF
    obtain ⟨I,J,pI,pJ,ar,_,as,_,a6,au,av,aw,ax,E,_,_⟩:=tFl hF am an
    rw [ao,ap] at a6 E
    exact ⟨G',A,B,C, ι,i,j,tAl hF,I,J,pI,pJ,
      hι,hF,hH,hK,aq,ar,as,a6,au,av,aw,ax,E⟩
  have ay : AdmitsTakeuchiKacCoidealModel H K → AdmitsOvergroupExactFactorization H K := by
    rintro ⟨G',A,B,C, ι,i,j,_,_,_,_,_,hι,hF,hH,hK,_⟩
    exact ⟨G',A,B,C, ι,i,j,hι,hF,hH,hK⟩
  have D : AdmitsOvergroupExactFactorization H K → S.IsKacCoideal:=q142 U
  have a7 : AreConjugateDisjoint H K → Fintype.card H * Fintype.card K ∣ Fintype.card G := by
    intro hcd
    let X : Setoid G :=
      { r := fun x y=>∃ h ∈ H,∃ k ∈ K,h * x * k=y,iseqv :=
          ⟨fun x => ⟨1, H.one_mem, 1, K.one_mem, by simp⟩,
           fun ⟨h, hh, k, hk, he⟩ => ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, by rw [← he]; group⟩,
           fun ⟨a8,Z,a9,a0,aa⟩ ⟨ab,a1,ac,a2,ad⟩ =>
             ⟨ab * a8,H.mul_mem a1 Z,a9 * ac,K.mul_mem a0 a2,
              by rw [← ad, ← aa]; group⟩⟩ }
    let Q:=Quotient X;let _:=fof Q;let _ : DecidableEq Q:=cdq Q
    have ae : ∀ q : Q,
        (Finset.univ.filter fun x : G=>Quotient.mk X x=q).card =
          Fintype.card H * Fintype.card K := fun q => by
      refine Quotient.inductionOn q fun g => ?_
      rw [← Fintype.card_prod, ← fcu];symm
      refine Finset.card_bij (fun (p : H × K) _=>p.1.1 * g * p.2.1)
        (fun p _ => by
          simp only [fmf,fmu,true_and]
          exact Quotient.sound ⟨p.1.1⁻¹, H.inv_mem p.1.2, p.2.1⁻¹, K.inv_mem p.2.2, by group⟩)
        (fun c _ d _ he => by
          have az : g * (d.2.1 * c.2.1⁻¹) * g⁻¹ = d.1.1⁻¹ * c.1.1 := by
            have h1 : d.1.1 * (g * (d.2.1 * c.2.1⁻¹) * g⁻¹) * g * c.2.1 =
                c.1.1 * g * c.2.1 := by
              calc d.1.1 * (g * (d.2.1 * c.2.1⁻¹) * g⁻¹) * g * c.2.1
                  = (d.1.1 * g * d.2.1) * c.2.1⁻¹ * c.2.1 := by group
                _ = d.1.1 * g * d.2.1 := by group
                _ = c.1.1 * g * c.2.1 := he.symm
            have h2:=mrc (mrc h1)
            calc g * (d.2.1 * c.2.1⁻¹) * g⁻¹
                = d.1.1⁻¹ * (d.1.1 * (g * (d.2.1 * c.2.1⁻¹) * g⁻¹)) := by group
              _ = d.1.1⁻¹ * c.1.1 := by rw [h2]
          have aA : d.2.1 * c.2.1⁻¹ = 1:=hcd g _ (K.mul_mem d.2.2 (K.inv_mem c.2.2))
            (az ▸ H.mul_mem (H.inv_mem d.1.2) c.1.2)
          have O : c.2.1=d.2.1:=(eq_of_mul_inv_eq_one aA).symm
          have af : c.1.1=d.1.1 :=
            mrc (mrc (by change c.1.1 * g * c.2.1 = d.1.1 * g * d.2.1 at he; rwa [O] at he))
          exact pex (sxt af) (sxt O))
        fun x hx => by
          simp only [fmf,fmu,true_and] at hx;obtain ⟨h,hh,k,hk,he⟩:=Quotient.exact hx
          exact ⟨(⟨h⁻¹,H.inv_mem hh⟩,⟨k⁻¹,K.inv_mem hk⟩),fmu _,
            by dsimp; rw [← he]; group⟩
    have ag : Fintype.card G=Fintype.card Q * (Fintype.card H * Fintype.card K) := by
      have h0 : (Finset.univ : Finset G).card =
          ∑ q : Q,(Finset.univ.filter fun x : G=>Quotient.mk X x=q).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _=>fmu _
      simpa only [Finset.card_univ,ae,Finset.sum_const,smul_eq_mul] using h0
    exact ⟨Fintype.card Q, by rw [ag, mcm]⟩
  exact ⟨⟨l,fun h=>D (z (o (n h)))⟩,⟨n,fun h=>l (D (z (o h)))⟩,
    ⟨o,fun h=>n (l (D (z h)))⟩,
    ⟨z,fun h=>o (n (l (D h)))⟩,
    ⟨al,ay⟩,
    fun hk=>a7 (o (n (l hk)))⟩

/-- **Index-4 dihedral Kac-coideal parity dichotomy and genuine non-Hopf coideals.** For `m ≥ 2`,
`U.dihedralBischHaagerup` is irreducible of finite depth and index `4`, Kac-coideal iff `Even m`;
for `m = 2k`, its `4k`-dimensional Takeuchi model has a non-Hopf index-`4` coideal for `k ≥ 2`. -/
theorem dihedral_index4_kacCoideal_dichotomy :
    (∀ (m : ℕ) [NeZero m], 2 ≤ m →
      Nonempty (GroupSubgroup2Cat (DihedralGroup m)) ∧
      ∀ U : GroupSubgroup2Cat (DihedralGroup m),
        U.dihedralBischHaagerup.IsIrreducible ∧
        U.dihedralBischHaagerup.IsFiniteDepth ∧
        U.dihedralBischHaagerup.index = 4 ∧
        (U.dihedralBischHaagerup.IsKacCoideal ↔ Even m)) ∧
    (∀ (k : ℕ) [NeZero (2 * k)], 1 ≤ k →
      (Nonempty (GroupSubgroup2Cat (DihedralGroup (2 * k))) ∧
       ∀ U : GroupSubgroup2Cat (DihedralGroup (2 * k)),
         U.dihedralBischHaagerup.IsIntermediateOfIrreducibleDepthTwo) ∧
      ∃ (A : KacAlgebra) (I J : LeftCoidealStarSubalgebra A) (pI pJ : A.Carrier),
        A.dim = 4 * k ∧ I.IsContainedIn J ∧ I.dim = 1 ∧ J.dim = 4 ∧
        I.IsHaarProjection pI ∧ J.IsHaarProjection pJ ∧
        A.haar pI = 1 ∧ A.haar pJ = (4 : ℂ)⁻¹ ∧
        (2 ≤ k → ¬ J.IsSubbialgebra ∧ ¬ J.IsHopfStarSubalgebra)) := by
  refine ⟨?_, ?_⟩
  · intro m _ hm;obtain ⟨i,q,l,u,E⟩:=dih_bas hm
    let H:=Subgroup.zpowers (DihedralGroup.sr (0 : ZMod m))
    let K:=Subgroup.zpowers (DihedralGroup.sr (1 : ZMod m));refine ⟨⟨q130 (dgp m)⟩,fun U => ?_⟩
    have c:=(bischHaagerup_kacCoideal_iff (dgp m) H K i).2 U
    have d:=(bischHaagerup_odd_simple_dimensions (DihedralGroup m) H K i q).2 U
    have w : U.dihedralBischHaagerup.index=4 := by
      let _ := fof H; let _ := fof K; exact d.2.2.1.trans (by rw [l, u]; norm_num)
    exact ⟨d.1,d.2.1,w,(c.1.trans (c.2.1.trans c.2.2.1)).trans E⟩
  · intro k _ hk;let y:=dihF1 k
    let j:=Subgroup.zpowers (DihedralGroup.sr (1 : ZMod (2 * k)))
    have hK : Subgroup.zpowers (DihedralGroup.sr (1 : ZMod (2 * k))) ≤ j:=le_rfl
    obtain ⟨hF,hH,z,e,_⟩:=dih_fac hk
    let H:=Subgroup.zpowers (DihedralGroup.sr (0 : ZMod (2 * k)))
    let K:=Subgroup.zpowers (DihedralGroup.sr (1 : ZMod (2 * k)))
    obtain ⟨_, _, l, u, _⟩ := dih_bas (m := 2 * k) (by omega); obtain ⟨hd1, _⟩ := tDm hF
    obtain ⟨I,J,pI,pJ,F,G,_,L,_,O,P,Q,R,_,_,n⟩:=tFl hF hH hK
    let _:=fof y;let _:=fof j;let _:=fof H;let _:=fof K
    have o : (tAl hF).dim = 4 * k := by rw [hd1, z, e]; ring
    have g : I.dim = 1 := by rw [G, e]
    have h : J.dim = 4 := by rw [L, l, e]
    have B : (tAl hF).haar pI = 1 := by rw [Q, g, nco, ivo]
    have C : (tAl hF).haar pJ = (4 : ℂ)⁻¹ := by rw [R, h]; norm_num
    have D:=q122 (dgp (2 * k)) hF hH hK
    exact ⟨⟨⟨q130 _⟩,fun U=>q141 U D⟩,
      tAl hF,I,J,pI,pJ,o,F,g,h,O,P,B,C,
      fun S=>n (dih_nhopf k S)⟩

/-- **Squarefree-index classification for finite-depth Bisch-Haagerup subfactors.** For `n ≥ 1`,
an irreducible finite-depth non-Kac-coideal Bisch-Haagerup subfactor of index `n` exists if and
only if `¬ Squarefree n`. -/
theorem exists_nonKacCoideal_bischHaagerup_iff_not_squarefree (n : ℕ) (hn : 1 ≤ n) :
    (∃ (G : Type) (iG : Group G) (iF : Fintype G) (U : @GroupSubgroup2Cat G iG iF)
        (H K : @Subgroup G iG),
      H ⊔ K = ⊤ ∧ H ⊓ K = ⊥ ∧
      (U.bischHaagerupSubfactor H K).IsIrreducible ∧
      (U.bischHaagerupSubfactor H K).IsFiniteDepth ∧
      (U.bischHaagerupSubfactor H K).index = (n : ℝ) ∧
      ¬ (U.bischHaagerupSubfactor H K).IsKacCoideal) ↔
    ¬ Squarefree n := by
  constructor
  · rintro ⟨G,iG,iF,U,H,K,e,i,_,_,l,k⟩ hsq
    let _ : Group G:=iG;let _ : Fintype G:=iF;let _:=fof H;let _:=fof K
    have h:=(bischHaagerup_odd_simple_dimensions G H K e i).2 U
    have j : Fintype.card H * Fintype.card K = n := by exact_mod_cast h.2.2.1.symm.trans l
    have d:=(bischHaagerup_kacCoideal_iff G H K e).2 U
    have c : (U.bischHaagerupSubfactor H K).IsKacCoideal ↔ AreConjugateDisjoint H K :=
      d.1.trans (d.2.1.trans d.2.2.1)
    have z : AreConjugateDisjoint H K := fun g x A o => by
      let L:=conjInterSubgroup H K g;let _:=fof L
      have B : Fintype.card L ∣ Fintype.card H := by
        have this : Nat.card L ∣ Nat.card H:=Subgroup.card_dvd_of_le (inf_le_left : L ≤ H)
        rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at this
      have C : Fintype.card L ∣ Fintype.card K := by
        let K':=K.map (MulEquiv.toMonoidHom (MulAut.conj g));let _ : Fintype K':=fof K'
        have q : Nat.card L ∣ Nat.card K':=Subgroup.card_dvd_of_le (inf_le_right : L ≤ K')
        rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at q
        rwa [fcv (K.equivMapOfInjective (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective).toEquiv.symm] at q
      have D : Fintype.card L=1 :=
        Nat.isUnit_iff.mp (hsq (Fintype.card L) (j ▸ Nat.mul_dvd_mul B C))
      have _ : Subsingleton L:=Fintype.card_le_one_iff_subsingleton.mp D.le
      have u : g * x * g⁻¹ = 1 :=
        cga sbv (Subsingleton.elim (⟨g * x * g⁻¹,o,⟨x,A,rfl⟩⟩ : L) 1)
      exact mlc (a:=g)
        (by have := cga (· * g) u; simpa [mac] using this)
    exact k (c.mpr z)
  · intro w;obtain ⟨G,iG,iF,_,H,K,e,i,j,y⟩:=ncd_of_nsq hn w
    let _ : Group G:=iG;let _ : Fintype G:=iF;let U:=q130 G
    have d:=(bischHaagerup_kacCoideal_iff G H K e).2 U
    have h:=(bischHaagerup_odd_simple_dimensions G H K e i).2 U
    have c : (U.bischHaagerupSubfactor H K).IsKacCoideal ↔ AreConjugateDisjoint H K :=
      d.1.trans (d.2.1.trans d.2.2.1)
    exact ⟨G,iG,iF,U,H,K,e,i,h.1,h.2.1,
      h.2.2.1.trans (by rw [j]), mt c.mp y⟩

/-- **Strict necessity of finite overgroups for Kac-coideal realization (`A₅`, index `12`).**
Generating subgroups `H, K ≤ A₅` (`|H| = 4`, `|K| = 3`) yield an irreducible finite-depth index-12
Kac-coideal Bisch-Haagerup subfactor admitting no intrinsic exact factorization of `A₅`. -/
theorem a5_overgroup_factorization_strictly_necessary :
    Nonempty (GroupSubgroup2Cat (alternatingGroup (Fin 5))) ∧
    ∃ H K : Subgroup (alternatingGroup (Fin 5)),
      let _ : Fintype H := Fintype.ofFinite H
      let _ : Fintype K := Fintype.ofFinite K
      H ⊔ K = ⊤ ∧ H ⊓ K = ⊥ ∧
      Fintype.card H = 4 ∧ Fintype.card K = 3 ∧
      AreConjugateDisjoint H K ∧
      AdmitsOvergroupExactFactorization H K ∧
      AdmitsTakeuchiKacCoidealModel H K ∧
      (∀ U : GroupSubgroup2Cat (alternatingGroup (Fin 5)),
        let S := U.bischHaagerupSubfactor H K
        S.IsIrreducible ∧ S.IsFiniteDepth ∧ S.index = 12 ∧ S.IsKacCoideal) ∧
      ¬ ∃ F₁ F₂ : Subgroup (alternatingGroup (Fin 5)),
          IsExactFactorization F₁ F₂ ∧ H ≤ F₁ ∧ K ≤ F₂ := by
  obtain ⟨H,K,d,h,k,l,j,o⟩:=a5_strict;let _:=fof H;let _:=fof K
  let i:=q130 (alternatingGroup (Fin 5))
  have c:=(bischHaagerup_kacCoideal_iff (alternatingGroup (Fin 5)) H K d).2 i
  have n : AdmitsOvergroupExactFactorization H K:=c.2.2.2.1.mp j
  have q : AdmitsTakeuchiKacCoidealModel H K:=c.2.2.2.2.1.mp n
  refine ⟨⟨i⟩,H,K,d,h,k,l,j,n,q,fun U => ?_,o⟩
  have e:=(bischHaagerup_kacCoideal_iff (alternatingGroup (Fin 5)) H K d).2 U
  have g:=(bischHaagerup_odd_simple_dimensions (alternatingGroup (Fin 5)) H K d h).2 U
  exact ⟨g.1, g.2.1, g.2.2.1.trans (by rw [k, l]; norm_num),
    (e.1.trans (e.2.1.trans e.2.2.1)).mpr j⟩

end Mathoverflow179838

open OMA.S_mo_179838 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179838.main) := by
  intro hall
  let g : Mathoverflow179838.RigidCStar2Cat → RigidCStar2Cat := fun C =>
    { Obj:=C.Obj,Hom1:=C.Hom1,Hom2:=C.Hom2,instAddCommGroup:=C.instAddCommGroup,
      instModule:=C.instModule,instFiniteDimensional:=C.instFiniteDimensional,id2:=C.id2,
      vcomp:=C.vcomp,vcomp_assoc:=C.vcomp_assoc,id2_vcomp:=C.id2_vcomp,
      vcomp_id2:=C.vcomp_id2,add_vcomp:=C.add_vcomp,vcomp_add:=C.vcomp_add,
      smul_vcomp:=C.smul_vcomp,vcomp_smul:=C.vcomp_smul,dag:=C.dag,dag_dag:=C.dag_dag,
      dag_vcomp:=C.dag_vcomp,dag_id2:=C.dag_id2,dag_add:=C.dag_add,
      dag_smul:=C.dag_smul,vcomp_dag_eq_zero:=C.vcomp_dag_eq_zero,
      vcomp_dag_scalar_nonneg:=C.vcomp_dag_scalar_nonneg,zero1:=C.zero1,
      id2_zero1:=C.id2_zero1,dsum:=C.dsum,inl:=C.inl,inr:=C.inr,inl_dag:=C.inl_dag,
      inr_dag:=C.inr_dag,inl_dag_inr:=C.inl_dag_inr,
      dag_inl_add_dag_inr:=C.dag_inl_add_dag_inr,splitProj:=C.splitProj,one1:=C.one1,
      finrank_one1:=C.finrank_one1,comp1:=C.comp1,hcomp:=C.hcomp,
      hcomp_id2:=C.hcomp_id2,hcomp_vcomp:=C.hcomp_vcomp,dag_hcomp:=C.dag_hcomp,
      add_hcomp:=C.add_hcomp,hcomp_add:=C.hcomp_add,smul_hcomp:=C.smul_hcomp,
      hcomp_smul:=C.hcomp_smul,assoc:=C.assoc,assoc_dag:=C.assoc_dag,
      dag_assoc:=C.dag_assoc,assoc_natural:=C.assoc_natural,leftUnitor:=C.leftUnitor,
      leftUnitor_dag:=C.leftUnitor_dag,dag_leftUnitor:=C.dag_leftUnitor,
      leftUnitor_natural:=C.leftUnitor_natural,rightUnitor:=C.rightUnitor,
      rightUnitor_dag:=C.rightUnitor_dag,dag_rightUnitor:=C.dag_rightUnitor,
      rightUnitor_natural:=C.rightUnitor_natural,pentagon:=C.pentagon,
      triangle:=C.triangle,conj1:=C.conj1,qdim:=C.qdim,coevR:=C.coevR,
      coevL:=C.coevL,zigzag_right:=C.zigzag_right,zigzag_left:=C.zigzag_left,
      coevR_dag:=C.coevR_dag,coevL_dag:=C.coevL_dag,qtrace_comm:=C.qtrace_comm,
      qdim_comp1:=C.qdim_comp1,qdim_conj1:=C.qdim_conj1,conjComp:=C.conjComp,
      conjComp_dag:=C.conjComp_dag,dag_conjComp:=C.dag_conjComp,conjMap:=C.conjMap,
      conjMap_id2:=C.conjMap_id2,conjMap_vcomp:=C.conjMap_vcomp,
      conjMap_dag:=C.conjMap_dag }
  let e : RigidCStar2Cat → Mathoverflow179838.RigidCStar2Cat := fun C =>
    { Obj:=C.Obj,Hom1:=C.Hom1,Hom2:=C.Hom2,instAddCommGroup:=C.instAddCommGroup,
      instModule:=C.instModule,instFiniteDimensional:=C.instFiniteDimensional,id2:=C.id2,
      vcomp:=C.vcomp,vcomp_assoc:=C.vcomp_assoc,id2_vcomp:=C.id2_vcomp,
      vcomp_id2:=C.vcomp_id2,add_vcomp:=C.add_vcomp,vcomp_add:=C.vcomp_add,
      smul_vcomp:=C.smul_vcomp,vcomp_smul:=C.vcomp_smul,dag:=C.dag,dag_dag:=C.dag_dag,
      dag_vcomp:=C.dag_vcomp,dag_id2:=C.dag_id2,dag_add:=C.dag_add,
      dag_smul:=C.dag_smul,vcomp_dag_eq_zero:=C.vcomp_dag_eq_zero,
      vcomp_dag_scalar_nonneg:=C.vcomp_dag_scalar_nonneg,zero1:=C.zero1,
      id2_zero1:=C.id2_zero1,dsum:=C.dsum,inl:=C.inl,inr:=C.inr,inl_dag:=C.inl_dag,
      inr_dag:=C.inr_dag,inl_dag_inr:=C.inl_dag_inr,
      dag_inl_add_dag_inr:=C.dag_inl_add_dag_inr,splitProj:=C.splitProj,one1:=C.one1,
      finrank_one1:=C.finrank_one1,comp1:=C.comp1,hcomp:=C.hcomp,
      hcomp_id2:=C.hcomp_id2,hcomp_vcomp:=C.hcomp_vcomp,dag_hcomp:=C.dag_hcomp,
      add_hcomp:=C.add_hcomp,hcomp_add:=C.hcomp_add,smul_hcomp:=C.smul_hcomp,
      hcomp_smul:=C.hcomp_smul,assoc:=C.assoc,assoc_dag:=C.assoc_dag,
      dag_assoc:=C.dag_assoc,assoc_natural:=C.assoc_natural,leftUnitor:=C.leftUnitor,
      leftUnitor_dag:=C.leftUnitor_dag,dag_leftUnitor:=C.dag_leftUnitor,
      leftUnitor_natural:=C.leftUnitor_natural,rightUnitor:=C.rightUnitor,
      rightUnitor_dag:=C.rightUnitor_dag,dag_rightUnitor:=C.dag_rightUnitor,
      rightUnitor_natural:=C.rightUnitor_natural,pentagon:=C.pentagon,
      triangle:=C.triangle,conj1:=C.conj1,qdim:=C.qdim,coevR:=C.coevR,
      coevL:=C.coevL,zigzag_right:=C.zigzag_right,zigzag_left:=C.zigzag_left,
      coevR_dag:=C.coevR_dag,coevL_dag:=C.coevL_dag,qtrace_comm:=C.qtrace_comm,
      qdim_comp1:=C.qdim_comp1,qdim_conj1:=C.qdim_conj1,conjComp:=C.conjComp,
      conjComp_dag:=C.conjComp_dag,dag_conjComp:=C.dag_conjComp,conjMap:=C.conjMap,
      conjMap_id2:=C.conjMap_id2,conjMap_vcomp:=C.conjMap_vcomp,
      conjMap_dag:=C.conjMap_dag }
  let c : ∀ {C : RigidCStar2Cat} {a b : C.Obj} {X Y : C.Hom1 a b},
      C.UnitaryIso2 X Y → (e C).UnitaryIso2 X Y :=
    fun u=>⟨u.hom,u.hom_dag,u.dag_hom⟩
  let i : ∀ {C D : RigidCStar2Cat},
      Unitary2Functor C D → Mathoverflow179838.Unitary2Functor (e C) (e D) :=
    fun F =>
      { mapObj:=F.mapObj,map1:=F.map1,map2:=F.map2,map2_id2:=F.map2_id2,
        map2_vcomp:=F.map2_vcomp,map2_dag:=F.map2_dag,map2_add:=F.map2_add,
        map2_smul:=F.map2_smul,map2_bijective:=F.map2_bijective,
        mapOne := fun a=>c (F.mapOne a),
        mapComp := fun X Y=>c (F.mapComp X Y),
        mapConj := fun X=>c (F.mapConj X),
        map_qdim:=F.map_qdim }
  refine Mathoverflow179838.not_mathoverflow_179838.2 fun C S hirr ⟨d,hd⟩ hint => ?_
  let S' : SubfactorInclusion (g C):=⟨S.N,S.M,S.gen,S.gen_nonzero⟩
  have E : ∀ k,S'.altEven k=S.altEven k := fun k => by
    induction k with | zero=>rfl | succ k ih=>exact congrArg (fun X=>C.comp1 X _) ih
  have G : ∀ k,S'.altOdd k=S.altOdd k :=
    fun k=>congrArg (fun X=>C.comp1 X S.gen) (E k)
  have tr : ∀ {a b : C.Obj} {X : C.Hom1 a b} {A B : C.Hom1 a b} (h : A=B),
      (∃ ι : C.Hom2 X A,C.vcomp ι (C.dag ι)=C.id2 X) ↔
      (∃ ι : C.Hom2 X B,C.vcomp ι (C.dag ι)=C.id2 X) := by
    rintro _ _ _ _ _ rfl;exact Iff.rfl
  have H : S'.IsFiniteDepth :=
    ⟨d,fun k Z hZ h=>let ⟨j,hj,h'⟩:=hd.1 k Z hZ ((tr (E k)).mp h)
        ⟨j,hj,(tr (E j)).mpr h'⟩,
      fun k Y hY h=>let ⟨j,hj,h'⟩:=hd.2 k Y hY ((tr (G k)).mp h)
        ⟨j,hj,(tr (G j)).mpr h'⟩⟩
  rcases hall (g C) S' hirr H hint with
    ⟨D,SD,⟨I,w,J,K,l,n,o,q,⟨y⟩,⟨z⟩⟩,
      ⟨T,U,W,hU,hW,⟨uT⟩,hTirr,hTd2⟩⟩
  refine ⟨e D,⟨SD.N,SD.M,SD.gen,SD.gen_nonzero⟩,
    ⟨e I,⟨w.N,w.M,w.gen,w.gen_nonzero⟩,
      i J,i K,l,n,o,q, ?_, ?_⟩,
    ⟨⟨T.N,T.M,T.gen,T.gen_nonzero⟩,U,W,hU,hW,⟨c uT⟩,hTirr,
      fun Y hY ⟨ι,hι⟩=>let ⟨ι',hι'⟩:=hTd2 Y hY ⟨ι,hι⟩; ⟨ι',hι'⟩⟩⟩
  · rcases S with ⟨P,Q,R,L⟩;dsimp [S'] at l n y ⊢
    subst l;subst n;exact ⟨c y⟩
  · rcases SD with ⟨V,a0,a1,O⟩;dsimp at o q z ⊢
    subst o;subst q;exact ⟨c z⟩
