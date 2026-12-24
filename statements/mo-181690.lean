import Mathlib

/-!
# Vector bundles with flat connections having regular singular points over `ℚ̄`

Source: https://mathoverflow.net/questions/181690

Let `V` and `W` be smooth algebraic varieties defined over a number field `K₀`, and let
`f : V → W` be a morphism over `K₀`. When `f` induces an isomorphism on complex fundamental
groups `π₁(V(ℂ)) ≃ π₁(W(ℂ))`, Deligne's Riemann-Hilbert correspondence yields an equivalence
between the categories of algebraic vector bundles over `ℂ` with flat connections having
regular singular points on `W_ℂ` and on `V_ℂ`.

MathOverflow 181690 asks whether the same correspondence holds over `ℚ̄` (`AlgebraicClosure ℚ`).

Formalization notes:
* A smooth algebraic variety over `K₀` with its algebraic de Rham complex `(O, Om1, Om2, d₀, d₁, ∧)`
  (or a smooth compactification `(X̄, D)` with its logarithmic de Rham complex `Ω•(log D)`) is
  modeled by a `DiffAtlas K₀`: a finite affine open cover `{U_i}` with coordinate rings `A i`,
  double-overlap rings `A₂ i j`, triple-overlap rings `A₃ i j l`, 1-forms `Om1 i`, 2-forms `Om2 i`,
  overlap 1-forms `Om12 i j`, derivations `d₀`, `d₀₂`, exterior derivative `d₁`, and alternating
  wedge product satisfying the graded Leibniz rule and `d₁ ∘ d₀ = 0`.
* A `CompactifiedVariety K₀` consists of an open variety `openAtlas` together with a smooth
  compactification `compAtlas` (equipped with its logarithmic de Rham complex) and the open
  embedding `openEmb : AtlasMorphism K₀ openAtlas compAtlas`.
* Over any `K₀`-algebra `S`, an algebraic vector bundle with flat connection on an atlas `X` is
  represented on the affine cover by finitely generated projective modules `im(proj i)` via
  idempotent matrices `proj i` over `S ⊗[K₀] A i`, gluing isomorphisms `glue i j` over
  `S ⊗[K₀] A₂ i j` satisfying the cocycle condition on `S ⊗[K₀] A₃ i j l`, and connection
  1-form matrices `form i` over `S ⊗[K₀] Om1 i` satisfying gauge compatibility on overlaps and
  vanishing curvature `e (d₀ e ∧ d₀ e) e + e (d₁ ω) e + ω ∧ ω = 0`.
* Following Deligne (1970, Ch. II, §4-§5), a flat connection on `X.openAtlas` has regular singular
  points (`HasRegSingularities`) if and only if it is isomorphic to the restriction along
  `X.openEmb` of a logarithmic flat connection on `X.compAtlas`.
* `main` states the affirmative answer to MO 181690: for any number field `K₀` embedded in `ℚ̄`
  and `ℂ`, any compactified varieties `V, W` over `K₀`, and any morphism `f : V → W` over `K₀`,
  if pullback `f_ℂ*` induces an equivalence of categories of regular-singular flat vector bundles
  over `ℂ`, then pullback `f_ℚ̄*` induces an equivalence of categories of regular-singular flat
  vector bundles over `ℚ̄`.
-/

namespace OMA.S_mo_181690

open scoped TensorProduct Matrix BigOperators

/-- A finite affine atlas of an algebraic variety over `K₀` equipped with a de Rham complex
`(O, Om1, Om2, d₀, d₁, ∧)` (either ordinary Kähler differentials or logarithmic differentials
`Ω•(log D)` on a smooth compactification). -/
structure DiffAtlas (K₀ : Type) [Field K₀] where
  /-- Index type of the finite affine open cover. -/
  ι : Type
  fintypeIdx : Fintype ι
  decEqIdx : DecidableEq ι
  /-- Coordinate rings of the affine charts `U_i`. -/
  A : ι → Type
  commRingA : ∀ i, CommRing (A i)
  algebraA : ∀ i, Algebra K₀ (A i)
  /-- Coordinate rings of double overlaps `U_i ∩ U_j`. -/
  A₂ : ι → ι → Type
  commRingA₂ : ∀ i j, CommRing (A₂ i j)
  algebraA₂ : ∀ i j, Algebra K₀ (A₂ i j)
  /-- Coordinate rings of triple overlaps `U_i ∩ U_j ∩ U_l`. -/
  A₃ : ι → ι → ι → Type
  commRingA₃ : ∀ i j l, CommRing (A₃ i j l)
  algebraA₃ : ∀ i j l, Algebra K₀ (A₃ i j l)
  /-- Restriction maps from charts to double overlaps. -/
  resL : ∀ i j, A i →ₐ[K₀] A₂ i j
  resR : ∀ i j, A j →ₐ[K₀] A₂ i j
  /-- Restriction maps from double overlaps to triple overlaps. -/
  res12 : ∀ i j l, A₂ i j →ₐ[K₀] A₃ i j l
  res23 : ∀ i j l, A₂ j l →ₐ[K₀] A₃ i j l
  res13 : ∀ i j l, A₂ i l →ₐ[K₀] A₃ i j l
  res12_resL : ∀ i j l a, res12 i j l (resL i j a) = res13 i j l (resL i l a)
  res12_resR : ∀ i j l a, res12 i j l (resR i j a) = res23 i j l (resL j l a)
  res23_resR : ∀ i j l a, res23 i j l (resR j l a) = res13 i j l (resR i l a)
  resL_diag : ∀ i, resL i i = resR i i
  /-- Differential 1-forms on charts `U_i`. -/
  Om1 : ι → Type
  addCommGroupOm1 : ∀ i, AddCommGroup (Om1 i)
  moduleK₀Om1 : ∀ i, Module K₀ (Om1 i)
  moduleAOm1 : ∀ i, Module (A i) (Om1 i)
  towerOm1 : ∀ i, IsScalarTower K₀ (A i) (Om1 i)
  /-- Differential 2-forms on charts `U_i`. -/
  Om2 : ι → Type
  addCommGroupOm2 : ∀ i, AddCommGroup (Om2 i)
  moduleK₀Om2 : ∀ i, Module K₀ (Om2 i)
  moduleAOm2 : ∀ i, Module (A i) (Om2 i)
  towerOm2 : ∀ i, IsScalarTower K₀ (A i) (Om2 i)
  /-- Differential 1-forms on double overlaps `U_i ∩ U_j`. -/
  Om12 : ι → ι → Type
  addCommGroupOm12 : ∀ i j, AddCommGroup (Om12 i j)
  moduleK₀Om12 : ∀ i j, Module K₀ (Om12 i j)
  moduleAOm12 : ∀ i j, Module (A₂ i j) (Om12 i j)
  towerOm12 : ∀ i j, IsScalarTower K₀ (A₂ i j) (Om12 i j)
  /-- Exterior derivative `d₀ : O(U_i) → Om1(U_i)`. -/
  d₀ : ∀ i, Derivation K₀ (A i) (Om1 i)
  /-- Exterior derivative `d₀₂ : O(U_ij) → Om1(U_ij)`. -/
  d₀₂ : ∀ i j, Derivation K₀ (A₂ i j) (Om12 i j)
  /-- Exterior derivative `d₁ : Om1(U_i) → Om2(U_i)`. -/
  d₁ : ∀ i, Om1 i →ₗ[K₀] Om2 i
  /-- Alternating `A i`-bilinear wedge product `Om1(U_i) × Om1(U_i) → Om2(U_i)`. -/
  wedge : ∀ i, Om1 i →ₗ[K₀] Om1 i →ₗ[K₀] Om2 i
  wedge_smul_left : ∀ i (a : A i) (ω₁ ω₂ : Om1 i),
    wedge i (a • ω₁) ω₂ = a • wedge i ω₁ ω₂
  wedge_smul_right : ∀ i (a : A i) (ω₁ ω₂ : Om1 i),
    wedge i ω₁ (a • ω₂) = a • wedge i ω₁ ω₂
  wedge_self : ∀ i (ω : Om1 i), wedge i ω ω = 0
  /-- Graded Leibniz rule and `d₁ ∘ d₀ = 0`. -/
  d₁_smul : ∀ i (a : A i) (ω : Om1 i), d₁ i (a • ω) = wedge i (d₀ i a) ω + a • d₁ i ω
  d₁_d₀ : ∀ i (a : A i), d₁ i (d₀ i a) = 0
  /-- Restriction of 1-forms to double overlaps. -/
  resOm1L : ∀ i j, Om1 i →ₗ[K₀] Om12 i j
  resOm1R : ∀ i j, Om1 j →ₗ[K₀] Om12 i j
  resOm1L_smul : ∀ i j (a : A i) (ω : Om1 i), resOm1L i j (a • ω) = resL i j a • resOm1L i j ω
  resOm1R_smul : ∀ i j (a : A j) (ω : Om1 j), resOm1R i j (a • ω) = resR i j a • resOm1R i j ω
  resOm1L_d₀ : ∀ i j (a : A i), resOm1L i j (d₀ i a) = d₀₂ i j (resL i j a)
  resOm1R_d₀ : ∀ i j (a : A j), resOm1R i j (d₀ j a) = d₀₂ i j (resR i j a)

section AtlasInstances

variable {K₀ : Type} [Field K₀] (X : DiffAtlas K₀)

instance instFintypeIdx : Fintype X.ι := X.fintypeIdx
instance instDecidableEqIdx : DecidableEq X.ι := X.decEqIdx
instance instCommRingA (i : X.ι) : CommRing (X.A i) := X.commRingA i
instance instAlgebraA (i : X.ι) : Algebra K₀ (X.A i) := X.algebraA i
instance instCommRingA₂ (i j : X.ι) : CommRing (X.A₂ i j) := X.commRingA₂ i j
instance instAlgebraA₂ (i j : X.ι) : Algebra K₀ (X.A₂ i j) := X.algebraA₂ i j
instance instCommRingA₃ (i j l : X.ι) : CommRing (X.A₃ i j l) := X.commRingA₃ i j l
instance instAlgebraA₃ (i j l : X.ι) : Algebra K₀ (X.A₃ i j l) := X.algebraA₃ i j l
instance instAddCommGroupOm1 (i : X.ι) : AddCommGroup (X.Om1 i) := X.addCommGroupOm1 i
instance instModuleK₀Om1 (i : X.ι) : Module K₀ (X.Om1 i) := X.moduleK₀Om1 i
instance instModuleAOm1 (i : X.ι) : Module (X.A i) (X.Om1 i) := X.moduleAOm1 i
instance instTowerOm1 (i : X.ι) : IsScalarTower K₀ (X.A i) (X.Om1 i) := X.towerOm1 i
instance instAddCommGroupOm2 (i : X.ι) : AddCommGroup (X.Om2 i) := X.addCommGroupOm2 i
instance instModuleK₀Om2 (i : X.ι) : Module K₀ (X.Om2 i) := X.moduleK₀Om2 i
instance instModuleAOm2 (i : X.ι) : Module (X.A i) (X.Om2 i) := X.moduleAOm2 i
instance instTowerOm2 (i : X.ι) : IsScalarTower K₀ (X.A i) (X.Om2 i) := X.towerOm2 i
instance instAddCommGroupOm12 (i j : X.ι) : AddCommGroup (X.Om12 i j) := X.addCommGroupOm12 i j
instance instModuleK₀Om12 (i j : X.ι) : Module K₀ (X.Om12 i j) := X.moduleK₀Om12 i j
instance instModuleAOm12 (i j : X.ι) : Module (X.A₂ i j) (X.Om12 i j) := X.moduleAOm12 i j
instance instTowerOm12 (i j : X.ι) : IsScalarTower K₀ (X.A₂ i j) (X.Om12 i j) := X.towerOm12 i j

end AtlasInstances

/-- A morphism of differential atlases `f : X → Y` over `K₀`, consisting of chart index assignment
and compatible pullback maps on functions and differential forms. -/
structure AtlasMorphism (K₀ : Type) [Field K₀] (X Y : DiffAtlas K₀) where
  idx : X.ι → Y.ι
  ringMap : ∀ i, Y.A (idx i) →ₐ[K₀] X.A i
  ringMap₂ : ∀ i j, Y.A₂ (idx i) (idx j) →ₐ[K₀] X.A₂ i j
  ringMap₃ : ∀ i j l, Y.A₃ (idx i) (idx j) (idx l) →ₐ[K₀] X.A₃ i j l
  form1Map : ∀ i, Y.Om1 (idx i) →ₗ[K₀] X.Om1 i
  form2Map : ∀ i, Y.Om2 (idx i) →ₗ[K₀] X.Om2 i
  form1Map₂ : ∀ i j, Y.Om12 (idx i) (idx j) →ₗ[K₀] X.Om12 i j
  ringMap₂_resL : ∀ i j a, ringMap₂ i j (Y.resL (idx i) (idx j) a) = X.resL i j (ringMap i a)
  ringMap₂_resR : ∀ i j a, ringMap₂ i j (Y.resR (idx i) (idx j) a) = X.resR i j (ringMap j a)
  ringMap₃_res12 : ∀ i j l a,
    ringMap₃ i j l (Y.res12 (idx i) (idx j) (idx l) a) = X.res12 i j l (ringMap₂ i j a)
  ringMap₃_res23 : ∀ i j l a,
    ringMap₃ i j l (Y.res23 (idx i) (idx j) (idx l) a) = X.res23 i j l (ringMap₂ j l a)
  ringMap₃_res13 : ∀ i j l a,
    ringMap₃ i j l (Y.res13 (idx i) (idx j) (idx l) a) = X.res13 i j l (ringMap₂ i l a)
  form1Map_smul : ∀ i a ω, form1Map i (a • ω) = ringMap i a • form1Map i ω
  form2Map_smul : ∀ i a η, form2Map i (a • η) = ringMap i a • form2Map i η
  form1Map₂_smul : ∀ i j a ω, form1Map₂ i j (a • ω) = ringMap₂ i j a • form1Map₂ i j ω
  form1Map_d₀ : ∀ i a, form1Map i (Y.d₀ (idx i) a) = X.d₀ i (ringMap i a)
  form2Map_d₁ : ∀ i ω, form2Map i (Y.d₁ (idx i) ω) = X.d₁ i (form1Map i ω)
  form2Map_wedge : ∀ i ω₁ ω₂,
    form2Map i (Y.wedge (idx i) ω₁ ω₂) = X.wedge i (form1Map i ω₁) (form1Map i ω₂)
  form1Map₂_d₀₂ : ∀ i j a,
    form1Map₂ i j (Y.d₀₂ (idx i) (idx j) a) = X.d₀₂ i j (ringMap₂ i j a)
  form1Map₂_resL : ∀ i j ω,
    form1Map₂ i j (Y.resOm1L (idx i) (idx j) ω) = X.resOm1L i j (form1Map i ω)
  form1Map₂_resR : ∀ i j ω,
    form1Map₂ i j (Y.resOm1R (idx i) (idx j) ω) = X.resOm1R i j (form1Map j ω)

/-- A smooth algebraic variety over `K₀` paired with a smooth compactification `(X̄, D)` carrying
its logarithmic de Rham complex and the open immersion `X ↪ X̄`. -/
structure CompactifiedVariety (K₀ : Type) [Field K₀] where
  openAtlas : DiffAtlas K₀
  compAtlas : DiffAtlas K₀
  openEmb : AtlasMorphism K₀ openAtlas compAtlas

section TensorOps

variable (K₀ S : Type) [Field K₀] [CommRing S] [Algebra K₀ S]

/-- Bilinear module action of `S ⊗[K₀] A` on `S ⊗[K₀] M` induced by `Module A M`. -/
noncomputable def smulT {A M : Type} [CommRing A] [Algebra K₀ A]
    [AddCommGroup M] [Module K₀ M] [Module A M] [IsScalarTower K₀ A M] :
    (S ⊗[K₀] A) →ₗ[K₀] (S ⊗[K₀] M) →ₗ[K₀] (S ⊗[K₀] M) :=
  TensorProduct.lift
    (LinearMap.compl₁₂
      (TensorProduct.mapBilinear (R := K₀) (R₂ := K₀) (M := S) (N := M) (M₂ := S) (N₂ := M)
        (RingHom.id K₀))
      (LinearMap.mul K₀ S)
      (Algebra.lsmul K₀ K₀ M).toLinearMap)

/-- Base-changed wedge product on `S ⊗[K₀] Om1`. -/
noncomputable def wedgeT {M₁ M₂ : Type} [AddCommGroup M₁] [Module K₀ M₁]
    [AddCommGroup M₂] [Module K₀ M₂] (w : M₁ →ₗ[K₀] M₁ →ₗ[K₀] M₂) :
    (S ⊗[K₀] M₁) →ₗ[K₀] (S ⊗[K₀] M₁) →ₗ[K₀] (S ⊗[K₀] M₂) :=
  TensorProduct.lift
    (LinearMap.compl₁₂
      (TensorProduct.mapBilinear (R := K₀) (R₂ := K₀) (M := S) (N := M₁) (M₂ := S) (N₂ := M₂)
        (RingHom.id K₀))
      (LinearMap.mul K₀ S)
      w)

/-- Entrywise application of a function to a matrix. -/
def matMap {m n α β : Type} (f : α → β) (M : Matrix m n α) : Matrix m n β :=
  fun a b => f (M a b)

/-- Left multiplication of an `S ⊗ A`-matrix against an `S ⊗ M`-matrix. -/
noncomputable def matSmulL {A M : Type} [CommRing A] [Algebra K₀ A]
    [AddCommGroup M] [Module K₀ M] [Module A M] [IsScalarTower K₀ A M]
    {m n p : ℕ}
    (P : Matrix (Fin m) (Fin n) (S ⊗[K₀] A))
    (Q : Matrix (Fin n) (Fin p) (S ⊗[K₀] M)) :
    Matrix (Fin m) (Fin p) (S ⊗[K₀] M) :=
  fun a c => ∑ b : Fin n, smulT K₀ S (P a b) (Q b c)

/-- Right multiplication of an `S ⊗ M`-matrix against an `S ⊗ A`-matrix. -/
noncomputable def matSmulR {A M : Type} [CommRing A] [Algebra K₀ A]
    [AddCommGroup M] [Module K₀ M] [Module A M] [IsScalarTower K₀ A M]
    {m n p : ℕ}
    (Q : Matrix (Fin m) (Fin n) (S ⊗[K₀] M))
    (P : Matrix (Fin n) (Fin p) (S ⊗[K₀] A)) :
    Matrix (Fin m) (Fin p) (S ⊗[K₀] M) :=
  fun a c => ∑ b : Fin n, smulT K₀ S (P b c) (Q a b)

/-- Matrix wedge product of two matrices of 1-forms over `S ⊗ Om1`. -/
noncomputable def matWedge {M₁ M₂ : Type} [AddCommGroup M₁] [Module K₀ M₁]
    [AddCommGroup M₂] [Module K₀ M₂] (w : M₁ →ₗ[K₀] M₁ →ₗ[K₀] M₂)
    {m n p : ℕ}
    (Ω₁ : Matrix (Fin m) (Fin n) (S ⊗[K₀] M₁))
    (Ω₂ : Matrix (Fin n) (Fin p) (S ⊗[K₀] M₁)) :
    Matrix (Fin m) (Fin p) (S ⊗[K₀] M₂) :=
  fun a c => ∑ b : Fin n, wedgeT K₀ S w (Ω₁ a b) (Ω₂ b c)

end TensorOps

section Connections

variable (K₀ S : Type) [Field K₀] [CommRing S] [Algebra K₀ S]

/-- Raw data of an algebraic vector bundle with connection over `S` on a differential atlas `X`:
ambient projective-module dimensions `dim i`, idempotent projectors `proj i`, transition
matrices `glue i j`, and connection 1-form matrices `form i`. -/
structure ConnData (X : DiffAtlas K₀) where
  dim : X.ι → ℕ
  proj : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) (S ⊗[K₀] X.A i)
  glue : ∀ i j, Matrix (Fin (dim i)) (Fin (dim j)) (S ⊗[K₀] X.A₂ i j)
  glueInv : ∀ i j, Matrix (Fin (dim j)) (Fin (dim i)) (S ⊗[K₀] X.A₂ i j)
  form : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) (S ⊗[K₀] X.Om1 i)

/-- Predicate asserting that `E : ConnData K₀ S X` defines an algebraic vector bundle with a
flat (integrable) connection on `X_S`. -/
def IsFlatConn (X : DiffAtlas K₀) (E : ConnData K₀ S X) : Prop :=
  let resLT := fun i j => LinearMap.lTensor S (X.resL i j).toLinearMap
  let resRT := fun i j => LinearMap.lTensor S (X.resR i j).toLinearMap
  let res12T := fun i j l => LinearMap.lTensor S (X.res12 i j l).toLinearMap
  let res23T := fun i j l => LinearMap.lTensor S (X.res23 i j l).toLinearMap
  let res13T := fun i j l => LinearMap.lTensor S (X.res13 i j l).toLinearMap
  let resOm1LT := fun i j => LinearMap.lTensor S (X.resOm1L i j)
  let resOm1RT := fun i j => LinearMap.lTensor S (X.resOm1R i j)
  let d₀T := fun i => LinearMap.lTensor S (X.d₀ i).toLinearMap
  let d₀₂T := fun i j => LinearMap.lTensor S (X.d₀₂ i j).toLinearMap
  let d₁T := fun i => LinearMap.lTensor S (X.d₁ i)
  -- Idempotent projectors defining finitely generated projective modules on each affine chart
  (∀ i, E.proj i * E.proj i = E.proj i) ∧
  -- Gluing matrices act between `im(proj j)` and `im(proj i)` and are mutual inverses
  (∀ i j, matMap (resLT i j) (E.proj i) * E.glue i j = E.glue i j) ∧
  (∀ i j, E.glue i j * matMap (resRT i j) (E.proj j) = E.glue i j) ∧
  (∀ i j, matMap (resRT i j) (E.proj j) * E.glueInv i j = E.glueInv i j) ∧
  (∀ i j, E.glueInv i j * matMap (resLT i j) (E.proj i) = E.glueInv i j) ∧
  (∀ i j, E.glue i j * E.glueInv i j = matMap (resLT i j) (E.proj i)) ∧
  (∀ i j, E.glueInv i j * E.glue i j = matMap (resRT i j) (E.proj j)) ∧
  (∀ i, E.glue i i = matMap (resLT i i) (E.proj i)) ∧
  -- Cocycle condition on triple overlaps
  (∀ i j l,
    matMap (res12T i j l) (E.glue i j) * matMap (res23T i j l) (E.glue j l) =
      matMap (res13T i j l) (E.glue i l)) ∧
  -- Connection 1-form matrices restrict to endomorphisms of `im(proj i)`
  (∀ i, matSmulL K₀ S (E.proj i) (E.form i) = E.form i) ∧
  (∀ i, matSmulR K₀ S (E.form i) (E.proj i) = E.form i) ∧
  -- Gauge compatibility of the connection across overlaps `U_i ∩ U_j`
  (∀ i j,
    matSmulR K₀ S
      (matSmulL K₀ S (matMap (resLT i j) (E.proj i)) (matMap (d₀₂T i j) (E.glue i j)))
      (matMap (resRT i j) (E.proj j)) +
    matSmulR K₀ S (matMap (resOm1LT i j) (E.form i)) (E.glue i j) =
      matSmulL K₀ S (E.glue i j) (matMap (resOm1RT i j) (E.form j))) ∧
  -- Flatness (zero curvature): `e (d₀ e ∧ d₀ e) e + e (d₁ ω) e + ω ∧ ω = 0`
  (∀ i,
    matSmulR K₀ S
      (matSmulL K₀ S (E.proj i)
        (matWedge K₀ S (X.wedge i) (matMap (d₀T i) (E.proj i)) (matMap (d₀T i) (E.proj i))))
      (E.proj i) +
    matSmulR K₀ S (matSmulL K₀ S (E.proj i) (matMap (d₁T i) (E.form i))) (E.proj i) +
    matWedge K₀ S (X.wedge i) (E.form i) (E.form i) = 0)

/-- Raw data of a morphism between two vector bundles with connection over `S` on `X`. -/
structure ConnHomData (X : DiffAtlas K₀) (E F : ConnData K₀ S X) where
  mat : ∀ i, Matrix (Fin (F.dim i)) (Fin (E.dim i)) (S ⊗[K₀] X.A i)

/-- Identity morphism data on `E`. -/
def idHomData (X : DiffAtlas K₀) (E : ConnData K₀ S X) : ConnHomData K₀ S X E E where
  mat := E.proj

/-- Composition of morphism data. -/
def compHomData (X : DiffAtlas K₀) {E F G : ConnData K₀ S X}
    (ψ : ConnHomData K₀ S X F G) (φ : ConnHomData K₀ S X E F) :
    ConnHomData K₀ S X E G where
  mat := fun i => ψ.mat i * φ.mat i

/-- Predicate asserting that `φ : ConnHomData K₀ S X E F` is a flat (horizontal) morphism of
algebraic vector bundles with connection. -/
def IsFlatConnHom (X : DiffAtlas K₀) (E F : ConnData K₀ S X)
    (φ : ConnHomData K₀ S X E F) : Prop :=
  let resLT := fun i j => LinearMap.lTensor S (X.resL i j).toLinearMap
  let resRT := fun i j => LinearMap.lTensor S (X.resR i j).toLinearMap
  let d₀T := fun i => LinearMap.lTensor S (X.d₀ i).toLinearMap
  (∀ i, F.proj i * φ.mat i = φ.mat i) ∧
  (∀ i, φ.mat i * E.proj i = φ.mat i) ∧
  (∀ i j, F.glue i j * matMap (resRT i j) (φ.mat j) =
    matMap (resLT i j) (φ.mat i) * E.glue i j) ∧
  (∀ i,
    matSmulR K₀ S (matSmulL K₀ S (F.proj i) (matMap (d₀T i) (φ.mat i))) (E.proj i) +
      matSmulR K₀ S (F.form i) (φ.mat i) =
    matSmulL K₀ S (φ.mat i) (E.form i))

/-- Predicate asserting that `φ : ConnHomData K₀ S X E F` is an isomorphism of flat connections. -/
def IsFlatConnIso (X : DiffAtlas K₀) (E F : ConnData K₀ S X)
    (φ : ConnHomData K₀ S X E F) : Prop :=
  IsFlatConnHom K₀ S X E F φ ∧
  ∃ ψ : ConnHomData K₀ S X F E,
    IsFlatConnHom K₀ S X F E ψ ∧
    compHomData K₀ S X ψ φ = idHomData K₀ S X E ∧
    compHomData K₀ S X φ ψ = idHomData K₀ S X F

/-- Pullback of connection data along an atlas morphism `f : X → Y`. -/
noncomputable def pullbackConnData {X Y : DiffAtlas K₀} (f : AtlasMorphism K₀ X Y)
    (E : ConnData K₀ S Y) : ConnData K₀ S X where
  dim := fun i => E.dim (f.idx i)
  proj := fun i => matMap (LinearMap.lTensor S (f.ringMap i).toLinearMap) (E.proj (f.idx i))
  glue := fun i j =>
    matMap (LinearMap.lTensor S (f.ringMap₂ i j).toLinearMap) (E.glue (f.idx i) (f.idx j))
  glueInv := fun i j =>
    matMap (LinearMap.lTensor S (f.ringMap₂ i j).toLinearMap) (E.glueInv (f.idx i) (f.idx j))
  form := fun i => matMap (LinearMap.lTensor S (f.form1Map i)) (E.form (f.idx i))

/-- Pullback of morphism data along an atlas morphism `f : X → Y`. -/
noncomputable def pullbackHomData {X Y : DiffAtlas K₀} (f : AtlasMorphism K₀ X Y)
    {E F : ConnData K₀ S Y} (φ : ConnHomData K₀ S Y E F) :
    ConnHomData K₀ S X (pullbackConnData K₀ S f E) (pullbackConnData K₀ S f F) where
  mat := fun i => matMap (LinearMap.lTensor S (f.ringMap i).toLinearMap) (φ.mat (f.idx i))

/-- Regular singular points (Deligne's logarithmic extension criterion): a flat connection `E` on
`X.openAtlas` has regular singular points if it is isomorphic to the restriction along `X.openEmb`
of a logarithmic flat connection `Ebar` on the smooth compactification `X.compAtlas`. -/
def HasRegSingularities (X : CompactifiedVariety K₀) (E : ConnData K₀ S X.openAtlas) : Prop :=
  ∃ (Ebar : ConnData K₀ S X.compAtlas),
    IsFlatConn K₀ S X.compAtlas Ebar ∧
    ∃ (α : ConnHomData K₀ S X.openAtlas (pullbackConnData K₀ S X.openEmb Ebar) E),
      IsFlatConnIso K₀ S X.openAtlas (pullbackConnData K₀ S X.openEmb Ebar) E α

/-- An algebraic vector bundle with flat connection having regular singular points on `X_S`. -/
def IsRegFlatConn (X : CompactifiedVariety K₀) (E : ConnData K₀ S X.openAtlas) : Prop :=
  IsFlatConn K₀ S X.openAtlas E ∧ HasRegSingularities K₀ S X E

/-- Pullback `f_S*` induces an equivalence of categories between algebraic vector bundles over `S`
with flat connections having regular singular points on `W_S` and on `V_S`: it preserves regular
singularities, is faithful, full, and essentially surjective. -/
def IsPullbackEquiv (V W : CompactifiedVariety K₀)
    (f : AtlasMorphism K₀ V.openAtlas W.openAtlas) : Prop :=
  (∀ E, IsRegFlatConn K₀ S W E → IsRegFlatConn K₀ S V (pullbackConnData K₀ S f E)) ∧
  (∀ E₁ E₂, IsRegFlatConn K₀ S W E₁ → IsRegFlatConn K₀ S W E₂ →
    ∀ φ₁ φ₂ : ConnHomData K₀ S W.openAtlas E₁ E₂,
      IsFlatConnHom K₀ S W.openAtlas E₁ E₂ φ₁ →
      IsFlatConnHom K₀ S W.openAtlas E₁ E₂ φ₂ →
      pullbackHomData K₀ S f φ₁ = pullbackHomData K₀ S f φ₂ →
      φ₁ = φ₂) ∧
  (∀ E₁ E₂, IsRegFlatConn K₀ S W E₁ → IsRegFlatConn K₀ S W E₂ →
    ∀ ψ : ConnHomData K₀ S V.openAtlas
        (pullbackConnData K₀ S f E₁) (pullbackConnData K₀ S f E₂),
      IsFlatConnHom K₀ S V.openAtlas
        (pullbackConnData K₀ S f E₁) (pullbackConnData K₀ S f E₂) ψ →
      ∃ φ : ConnHomData K₀ S W.openAtlas E₁ E₂,
        IsFlatConnHom K₀ S W.openAtlas E₁ E₂ φ ∧ pullbackHomData K₀ S f φ = ψ) ∧
  (∀ F, IsRegFlatConn K₀ S V F →
    ∃ E, IsRegFlatConn K₀ S W E ∧
      ∃ α : ConnHomData K₀ S V.openAtlas (pullbackConnData K₀ S f E) F,
        IsFlatConnIso K₀ S V.openAtlas (pullbackConnData K₀ S f E) F α)

end Connections

/-- Affirmative answer to MathOverflow 181690: for any smooth compactified varieties `V, W`
defined over a number field `K₀` and any morphism `f : V → W` over `K₀`, if pullback over `ℂ`
gives an equivalence of categories of algebraic vector bundles with flat connections having
regular singular points (as follows from Deligne's theorem when `π₁(V(ℂ)) ≃ π₁(W(ℂ))`), then
pullback over `ℚ̄` (`AlgebraicClosure ℚ`) also gives an equivalence of categories. -/
theorem main :
    ∀ (K₀ : Type) [Field K₀] [NumberField K₀]
      [Algebra K₀ (AlgebraicClosure ℚ)] [Algebra K₀ ℂ]
      [Algebra (AlgebraicClosure ℚ) ℂ] [IsScalarTower K₀ (AlgebraicClosure ℚ) ℂ]
      (V W : CompactifiedVariety K₀)
      (f : AtlasMorphism K₀ V.openAtlas W.openAtlas),
      IsPullbackEquiv K₀ ℂ V W f →
      IsPullbackEquiv K₀ (AlgebraicClosure ℚ) V W f := by
  sorry

end OMA.S_mo_181690
