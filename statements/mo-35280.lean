import Mathlib

/-!
# Isomorphism of categories of rigged modules via completely bounded isomorphism

Source: https://mathoverflow.net/questions/35280

Let `A` and `B` be unital algebras over `ℂ` equipped with sequences of matrix norms on `M_n(A)`
and `M_n(B)` satisfying the conditions of the Blecher-Ruan-Sinclair characterization theorem for
operator algebras, and let `f : A ≃ₐ[ℂ] B` be a completely bounded algebra isomorphism whose
inverse `f⁻¹ : B → A` is also completely bounded. The question asks whether one can establish an
isomorphism (or equivalence) between the categories of rigged modules over `A` and `B`.

We formalize Blecher-Ruan-Sinclair operator algebras, right rigged modules (Blecher 1996;
Blecher-Muhly-Paulsen 2000), and the category `RightRiggedModule EA` whose morphisms are the
adjointable completely bounded right module maps, and state the existence of a categorical
equivalence (which in particular subsumes strict isomorphism of categories).
-/

namespace OMA.S_mo_35280

/-- Operator norm of an `m × n` complex matrix acting between Euclidean Hilbert spaces
`ℓ²(n) → ℓ²(m)`. -/
noncomputable def scalarMatNorm {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin α).toContinuousLinearMap‖

/-- Block-diagonal direct sum `x ⊕ y ∈ M_{m+n}(X)` of `x ∈ M_m(X)` and `y ∈ M_n(X)`. -/
def matDirectSum {X : Type} [Zero X] {m n : ℕ}
    (x : Matrix (Fin m) (Fin m) X) (y : Matrix (Fin n) (Fin n) X) :
    Matrix (Fin (m + n)) (Fin (m + n)) X :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x 0 0 y)

/-- Two-sided scalar matrix product `α · x · β ∈ M_m(X)` for `α ∈ M_{m,n}(ℂ)`, `x ∈ M_n(X)`,
and `β ∈ M_{n,m}(ℂ)`. -/
def scalarSandwich {X : Type} [AddCommMonoid X] [Module ℂ X] {m n : ℕ}
    (α : Matrix (Fin m) (Fin n) ℂ) (x : Matrix (Fin n) (Fin n) X)
    (β : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin m) (Fin m) X :=
  fun i j => ∑ p : Fin n, ∑ q : Fin n, (α i p * β q j) • x p q

/-- Entrywise matrix amplification `u_n : M_n(X) → M_n(Y)` of a map `u : X → Y`. -/
def matAmplify {X Y : Type} (u : X → Y) {n : ℕ} (x : Matrix (Fin n) (Fin n) X) :
    Matrix (Fin n) (Fin n) Y :=
  x.map u

/-- A complete abstract operator space over `ℂ`: a complex Banach space `X` equipped with matrix
norms `‖·‖_n` on `M_n(X)` satisfying Ruan's direct-sum and scalar-multiplication conditions. -/
structure OperatorSpace (X : Type)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] where
  matNorm : ∀ n : ℕ, Matrix (Fin n) (Fin n) X → ℝ
  matNorm_nonneg : ∀ {n : ℕ} (x : Matrix (Fin n) (Fin n) X), 0 ≤ matNorm n x
  matNorm_eq_zero_iff : ∀ {n : ℕ} (x : Matrix (Fin n) (Fin n) X), matNorm n x = 0 ↔ x = 0
  matNorm_add_le : ∀ {n : ℕ} (x y : Matrix (Fin n) (Fin n) X),
    matNorm n (x + y) ≤ matNorm n x + matNorm n y
  matNorm_smul : ∀ {n : ℕ} (c : ℂ) (x : Matrix (Fin n) (Fin n) X),
    matNorm n (c • x) = ‖c‖ * matNorm n x
  matNorm_one : ∀ x : Matrix (Fin 1) (Fin 1) X, matNorm 1 x = ‖x 0 0‖
  matNorm_directSum : ∀ {m n : ℕ} (x : Matrix (Fin m) (Fin m) X) (y : Matrix (Fin n) (Fin n) X),
    matNorm (m + n) (matDirectSum x y) = max (matNorm m x) (matNorm n y)
  matNorm_sandwich : ∀ {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ)
    (x : Matrix (Fin n) (Fin n) X) (β : Matrix (Fin n) (Fin m) ℂ),
    matNorm m (scalarSandwich α x β) ≤ scalarMatNorm α * matNorm n x * scalarMatNorm β

/-- A unital complex algebra `A` equipped with a sequence of matrix norms `‖·‖_{A,n}` on `M_n(A)`
satisfying the Blecher-Ruan-Sinclair characterization conditions for operator algebras. -/
structure BRSOperatorAlgebra (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    extends OperatorSpace A where
  matNorm_mul : ∀ {n : ℕ} (x y : Matrix (Fin n) (Fin n) A),
    matNorm n (x * y) ≤ matNorm n x * matNorm n y
  norm_one_eq : ‖(1 : A)‖ = 1

/-- A `ℂ`-linear map `u : X → Y` between operator spaces is completely bounded if its matrix
amplifications `u_n` are uniformly bounded in norm. -/
def IsCompletelyBounded {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (EX : OperatorSpace X) (EY : OperatorSpace Y) (u : X →ₗ[ℂ] Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) X),
    EY.matNorm n (matAmplify u x) ≤ C * EX.matNorm n x

/-- Canonical embedding of `M_n(C_k(A))` into `M_{n·k}(A)`, identifying each element of the
column space `C_k(A) = (Fin k → A)` with the first column of `M_k(A)`. -/
def colMatEmbed {A : Type} [Zero A] {k n : ℕ}
    (x : Matrix (Fin n) (Fin n) (Fin k → A)) : Matrix (Fin (n * k)) (Fin (n * k)) A :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (fun p q => if q.2.val = 0 then x p.1 q.1 p.2 else 0)

/-- Induced `n`-th matrix norm on the column operator space `C_k(A)`. -/
def colMatNorm {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (EA : BRSOperatorAlgebra A) {k : ℕ} (n : ℕ)
    (x : Matrix (Fin n) (Fin n) (Fin k → A)) : ℝ :=
  EA.matNorm (n * k) (colMatEmbed x)

/-- Matrix right-module multiplication `y · a ∈ M_n(Y)` for `y ∈ M_n(Y)` and `a ∈ M_n(A)`. -/
def matRightAction {A Y : Type} [Ring A] [AddCommMonoid Y] [Module Aᵐᵒᵖ Y] {n : ℕ}
    (y : Matrix (Fin n) (Fin n) Y) (a : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin n) Y :=
  fun i j => ∑ p : Fin n, MulOpposite.op (a p j) • y i p

/-- A Blecher rigging net on a right operator `A`-module `Y`: a directed net of completely
contractive right `A`-module factorizations `Y → C_{k(i)}(A) → Y` converging strongly to `id_Y`
with asymptotically subordinate factor maps. -/
structure RiggingNet {A Y : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] [Module Aᵐᵒᵖ Y]
    (EA : BRSOperatorAlgebra A) (EY : OperatorSpace Y) where
  Idx : Type
  instPreorder : Preorder Idx
  instDirected : @IsDirected Idx instPreorder.le
  instNonempty : Nonempty Idx
  size : Idx → ℕ
  size_pos : ∀ i : Idx, 0 < size i
  phi : ∀ i : Idx, Y →ₗ[ℂ] (Fin (size i) → A)
  psi : ∀ i : Idx, (Fin (size i) → A) →ₗ[ℂ] Y
  phi_rightLinear : ∀ (i : Idx) (y : Y) (a : A) (r : Fin (size i)),
    phi i (MulOpposite.op a • y) r = phi i y r * a
  psi_rightLinear : ∀ (i : Idx) (v : Fin (size i) → A) (a : A),
    psi i (fun r => v r * a) = MulOpposite.op a • psi i v
  phi_cc : ∀ (i : Idx) (n : ℕ) (y : Matrix (Fin n) (Fin n) Y),
    colMatNorm EA n (matAmplify (phi i) y) ≤ EY.matNorm n y
  psi_cc : ∀ (i : Idx) (n : ℕ) (z : Matrix (Fin n) (Fin n) (Fin (size i) → A)),
    EY.matNorm n (matAmplify (psi i) z) ≤ colMatNorm EA n z
  approx_id : ∀ y : Y,
    Filter.Tendsto (fun i : Idx => psi i (phi i y)) (@Filter.atTop Idx instPreorder) (nhds y)
  phi_subord : ∀ (j : Idx) (ε : ℝ), 0 < ε → ∃ i₀ : Idx,
    ∀ i : Idx, instPreorder.le i₀ i → ∀ (n : ℕ) (y : Matrix (Fin n) (Fin n) Y),
      colMatNorm EA n
        (matAmplify ((phi j).comp ((psi i).comp (phi i)) - phi j) y) ≤ ε * EY.matNorm n y
  psi_subord : ∀ (j : Idx) (ε : ℝ), 0 < ε → ∃ i₀ : Idx,
    ∀ i : Idx, instPreorder.le i₀ i →
      ∀ (n : ℕ) (z : Matrix (Fin n) (Fin n) (Fin (size j) → A)),
        EY.matNorm n
          (matAmplify ((psi i).comp ((phi i).comp (psi j)) - psi j) z) ≤ ε * colMatNorm EA n z

/-- A right rigged module over a unital Blecher-Ruan-Sinclair operator algebra `A`
(Blecher 1996; Blecher-Muhly-Paulsen 2000). -/
structure RightRiggedModule {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (EA : BRSOperatorAlgebra A) where
  Carrier : Type
  instNormedAddCommGroup : NormedAddCommGroup Carrier
  instNormedSpace : @NormedSpace ℂ Carrier _ instNormedAddCommGroup.toSeminormedAddCommGroup
  instCompleteSpace : @CompleteSpace Carrier instNormedAddCommGroup.toUniformSpace
  instRightModule : @Module Aᵐᵒᵖ Carrier _ instNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
  opSpace : @OperatorSpace Carrier instNormedAddCommGroup instNormedSpace instCompleteSpace
  algebraMap_smul : ∀ (c : ℂ) (y : Carrier),
    @SMul.smul Aᵐᵒᵖ Carrier instRightModule.toSMul (MulOpposite.op (algebraMap ℂ A c)) y =
      @SMul.smul ℂ Carrier instNormedSpace.toModule.toSMul c y
  matNorm_rightAction : ∀ {n : ℕ} (y : Matrix (Fin n) (Fin n) Carrier)
    (a : Matrix (Fin n) (Fin n) A),
    opSpace.matNorm n
      (@matRightAction A Carrier _ instNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
        instRightModule n y a) ≤
      opSpace.matNorm n y * EA.matNorm n a
  isRigged : Nonempty
    (@RiggingNet A Carrier _ _ _
      instNormedAddCommGroup instNormedSpace instCompleteSpace instRightModule EA opSpace)

instance instCarrierNormedAddCommGroup {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} (Y : RightRiggedModule EA) :
    NormedAddCommGroup Y.Carrier :=
  Y.instNormedAddCommGroup

instance instCarrierNormedSpace {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} (Y : RightRiggedModule EA) :
    NormedSpace ℂ Y.Carrier :=
  Y.instNormedSpace

instance instCarrierCompleteSpace {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} (Y : RightRiggedModule EA) :
    CompleteSpace Y.Carrier :=
  Y.instCompleteSpace

instance instCarrierRightModule {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} (Y : RightRiggedModule EA) :
    Module Aᵐᵒᵖ Y.Carrier :=
  Y.instRightModule

/-- Membership of `x : Y →ₗ[ℂ] A` in the canonical dual left `A`-module `Ỹ` of a right rigged
module `Y`: `x` is a completely bounded right `A`-module map satisfying `x ∘ ψ_i ∘ φ_i → x` in
completely bounded norm along the rigging nets of `Y`. -/
def InDualModule {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} (Y : RightRiggedModule EA) (x : Y.Carrier →ₗ[ℂ] A) : Prop :=
  (∀ (y : Y.Carrier) (a : A), x (MulOpposite.op a • y) = x y * a) ∧
  IsCompletelyBounded Y.opSpace EA.toOperatorSpace x ∧
  ∀ R : RiggingNet EA Y.opSpace, ∀ ε : ℝ, 0 < ε → ∃ i₀ : R.Idx,
    ∀ i : R.Idx, R.instPreorder.le i₀ i → ∀ (n : ℕ) (y : Matrix (Fin n) (Fin n) Y.Carrier),
      EA.matNorm n (matAmplify ((x.comp (R.psi i)).comp (R.phi i) - x) y) ≤
        ε * Y.opSpace.matNorm n y

/-- A morphism `T : Y → Z` in the category of right `A`-rigged modules: an adjointable
completely bounded right `A`-module map. -/
structure RiggedHom {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} (Y Z : RightRiggedModule EA) where
  hom : Y.Carrier →ₗ[ℂ] Z.Carrier
  rightLinear : ∀ (y : Y.Carrier) (a : A),
    hom (MulOpposite.op a • y) = MulOpposite.op a • hom y
  cb : IsCompletelyBounded Y.opSpace Z.opSpace hom
  adjointable : ∀ x : Z.Carrier →ₗ[ℂ] A, InDualModule Z x → InDualModule Y (x.comp hom)

/-- Identity morphism of a right rigged module. -/
def RiggedHom.id {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} (Y : RightRiggedModule EA) : RiggedHom Y Y where
  hom := LinearMap.id
  rightLinear _ _ := rfl
  cb := ⟨1, zero_le_one, fun n y =>
    le_of_eq ((congrArg (Y.opSpace.matNorm n) (Matrix.map_id y)).trans (one_mul _).symm)⟩
  adjointable _ hx := hx

/-- Composition of morphisms of right rigged modules. -/
def RiggedHom.comp {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} {X Y Z : RightRiggedModule EA}
    (f : RiggedHom X Y) (g : RiggedHom Y Z) : RiggedHom X Z where
  hom := g.hom.comp f.hom
  rightLinear x a := (congrArg g.hom (f.rightLinear x a)).trans (g.rightLinear (f.hom x) a)
  cb :=
    Exists.elim f.cb fun Cf hCf =>
      Exists.elim g.cb fun Cg hCg =>
        ⟨Cg * Cf, mul_nonneg hCg.1 hCf.1, fun n x =>
          le_trans
            (le_of_eq_of_le
              (congrArg (Z.opSpace.matNorm n)
                (Matrix.ext fun _ _ => rfl))
              (hCg.2 n (matAmplify f.hom x)))
            (le_of_le_of_eq
              (mul_le_mul_of_nonneg_left (hCf.2 n x) hCg.1)
              (mul_assoc Cg Cf _).symm)⟩
  adjointable x hx := f.adjointable (x.comp g.hom) (g.adjointable x hx)

/-- The category of right rigged modules over a Blecher-Ruan-Sinclair operator algebra `A`. -/
instance instCategoryRightRiggedModule {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (EA : BRSOperatorAlgebra A) : CategoryTheory.Category (RightRiggedModule EA) where
  Hom Y Z := RiggedHom Y Z
  id Y := RiggedHom.id Y
  comp f g := RiggedHom.comp f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Given any two unital complex algebras `A` and `B` equipped with matrix norms satisfying the
Blecher-Ruan-Sinclair conditions and any completely bounded algebra isomorphism `f : A ≃ₐ[ℂ] B`
with completely bounded inverse, the categories of right rigged modules over `A` and `B` are
equivalent (in particular, if they are isomorphic). -/
theorem main :
    ∀ (A B : Type)
      [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
      [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
      (EA : BRSOperatorAlgebra A) (EB : BRSOperatorAlgebra B)
      (f : A ≃ₐ[ℂ] B),
      IsCompletelyBounded EA.toOperatorSpace EB.toOperatorSpace f.toLinearMap →
      IsCompletelyBounded EB.toOperatorSpace EA.toOperatorSpace f.symm.toLinearMap →
      Nonempty (CategoryTheory.Equivalence (RightRiggedModule EA) (RightRiggedModule EB)) := by
  sorry

end OMA.S_mo_35280
