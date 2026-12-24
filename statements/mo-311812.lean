import Mathlib

/-!
# Tannakian theory for Lie algebras

Source: https://mathoverflow.net/questions/311812 (Rosa Ivanovic, 1 October 2018)
Credit: @sobrien032

Is it true that the Lie algebra $\mathfrak{g}$ is nothing else but the Lie algebra of endomorphisms $E\colon F \rightarrow F $ such that for any two representations $V,W \in \operatorname{Rep}(G)$ the following map
$ F(V) \otimes F(W) \xrightarrow{E(V)\otimes \operatorname{Id} + \operatorname{Id} \otimes E(W)} F(V)\otimes F(W)
$
coincides with the map $F(V\otimes W) \xrightarrow{E(V\otimes W)} F(V\otimes W)$
with respect to the identification $F(V)\otimes F(W) \simeq F(V\otimes W)$?

`main` states the affirmative answer as the canonical complex Lie algebra isomorphism.

* A linear algebraic group over ℂ is presented by its coordinate ring `A`, a reduced,
  finitely generated commutative ℂ-Hopf algebra. The comultiplication pulls back group
  multiplication in the order `(g, h) ↦ gh`, and the counit evaluates at the identity.
* Here reductivity is expressed as linear reductivity over ℂ. In characteristic zero
  this is equivalent to reductivity of the identity component for a linear algebraic
  group over an algebraically closed field. The coordinate coalgebra of a linearly
  reductive group is cosemisimple. Over ℂ, cosemisimplicity means a direct sum of full
  matrix coalgebras, since the field is algebraically closed. `CoordinateDecomposition`
  gives their matrix coefficient bases, and only existence of such a decomposition is
  required. This convention allows disconnected groups with reductive identity component.
* `Corep A` models finite-dimensional rational representations in bases. Its coefficient
  matrix consists of regular functions. The counit and comultiplication identities are the
  identity and multiplication laws, and the antipode gives invertibility. The forgetful
  functor sends a representation with index type `I` to the space of complex coordinate
  columns on `I`. Every finite-dimensional representation admits this presentation,
  including the zero representation. `Intertwines` tests equivariance of every linear
  map between the specified representations. Thus a family commuting with all these maps
  is a natural endomorphism of the forgetful functor.
* The tensor product is presented in the product basis. Its coefficient matrix is the
  Kronecker product, and the two summands in the question are the Kronecker products
  with the corresponding identity matrices. `TensorDerivations` applies the rule to
  every pair and carries the componentwise commutator bracket. There is no separate
  unit condition in the question. The tensor rule forces the component at the unit
  to vanish.
* The Lie algebra of the group is the space of complex-linear derivations at the
  counit, with the convolution commutator for its bracket. A derivation at the
  counit is the linear term of an algebra map to the dual numbers that reduces to
  the counit. `differentiate` applies the linear functional to each regular matrix
  coefficient. `main` characterizes membership in the source Lie subalgebra by this
  derivation law and requires the isomorphism to be the differential on every object.
* The question's Tannakian reconstruction sentence gives motivation for the claim.
  The statement requires only the proposed Lie algebra identification.
-/

noncomputable section

open Coalgebra TensorProduct WithConv Module
open scoped TensorProduct Kronecker

namespace OMA.S_mo_311812

universe u
variable {A : Type u} [CommRing A] [HopfAlgebra ℂ A]

structure Corep (A : Type u) [CommRing A] [HopfAlgebra ℂ A] where
  Index : Type
  [finiteIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  coeff : Matrix Index Index A
  counit_coeff : ∀ i j, counit (R := ℂ) (coeff i j) = (1 : Matrix Index Index ℂ) i j
  comul_coeff : ∀ i j, comul (R := ℂ) (coeff i j) =
    ∑ k, coeff i k ⊗ₜ[ℂ] coeff k j

instance (V : Corep A) : Fintype V.Index := V.finiteIndex
instance (V : Corep A) : DecidableEq V.Index := V.decidableIndex

abbrev Corep.tensor (V W : Corep A) : Corep A where
  Index := V.Index × W.Index
  coeff := V.coeff ⊗ₖ W.coeff
  counit_coeff := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    rw [← Matrix.one_kronecker_one]
    simp only [Matrix.kronecker_apply, Bialgebra.counit_mul, V.counit_coeff, W.counit_coeff]
  comul_coeff := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kronecker_apply, Bialgebra.comul_mul, V.comul_coeff, W.comul_coeff,
      Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    exact Finset.sum_comm

structure CoordinateDecomposition (A : Type u) [CommRing A] [HopfAlgebra ℂ A] where
  Block : Type u
  size : Block → ℕ
  basis : Basis (Σ b : Block, Fin (size b) × Fin (size b)) ℂ A
  counit_basis : ∀ b i j, counit (R := ℂ) (basis ⟨b, i, j⟩) =
    (1 : Matrix (Fin (size b)) (Fin (size b)) ℂ) i j
  comul_basis : ∀ b i j, comul (R := ℂ) (basis ⟨b, i, j⟩) =
    ∑ k, basis ⟨b, i, k⟩ ⊗ₜ[ℂ] basis ⟨b, k, j⟩

abbrev Family (A : Type u) [CommRing A] [HopfAlgebra ℂ A] :=
  (V : Corep A) → Matrix V.Index V.Index ℂ

def Intertwines {V W : Corep A} (f : Matrix W.Index V.Index ℂ) : Prop :=
  f.map (algebraMap ℂ A) * V.coeff = W.coeff * f.map (algebraMap ℂ A)

def IsTensorDerivation (E : Family A) : Prop :=
  (∀ {V W : Corep A} (f : Matrix W.Index V.Index ℂ), Intertwines f → E W * f = f * E V) ∧
  (∀ V W, E (V.tensor W) = E V ⊗ₖ 1 + 1 ⊗ₖ E W)

abbrev Dual (A : Type u) [CommRing A] [HopfAlgebra ℂ A] :=
  WithConv (A →ₗ[ℂ] ℂ)

def IsIdentityDerivation (d : Dual A) : Prop :=
  ∀ a b, d (a * b) = d a * counit (R := ℂ) b + counit (R := ℂ) a * d b

def differentiate : Dual A →ₐ[ℂ] Family A where
  toFun d V := V.coeff.map d
  map_one' := by
    funext V
    ext i j
    exact V.counit_coeff i j
  map_mul' d e := by
    funext V
    ext i j
    change (d * e) (V.coeff i j) = _
    rw [LinearMap.convMul_apply, V.comul_coeff]
    simp [Matrix.mul_apply, Matrix.map_apply]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    funext V
    ext i j
    change algebraMap ℂ (Dual A) c (V.coeff i j) = _
    rw [LinearMap.convAlgebraMap_apply, V.counit_coeff]
    simp [Algebra.algebraMap_eq_smul_one]

instance : LieRing (Family A) := LieRing.ofAssociativeRing
instance : LieRing (Dual A) := LieRing.ofAssociativeRing

def TensorDerivations (A : Type u) [CommRing A] [HopfAlgebra ℂ A] :
    LieSubalgebra ℂ (Family A) where
  carrier := {E | IsTensorDerivation E}
  zero_mem' := by
    constructor
    · intro V W f _
      exact (Matrix.zero_mul f).trans (Matrix.mul_zero f).symm
    · intro V W
      change (0 : Matrix (V.Index × W.Index) (V.Index × W.Index) ℂ) =
        (0 : Matrix V.Index V.Index ℂ) ⊗ₖ 1 + 1 ⊗ₖ (0 : Matrix W.Index W.Index ℂ)
      rw [Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero]
  add_mem' := by
    intro E H hE hH
    constructor
    · intro V W f hf
      change (E W + H W) * f = f * (E V + H V)
      rw [Matrix.add_mul, Matrix.mul_add, hE.1 f hf, hH.1 f hf]
    · intro V W
      change E (V.tensor W) + H (V.tensor W) = (E V + H V) ⊗ₖ 1 + 1 ⊗ₖ (E W + H W)
      rw [hE.2, hH.2, Matrix.add_kronecker, Matrix.kronecker_add]
      abel
  smul_mem' := by
    intro c E hE
    constructor
    · intro V W f hf
      change (c • E W) * f = f * (c • E V)
      rw [Matrix.smul_mul, Matrix.mul_smul, hE.1 f hf]
    · intro V W
      change c • E (V.tensor W) = (c • E V) ⊗ₖ 1 + 1 ⊗ₖ (c • E W)
      rw [hE.2, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_add]
  lie_mem' := by
    intro E H hE hH
    constructor
    · intro V W f hf
      change (E W * H W - H W * E W) * f = f * (E V * H V - H V * E V)
      have compose (P Q : Family A) (hP : P W * f = f * P V)
          (hQ : Q W * f = f * Q V) : (P W * Q W) * f = f * (P V * Q V) := by
        rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, hP, Matrix.mul_assoc]
      rw [Matrix.sub_mul, Matrix.mul_sub, compose E H (hE.1 f hf) (hH.1 f hf),
        compose H E (hH.1 f hf) (hE.1 f hf)]
    · intro V W
      change E (V.tensor W) * H (V.tensor W) - H (V.tensor W) * E (V.tensor W) =
        (E V * H V - H V * E V) ⊗ₖ 1 + 1 ⊗ₖ (E W * H W - H W * E W)
      rw [hE.2, hH.2]
      have sub_left (x y : Matrix V.Index V.Index ℂ) (z : Matrix W.Index W.Index ℂ) :
          (x - y) ⊗ₖ z = x ⊗ₖ z - y ⊗ₖ z :=
        (Matrix.kroneckerBilinear (R := ℂ).flip z).map_sub x y
      have sub_right (x : Matrix V.Index V.Index ℂ) (y z : Matrix W.Index W.Index ℂ) :
          x ⊗ₖ (y - z) = x ⊗ₖ y - x ⊗ₖ z :=
        (Matrix.kroneckerBilinear (R := ℂ) x).map_sub y z
      simp only [sub_left, sub_right, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
        one_mul, mul_one]
      abel

theorem main : ∀ (A : Type u) [CommRing A] [HopfAlgebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsReduced A], Nonempty (CoordinateDecomposition A) →
    ∃ (g : LieSubalgebra ℂ (Dual A)) (e : g ≃ₗ⁅ℂ⁆ TensorDerivations A),
      (∀ d : Dual A, d ∈ g ↔ IsIdentityDerivation d) ∧
      (∀ d : g, (e d : Family A) = differentiate d.1) := by
  sorry

end OMA.S_mo_311812
