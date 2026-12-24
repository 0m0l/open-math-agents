import Mathlib

/-!
# Cartan Model Differential and Basic Subalgebra of a `𝔤`-Differential Algebra

Source: https://arxiv.org/abs/1803.03342 (Chapter 2, Section 2.1, Definitions `Def2.1.1`–`Def2.1.5`,
Equations `eq:2.1`–`eq:2.2`, and the Cartan-model identities immediately following `eq:2.2` in
`these_nouvelle.tex`).

Statement: Let `K` be a field of characteristic `0`, `𝔤` a finite-dimensional Lie algebra over `K`
with basis `b : Module.Basis (Fin n) K 𝔤`, and `(A, grade, d, i, ℒ)` a `𝔤`-differential algebra:
an associative `ℤ`-graded `K`-algebra `A` with `K`-linear operators `d : A →ₗ[K] A` (degree `+1`),
`i : 𝔤 →ₗ[K] A →ₗ[K] A` (degree `-1`), and `ℒ : 𝔤 →ₗ[K] A →ₗ[K] A` (degree `0`) satisfying
`d² = 0`, `i_X² = 0`, the Cartan relations `[ℒ_X, ℒ_Y] = ℒ_{[X, Y]}`, `[ℒ_X, i_Y] = i_{[X, Y]}`,
`ℒ_X = d ∘ i_X + i_X ∘ d`, and the graded odd/even derivation identities.

On the polynomial Cartan space `S := MvPolynomial (Fin n) K ⊗[K] A` (representing `S(𝔤*) ⊗ A`):
- `liePoly b Y : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)` sends the dual
  coordinate `X j` to `-∑ k, b.repr ⁅Y, b k⁆ j • X k`,
- `lieCartan b ℒ Y := liePoly b Y ⊗ id + id ⊗ ℒ Y`,
- `dCartan b d i := id ⊗ d - ∑ j, (X j · _) ⊗ i (b j)` (Equation `eq:2.2`),
- `evalAt b X : S →ₗ[K] A` evaluates `P ⊗ a ↦ P(b.repr X) • a`,
- `C_𝔤(A) := {α ∈ S | ∀ Y : 𝔤, lieCartan b ℒ Y α = 0}` (Definition `Def2.1.2`).

We prove:
1. (Evaluation formula `eq:2.1`) `evalAt b X (dCartan b d i α) = d (evalAt b X α) - i X (evalAt b X α)`.
2. (Magic square formula after `eq:2.2`) For every `α ∈ S`:
   - `evalAt b X (dCartan b d i (dCartan b d i α)) = -ℒ X (evalAt b X α)`, and
   - `dCartan b d i (dCartan b d i α) = -∑ j, (X j · _ ⊗ id) (lieCartan b ℒ (b j) α)`.
3. (`d` commutes with `ℒ_X`, and `d_𝔤` commutes with `lieCartan`)
   Hence `dCartan b d i` preserves `C_𝔤(A)` and satisfies `d_𝔤² = 0` on `C_𝔤(A)`.
4. (Basic subalgebra `A_bas` and cochain inclusion `A_bas ↪ C_𝔤(A)`)
   `A_bas = A_hor ∩ A^𝔤`, `d` preserves `A_bas`, `A_hor / A^𝔤 / A_bas` are `K`-subalgebras of `A`
   (when `A` is spanned by homogeneous elements), and `a ↦ 1 ⊗ a` maps `A_bas` into `C_𝔤(A)`
   intertwining `d` and `d_𝔤`.
5. (Non-vacuous realization with `d ≠ 0`, `i ≠ 0`, `ℒ ≠ 0`, nontrivial equivariant cocycle,
   and sharpness of `𝔤`-invariance) On `𝔤 = ℝ` (`n = 1`) and the `3`-dimensional graded
   commutative `ℝ`-algebra `A = ℝ[x, ε]/(x², ε², xε)` (`deg 1 = deg x = 0`, `deg ε = 1`) with
   `d(x) = ε`, `i_t(ε) = t x`, `ℒ_t(x) = t x`, `ℒ_t(ε) = t ε`: all axioms hold, `d, i, ℒ` are all
   nonzero, `1 ⊗ 1` is a nonzero `d_𝔤`-cocycle not in `im d_𝔤`, and `d_𝔤² (1 ⊗ x) ≠ 0`.

Conventions mapped to Mathlib:
- `LieRing`, `LieAlgebra K 𝔤`, `Module.Basis (Fin n) K 𝔤`, `MvPolynomial (Fin n) K`.
- `TensorProduct K (MvPolynomial (Fin n) K) A`, `Derivation K (MvPolynomial (Fin n) K) _`.
- Not stated: smooth manifolds / principal bundles / Chern-Weil isomorphism `H_𝔤(A) ≃ H(A_bas)`
  (Theorem `Thm2.1.1`, which cites `[GS]`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_1803_03342

open scoped TensorProduct

/-- The Cartan coadjoint derivation on `S(𝔤*) = MvPolynomial (Fin n) K`. -/
noncomputable def liePoly {K 𝔤 : Type} {n : ℕ} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    (b : Module.Basis (Fin n) K 𝔤) (Y : 𝔤) :
    Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
  MvPolynomial.mkDerivation K fun j =>
    -∑ k : Fin n, b.repr ⁅Y, b k⁆ j • MvPolynomial.X k

/-- The Lie derivative `ℒ_Y` on the Cartan space `S(𝔤*) ⊗[K] A`. -/
noncomputable def lieCartan {K 𝔤 A : Type} {n : ℕ} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    [AddCommGroup A] [Module K A]
    (b : Module.Basis (Fin n) K 𝔤) (ℒ : 𝔤 →ₗ[K] A →ₗ[K] A) (Y : 𝔤) :
    (MvPolynomial (Fin n) K ⊗[K] A) →ₗ[K] (MvPolynomial (Fin n) K ⊗[K] A) :=
  LinearMap.rTensor A (liePoly b Y).toLinearMap + LinearMap.lTensor _ (ℒ Y)

/-- The Cartan equivariant differential `d_𝔤 = 1 ⊗ d - ∑ j, X j ⊗ i_{b j}` (eq. `eq:2.2`). -/
noncomputable def dCartan {K 𝔤 A : Type} {n : ℕ} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    [AddCommGroup A] [Module K A]
    (b : Module.Basis (Fin n) K 𝔤) (d : A →ₗ[K] A) (i : 𝔤 →ₗ[K] A →ₗ[K] A) :
    (MvPolynomial (Fin n) K ⊗[K] A) →ₗ[K] (MvPolynomial (Fin n) K ⊗[K] A) :=
  LinearMap.lTensor _ d -
    ∑ j : Fin n, TensorProduct.map (LinearMap.mulLeft K (MvPolynomial.X j)) (i (b j))

/-- Evaluation of `α ∈ S(𝔤*) ⊗[K] A` at `X ∈ 𝔤`. -/
noncomputable def evalAt {K 𝔤 A : Type} {n : ℕ} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    [AddCommGroup A] [Module K A]
    (b : Module.Basis (Fin n) K 𝔤) (X : 𝔤) :
    (MvPolynomial (Fin n) K ⊗[K] A) →ₗ[K] A :=
  TensorProduct.lift <|
    LinearMap.mk₂ K (fun P a => MvPolynomial.eval (fun j => b.repr X j) P • a)
      (fun P₁ P₂ a => by rw [map_add, add_smul])
      (fun c P a => by
        rw [← mul_smul, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C])
      (fun P a₁ a₂ => by rw [smul_add])
      (fun c P a => by rw [smul_comm])

/-- `𝔤`-invariant elements defining the Cartan complex `C_𝔤(A) = (S(𝔤*) ⊗ A)^𝔤`. -/
def isEquivInv {K 𝔤 A : Type} {n : ℕ} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    [AddCommGroup A] [Module K A]
    (b : Module.Basis (Fin n) K 𝔤) (ℒ : 𝔤 →ₗ[K] A →ₗ[K] A)
    (α : MvPolynomial (Fin n) K ⊗[K] A) : Prop :=
  ∀ Y : 𝔤, lieCartan b ℒ Y α = 0

/-- Horizontal elements `A_hor := {a | ∀ X, i X a = 0}`. -/
def isHor {K 𝔤 A : Type} [Field K] [AddCommGroup 𝔤] [Module K 𝔤]
    [AddCommGroup A] [Module K A]
    (i : 𝔤 →ₗ[K] A →ₗ[K] A) (a : A) : Prop :=
  ∀ X : 𝔤, i X a = 0

/-- Invariant elements `A^𝔤 := {a | ∀ X, ℒ X a = 0}`. -/
def isInv {K 𝔤 A : Type} [Field K] [AddCommGroup 𝔤] [Module K 𝔤]
    [AddCommGroup A] [Module K A]
    (ℒ : 𝔤 →ₗ[K] A →ₗ[K] A) (a : A) : Prop :=
  ∀ X : 𝔤, ℒ X a = 0

/-- Basic elements `A_bas := {a | ∀ X, i X a = 0 ∧ i X (d a) = 0}`. -/
def isBasic {K 𝔤 A : Type} [Field K] [AddCommGroup 𝔤] [Module K 𝔤]
    [AddCommGroup A] [Module K A]
    (d : A →ₗ[K] A) (i : 𝔤 →ₗ[K] A →ₗ[K] A) (a : A) : Prop :=
  ∀ X : 𝔤, i X a = 0 ∧ i X (d a) = 0

/-- Main theorem formalizing the Cartan-model equivariant differential and basic subalgebra
results of Chapter 2, Section 2.1 of arXiv:1803.03342, plus a non-vacuous sharpness witness. -/
theorem main :
    -- (1) Cartan complex differential identities and basic subalgebra
    (∀ (K : Type) [Field K] [CharZero K]
      (n : ℕ) (𝔤 : Type) [LieRing 𝔤] [LieAlgebra K 𝔤]
      (b : Module.Basis (Fin n) K 𝔤)
      (A : Type) [Ring A] [Algebra K A]
      (grade : ℤ → Submodule K A)
      (d : A →ₗ[K] A)
      (i ℒ : 𝔤 →ₗ[K] A →ₗ[K] A),
      (∀ a : A, d (d a) = 0) →
      (∀ X : 𝔤, ∀ a : A, i X (i X a) = 0) →
      (∀ X Y : 𝔤, ∀ a : A, ℒ X (ℒ Y a) - ℒ Y (ℒ X a) = ℒ ⁅X, Y⁆ a) →
      (∀ X Y : 𝔤, ∀ a : A, ℒ X (i Y a) - i Y (ℒ X a) = i ⁅X, Y⁆ a) →
      (∀ X : 𝔤, ∀ a : A, ℒ X a = d (i X a) + i X (d a)) →
      (∀ (k : ℤ), ∀ a ∈ grade k, d a ∈ grade (k + 1)) →
      (∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, i X a ∈ grade (k - 1)) →
      (∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, ℒ X a ∈ grade k) →
      (∀ (k : ℤ), ∀ a ∈ grade k, ∀ b' : A, d (a * b') = d a * b' + (-1 : K) ^ k • (a * d b')) →
      (∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, ∀ b' : A,
        i X (a * b') = i X a * b' + (-1 : K) ^ k • (a * i X b')) →
      (∀ X : 𝔤, ∀ a b' : A, ℒ X (a * b') = ℒ X a * b' + a * ℒ X b') →
      (1 : A) ∈ grade 0 →
      (∀ (k l : ℤ), ∀ a ∈ grade k, ∀ b' ∈ grade l, a * b' ∈ grade (k + l)) →
      -- (1a) Evaluation formula (eq:2.1)
      (∀ (α : MvPolynomial (Fin n) K ⊗[K] A) (X : 𝔤),
        evalAt b X (dCartan b d i α) = d (evalAt b X α) - i X (evalAt b X α)) ∧
      -- (1b) Magic square formulas (after eq:2.2)
      (∀ (α : MvPolynomial (Fin n) K ⊗[K] A) (X : 𝔤),
        evalAt b X (dCartan b d i (dCartan b d i α)) = -ℒ X (evalAt b X α)) ∧
      (∀ α : MvPolynomial (Fin n) K ⊗[K] A,
        dCartan b d i (dCartan b d i α) =
          -∑ j : Fin n,
            (LinearMap.rTensor A (LinearMap.mulLeft K (MvPolynomial.X j)))
              (lieCartan b ℒ (b j) α)) ∧
      -- (1c) d commutes with ℒ_X, and d_𝔤 commutes with lieCartan Y
      (∀ (X : 𝔤) (a : A), d (ℒ X a) = ℒ X (d a)) ∧
      (∀ (Y : 𝔤) (α : MvPolynomial (Fin n) K ⊗[K] A),
        lieCartan b ℒ Y (dCartan b d i α) = dCartan b d i (lieCartan b ℒ Y α)) ∧
      -- (1d) d_𝔤 preserves C_𝔤(A) and squares to 0 on C_𝔤(A)
      (∀ α : MvPolynomial (Fin n) K ⊗[K] A, isEquivInv b ℒ α →
        isEquivInv b ℒ (dCartan b d i α) ∧
        dCartan b d i (dCartan b d i α) = 0) ∧
      -- (1e) Basic subalgebra identities and cochain inclusion A_bas ↪ C_𝔤(A)
      (∀ a : A, isBasic d i a ↔ isHor i a ∧ isInv ℒ a) ∧
      (∀ a : A, isBasic d i a → isBasic d i (d a)) ∧
      ((∀ a : A, a ∈ iSup grade) →
        (∃ B : Subalgebra K A, ∀ a : A, a ∈ B ↔ isHor i a) ∧
        (∃ B : Subalgebra K A, ∀ a : A, a ∈ B ↔ isInv ℒ a) ∧
        (∃ B : Subalgebra K A, ∀ a : A, a ∈ B ↔ isBasic d i a)) ∧
      (∀ a : A, isBasic d i a →
        isEquivInv b ℒ ((1 : MvPolynomial (Fin n) K) ⊗ₜ[K] a) ∧
        dCartan b d i ((1 : MvPolynomial (Fin n) K) ⊗ₜ[K] a) =
          (1 : MvPolynomial (Fin n) K) ⊗ₜ[K] d a)) ∧
    -- (2) Non-vacuous witness on ℝ[x, ε]/(x², ε², xε) with d, i, ℒ ≠ 0 and sharpness
    (∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℝ 𝔤)
       (b : Module.Basis (Fin 1) ℝ 𝔤)
       (A : Type) (_ : Ring A) (_ : Algebra ℝ A)
       (grade : ℤ → Submodule ℝ A)
       (d : A →ₗ[ℝ] A)
       (i ℒ : 𝔤 →ₗ[ℝ] A →ₗ[ℝ] A),
       Nontrivial 𝔤 ∧
       (∀ a : A, d (d a) = 0) ∧
       (∀ X : 𝔤, ∀ a : A, i X (i X a) = 0) ∧
       (∀ X Y : 𝔤, ∀ a : A, ℒ X (ℒ Y a) - ℒ Y (ℒ X a) = ℒ ⁅X, Y⁆ a) ∧
       (∀ X Y : 𝔤, ∀ a : A, ℒ X (i Y a) - i Y (ℒ X a) = i ⁅X, Y⁆ a) ∧
       (∀ X : 𝔤, ∀ a : A, ℒ X a = d (i X a) + i X (d a)) ∧
       (∀ (k : ℤ), ∀ a ∈ grade k, d a ∈ grade (k + 1)) ∧
       (∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, i X a ∈ grade (k - 1)) ∧
       (∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, ℒ X a ∈ grade k) ∧
       (∀ (k : ℤ), ∀ a ∈ grade k, ∀ b' : A, d (a * b') = d a * b' + (-1 : ℝ) ^ k • (a * d b')) ∧
       (∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, ∀ b' : A,
         i X (a * b') = i X a * b' + (-1 : ℝ) ^ k • (a * i X b')) ∧
       (∀ X : 𝔤, ∀ a b' : A, ℒ X (a * b') = ℒ X a * b' + a * ℒ X b') ∧
       (1 : A) ∈ grade 0 ∧
       (∀ (k l : ℤ), ∀ a ∈ grade k, ∀ b' ∈ grade l, a * b' ∈ grade (k + l)) ∧
       (∀ a : A, a ∈ iSup grade) ∧
       d ≠ 0 ∧ i ≠ 0 ∧ ℒ ≠ 0 ∧
       (∃ a : A, isBasic d i a ∧ a ≠ 0 ∧
         dCartan b d i ((1 : MvPolynomial (Fin 1) ℝ) ⊗ₜ[ℝ] a) = 0 ∧
         ¬ ∃ β : MvPolynomial (Fin 1) ℝ ⊗[ℝ] A,
           isEquivInv b ℒ β ∧
           dCartan b d i β = (1 : MvPolynomial (Fin 1) ℝ) ⊗ₜ[ℝ] a) ∧
       (∃ α : MvPolynomial (Fin 1) ℝ ⊗[ℝ] A, dCartan b d i (dCartan b d i α) ≠ 0)) := by
  sorry

end OMA.S_arxiv_1803_03342
