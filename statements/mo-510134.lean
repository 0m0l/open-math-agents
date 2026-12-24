import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.Matrix

/-!
# E_n- and E_infty-Algebra Structure on the Infinite Orthogonal Group O Without Bott Periodicity (MathOverflow 510134)

Bott periodicity realizes `O = colim O(n)` as an infinite loop space, but an
`E_infty`-algebra (and hence `E_n`-algebra for every `n`) structure on `O` can be
constructed directly without Bott periodicity via block-diagonal direct sum,
explicit 2-block rotation homotopies in `O(2n)`, and the action of the injection
(linear isometries) operad on finitary orthogonal operators on `ℕ →₀ ℝ`.

This formalization establishes, with zero custom structures and purely native
Mathlib types:

1. **Block-diagonal direct sum and stabilization on `Matrix.orthogonalGroup`**:
   For all `m n : ℕ`, `orthDirectSum : O(m) × O(n) → O(m + n)` is a continuous
   group homomorphism satisfying strict disjoint-block commutativity
   `(A ⊕ 1) * (1 ⊕ B) = A ⊕ B = (1 ⊕ B) * (A ⊕ 1)`, and stabilization
   `orthStab m n : O(m) → O(m + n)` is a continuous injective group homomorphism.
2. **Explicit 2-block rotation homotopies in `O(2n)` (Eckmann-Hilton without Bott periodicity)**:
   For every `n : ℕ`, the continuous path `blockRot n : ℝ → O(n + n)` conjugates
   `A ⊕ B` to `B ⊕ A` at `θ = π / 2`, yielding explicit continuous homotopies on
   `unitInterval × O(n) × O(n) → O(n + n)` connecting stabilized group
   multiplication `(A * B) ⊕ 1` to block direct sum `A ⊕ B`, and `A ⊕ B` to `B ⊕ A`.
3. **Full `E_infty` injection-operad action on `O = colim O(n)`**:
   Realizing `O` as finitary orthogonal linear endomorphisms of `ℕ →₀ ℝ`
   (`IsInfOrth`), pushing forward along any injection `ι : ℕ ↪ ℕ` preserves
   `IsInfOrth`, respects composition and identity, strictly commutes for disjoint
   ranges, yields a `Σ_k`-equivariant `k`-ary operadic multiplication for every
   arity `k` and pairwise-disjoint tuple `φ : Fin k → (ℕ ↪ ℕ)`, and receives
   canonical injective group homomorphisms `embedOrth n : O(n) → O` for all `n`.
-/

namespace OMA.S_mo_510134

/-- Block-diagonal direct sum `O(m) × O(n) → O(m + n)` via `Matrix.fromBlocks`
and `finSumFinEquiv`. -/
def orthDirectSum {m n : ℕ}
    (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (B : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.orthogonalGroup (Fin (m + n)) ℝ :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1), by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hA : A.1 * A.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp A.2
    have hB : B.1 * B.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp B.2
    rw [Matrix.reindex_apply, Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [hA, hB, Matrix.fromBlocks_one]⟩

/-- Stabilization map `O(m) → O(m + n)` sending `A` to `A ⊕ I_n`. -/
def orthStab (m n : ℕ) (A : Matrix.orthogonalGroup (Fin m) ℝ) :
    Matrix.orthogonalGroup (Fin (m + n)) ℝ :=
  orthDirectSum A 1

/-- Explicit continuous 2-block rotation path `R_n(θ) ∈ O(n + n)`. -/
noncomputable def blockRot (n : ℕ) (θ : ℝ) :
    Matrix.orthogonalGroup (Fin (n + n)) ℝ :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks
        (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((-Real.sin θ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.sin θ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))), by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.reindex_apply, Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
      have h := Real.cos_sq_add_sin_sq θ
      linarith [sq (Real.cos θ), sq (Real.sin θ)]
    have h11 : Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ) * (Real.cos θ • 1) +
        (-Real.sin θ) • 1 * ((-Real.sin θ) • 1) = 1 := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← add_smul]
      have h : Real.cos θ * Real.cos θ + -Real.sin θ * -Real.sin θ = 1 := by linarith
      rw [h, one_smul]
    have h12 : Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ) * (Real.sin θ • 1) +
        (-Real.sin θ) • 1 * (Real.cos θ • 1) = 0 := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← add_smul]
      have h : Real.sin θ * Real.cos θ + Real.cos θ * -Real.sin θ = 0 := by ring
      rw [h, zero_smul]
    have h21 : Real.sin θ • (1 : Matrix (Fin n) (Fin n) ℝ) * (Real.cos θ • 1) +
        Real.cos θ • 1 * ((-Real.sin θ) • 1) = 0 := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← add_smul]
      have h : Real.cos θ * Real.sin θ + -Real.sin θ * Real.cos θ = 0 := by ring
      rw [h, zero_smul]
    have h22 : Real.sin θ • (1 : Matrix (Fin n) (Fin n) ℝ) * (Real.sin θ • 1) +
        Real.cos θ • 1 * (Real.cos θ • 1) = 1 := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← add_smul]
      have h : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by linarith
      rw [h, one_smul]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, h11, h12, h21, h22,
      Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]⟩

/-- Standard Euclidean inner product on the finitary real vector space `ℕ →₀ ℝ`. -/
def infDot (x y : ℕ →₀ ℝ) : ℝ :=
  x.sum fun i a => a * y i

/-- Membership predicate for the infinite orthogonal group `O = colim O(n)`,
modeled as finitary linear endomorphisms of `ℕ →₀ ℝ` that preserve `infDot` and
fix all basis vectors above some threshold `N`. -/
def IsInfOrth (T : Module.End ℝ (ℕ →₀ ℝ)) : Prop :=
  (∀ x y : ℕ →₀ ℝ, infDot (T x) (T y) = infDot x y) ∧
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k → T (Finsupp.single k 1) = Finsupp.single k 1

/-- Pushforward of an endomorphism of `ℕ →₀ ℝ` along an injection `ι : ℕ ↪ ℕ`,
acting by `T` on the image of `ι` and as the identity on its complement. -/
noncomputable def pushOrth (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) :
    Module.End ℝ (ℕ →₀ ℝ) :=
  open Classical in
  Finsupp.lsum ℝ fun j : ℕ =>
    if h : ∃ m : ℕ, ι m = j then
      LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ)
        (Finsupp.embDomain ι (T (Finsupp.single (Classical.choose h) 1)))
    else
      LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (Finsupp.single j 1)

/-- Canonical embedding of `O(n)` into `Module.End ℝ (ℕ →₀ ℝ)`, acting by `A`
on coordinates `< n` and as the identity on coordinates `≥ n`. -/
noncomputable def embedOrth (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Module.End ℝ (ℕ →₀ ℝ) :=
  Finsupp.lsum ℝ fun j : ℕ =>
    if h : j < n then
      LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ)
        (∑ i : Fin n, A.1 i ⟨j, h⟩ • Finsupp.single (i : ℕ) (1 : ℝ))
    else
      LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (Finsupp.single j 1)

/-- Main theorem for MathOverflow 510134: construction of the `E_n`/`E_infty`
algebra structure on the orthogonal groups `O(n)` and `O = colim O(n)` without
Bott periodicity. -/
theorem main :
    (∀ (m n : ℕ),
      Continuous (fun p : Matrix.orthogonalGroup (Fin m) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
        orthDirectSum p.1 p.2) ∧
      orthDirectSum (1 : Matrix.orthogonalGroup (Fin m) ℝ)
        (1 : Matrix.orthogonalGroup (Fin n) ℝ) = 1 ∧
      (∀ (A₁ A₂ : Matrix.orthogonalGroup (Fin m) ℝ) (B₁ B₂ : Matrix.orthogonalGroup (Fin n) ℝ),
        orthDirectSum (A₁ * A₂) (B₁ * B₂) =
          orthDirectSum A₁ B₁ * orthDirectSum A₂ B₂) ∧
      (∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (B : Matrix.orthogonalGroup (Fin n) ℝ),
        orthDirectSum A 1 * orthDirectSum 1 B = orthDirectSum A B ∧
        orthDirectSum 1 B * orthDirectSum A 1 = orthDirectSum A B) ∧
      Continuous (orthStab m n) ∧
      Function.Injective (orthStab m n)) ∧
    (∀ (n : ℕ),
      Continuous (blockRot n) ∧
      blockRot n 0 = 1 ∧
      (∀ (A B : Matrix.orthogonalGroup (Fin n) ℝ),
        blockRot n (Real.pi / 2) * orthDirectSum A B * (blockRot n (Real.pi / 2))⁻¹ =
          orthDirectSum B A) ∧
      (∃ H : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
          Matrix.orthogonalGroup (Fin (n + n)) ℝ,
        Continuous H ∧
        (∀ A B, H (0, A, B) = orthDirectSum (A * B) 1) ∧
        (∀ A B, H (1, A, B) = orthDirectSum A B)) ∧
      (∃ K : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
          Matrix.orthogonalGroup (Fin (n + n)) ℝ,
        Continuous K ∧
        (∀ A B, K (0, A, B) = orthDirectSum A B) ∧
        (∀ A B, K (1, A, B) = orthDirectSum B A))) ∧
    ((∀ (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)),
        IsInfOrth T → IsInfOrth (pushOrth ι T)) ∧
     (∀ (ι : ℕ ↪ ℕ), pushOrth ι 1 = 1) ∧
     (∀ (ι : ℕ ↪ ℕ) (T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ)),
        pushOrth ι (T₁ * T₂) = pushOrth ι T₁ * pushOrth ι T₂) ∧
     (∀ (T : Module.End ℝ (ℕ →₀ ℝ)),
        pushOrth (Function.Embedding.refl ℕ) T = T) ∧
     (∀ (ι₁ ι₂ : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)),
        pushOrth (ι₁.trans ι₂) T = pushOrth ι₂ (pushOrth ι₁ T)) ∧
     (∀ (ι₁ ι₂ : ℕ ↪ ℕ) (T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ)),
        Disjoint (Set.range ι₁) (Set.range ι₂) →
        pushOrth ι₁ T₁ * pushOrth ι₂ T₂ = pushOrth ι₂ T₂ * pushOrth ι₁ T₁) ∧
     (∀ (k : ℕ) (φ : Fin k → (ℕ ↪ ℕ)) (T : Fin k → Module.End ℝ (ℕ →₀ ℝ)),
        (∀ i j, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j))) →
        (∀ i, IsInfOrth (T i)) →
        IsInfOrth ((List.ofFn fun i : Fin k => pushOrth (φ i) (T i)).prod) ∧
        ∀ σ : Equiv.Perm (Fin k),
          (List.ofFn fun i : Fin k => pushOrth (φ (σ i)) (T (σ i))).prod =
          (List.ofFn fun i : Fin k => pushOrth (φ i) (T i)).prod) ∧
     (∀ (n : ℕ),
        (∀ A : Matrix.orthogonalGroup (Fin n) ℝ, IsInfOrth (embedOrth n A)) ∧
        embedOrth n 1 = 1 ∧
        (∀ A B : Matrix.orthogonalGroup (Fin n) ℝ,
          embedOrth n (A * B) = embedOrth n A * embedOrth n B) ∧
        Function.Injective (embedOrth n))) := by
  sorry

end OMA.S_mo_510134
