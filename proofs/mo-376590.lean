import OMAStatements.S_mo_376590
/- References:
J. Bourgain and S. J. Szarek, The Banach–Mazur distance to the cube and the Dvoretzky–Rogers factorization, Remark 8 (1988), https://doi.org/10.1007/BF02787120
R. Gartsman and N. Linial, On the Löwner–John Ellipsoids of the Metric Polytope, outer contact characterization (2024), https://arxiv.org/abs/2305.02113
D. A. Spielman and N. Srivastava, An elementary proof of the restricted invertibility theorem (2012), https://arxiv.org/abs/0911.1114
Google DeepMind, formal-papers, RestrictedInvertibility.lean (2026), Apache 2.0, https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Matrix/RestrictedInvertibility.lean
Google DeepMind, formal-papers, LoewnerEllipsoidExt.lean (2026), Apache 2.0, https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/LoewnerEllipsoidExt.lean
TauCeti contributors, Caratheodory.lean and Determinant.lean (2026), https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/


section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Gram matrices and spectral barrier potential -/

section GramMatrix

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The Gram matrix `G(w)` of a family of inner-product vectors `w : ι → H`, with entries
`G(w) p q = ⟪w p, w q⟫_𝕜`. -/
noncomputable def gramMatrix (w : ι → H) : Matrix ι ι 𝕜 :=
  Matrix.of fun p q ↦ ⟪w p, w q⟫_𝕜

/-- Entrywise evaluation of `Matrix.gramMatrix`. -/
@[simp]
theorem gramMatrix_apply (w : ι → H) (p q : ι) :
    (gramMatrix w : Matrix ι ι 𝕜) p q = ⟪w p, w q⟫_𝕜 := rfl

/-- Every Gram matrix `Matrix.gramMatrix w` is Hermitian. -/
theorem isHermitian_gramMatrix (w : ι → H) : (gramMatrix (𝕜 := 𝕜) w).IsHermitian := by
  ext p q
  simp [Matrix.conjTranspose_apply, RCLike.star_def, inner_conj_symm]

/-- Quadratic form of the Gram matrix: `star a ⬝ᵥ (gramMatrix w *ᵥ a) = ‖∑ p, a p • w p‖ ^ 2`. -/
theorem star_dotProduct_gramMatrix_mulVec [Fintype ι] (w : ι → H) (a : ι → 𝕜) :
    star a ⬝ᵥ (gramMatrix (𝕜 := 𝕜) w *ᵥ a) = ((‖∑ p : ι, a p • w p‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply]
  calc ∑ p : ι, star (a p) * ∑ q : ι, ⟪w p, w q⟫_𝕜 * a q
      = ∑ p : ι, ∑ q : ι, star (a p) * (a q * ⟪w p, w q⟫_𝕜) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p : ι, ∑ q : ι, ⟪a p • w p, a q • w q⟫_𝕜 :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          rw [inner_smul_left, inner_smul_right, RCLike.star_def]
    _ = ⟪∑ p : ι, a p • w p, ∑ q : ι, a q • w q⟫_𝕜 := by simp_rw [sum_inner, inner_sum]
    _ = ((‖∑ p : ι, a p • w p‖ ^ 2 : ℝ) : 𝕜) := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

/-- Quadratic form of the shifted Gram matrix `gramMatrix w - b • 1`. -/
theorem star_dotProduct_gramMatrix_sub_smul_mulVec [Fintype ι] [DecidableEq ι]
    (w : ι → H) (b : ℝ) (a : ι → 𝕜) :
    star a ⬝ᵥ ((gramMatrix (𝕜 := 𝕜) w - (b : 𝕜) • (1 : Matrix ι ι 𝕜)) *ᵥ a) =
      ((‖∑ p : ι, a p • w p‖ ^ 2 - b * ∑ p : ι, ‖a p‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    star_dotProduct_gramMatrix_mulVec]
  have hnorm : star a ⬝ᵥ a = ((∑ p : ι, ‖a p‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]; norm_cast
  rw [hnorm, smul_eq_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub]

/-- Positive definiteness of `gramMatrix w - b • 1` is equivalent to the strict quadratic lower
bound `b * ∑ p, ‖a p‖ ^ 2 < ‖∑ p, a p • w p‖ ^ 2` for all nonzero `a`. -/
theorem posDef_gramMatrix_sub_smul_iff [Fintype ι] [DecidableEq ι] (w : ι → H) (b : ℝ) :
    (gramMatrix (𝕜 := 𝕜) w - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef ↔
      ∀ a : ι → 𝕜, a ≠ 0 → b * ∑ p : ι, ‖a p‖ ^ 2 < ‖∑ p : ι, a p • w p‖ ^ 2 := by
  have hsb : IsSelfAdjoint (b : 𝕜) := by rw [isSelfAdjoint_iff, RCLike.star_def, RCLike.conj_ofReal]
  have hH : (gramMatrix (𝕜 := 𝕜) w - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    (isHermitian_gramMatrix w).sub (hsb.smul Matrix.isHermitian_one)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ a ha ↦ ?_, fun h ↦ ⟨hH, fun a ha ↦ ?_⟩⟩
  · have hlt := hpos ha
    rw [star_dotProduct_gramMatrix_sub_smul_mulVec, RCLike.ofReal_pos] at hlt; linarith
  · rw [star_dotProduct_gramMatrix_sub_smul_mulVec, RCLike.ofReal_pos]; exact sub_pos.mpr (h a ha)

/-- A positive definite shifted Gram matrix yields the weak Riesz lower bound for every vector
`a : ι → 𝕜`. -/
theorem le_norm_sq_sum_of_posDef_gramMatrix_sub [Fintype ι] [DecidableEq ι]
    {w : ι → H} {b : ℝ} (hPD : (gramMatrix (𝕜 := 𝕜) w - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef)
    (a : ι → 𝕜) :
    b * ∑ p : ι, ‖a p‖ ^ 2 ≤ ‖∑ p : ι, a p • w p‖ ^ 2 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact ((posDef_gramMatrix_sub_smul_iff w b).mp hPD a ha).le

end GramMatrix

section SpectralBarrier

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Spectral barrier potential `∑ r, (λ_r - b)⁻¹` of a Hermitian matrix `M` at barrier `b : ℝ`. -/
noncomputable def spectralBarrierPotential {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (b : ℝ) : ℝ :=
  ∑ r : ι, (hM.eigenvalues r - b)⁻¹

/-- Definitional formula for `Matrix.spectralBarrierPotential`. -/
theorem spectralBarrierPotential_def {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (b : ℝ) :
    spectralBarrierPotential hM b = ∑ r : ι, (hM.eigenvalues r - b)⁻¹ := rfl

private lemma sub_smul_one_eq_conj_diagonal {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (b : ℝ) :
    M - (b : 𝕜) • (1 : Matrix ι ι 𝕜) =
      (hM.eigenvectorUnitary : Matrix ι ι 𝕜) *
        diagonal (fun r ↦ ((hM.eigenvalues r - b : ℝ) : 𝕜)) *
        star (hM.eigenvectorUnitary : Matrix ι ι 𝕜) := by
  let U : Matrix ι ι 𝕜 := hM.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hM.spectral_theorem
  have hdiag : (diagonal (RCLike.ofReal ∘ hM.eigenvalues) : Matrix ι ι 𝕜) - (b : 𝕜) • 1 =
      diagonal (fun r ↦ ((hM.eigenvalues r - b : ℝ) : 𝕜)) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Function.comp_apply, RCLike.ofReal_sub]
    · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hpq, Matrix.smul_apply,
        Matrix.one_apply_ne hpq, smul_eq_mul, mul_zero, sub_self]
  conv_lhs => rw [hspec]
  calc
    U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U - (b : 𝕜) • (1 : Matrix ι ι 𝕜)
      = U * (diagonal (RCLike.ofReal ∘ hM.eigenvalues) - (b : 𝕜) • 1) * star U := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            Matrix.mul_assoc, hUU]
    _ = U * diagonal (fun r ↦ ((hM.eigenvalues r - b : ℝ) : 𝕜)) * star U := by rw [hdiag]

/-- For a Hermitian matrix `M`, `M - b • 1` is positive definite if and only if every eigenvalue of
`M` strictly exceeds `b`. -/
theorem posDef_sub_smul_one_iff_lt_eigenvalues {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (b : ℝ) :
    (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef ↔ ∀ r : ι, b < hM.eigenvalues r := by
  rw [sub_smul_one_eq_conj_diagonal hM b]
  have hU : IsUnit (hM.eigenvectorUnitary : Matrix ι ι 𝕜) := Unitary.isUnit_coe
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hU, Matrix.posDef_diagonal_iff]
  simp only [RCLike.ofReal_pos, sub_pos]

/-- Any right inverse `N` of `M - b • 1` (when `M - b • 1` is positive definite) has trace real
part equal to `spectralBarrierPotential hM b`. -/
theorem re_trace_eq_spectralBarrierPotential_of_mul_eq_one {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
    {b : ℝ} (hPD : (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef) {N : Matrix ι ι 𝕜}
    (hN : (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)) * N = 1) :
    RCLike.re N.trace = spectralBarrierPotential hM b := by
  let U : Matrix ι ι 𝕜 := hM.eigenvectorUnitary
  let D : Matrix ι ι 𝕜 := diagonal (fun r ↦ ((hM.eigenvalues r - b : ℝ) : 𝕜))
  let Dinv : Matrix ι ι 𝕜 := diagonal (fun r ↦ (((hM.eigenvalues r - b)⁻¹ : ℝ) : 𝕜))
  let Minv : Matrix ι ι 𝕜 := U * Dinv * star U
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hU'U : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hlam : ∀ r : ι, hM.eigenvalues r - b ≠ 0 := fun r ↦
    (sub_pos.mpr ((posDef_sub_smul_one_iff_lt_eigenvalues hM b).mp hPD r)).ne'
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext p q
    by_cases hpq : p = q
    · subst hpq; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← RCLike.ofReal_mul]
      rw [inv_mul_cancel₀ (hlam p), RCLike.ofReal_one]
    · simp [hpq]
  have hMinvM : Minv * (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)) = 1 := by
    rw [sub_smul_one_eq_conj_diagonal hM b]
    calc (U * Dinv * star U) * (U * D * star U)
        = U * Dinv * (star U * U) * (D * star U) := by simp only [Matrix.mul_assoc]
      _ = U * (Dinv * D) * star U := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.mul_one, hUU]
  have hNeq : N = Minv := by
    calc N = 1 * N := (Matrix.one_mul N).symm
      _ = (Minv * (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜))) * N := by rw [hMinvM]
      _ = Minv * ((M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)) * N) := Matrix.mul_assoc _ _ _
      _ = Minv := by rw [hN, Matrix.mul_one]
  have htr : Minv.trace = Dinv.trace := by
    change (U * Dinv * star U).trace = Dinv.trace
    rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]
  rw [hNeq, htr, Matrix.trace_diagonal, map_sum]
  simp only [RCLike.ofReal_re, spectralBarrierPotential_def]

end SpectralBarrier

/-! ### 2. Block-unitary lift and arrowhead Schur complements -/

section BlockUnitLift

variable {𝕜 : Type*} [Semiring 𝕜] {t : ℕ}

/-- Lifts a `t × t` matrix `U` to a `(t + 1) × (t + 1)` block matrix with `U` in the top-left
`Fin t × Fin t` block and `1` at `(Fin.last t, Fin.last t)`. -/
noncomputable def blockUnitLift (U : Matrix (Fin t) (Fin t) 𝕜) : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (1 : 𝕜) (fun _ ↦ 0) j)
    (fun p ↦ Fin.lastCases 0 (fun q ↦ U p q) j) i

/-- Top-left block entry of `Matrix.blockUnitLift`. -/
@[simp]
theorem blockUnitLift_castSucc_castSucc (U : Matrix (Fin t) (Fin t) 𝕜) (p q : Fin t) :
    blockUnitLift U p.castSucc q.castSucc = U p q := by simp [blockUnitLift]

/-- Top-right column entry of `Matrix.blockUnitLift`. -/
@[simp]
theorem blockUnitLift_castSucc_last (U : Matrix (Fin t) (Fin t) 𝕜) (p : Fin t) :
    blockUnitLift U p.castSucc (Fin.last t) = 0 := by simp [blockUnitLift]

/-- Bottom-left row entry of `Matrix.blockUnitLift`. -/
@[simp]
theorem blockUnitLift_last_castSucc (U : Matrix (Fin t) (Fin t) 𝕜) (q : Fin t) :
    blockUnitLift U (Fin.last t) q.castSucc = 0 := by simp [blockUnitLift]

/-- Bottom-right entry of `Matrix.blockUnitLift`. -/
@[simp]
theorem blockUnitLift_last_last (U : Matrix (Fin t) (Fin t) 𝕜) :
    blockUnitLift U (Fin.last t) (Fin.last t) = 1 := by simp [blockUnitLift]

/-- Lifting the identity matrix gives the `(t + 1) × (t + 1)` identity matrix. -/
@[simp]
theorem blockUnitLift_one : blockUnitLift (1 : Matrix (Fin t) (Fin t) 𝕜) = 1 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

/-- `Matrix.blockUnitLift` preserves matrix multiplication. -/
@[simp]
theorem blockUnitLift_mul (U V : Matrix (Fin t) (Fin t) 𝕜) :
    blockUnitLift U * blockUnitLift V = blockUnitLift (U * V) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [Matrix.mul_apply]

/-- `Matrix.blockUnitLift` commutes with `star` when `𝕜` is a `StarRing`. -/
@[simp]
theorem star_blockUnitLift {R : Type*} [Ring R] [StarRing R] (U : Matrix (Fin t) (Fin t) R) :
    star (blockUnitLift U) = blockUnitLift (star U) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [Matrix.star_apply]

/-- The block-unitary lift of a unitary matrix is unitary (and in particular a unit). -/
theorem isUnit_blockUnitLift {R : Type*} [CommRing R] [StarRing R]
    (U : Matrix.unitaryGroup (Fin t) R) :
    IsUnit (blockUnitLift (U : Matrix (Fin t) (Fin t) R)) := by
  have h1 : blockUnitLift (U : Matrix (Fin t) (Fin t) R) *
      blockUnitLift (star (U : Matrix (Fin t) (Fin t) R)) = 1 := by
    rw [blockUnitLift_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, blockUnitLift_one]
  have h2 : blockUnitLift (star (U : Matrix (Fin t) (Fin t) R)) *
      blockUnitLift (U : Matrix (Fin t) (Fin t) R) = 1 := by
    rw [blockUnitLift_mul, Unitary.coe_star_mul_self, blockUnitLift_one]
  exact ⟨⟨blockUnitLift (U : Matrix (Fin t) (Fin t) R),
    blockUnitLift (star (U : Matrix (Fin t) (Fin t) R)), h1, h2⟩, rfl⟩

end BlockUnitLift

section Arrowhead

variable {𝕜 : Type*} [RCLike 𝕜] {t : ℕ}

/-- The `(t + 1) × (t + 1)` Hermitian arrowhead matrix with diagonal `μ` on `Fin t`, last column
`y`, last row `star y`, and bottom-right entry `s₀`. -/
noncomputable def arrowhead (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 :=
  Matrix.of fun i j ↦ Fin.lastCases
    (Fin.lastCases (s₀ : 𝕜) (fun q ↦ star (y q)) j)
    (fun p ↦ Fin.lastCases (y p) (fun q ↦ if p = q then (μ p : 𝕜) else 0) j) i

/-- Top-left block entry of `Matrix.arrowhead`. -/
@[simp]
theorem arrowhead_castSucc_castSucc (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (p q : Fin t) :
    arrowhead μ y s₀ p.castSucc q.castSucc = if p = q then (μ p : 𝕜) else 0 := by simp [arrowhead]

/-- Last-column entry of `Matrix.arrowhead`. -/
@[simp]
theorem arrowhead_castSucc_last (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (p : Fin t) :
    arrowhead μ y s₀ p.castSucc (Fin.last t) = y p := by simp [arrowhead]

/-- Last-row entry of `Matrix.arrowhead`. -/
@[simp]
theorem arrowhead_last_castSucc (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (q : Fin t) :
    arrowhead μ y s₀ (Fin.last t) q.castSucc = star (y q) := by simp [arrowhead]

/-- Bottom-right entry of `Matrix.arrowhead`. -/
@[simp]
theorem arrowhead_last_last (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    arrowhead μ y s₀ (Fin.last t) (Fin.last t) = (s₀ : 𝕜) := by simp [arrowhead]

/-- Scalar Schur complement `s₀ - ∑ r, ‖y r‖ ^ 2 / μ r` of an arrowhead matrix. -/
noncomputable def arrowheadSchur (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) : ℝ :=
  s₀ - ∑ r : Fin t, ‖y r‖ ^ 2 / μ r

/-- Definitional formula for `Matrix.arrowheadSchur`. -/
theorem arrowheadSchur_def (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    arrowheadSchur μ y s₀ = s₀ - ∑ r : Fin t, ‖y r‖ ^ 2 / μ r := rfl

/-- Every `Matrix.arrowhead` matrix is Hermitian. -/
theorem isHermitian_arrowhead (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    (arrowhead μ y s₀).IsHermitian := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [Matrix.conjTranspose_apply, RCLike.star_def]
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · rename_i p q
    by_cases h : p = q
    · subst h; simp [Matrix.conjTranspose_apply, RCLike.star_def]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

private lemma star_add_mul_sq_term (μ : ℝ) (z y ξ : 𝕜) (hμ : μ ≠ 0) :
    (μ : 𝕜) * (‖z + (y / (μ : 𝕜)) * ξ‖ : 𝕜) ^ 2 =
      (μ : 𝕜) * (star z * z) + star z * y * ξ + star ξ * star y * z +
        ((‖y‖ : 𝕜) ^ 2 / (μ : 𝕜)) * (star ξ * ξ) := by
  have hμK : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hμ
  have hstar_μ : star (μ : 𝕜) = (μ : 𝕜) := by rw [RCLike.star_def, RCLike.conj_ofReal]
  have hnorm : (‖z + (y / (μ : 𝕜)) * ξ‖ : 𝕜) ^ 2 =
      star (z + (y / (μ : 𝕜)) * ξ) * (z + (y / (μ : 𝕜)) * ξ) := by
    rw [RCLike.star_def, RCLike.conj_mul]
  have hy : (‖y‖ : 𝕜) ^ 2 = star y * y := by rw [RCLike.star_def, RCLike.conj_mul]
  rw [hnorm, star_add, star_mul, star_div₀, hstar_μ, hy]
  field_simp [hμK]; ring

/-- Completing-the-square identity for the quadratic form of `Matrix.arrowhead` when
`∀ r, μ r ≠ 0`. -/
theorem star_dotProduct_arrowhead_mulVec (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ)
    (hμ : ∀ r : Fin t, μ r ≠ 0) (z : Fin (t + 1) → 𝕜) :
    star z ⬝ᵥ (arrowhead μ y s₀ *ᵥ z) =
      ((∑ r : Fin t, μ r * ‖z r.castSucc + (y r / (μ r : 𝕜)) * z (Fin.last t)‖ ^ 2 +
        arrowheadSchur μ y s₀ * ‖z (Fin.last t)‖ ^ 2 : ℝ) : 𝕜) := by
  have hquad : star z ⬝ᵥ (arrowhead μ y s₀ *ᵥ z) =
      (∑ r : Fin t, ((μ r : 𝕜) * (star (z r.castSucc) * z r.castSucc) +
        star (z r.castSucc) * y r * z (Fin.last t) +
        star (z (Fin.last t)) * star (y r) * z r.castSucc)) +
        (s₀ : 𝕜) * (star (z (Fin.last t)) * z (Fin.last t)) := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_castSucc,
      arrowhead_castSucc_castSucc, arrowhead_castSucc_last, arrowhead_last_castSucc,
      arrowhead_last_last, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hsplit : ∀ r : Fin t,
        star (z r.castSucc) * ((μ r : 𝕜) * z r.castSucc + y r * z (Fin.last t)) =
          (μ r : 𝕜) * (star (z r.castSucc) * z r.castSucc) +
            star (z r.castSucc) * y r * z (Fin.last t) := fun r ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hlast : star (z (Fin.last t)) * (∑ x : Fin t, star (y x) * z x.castSucc +
        (s₀ : 𝕜) * z (Fin.last t)) =
        (∑ x : Fin t, star (z (Fin.last t)) * star (y x) * z x.castSucc) +
          (s₀ : 𝕜) * (star (z (Fin.last t)) * z (Fin.last t)) := by
      rw [mul_add, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun x _ ↦ by ring
      · ring
    rw [hlast]; ring
  have hsum :
      ∑ r : Fin t, (μ r : 𝕜) * (‖z r.castSucc + (y r / (μ r : 𝕜)) * z (Fin.last t)‖ : 𝕜) ^ 2 =
        (∑ r : Fin t, ((μ r : 𝕜) * (star (z r.castSucc) * z r.castSucc) +
          star (z r.castSucc) * y r * z (Fin.last t) +
          star (z (Fin.last t)) * star (y r) * z r.castSucc)) +
        (∑ r : Fin t, (‖y r‖ : 𝕜) ^ 2 / (μ r : 𝕜)) * (star (z (Fin.last t)) * z (Fin.last t)) := by
    simp_rw [star_add_mul_sq_term _ _ _ _ (hμ _), Finset.sum_add_distrib, ← Finset.sum_mul]
  have hξ : (‖z (Fin.last t)‖ : 𝕜) ^ 2 = star (z (Fin.last t)) * z (Fin.last t) := by
    rw [RCLike.star_def, RCLike.conj_mul]
  rw [hquad]
  push_cast [arrowheadSchur_def]
  rw [hsum, hξ]
  ring

/-- `Matrix.arrowhead μ y s₀` is positive definite whenever `∀ r, 0 < μ r` and
`0 < arrowheadSchur μ y s₀`. -/
theorem posDef_arrowhead_of_pos (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ)
    (hμ : ∀ r : Fin t, 0 < μ r) (hs : 0 < arrowheadSchur μ y s₀) :
    (arrowhead μ y s₀).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_arrowhead μ y s₀) fun z hz ↦ ?_
  rw [star_dotProduct_arrowhead_mulVec μ y s₀ (fun r ↦ (hμ r).ne') z, RCLike.ofReal_pos]
  by_contra hle; push Not at hle
  have hsum_nn : 0 ≤ ∑ r : Fin t, μ r * ‖z r.castSucc + (y r / (μ r : 𝕜)) * z (Fin.last t)‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hμ r).le (sq_nonneg _)
  have htail_nn : 0 ≤ arrowheadSchur μ y s₀ * ‖z (Fin.last t)‖ ^ 2 := mul_nonneg hs.le (sq_nonneg _)
  have hsum_zero :
      ∑ r : Fin t, μ r * ‖z r.castSucc + (y r / (μ r : 𝕜)) * z (Fin.last t)‖ ^ 2 = 0 := by linarith
  have htail_zero : arrowheadSchur μ y s₀ * ‖z (Fin.last t)‖ ^ 2 = 0 := by linarith
  have hlast_zero : z (Fin.last t) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp htail_zero).resolve_left hs.ne'))
  have hterm_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hμ r).le (sq_nonneg _)).mp hsum_zero
  apply hz; ext i
  cases i using Fin.lastCases with
  | last => exact hlast_zero
  | cast r =>
    have hr := (mul_eq_zero.mp (hterm_zero r (Finset.mem_univ r))).resolve_left (hμ r).ne'
    exact norm_eq_zero.mp (by simpa [hlast_zero] using sq_eq_zero_iff.mp hr)

/-- Explicit block-Schur inverse of `Matrix.arrowhead μ y s₀`. -/
noncomputable def arrowheadInv (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 :=
  let s : ℝ := arrowheadSchur μ y s₀
  Matrix.of fun i j ↦ Fin.lastCases
    (Fin.lastCases ((s⁻¹ : ℝ) : 𝕜) (fun q ↦ -((s⁻¹ : ℝ) : 𝕜) * star (y q / (μ q : 𝕜))) j)
    (fun p ↦ Fin.lastCases (-((s⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)))
      (fun q ↦ (if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) +
        ((s⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)) * star (y q / (μ q : 𝕜))) j) i

/-- Top-left block entry of `Matrix.arrowheadInv`. -/
@[simp]
theorem arrowheadInv_castSucc_castSucc (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (p q : Fin t) :
    arrowheadInv μ y s₀ p.castSucc q.castSucc =
      (if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) +
        (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)) * star (y q / (μ q : 𝕜)) := by
  simp [arrowheadInv]

/-- Last-column entry of `Matrix.arrowheadInv`. -/
@[simp]
theorem arrowheadInv_castSucc_last (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (p : Fin t) :
    arrowheadInv μ y s₀ p.castSucc (Fin.last t) =
      -(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)) := by simp [arrowheadInv]

/-- Last-row entry of `Matrix.arrowheadInv`. -/
@[simp]
theorem arrowheadInv_last_castSucc (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (q : Fin t) :
    arrowheadInv μ y s₀ (Fin.last t) q.castSucc =
      -(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * star (y q / (μ q : 𝕜)) := by simp [arrowheadInv]

/-- Bottom-right entry of `Matrix.arrowheadInv`. -/
@[simp]
theorem arrowheadInv_last_last (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    arrowheadInv μ y s₀ (Fin.last t) (Fin.last t) = (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) := by
  simp [arrowheadInv]

/-- `Matrix.arrowheadInv` is a right inverse of `Matrix.arrowhead` when `∀ r, μ r ≠ 0` and
`arrowheadSchur μ y s₀ ≠ 0`. -/
theorem arrowhead_mul_arrowheadInv (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ)
    (hμ : ∀ r : Fin t, μ r ≠ 0) (hs : arrowheadSchur μ y s₀ ≠ 0) :
    arrowhead μ y s₀ * arrowheadInv μ y s₀ = 1 := by
  have hμK : ∀ r : Fin t, (μ r : 𝕜) ≠ 0 := fun r ↦ RCLike.ofReal_ne_zero.mpr (hμ r)
  have hsK : (arrowheadSchur μ y s₀ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hs
  have hschur : (s₀ : 𝕜) - ∑ r : Fin t, star (y r) * (y r / (μ r : 𝕜)) =
      (arrowheadSchur μ y s₀ : 𝕜) := by
    rw [arrowheadSchur_def, RCLike.ofReal_sub, RCLike.ofReal_sum]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.ofReal_div, RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.star_def]; ring
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp only [arrowhead_last_castSucc, arrowheadInv_castSucc_last, arrowhead_last_last,
      arrowheadInv_last_last, Matrix.one_apply_eq]
    have hsum :
        ∑ r : Fin t, star (y r) * (-(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y r / (μ r : 𝕜))) =
          -((((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
            ∑ r : Fin t, star (y r) * (y r / (μ r : 𝕜))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hcomb :
        -((((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * ∑ r : Fin t, star (y r) * (y r / (μ r : 𝕜))) +
            (s₀ : 𝕜) * (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) =
          (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
            ((s₀ : 𝕜) - ∑ r : Fin t, star (y r) * (y r / (μ r : 𝕜))) := by ring
    rw [hsum, hcomb, hschur, RCLike.ofReal_inv, inv_mul_cancel₀ hsK]
  · rename_i q
    simp only [arrowhead_last_castSucc, arrowheadInv_castSucc_castSucc, arrowhead_last_last,
      arrowheadInv_last_castSucc, Matrix.one_apply_ne (Fin.castSucc_ne_last q).symm]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have h1 : star (y q) * (((μ q)⁻¹ : ℝ) : 𝕜) = star (y q / (μ q : 𝕜)) := by
      rw [star_div₀, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_inv, div_eq_mul_inv]
    have h2 :
        ∑ x : Fin t, star (y x) *
            ((((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y x / (μ x : 𝕜)) * star (y q / (μ q : 𝕜))) =
          (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (∑ x : Fin t, star (y x) * (y x / (μ x : 𝕜))) *
            star (y q / (μ q : 𝕜)) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hfac :
        star (y q / (μ q : 𝕜)) + (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
            (∑ x : Fin t, star (y x) * (y x / (μ x : 𝕜))) * star (y q / (μ q : 𝕜)) +
          (s₀ : 𝕜) * (-(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * star (y q / (μ q : 𝕜))) =
          (1 - (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
            ((s₀ : 𝕜) - ∑ x : Fin t, star (y x) * (y x / (μ x : 𝕜)))) *
            star (y q / (μ q : 𝕜)) := by ring
    rw [h1, h2, hfac, hschur, RCLike.ofReal_inv, inv_mul_cancel₀ hsK, sub_self, zero_mul]
  · rename_i p
    simp only [arrowhead_castSucc_castSucc, arrowheadInv_castSucc_last, arrowhead_castSucc_last,
      arrowheadInv_last_last, Matrix.one_apply_ne (Fin.castSucc_ne_last p), ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hp : (μ p : 𝕜) * (y p / (μ p : 𝕜)) = y p := mul_div_cancel₀ (y p) (hμK p)
    calc (μ p : 𝕜) * (-(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜))) +
          y p * (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜)
        = -(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * ((μ p : 𝕜) * (y p / (μ p : 𝕜))) +
            y p * (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) := by ring
      _ = 0 := by rw [hp]; ring
  · rename_i p q
    simp only [arrowhead_castSucc_castSucc, arrowheadInv_castSucc_castSucc, arrowhead_castSucc_last,
      arrowheadInv_last_castSucc, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hp : (μ p : 𝕜) * (y p / (μ p : 𝕜)) = y p := mul_div_cancel₀ (y p) (hμK p)
    have hdiag : (μ p : 𝕜) * (if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) =
        (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜) p.castSucc q.castSucc := by
      by_cases hpq : p = q
      · subst hpq; simp [mul_inv_cancel₀ (hμK p)]
      · simp [hpq]
    calc (μ p : 𝕜) * ((if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) +
          (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)) * star (y q / (μ q : 𝕜))) +
          y p * (-(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * star (y q / (μ q : 𝕜)))
        = (μ p : 𝕜) * (if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) +
            (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * ((μ p : 𝕜) * (y p / (μ p : 𝕜)) - y p) *
              star (y q / (μ q : 𝕜)) := by ring
      _ = (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜) p.castSucc q.castSucc := by
          rw [hp, sub_self, mul_zero, zero_mul, add_zero, hdiag]

/-- Trace real part of `Matrix.arrowheadInv`. -/
theorem re_trace_arrowheadInv (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    RCLike.re (arrowheadInv μ y s₀).trace =
      (∑ r : Fin t, (μ r)⁻¹) +
        (1 + ∑ r : Fin t, ‖y r‖ ^ 2 / μ r ^ 2) / arrowheadSchur μ y s₀ := by
  rw [Matrix.trace, Fin.sum_univ_castSucc, map_add, map_sum]
  simp only [Matrix.diag_apply, arrowheadInv_castSucc_castSucc, ↓reduceIte, arrowheadInv_last_last,
    RCLike.ofReal_re]
  have hterm : ∀ r : Fin t,
      RCLike.re ((((μ r)⁻¹ : ℝ) : 𝕜) + (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
        (y r / (μ r : 𝕜)) * star (y r / (μ r : 𝕜))) =
        (μ r)⁻¹ + (arrowheadSchur μ y s₀)⁻¹ * (‖y r‖ ^ 2 / μ r ^ 2) := fun r ↦ by
    have hnorm : (y r / (μ r : 𝕜)) * star (y r / (μ r : 𝕜)) =
        ((‖y r‖ ^ 2 / μ r ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, norm_div, RCLike.norm_ofReal,
        div_pow, sq_abs, RCLike.ofReal_div, RCLike.ofReal_pow]
    rw [map_add, RCLike.ofReal_re, mul_assoc, hnorm, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end Arrowhead

section GramArrowheadBridge

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma star_blockUnitLift_mul_mul_blockUnitLift {t : ℕ}
    (U : Matrix (Fin t) (Fin t) 𝕜) (M : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜) :
    let M₀₀ : Matrix (Fin t) (Fin t) 𝕜 := M.submatrix Fin.castSucc Fin.castSucc
    let m₀₁ : Fin t → 𝕜 := fun p ↦ M p.castSucc (Fin.last t)
    let m₁₀ : Fin t → 𝕜 := fun q ↦ M (Fin.last t) q.castSucc
    star (blockUnitLift U) * M * blockUnitLift U =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases (M (Fin.last t) (Fin.last t)) (fun q ↦ (m₁₀ ᵥ* U) q) j)
          (fun p ↦ Fin.lastCases ((star U *ᵥ m₀₁) p) (fun q ↦ (star U * M₀₀ * U) p q) j)
          i := by
  intro M₀₀ m₀₁ m₁₀
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp_rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp
  · rename_i q; simp [Matrix.vecMul, dotProduct, m₁₀]
  · rename_i p; simp [Matrix.mulVec, dotProduct, Matrix.star_apply, m₀₁]
  · rename_i p q; simp [Matrix.star_apply, M₀₀]

/-- Conjugating the shifted extended Gram matrix `gramMatrix (Fin.snoc w v₀) - b' • 1` by
`blockUnitLift (isHermitian_gramMatrix w).eigenvectorUnitary` produces `arrowhead μ y (1 - b')`
with `μ r = (isHermitian_gramMatrix w).eigenvalues r - b'` and
`y r = ⟪∑ p, U p r • w p, v₀⟫_𝕜`. -/
theorem star_blockUnitLift_mul_gramMatrix_sub_mul_blockUnitLift {t : ℕ}
    (w : Fin t → H) {v₀ : H} (hv₀ : ‖v₀‖ = 1) (b' : ℝ) :
    let hG := isHermitian_gramMatrix (𝕜 := 𝕜) w
    let U : Matrix (Fin t) (Fin t) 𝕜 := hG.eigenvectorUnitary
    let μ : Fin t → ℝ := fun r ↦ hG.eigenvalues r - b'
    let y : Fin t → 𝕜 := fun r ↦ ⟪∑ p : Fin t, U p r • w p, v₀⟫_𝕜
    star (blockUnitLift U) * (gramMatrix (Fin.snoc w v₀) - (b' : 𝕜) • 1) * blockUnitLift U =
      arrowhead μ y (1 - b') := by
  intro hG U μ y
  have hdiag : star U * gramMatrix (𝕜 := 𝕜) w * U =
      diagonal (RCLike.ofReal ∘ hG.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply] using hG.conjStarAlgAut_star_eigenvectorUnitary
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hv₀_inner : (⟪v₀, v₀⟫_𝕜 : 𝕜) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv₀]; norm_num
  rw [star_blockUnitLift_mul_mul_blockUnitLift]
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp only [Matrix.of_apply, Fin.lastCases_last, Matrix.sub_apply, gramMatrix_apply,
      Fin.snoc_last, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      arrowhead_last_last, hv₀_inner, RCLike.ofReal_sub, RCLike.ofReal_one]
  · rename_i q
    simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, arrowhead_last_castSucc]
    calc
      ((fun q' : Fin t ↦
          (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) (Fin.last t) q'.castSucc) ᵥ* U)
          q
        = ∑ k : Fin t, ⟪v₀, w k⟫_𝕜 * U k q := by
            simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, gramMatrix_apply,
              Fin.snoc_last, Fin.snoc_castSucc, Matrix.smul_apply,
              Matrix.one_apply_ne (Fin.castSucc_ne_last _).symm, smul_eq_mul, mul_zero, sub_zero]
      _ = ∑ k : Fin t, U k q * ⟪v₀, w k⟫_𝕜 := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = ⟪v₀, ∑ k : Fin t, U k q • w k⟫_𝕜 := by simp [inner_sum, inner_smul_right]
      _ = star (y q) := by simp [y, RCLike.star_def, inner_conj_symm]
  · rename_i p
    simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, arrowhead_castSucc_last]
    calc
      (star U *ᵥ fun k : Fin t ↦
          (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) k.castSucc (Fin.last t)) p
        = ∑ k : Fin t, star (U k p) * ⟪w k, v₀⟫_𝕜 := by
            simp only [Matrix.mulVec, dotProduct, Matrix.star_apply, Matrix.sub_apply,
              gramMatrix_apply, Fin.snoc_castSucc, Fin.snoc_last, Matrix.smul_apply,
              Matrix.one_apply_ne (Fin.castSucc_ne_last _), smul_eq_mul, mul_zero, sub_zero]
      _ = ∑ k : Fin t, ⟪U k p • w k, v₀⟫_𝕜 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, RCLike.star_def]
      _ = y p := by simp [y, sum_inner]
  · rename_i p q
    simp only [Matrix.of_apply, Fin.lastCases_castSucc, arrowhead_castSucc_castSucc]
    have hsub : (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1).submatrix
        Fin.castSucc Fin.castSucc = gramMatrix (𝕜 := 𝕜) w - (b' : 𝕜) • 1 := by
      ext a b; simp [Matrix.one_apply]
    rw [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hdiag, hUU]
    by_cases hpq : p = q
    · subst hpq
      simp only [μ, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Function.comp_apply, RCLike.ofReal_sub,
        ite_true]
    · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hpq, Matrix.smul_apply,
        Matrix.one_apply_ne hpq, smul_eq_mul, mul_zero, sub_self, hpq, ite_false]

/-- Arrowhead extension theorem for shifted Gram matrices: if `gramMatrix w - bt • 1` is positive
definite, `b' < bt` (so `μ r = λ_r - b' > 0`), `‖v₀‖ = 1`, and the Schur complement
`s = (1 - b') - ∑ r, ‖y r‖ ^ 2 / μ r` is positive, then `gramMatrix (Fin.snoc w v₀) - b' • 1` is
positive definite and its spectral barrier potential at `b'` equals
`(∑ r, (μ r)⁻¹) + (1 + ∑ r, ‖y r‖ ^ 2 / μ r ^ 2) / s`. -/
theorem posDef_gramMatrix_snoc_and_potential_eq {t : ℕ}
    (w : Fin t → H) {v₀ : H} (hv₀ : ‖v₀‖ = 1) {bt b' : ℝ} (_hbt : b' < bt)
    (hPD : (gramMatrix (𝕜 := 𝕜) w - (bt : 𝕜) • (1 : Matrix (Fin t) (Fin t) 𝕜)).PosDef)
    (hs :
      0 <
        arrowheadSchur
          (fun r ↦ (isHermitian_gramMatrix (𝕜 := 𝕜) w).eigenvalues r - b')
          (fun r ↦
            ⟪∑ p : Fin t,
              ((isHermitian_gramMatrix (𝕜 := 𝕜) w).eigenvectorUnitary : Matrix _ _ 𝕜) p r • w p,
              v₀⟫_𝕜)
          (1 - b')) :
    let hG := isHermitian_gramMatrix (𝕜 := 𝕜) w
    let U : Matrix (Fin t) (Fin t) 𝕜 := hG.eigenvectorUnitary
    let μ : Fin t → ℝ := fun r ↦ hG.eigenvalues r - b'
    let y : Fin t → 𝕜 := fun r ↦ ⟪∑ p : Fin t, U p r • w p, v₀⟫_𝕜
    (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1).PosDef ∧
      spectralBarrierPotential (isHermitian_gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀)) b' =
        (∑ r : Fin t, (μ r)⁻¹) + (1 + ∑ r : Fin t, ‖y r‖ ^ 2 / μ r ^ 2) /
          arrowheadSchur μ y (1 - b') := by
  intro hG U μ y
  have hμ : ∀ r : Fin t, 0 < μ r := fun r ↦ by
    have hlt := (posDef_sub_smul_one_iff_lt_eigenvalues hG bt).mp hPD r; linarith
  let U₂ : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 := blockUnitLift U
  have hU₂_unit : IsUnit U₂ := isUnit_blockUnitLift hG.eigenvectorUnitary
  have hU₂_mul_star : U₂ * star U₂ = 1 := by
    change blockUnitLift U * star (blockUnitLift U) = 1
    rw [star_blockUnitLift, blockUnitLift_mul,
      show U * star U = 1 from Unitary.coe_mul_star_self hG.eigenvectorUnitary, blockUnitLift_one]
  have hstar_mul_U₂ : star U₂ * U₂ = 1 := by
    change star (blockUnitLift U) * blockUnitLift U = 1
    rw [star_blockUnitLift, blockUnitLift_mul,
      show star U * U = 1 from Unitary.coe_star_mul_self hG.eigenvectorUnitary, blockUnitLift_one]
  have hconj := star_blockUnitLift_mul_gramMatrix_sub_mul_blockUnitLift (𝕜 := 𝕜) w hv₀ b'
  have hG'_eq : gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1 =
      U₂ * arrowhead μ y (1 - b') * star U₂ := calc
    gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1
      = (U₂ * star U₂) * (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) *
          (U₂ * star U₂) := by rw [hU₂_mul_star, Matrix.one_mul, Matrix.mul_one]
    _ = U₂ * (star U₂ * (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) * U₂) *
          star U₂ := by simp only [Matrix.mul_assoc]
    _ = U₂ * arrowhead μ y (1 - b') * star U₂ := by rw [hconj]
  have hG'PD : (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1).PosDef := by
    rw [hG'_eq]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU₂_unit).mpr
      (posDef_arrowhead_of_pos μ y (1 - b') hμ hs)
  refine ⟨hG'PD, ?_⟩
  let B₂ : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 := arrowheadInv μ y (1 - b')
  have hAB : arrowhead μ y (1 - b') * B₂ = 1 :=
    arrowhead_mul_arrowheadInv μ y (1 - b') (fun r ↦ (hμ r).ne') hs.ne'
  let N : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 := U₂ * B₂ * star U₂
  have hGN : (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) * N = 1 := by
    rw [hG'_eq]
    calc U₂ * arrowhead μ y (1 - b') * star U₂ * (U₂ * B₂ * star U₂)
        = U₂ * arrowhead μ y (1 - b') * (star U₂ * U₂) * (B₂ * star U₂) := by
          simp only [Matrix.mul_assoc]
      _ = U₂ * (arrowhead μ y (1 - b') * B₂) * star U₂ := by
          rw [hstar_mul_U₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAB, Matrix.mul_one, hU₂_mul_star]
  have hpot := re_trace_eq_spectralBarrierPotential_of_mul_eq_one
    (isHermitian_gramMatrix (Fin.snoc w v₀)) hG'PD hGN
  have htr : N.trace = B₂.trace := by
    change (U₂ * B₂ * star U₂).trace = B₂.trace
    rw [Matrix.trace_mul_cycle, hstar_mul_U₂, Matrix.one_mul]
  rw [← hpot, htr]
  exact re_trace_arrowheadInv μ y (1 - b')

end GramArrowheadBridge

end Matrix

/-! ### 3. Bessel-bounded restricted invertibility -/


end

open scoped InnerProductSpace Matrix

namespace Mo376590

lemma gram_eigen_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℕ} (w : Fin t → H) (r : Fin t) :
    let hG := Matrix.isHermitian_gramMatrix (𝕜 := ℝ) w
    let U : Matrix (Fin t) (Fin t) ℝ := hG.eigenvectorUnitary
    ‖∑ p : Fin t, U p r • w p‖ ^ 2 = hG.eigenvalues r := by
  intro hG U
  have hdot : star (Uᵀ r) ⬝ᵥ (Matrix.gramMatrix (𝕜 := ℝ) w *ᵥ Uᵀ r) = hG.eigenvalues r := by
    rw [hG.eigenvectorUnitary_transpose_apply r, hG.mulVec_eigenvectorBasis r,
      dotProduct_smul, smul_eq_mul]
    have hunit_r : star ⇑(hG.eigenvectorBasis r) ⬝ᵥ ⇑(hG.eigenvectorBasis r) = (1 : ℝ) := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hG.eigenvectorBasis.norm_eq_one r]; norm_num
    rw [hunit_r, mul_one]
  simpa [Matrix.transpose_apply] using
    (Matrix.star_dotProduct_gramMatrix_mulVec (𝕜 := ℝ) w (Uᵀ r)).symm.trans hdot

lemma weighted_barrier_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] {v : ι → H} {weights : ι → ℝ} (hweights : ∀ j, 0 < weights j)
    {d : ℕ} (hd : 0 < d) (hweight : ∑ j, weights j = d)
    (hframe : ∀ x : H, ∑ j, weights j * ‖⟪x, v j⟫_ℝ‖ ^ 2 = ‖x‖ ^ 2)
    {t : ℕ} (ht : t ≤ d) (w : Fin t → H) {b b' : ℝ}
    (hb' : 0 < b') (hb : b' < b) (hstep : b ≤ 15 * d * b' * (b - b'))
    (hPD : (Matrix.gramMatrix (𝕜 := ℝ) w - b • 1).PosDef)
    (hPot : Matrix.spectralBarrierPotential (Matrix.isHermitian_gramMatrix (𝕜 := ℝ) w) b ≤
      ((d : ℝ) - t) / b - 16 * d) :
    let hG := Matrix.isHermitian_gramMatrix (𝕜 := ℝ) w
    let U : Matrix (Fin t) (Fin t) ℝ := hG.eigenvectorUnitary
    let μ : Fin t → ℝ := fun r => hG.eigenvalues r - b'
    let y : ι → Fin t → ℝ := fun j r => ⟪∑ p : Fin t, U p r • w p, v j⟫_ℝ
    ∃ j : ι, 0 < Matrix.arrowheadSchur μ (y j) (1 - b') ∧
      (∑ r, (μ r)⁻¹) + (1 + ∑ r, ‖y j r‖ ^ 2 / μ r ^ 2) /
        Matrix.arrowheadSchur μ (y j) (1 - b') ≤ ((d : ℝ) - (t + 1 : ℕ)) / b' - 16 * d := by
  classical
  intro hG U μ y
  let δ := b - b'
  let K := (d : ℝ) - t
  let S := ∑ r, (μ r)⁻¹
  let Q := ∑ r, (μ r ^ 2)⁻¹
  let Δ := Matrix.spectralBarrierPotential hG b - S
  let L := K / b' - 16 * d - S
  let M := L - b'⁻¹
  let s : ι → ℝ := fun j => Matrix.arrowheadSchur μ (y j) (1 - b')
  let N : ι → ℝ := fun j => 1 + ∑ r, ‖y j r‖ ^ 2 / μ r ^ 2
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb₀ : 0 < b := hb'.trans hb
  have hδ : 0 < δ := sub_pos.mpr hb
  have hK : 0 ≤ K := sub_nonneg.mpr (by exact_mod_cast ht)
  have hν (r : Fin t) : 0 < hG.eigenvalues r - b :=
    sub_pos.mpr ((Matrix.posDef_sub_smul_one_iff_lt_eigenvalues hG b).mp hPD r)
  have hμ (r : Fin t) : 0 < μ r := by dsimp [μ]; linarith [hν r]
  have hΔ_eq : Δ = ∑ r : Fin t, δ / ((hG.eigenvalues r - b) * μ r) := by
    simp only [Δ, S, Matrix.spectralBarrierPotential_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    field_simp [(hν r).ne', (hμ r).ne']
    simp only [μ, δ]
    <;> ring
  have hΔ : 0 ≤ Δ := by
    rw [hΔ_eq]
    exact Finset.sum_nonneg fun r _ => div_nonneg hδ.le (mul_nonneg (hν r).le (hμ r).le)
  have hQ : δ * Q ≤ Δ := by
    dsimp only [Q]
    rw [hΔ_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left hδ.le (mul_pos (hν r) (hμ r))
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (hμ r).le
    dsimp [μ]; linarith
  have hLb : Δ + K * δ / (b * b') ≤ L := by
    have heq : K * δ / (b * b') = K / b' - K / b := by
      dsimp [δ]
      field_simp [hb₀.ne', hb'.ne']
    rw [heq]
    dsimp [Δ, L]
    linarith [show Matrix.spectralBarrierPotential hG b ≤ K / b - 16 * d from hPot]
  have hL : 0 ≤ L := (add_nonneg hΔ (by positivity)).trans hLb
  have hratio : 1 ≤ b / b' := (le_div_iff₀ hb').2 (by linarith)
  have hQ' : δ * (Q + K / b' ^ 2) ≤ (b / b') * L := by
    calc
      δ * (Q + K / b' ^ 2) = δ * Q + (b / b') * (K * δ / (b * b')) := by
        field_simp [hb'.ne', hb₀.ne']
      _ ≤ (b / b') * (Δ + K * δ / (b * b')) := by
        rw [mul_add]
        apply add_le_add_left
        exact hQ.trans (by simpa using mul_le_mul_of_nonneg_right hratio hΔ)
      _ ≤ _ := mul_le_mul_of_nonneg_left hLb (by positivity)
  have htrace : b' * (Q + K / b' ^ 2) ≤ 15 * d * b' * L := by
    have h₁ : b' * (Q + K / b' ^ 2) ≤ b / δ * L := by
      calc
        _ = (b' / δ) * (δ * (Q + K / b' ^ 2)) := by field_simp [hδ.ne']
        _ ≤ (b' / δ) * ((b / b') * L) := mul_le_mul_of_nonneg_left hQ' (by positivity)
        _ = _ := by field_simp [hb'.ne']
    exact h₁.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).2 hstep) hL)
  have hy (r : Fin t) : ∑ j, weights j * ‖y j r‖ ^ 2 = μ r + b' := by
    rw [show μ r + b' = hG.eigenvalues r by simp [μ]]
    exact (hframe (∑ p : Fin t, U p r • w p)).trans (gram_eigen_norm w r)
  have hflip (D : Fin t → ℝ) :
      ∑ j, weights j * (∑ r, ‖y j r‖ ^ 2 / D r) = ∑ r, (μ r + b') / D r := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [← hy r, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum_s : ∑ j, weights j * s j = b' * (15 * d + L) := by
    simp only [s, Matrix.arrowheadSchur_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hweight, hflip]
    have heq : ∑ r, (μ r + b') / μ r = t + b' * S := by
      simp_rw [add_div, div_self (hμ _).ne', div_eq_mul_inv, Finset.sum_add_distrib]
      simp [S, Finset.mul_sum]
    rw [heq]
    dsimp [L, K]
    field_simp [hb'.ne']
    <;> ring
  have hsum_N : ∑ j, weights j * N j = -(15 * d + L) + b' * (Q + K / b' ^ 2) := by
    simp only [N, mul_add, mul_one, Finset.sum_add_distrib, hweight, hflip]
    have heq : ∑ r, (μ r + b') / μ r ^ 2 = S + b' * Q := by
      dsimp only [S, Q]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by field_simp [(hμ r).ne']
    rw [heq]
    dsimp [L]
    field_simp [hb'.ne']
    <;> ring
  have hN (j : ι) : 1 ≤ N j := by
    have hnn : 0 ≤ ∑ r, ‖y j r‖ ^ 2 / μ r ^ 2 :=
      Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
    exact le_add_of_nonneg_right hnn
  have hsump : 0 < ∑ j, weights j * N j := by
    calc 0 < (d : ℝ) := hd₀
      _ = ∑ j, weights j := hweight.symm
      _ ≤ ∑ j, weights j * N j := Finset.sum_le_sum fun j _ => le_mul_of_one_le_right (hweights j).le (hN j)
  have hsum_le : (∑ j, weights j * N j) ≤ M * (∑ j, weights j * s j) := by
    rw [hsum_N, hsum_s]
    have heq : M * (b' * (15 * d + L)) = b' * (15 * d) * L - (15 * d + L) + b' * L ^ 2 := by
      dsimp [M]
      field_simp [hb'.ne']
      <;> ring
    rw [heq]
    linarith [mul_nonneg hb'.le (sq_nonneg L)]
  have hM : 0 < M := by
    have hs_pos : 0 < ∑ j, weights j * s j := by rw [hsum_s]; positivity
    exact pos_of_mul_pos_left (hsump.trans_le hsum_le) hs_pos.le
  have hnonempty : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hweight
    exact hd₀.ne' hweight.symm
  have h' : (∑ j, weights j * N j) ≤ ∑ j, weights j * (M * s j) := by
    simpa only [Finset.mul_sum, mul_left_comm M] using hsum_le
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hnonempty h'
  have hj' : N j ≤ M * s j := (mul_le_mul_iff_right₀ (hweights j)).mp hj
  have hjpos : 0 < s j := pos_of_mul_pos_right ((zero_lt_one.trans_le (hN j)).trans_le hj') hM.le
  refine ⟨j, hjpos, ?_⟩
  have hJ : N j / s j ≤ M := (div_le_iff₀ hjpos).mpr (by simpa [mul_comm] using hj')
  change S + N j / s j ≤ _
  calc
    _ ≤ S + M := add_le_add_right hJ _
    _ = _ := by dsimp [M, L, K]; push_cast; ring

lemma weighted_restricted_invertibility {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] {v : ι → H} (hunit : ∀ j, ‖v j‖ = 1)
    {weights : ι → ℝ} (hweights : ∀ j, 0 < weights j) {n : ℕ} (hn : 32 ≤ n)
    (hweight : ∑ j, weights j = n)
    (hframe : ∀ x : H, ∑ j, weights j * ‖⟪x, v j⟫_ℝ‖ ^ 2 = ‖x‖ ^ 2) :
    ∃ f : Fin (n - n / 2) → ι, ∀ a : Fin (n - n / 2) → ℝ,
      (1 / 64 : ℝ) * ∑ j, ‖a j‖ ^ 2 ≤ ‖∑ j, a j • v (f j)‖ ^ 2 := by
  let k := n - n / 2
  let δ : ℝ := 1 / (12 * n)
  let b (t : ℕ) : ℝ := 1 / 16 - t * δ
  have hn_pos : 0 < n := by omega
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hδ : 0 < δ := by positivity
  have hδhi : δ ≤ 1 / 384 := by
    dsimp [δ]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (32 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hblow {t : ℕ} (ht : t ≤ k) : 1 / 64 ≤ b t := by
    have hnt : 2 * t ≤ n + 1 := by dsimp [k] at ht; omega
    have hntR : 2 * (t : ℝ) ≤ n + 1 := by exact_mod_cast hnt
    have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [b, δ]
    rw [mul_one_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith
  have hind : ∀ t : ℕ, t ≤ k → ∃ f : Fin t → ι,
      (Matrix.gramMatrix (𝕜 := ℝ) (v ∘ f) - b t • 1).PosDef ∧
      Matrix.spectralBarrierPotential (Matrix.isHermitian_gramMatrix (𝕜 := ℝ) (v ∘ f)) (b t) ≤
        ((n : ℝ) - t) / b t - 16 * n := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_, ?_⟩
      · refine Matrix.PosDef.of_dotProduct_mulVec_pos ((Matrix.isHermitian_gramMatrix _).sub ?_)
          fun x hx => False.elim (hx (funext fun i => i.elim0))
        exact (IsSelfAdjoint.all (b 0)).smul Matrix.isHermitian_one
      · simp [b, Matrix.spectralBarrierPotential_def, div_eq_mul_inv, mul_comm]
    | succ t ih =>
      intro ht
      obtain ⟨f, hPD, hPot⟩ := ih (Nat.le_of_succ_le ht)
      have hb' : 0 < b (t + 1) := (by norm_num : (0 : ℝ) < 1 / 64).trans_le (hblow ht)
      have hdiff : b t - b (t + 1) = δ := by dsimp [b]; push_cast; ring
      have hlt : b (t + 1) < b t := by linarith
      have htn : t ≤ n := (Nat.le_of_succ_le ht).trans (Nat.sub_le _ _)
      have hstep : b t ≤ 15 * n * b (t + 1) * (b t - b (t + 1)) := by
        rw [hdiff]
        have heq : 15 * (n : ℝ) * b (t + 1) * δ = 5 / 4 * b (t + 1) := by
          dsimp [δ]
          field_simp [hn₀.ne']
          <;> ring
        rw [heq]
        linarith [hblow ht]
      obtain ⟨j, hj, hnext⟩ := weighted_barrier_step hweights hn_pos hweight hframe htn (v ∘ f)
        hb' hlt hstep hPD hPot
      obtain ⟨hPD', hPot_eq⟩ := Matrix.posDef_gramMatrix_snoc_and_potential_eq
        (v ∘ f) (hunit j) hlt hPD hj
      have hcomp : v ∘ Fin.snoc f j = Fin.snoc (v ∘ f) (v j) := by
        ext i; cases i using Fin.lastCases <;> simp
      exact ⟨Fin.snoc f j, hcomp ▸ hPD', hcomp ▸ hPot_eq.symm ▸ hnext⟩
  obtain ⟨f, hp, _⟩ := hind k le_rfl
  refine ⟨f, fun a => ?_⟩
  exact (mul_le_mul_of_nonneg_right (hblow (t := k) le_rfl)
    (Finset.sum_nonneg fun j _ => sq_nonneg ‖a j‖)).trans
      (Matrix.le_norm_sq_sum_of_posDef_gramMatrix_sub hp a)

end Mo376590


namespace ContinuousLinearMap

variable {R M : Type*} [CommRing R] [TopologicalSpace M] [AddCommGroup M] [Module R M]

/-- The identity has determinant one. -/
@[simp]
theorem det_id : (ContinuousLinearMap.id R M).det = 1 :=
  LinearMap.det_id

/-- The determinant of a composition is the product of the determinants. -/
@[simp]
theorem det_comp (f g : M →L[R] M) : (f ∘L g).det = f.det * g.det :=
  LinearMap.det_comp (f : M →ₗ[R] M) g

/-- Multiplying a map by a scalar `c` multiplies its determinant by `c ^ finrank R M`. -/
@[simp]
theorem det_smul [ContinuousConstSMul R M] [Module.Free R M] (c : R) (f : M →L[R] M) :
    (c • f).det = c ^ Module.finrank R M * f.det :=
  LinearMap.det_smul c (f : M →ₗ[R] M)

section RCLike

open RCLike Set

variable {𝕜 E : Type*} [RCLike 𝕜] [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A second-order lower bound for `‖det (1 - δ H)‖` on `0 ≤ δ ≤ 1`, from the expansion
`det (1 + r M) = 1 + r trace M + O(r²)` of `Matrix.det_one_add_smul`. -/
theorem exists_le_norm_det_id_sub_smul (H : E →L[𝕜] E) :
    ∃ P : ℝ, ∀ δ ∈ Icc (0 : ℝ) 1,
      1 - δ * re (LinearMap.trace 𝕜 E H) - P * δ ^ 2 ≤
        ‖(ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H).det‖ := by
  classical
  let b := Module.finBasis 𝕜 E
  set M := LinearMap.toMatrix b b (H : E →ₗ[𝕜] E)
  set q := (Matrix.det (1 + (Polynomial.X : Polynomial 𝕜) • M.map Polynomial.C)).divX.divX
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    ((q.continuous.comp RCLike.continuous_ofReal).continuousOn)
  refine ⟨P, fun δ hδ ↦ ?_⟩
  have hM : LinearMap.toMatrix b b
      ((ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H : E →L[𝕜] E) : E →ₗ[𝕜] E) =
        1 + (-(δ : 𝕜)) • M := by
    simp [M, sub_eq_add_neg]
  have hdet : (ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H).det =
      1 + LinearMap.trace 𝕜 E H * (-(δ : 𝕜)) + q.eval (-(δ : 𝕜)) * ((δ ^ 2 : ℝ) : 𝕜) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hM, Matrix.det_one_add_smul,
      LinearMap.trace_eq_matrix_trace 𝕜 b]
    push_cast
    ring
  have hq : ‖q.eval (-(δ : 𝕜))‖ ≤ P := by
    have := hP (-δ) ⟨neg_le_neg hδ.2, neg_nonpos.2 hδ.1⟩
    simpa only [Function.comp_apply, ofReal_neg] using this
  have hre : -(P * δ ^ 2) ≤ re (q.eval (-(δ : 𝕜)) * ((δ ^ 2 : ℝ) : 𝕜)) := by
    rw [mul_comm (q.eval _), re_ofReal_mul]
    nlinarith [abs_le.1 ((abs_re_le_norm _).trans hq), sq_nonneg δ]
  have htr : re (LinearMap.trace 𝕜 E H * (-(δ : 𝕜))) = -δ * re (LinearMap.trace 𝕜 E H) := by
    rw [mul_comm, ← ofReal_neg, re_ofReal_mul]
  calc 1 - δ * re (LinearMap.trace 𝕜 E H) - P * δ ^ 2
      ≤ re ((ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H).det) := by
        rw [hdet, AddMonoidHom.map_add re, AddMonoidHom.map_add re, htr, one_re]
        linarith
    _ ≤ ‖(ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H).det‖ := re_le_norm _

end RCLike

end ContinuousLinearMap

section
open Set Module Function

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [OrderClosedTopology 𝕜] [CompactIccSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]

/-- In a finite-dimensional topological vector space, the convex hull of a compact set is
compact. -/
theorem IsCompact.convexHull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull 𝕜 s) := by
  classical
  -- The convex combinations of `m = d + 1` points of `s`, with their weights, form a compact set.
  set m := finrank 𝕜 E + 1
  set K : Set ((Fin m → 𝕜) × (Fin m → E)) :=
    (univ.pi (fun _ ↦ Icc 0 1) ×ˢ univ.pi (fun _ ↦ s)) ∩ {p | ∑ i, p.1 i = 1}
  have hK : IsCompact K :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ hs)).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  suffices _root_.convexHull 𝕜 s = (fun p ↦ ∑ i, p.1 i • p.2 i) '' K from
    this ▸ hK.image (by fun_prop)
  refine subset_antisymm (fun x hx ↦ ?_) ?_
  · -- By Carathéodory, `x` is a positive convex combination of affinely independent points of `s`,
    -- of which there are at most `m`; pad the family to `Fin m` by zero weights.
    obtain ⟨ι, _, z, w, hzs, hz, hw₀, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    obtain ⟨i₀⟩ : Nonempty ι := by
      by_contra h
      simp [not_nonempty_iff.1 h] at hw₁
    have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact hz.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hw_le (i : ι) : w i ≤ 1 :=
      hw₁ ▸ Finset.single_le_sum (fun j _ ↦ (hw₀ j).le) (Finset.mem_univ i)
    refine ⟨(extend g w 0, extend g z fun _ ↦ z i₀), ⟨⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩, ?_⟩, ?_⟩
    · dsimp only
      by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [g.injective.extend_apply]
        exact ⟨(hw₀ i).le, hw_le i⟩
      · rw [extend_apply' _ _ _ hj]
        exact ⟨le_rfl, zero_le_one⟩
    · dsimp only
      by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [g.injective.extend_apply]
        exact hzs (mem_range_self i)
      · rw [extend_apply' _ _ _ hj]
        exact hzs (mem_range_self i₀)
    · rw [mem_ofPred_eq, ← hw₁]
      exact (Fintype.sum_of_injective g g.injective w (extend g w 0)
        (fun j hj ↦ extend_apply' w (0 : Fin m → 𝕜) j hj)
        fun i ↦ (g.injective.extend_apply w 0 i).symm).symm
    · exact (Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i)
        (fun j ↦ extend g w 0 j • extend g z (fun _ ↦ z i₀) j)
        (fun j hj ↦ by simp only [extend_apply' w (0 : Fin m → 𝕜) j hj, Pi.zero_apply, zero_smul])
        fun i ↦ by simp only [g.injective.extend_apply]).symm
  · rintro _ ⟨p, ⟨⟨hp₀, hps⟩, hp₁⟩, rfl⟩
    exact (convex_convexHull 𝕜 s).sum_mem (fun i _ ↦ (hp₀ i (mem_univ i)).1) hp₁
      fun i _ ↦ subset_convexHull 𝕜 s (hps i (mem_univ i))

end

open scoped InnerProductSpace Topology
open Set Metric Module Filter InnerProductSpace

namespace Mo376590

section Loewner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def contacts (K : Set E) : Set E := K ∩ sphere 0 1

lemma contact_iff {F : Type*} [NormedAddCommGroup F] {K : Set F} {u : F} : u ∈ contacts K ↔ u ∈ K ∧ ‖u‖ = 1 := by
  simp [contacts]

lemma contacts_compact {K : Set E} (hK : IsCompact K) : IsCompact (contacts K) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  exact (isCompact_sphere (0 : E) 1).inter_left hK.isClosed

lemma contact_trace [Nontrivial E] {K : Set E} (hK : IsCompact K)
    (hball : ∀ u ∈ K, ‖u‖ ≤ 1)
    (hdet : ∀ F : E →L[ℝ] E, (∀ u ∈ K, ‖F u‖ ≤ 1) → |F.det| ≤ 1)
    (H : E →L[ℝ] E) (hH : 0 ≤ LinearMap.trace ℝ E H) :
    ∃ u ∈ contacts K, 0 ≤ ⟪u, H u⟫_ℝ := by
  by_contra! hneg
  obtain ⟨ε, hε, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ contacts K, ⟪u, H u⟫_ℝ < -2 * ε := by
    rcases (contacts K).eq_empty_or_nonempty with hC₀ | hCne
    · exact ⟨1, one_pos, fun u hu => by simp [hC₀] at hu⟩
    · obtain ⟨u₀, hu₀, hmax⟩ := (contacts_compact hK).exists_isMaxOn hCne
        (by fun_prop : Continuous fun x : E => ⟪x, H x⟫_ℝ).continuousOn
      exact ⟨-⟪u₀, H u₀⟫_ℝ / 4, by linarith [hneg u₀ hu₀],
        fun u hu => by have : ⟪u, H u⟫_ℝ ≤ ⟪u₀, H u₀⟫_ℝ := hmax hu; linarith [hneg u₀ hu₀]⟩
  let H₁ : E →L[ℝ] E := H + ε • ContinuousLinearMap.id ℝ E
  let φ : E → ℝ := fun x => ⟪x, H₁ x⟫_ℝ
  have hφ_C (u : E) (hu : u ∈ contacts K) : φ u < -ε := by
    have hu1 : ‖u‖ = 1 := (contact_iff.1 hu).2
    have hexp : φ u = ⟪u, H u⟫_ℝ + ε := by
      simp [φ, H₁, inner_add_right, inner_smul_right, hu1]
    linarith [hεC u hu]
  have htr_pos : 0 < LinearMap.trace ℝ E H₁ := by
    have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E))
    have htr : LinearMap.trace ℝ E H₁ = LinearMap.trace ℝ E H + ε * finrank ℝ E := by
      change LinearMap.trace ℝ E ((H : E →ₗ[ℝ] E) + ε • LinearMap.id) = _
      rw [map_add, map_smul, LinearMap.trace_id, smul_eq_mul]
    rw [htr]
    exact add_pos_of_nonneg_of_pos hH (mul_pos hε hn_pos)
  set B : Set E := K ∩ {x : E | -(ε / 2) ≤ φ x}
  have hB_comp : IsCompact B :=
    hK.inter_right (isClosed_le continuous_const (by fun_prop : Continuous φ))
  obtain ⟨r, hr, hrB⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B, ‖x‖ ≤ 1 - r := by
    rcases B.eq_empty_or_nonempty with hB₀ | hBne
    · exact ⟨1 / 2, by positivity, fun x hx => by simp [hB₀] at hx⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hB_comp.exists_isMaxOn hBne continuous_norm.continuousOn
      have hlt1 : ‖x₀‖ < 1 := lt_of_le_of_ne (hball x₀ hx₀.1) fun heq => by
        have : -(ε / 2) ≤ φ x₀ := hx₀.2
        linarith [hφ_C x₀ (contact_iff.2 ⟨hx₀.1, heq⟩)]
      exact ⟨1 - ‖x₀‖, by linarith, fun x hx => by have : ‖x‖ ≤ ‖x₀‖ := hmax hx; linarith⟩
  obtain ⟨P, hP⟩ := ContinuousLinearMap.exists_le_norm_det_id_sub_smul (-H₁)
  have hsmall (A L : ℝ) (hL : 0 < L) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * A < L :=
    nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul A)).eventually (gt_mem_nhds hL))
  obtain ⟨δ, ⟨⟨⟨hδ₁, hδ₂⟩, hδ₃⟩, hδ₄⟩, hδ⟩ :=
    (((hsmall 1 1 one_pos).and (hsmall ‖H₁‖ r hr)).and (hsmall (‖H₁‖ ^ 2) ε hε)).and
      (hsmall P (LinearMap.trace ℝ E H₁) htr_pos) |>.and self_mem_nhdsWithin |>.exists
  replace hδ₁ : δ < 1 := by simpa using hδ₁
  have hmaps (x : E) (hx : x ∈ K) : ‖(ContinuousLinearMap.id ℝ E + δ • H₁) x‖ ≤ 1 := by
    have hx1 := hball x hx
    have hMx : ‖H₁ x‖ ≤ ‖H₁‖ := (H₁.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx1)
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply]
    by_cases hcase : -(ε / 2) ≤ φ x
    · have htri : ‖x + δ • H₁ x‖ ≤ ‖x‖ + δ * ‖H₁‖ := (norm_add_le _ _).trans <| by
        rw [norm_smul, Real.norm_of_nonneg hδ.le]; gcongr
      linarith [hrB x ⟨hx, hcase⟩]
    · push Not at hcase
      have hsq : ‖x + δ • H₁ x‖ ^ 2 ≤ 1 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]
        have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        have hM_sq : δ ^ 2 * ‖H₁ x‖ ^ 2 ≤ δ ^ 2 * ‖H₁‖ ^ 2 := by gcongr
        have hφx : ⟪x, H₁ x⟫_ℝ < -(ε / 2) := hcase
        nlinarith [mul_lt_mul_of_pos_left hδ₃ hδ, mul_lt_mul_of_pos_left hφx hδ]
      nlinarith [norm_nonneg (x + δ • H₁ x)]
  have hraw : 1 - δ * LinearMap.trace ℝ E (-H₁) - P * δ ^ 2 ≤
      |(ContinuousLinearMap.id ℝ E - δ • (-H₁)).det| := by
    simpa [RCLike.re_to_real, Real.norm_eq_abs] using hP δ ⟨hδ.le, hδ₁.le⟩
  rw [show LinearMap.trace ℝ E (-H₁) = -LinearMap.trace ℝ E H₁ from
      map_neg (LinearMap.trace ℝ E) (H₁ : E →ₗ[ℝ] E),
    show ContinuousLinearMap.id ℝ E - δ • (-H₁) = ContinuousLinearMap.id ℝ E + δ • H₁ by
      simp [sub_neg_eq_add]] at hraw
  have hd := hdet _ hmaps
  nlinarith [mul_lt_mul_of_pos_left hδ₄ hδ]

lemma contact_hull [Nontrivial E] {K : Set E} (hK : IsCompact K)
    (hball : ∀ u ∈ K, ‖u‖ ≤ 1)
    (hdet : ∀ F : E →L[ℝ] E, (∀ u ∈ K, ‖F u‖ ≤ 1) → |F.det| ≤ 1)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    (finrank ℝ E : ℝ)⁻¹ • (fun p : ι × ι => ⟪b p.1, b p.2⟫_ℝ) ∈
      convexHull ℝ ((fun u : E => (fun p : ι × ι => ⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ)) '' contacts K) := by
  classical
  let n := finrank ℝ E
  let M : E → (ι × ι → ℝ) := fun u p => ⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ
  let I₀ : ι × ι → ℝ := fun p => ⟪b p.1, b p.2⟫_ℝ
  have hQ : IsCompact (convexHull ℝ (M '' contacts K)) :=
    ((contacts_compact hK).image (by fun_prop : Continuous M)).convexHull
  by_contra hx
  obtain ⟨f, t, hft, hfQ⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hQ.isClosed hx
  let e : ι × ι → ι × ι → ℝ := fun p q => if p = q then 1 else 0
  have hf₁ (A : ι × ι → ℝ) : f A = ∑ p, A p * f (e p) := by
    simpa [smul_eq_mul] using (f : (ι × ι → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ A
  let H : E →L[ℝ] E :=
    t • ContinuousLinearMap.id ℝ E - ∑ p, f (e p) • rankOne ℝ (b p.2) (b p.1)
  have hHu (u : E) (hu : ‖u‖ = 1) : ⟪u, H u⟫_ℝ = t - f (M u) := by
    rw [hf₁]
    simp only [H, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      _root_.sum_apply, rankOne_apply, inner_sub_right, inner_smul_right, inner_sum,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by dsimp [M]; ring
  have htr : LinearMap.trace ℝ E H = t * n - f I₀ := by
    have hθ : LinearMap.trace ℝ E H = ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)) H := rfl
    rw [hf₁ I₀, hθ]
    simp [H, trace_rankOne, I₀, n, mul_comm]
  change f ((n : ℝ)⁻¹ • I₀) < t at hft
  rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ (Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E)))] at hft
  obtain ⟨u, hu, hnonneg⟩ := contact_trace hK hball hdet H (by linarith)
  linarith [hfQ (M u) (subset_convexHull ℝ _ ⟨u, hu, rfl⟩), hHu u (contact_iff.1 hu).2]

lemma contact_decomposition [Nontrivial E] {K : Set E} (hK : IsCompact K)
    (hball : ∀ u ∈ K, ‖u‖ ≤ 1)
    (hdet : ∀ F : E →L[ℝ] E, (∀ u ∈ K, ‖F u‖ ≤ 1) → |F.det| ≤ 1) :
    ∃ (m : ℕ) (u : Fin m → E) (weights : Fin m → ℝ), (∀ j, u j ∈ K ∧ ‖u j‖ = 1) ∧
      (∀ j, 0 < weights j) ∧ ∑ j, weights j = finrank ℝ E ∧
      ∑ j, weights j • rankOne ℝ (u j) (u j) = ContinuousLinearMap.id ℝ E := by
  classical
  let n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨ι, _, z, w, hzs, -, hw₀, hw₁, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (contact_hull hK hball hdet b)
  choose u hu hMu using fun i => hzs (mem_range_self i)
  let σ := Fintype.equivFin ι
  let u' : Fin (Fintype.card ι) → E := u ∘ σ.symm
  let weights : Fin (Fintype.card ι) → ℝ := fun j => n * w (σ.symm j)
  refine ⟨_, u', weights, fun j => contact_iff.1 (hu (σ.symm j)),
    fun j => mul_pos (Nat.cast_pos.2 hn) (hw₀ (σ.symm j)), ?_, ?_⟩
  · simp only [weights, ← Finset.mul_sum, σ.symm.sum_comp, hw₁, mul_one, n]
  · simp only [u', weights, Function.comp_apply]
    rw [σ.symm.sum_comp (fun i => ((n : ℝ) * w i) • rankOne ℝ (u i) (u i))]
    apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun k => ext_inner_left_basis b.toBasis fun j => ?_
    have hjk := congrFun hwz (j, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hMu] at hjk
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, _root_.sum_apply,
      _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply, inner_sum, inner_smul_right]
    calc ∑ i, (n : ℝ) * w i * (⟪u i, b k⟫_ℝ * ⟪b j, u i⟫_ℝ)
        = n * ∑ i, w i * (⟪b j, u i⟫_ℝ * ⟪u i, b k⟫_ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ⟪b j, b k⟫_ℝ := by rw [hjk, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]

end Loewner

lemma opNorm_le_one_of_unitBall {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y)
    (hA : ∀ x ∈ closedBall (0 : X) 1, ‖A x‖ ≤ 1) : ‖A‖ ≤ 1 := by
  apply A.opNorm_le_bound zero_le_one
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hy : ‖x‖⁻¹ • x ∈ closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne']
    have hh := hA _ hy
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le), ← div_eq_inv_mul,
      div_le_one hn] at hh
    simpa using hh

lemma max_det_equiv {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hnX : finrank ℝ X = n) :
    ∃ U : X ≃L[ℝ] EuclideanSpace ℝ (Fin n), ‖U.toContinuousLinearMap‖ ≤ 1 ∧
      ∀ F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        ‖F.comp U.toContinuousLinearMap‖ ≤ 1 → |F.det| ≤ 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let B₀ : X ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq X E (hnX.trans finrank_euclideanSpace_fin.symm)
  let B := B₀.toContinuousLinearEquiv
  let D (F : X →L[ℝ] E) : ℝ := |(F.comp B.symm.toContinuousLinearMap).det|
  have hD : Continuous D := (ContinuousLinearMap.continuous_det.comp
    ((ContinuousLinearMap.compL ℝ E X E).flip B.symm.toContinuousLinearMap).continuous).abs
  let : FiniteDimensional ℝ (X →L[ℝ] E) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace (X →L[ℝ] E) := FiniteDimensional.proper ℝ (X →L[ℝ] E)
  let ball := closedBall (0 : X →L[ℝ] E) 1
  obtain ⟨V, hV, hmax⟩ := (isCompact_closedBall (0 : X →L[ℝ] E) 1).exists_isMaxOn
    (nonempty_closedBall.2 zero_le_one) hD.continuousOn
  let c := (‖B.toContinuousLinearMap‖ + 1)⁻¹
  have hc : 0 < c := by positivity
  let W := c • B.toContinuousLinearMap
  have hW : W ∈ ball := by
    rw [show ball = closedBall (0 : X →L[ℝ] E) 1 from rfl, mem_closedBall_zero_iff,
      show W = c • B.toContinuousLinearMap from rfl, norm_smul, Real.norm_of_nonneg hc.le]
    rw [show c * ‖B.toContinuousLinearMap‖ = ‖B.toContinuousLinearMap‖ / (‖B.toContinuousLinearMap‖ + 1) by
      rw [div_eq_inv_mul]]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hDW : 0 < D W := by
    have hc₁ : W.comp B.symm.toContinuousLinearMap = c • ContinuousLinearMap.id ℝ E := by
      ext y
      simp [W]
    rw [show D W = |(W.comp B.symm.toContinuousLinearMap).det| from rfl, hc₁,
      ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one, abs_of_pos (pow_pos hc _)]
    exact pow_pos hc _
  have hDV : 0 < D V := hDW.trans_le (hmax hW)
  let R := V.comp B.symm.toContinuousLinearMap
  have hR : R.det ≠ 0 := abs_pos.mp hDV
  have hRbij : Function.Bijective R := by
    change Function.Bijective R.toLinearMap
    let b := Module.finBasis ℝ E
    have hu : IsUnit (LinearMap.toMatrix b b R.toLinearMap).det := by
      rw [LinearMap.det_toMatrix, isUnit_iff_ne_zero]
      exact hR
    exact (LinearEquiv.ofIsUnitDet hu).bijective
  have hVbij : Function.Bijective V := by
    have h := hRbij.comp B.bijective
    simpa [R, Function.comp_def] using h
  let U := (LinearEquiv.ofBijective V.toLinearMap hVbij).toContinuousLinearEquiv
  refine ⟨U, mem_closedBall_zero_iff.mp hV, fun F hF => ?_⟩
  have hFV : F.comp V ∈ closedBall (0 : X →L[ℝ] E) 1 := mem_closedBall_zero_iff.mpr hF
  have hm : D (F.comp V) ≤ D V := hmax hFV
  change |((F.comp V).comp B.symm.toContinuousLinearMap).det| ≤ |R.det| at hm
  rw [show (F.comp V).comp B.symm.toContinuousLinearMap = F.comp R from rfl,
    ContinuousLinearMap.det_comp, abs_mul] at hm
  exact (mul_le_mul_iff_left₀ hDV).mp (by simpa only [one_mul] using hm)

end Mo376590


open scoped ENNReal InnerProductSpace
open OMA.S_mo_376590

namespace Mo376590

lemma norm_l1_le (k : ℕ) (v : PiLp 1 (fun _ : Fin k => ℝ)) :
    ‖v‖ ≤ Real.sqrt k * ‖WithLp.toLp 2 v.ofLp‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L2]
  simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin k => (1 : ℝ))
    (fun i => ‖v.ofLp i‖)

lemma geometry {n : ℕ} (hn : 0 < n) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (U : X ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hU : ∀ x, ‖U x‖ ≤ ‖x‖) (hUinv : ∀ y, ‖U.symm y‖ ≤ Real.sqrt n * ‖y‖)
    (A : EuclideanSpace ℝ (Fin (n - n / 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ a, ‖a‖ ≤ 8 * ‖A a‖)
    (hcols : ∀ j, ‖U.symm (A (EuclideanSpace.single j 1))‖ ≤ 1) :
    ∃ T : X ≃L[ℝ] ComparisonSpace n,
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤ 16 * Real.sqrt n := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let k := n - n / 2
  let P := A.range
  have hAi : Function.Injective A := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have := hA a
    rw [ha, norm_zero, mul_zero] at this
    exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
  have hP : Module.finrank ℝ P = k := by
    simp [P, k, LinearMap.finrank_range_of_inj hAi]
  have hQ : Module.finrank ℝ ↥Pᗮ = n / 2 := by
    have h := P.finrank_add_finrank_orthogonal
    rw [hP, finrank_euclideanSpace_fin] at h
    dsimp [k] at h
    omega
  let B := (stdOrthonormalBasis ℝ ↥Pᗮ).reindex (finCongr hQ)
  let scale := Real.sqrt (n : ℝ)
  have hs : 0 < scale := Real.sqrt_pos.2 (by exact_mod_cast hn)
  let D : EuclideanSpace ℝ (Fin (n / 2)) ≃ₗ[ℝ] ↥Pᗮ :=
    (LinearEquiv.smulOfNeZero ℝ _ scale⁻¹ (inv_ne_zero hs.ne')).trans B.repr.symm.toLinearEquiv
  let J : PiLp 1 (fun _ : Fin k => ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (WithLp.linearEquiv 1 ℝ _).trans (WithLp.linearEquiv 2 ℝ _).symm
  let S₀ : ComparisonSpace n ≃ₗ[ℝ] X :=
    (((D.prodCongr (J.trans (LinearEquiv.ofInjective A hAi))).trans
      (Pᗮ.prodEquivOfIsCompl P P.isCompl_orthogonal.symm)).trans U.symm.toLinearEquiv)
  let S := S₀.toContinuousLinearEquiv
  have hS (v : ComparisonSpace n) :
      S v = U.symm (↑(D v.1) + A (J v.2)) := by
    simp [S, S₀, Submodule.coe_prodEquivOfIsCompl']
  have hD (u : EuclideanSpace ℝ (Fin (n / 2))) : ‖D u‖ = scale⁻¹ * ‖u‖ := by
    change ‖B.repr.symm (scale⁻¹ • u)‖ = _
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hs.le)]
  have hu1 (u : EuclideanSpace ℝ (Fin (n / 2))) : ‖U.symm (D u)‖ ≤ ‖u‖ := by
    have h := hUinv (D u)
    change ‖U.symm (D u)‖ ≤ scale * ‖D u‖ at h
    simpa [hD, ← mul_assoc, mul_inv_cancel₀ hs.ne'] using h
  have hu2 (v : PiLp 1 (fun _ : Fin k => ℝ)) : ‖U.symm (A (J v))‖ ≤ ‖v‖ := by
    let F := U.symm.toLinearEquiv.toLinearMap.comp A
    have hsum : (∑ j, (v.ofLp j) • EuclideanSpace.single j (1 : ℝ)) = J v := by
      simpa [J, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.sum_repr (J v)
    change ‖F (J v)‖ ≤ ‖v‖
    rw [← hsum, map_sum, PiLp.norm_eq_of_L1]
    calc
      _ ≤ ∑ j, ‖F (v.ofLp j • EuclideanSpace.single j 1)‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rw [map_smul, norm_smul]
        change ‖v.ofLp j‖ * ‖U.symm (A (EuclideanSpace.single j 1))‖ ≤ ‖v.ofLp j‖
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hcols j) (norm_nonneg (v.ofLp j))
  have hSo : ‖S.toContinuousLinearMap‖ ≤ 2 := by
    refine S.toContinuousLinearMap.opNorm_le_bound (by norm_num) (fun v => ?_)
    change ‖S v‖ ≤ 2 * ‖v‖
    rw [hS, map_add, Prod.norm_def]
    calc
      _ ≤ ‖U.symm (D v.1)‖ + ‖U.symm (A (J v.2))‖ := norm_add_le _ _
      _ ≤ ‖v.1‖ + ‖v.2‖ := add_le_add (hu1 v.1) (hu2 v.2)
      _ ≤ _ := by linarith [le_max_left ‖v.1‖ ‖v.2‖, le_max_right ‖v.1‖ ‖v.2‖]
  have hSio : ‖S.symm.toContinuousLinearMap‖ ≤ 8 * scale := by
    refine S.symm.toContinuousLinearMap.opNorm_le_bound (by positivity) (fun x => ?_)
    obtain ⟨v, rfl⟩ := S.surjective x
    change ‖S.symm (S v)‖ ≤ 8 * scale * ‖S v‖
    rw [S.symm_apply_apply, Prod.norm_def]
    have hbig : ‖(↑(D v.1) : E) + A (J v.2)‖ ≤ ‖S v‖ := by
      simpa only [hS, U.apply_symm_apply] using hU (S v)
    have horth : ⟪(↑(D v.1) : E), A (J v.2)⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (show A (J v.2) ∈ P from ⟨_, rfl⟩) (D v.1).property
    have hsq : ‖(↑(D v.1) : E) + A (J v.2)‖ ^ 2 = ‖D v.1‖ ^ 2 + ‖A (J v.2)‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
      rfl
    have hp : ‖D v.1‖ ≤ ‖(↑(D v.1) : E) + A (J v.2)‖ := by
      nlinarith [sq_nonneg ‖A (J v.2)‖, norm_nonneg (D v.1), norm_nonneg ((↑(D v.1) : E) + A (J v.2))]
    have hq : ‖A (J v.2)‖ ≤ ‖(↑(D v.1) : E) + A (J v.2)‖ := by
      nlinarith [sq_nonneg ‖D v.1‖, norm_nonneg (A (J v.2)), norm_nonneg ((↑(D v.1) : E) + A (J v.2))]
    apply max_le
    · have h := mul_le_mul_of_nonneg_left (hp.trans hbig) hs.le
      rw [hD, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at h
      nlinarith [mul_nonneg hs.le (norm_nonneg (S v))]
    · have hk : Real.sqrt k ≤ scale := Real.sqrt_le_sqrt (by dsimp [k]; exact_mod_cast Nat.sub_le n (n / 2))
      calc
        ‖v.2‖ ≤ Real.sqrt k * ‖J v.2‖ := norm_l1_le k v.2
        _ ≤ scale * ‖J v.2‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
        _ ≤ scale * (8 * ‖A (J v.2)‖) := mul_le_mul_of_nonneg_left (hA _) hs.le
        _ ≤ scale * (8 * ‖S v‖) := by gcongr; exact hq.trans hbig
        _ = _ := by ring
  refine ⟨S.symm, ?_⟩
  rw [ContinuousLinearEquiv.symm_symm]
  calc
    _ ≤ (8 * scale) * 2 := mul_le_mul hSio hSo (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [scale]; ring

end Mo376590

open Set Metric Module InnerProductSpace
open scoped InnerProductSpace ENNReal
open OMA.S_mo_376590

namespace Mo376590

lemma rankOne_coordinates {n m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {weights : Fin m → ℝ}
    (hid : ∑ j, weights j • rankOne ℝ (v j) (v j) = ContinuousLinearMap.id ℝ _) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j, (weights j * ⟪v j, x⟫_ℝ) • v j = x := by
  have h := DFunLike.congr_fun hid x
  simpa only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, smul_smul,
    ContinuousLinearMap.id_apply] using h

lemma frame_squares {n m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin n)} {weights : Fin m → ℝ}
    (hid : ∑ j, weights j • rankOne ℝ (v j) (v j) = ContinuousLinearMap.id ℝ _) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j, weights j * ‖⟪x, v j⟫_ℝ‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := congrArg (fun y => ⟪x, y⟫_ℝ) (rankOne_coordinates hid x)
  rw [inner_sum, real_inner_self_eq_norm_sq] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right, real_inner_comm (v j) x, Real.norm_eq_abs, sq_abs]
  ring

lemma frame_norm_bound {n m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : X ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {v : Fin m → EuclideanSpace ℝ (Fin n)} {weights : Fin m → ℝ}
    (hw : ∀ i, 0 < weights i) (hsum : ∑ j, weights j = n)
    (hcols : ∀ j, ‖U.symm (v j)‖ ≤ 1)
    (hid : ∑ j, weights j • rankOne ℝ (v j) (v j) = ContinuousLinearMap.id ℝ _)
    (x : EuclideanSpace ℝ (Fin n)) : ‖U.symm x‖ ≤ Real.sqrt n * ‖x‖ := by
  have hCS := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (f := weights) (g := fun j => weights j * ‖⟪x, v j⟫_ℝ‖ ^ 2)
    (fun j => (hw j).le) (fun j => mul_nonneg (hw j).le (sq_nonneg _))
  have hterm (j : Fin m) : Real.sqrt (weights j) * Real.sqrt (weights j * ‖⟪x, v j⟫_ℝ‖ ^ 2) =
      weights j * ‖⟪x, v j⟫_ℝ‖ := by
    rw [Real.sqrt_mul (hw j).le, ← mul_assoc, Real.mul_self_sqrt (hw j).le,
      Real.sqrt_sq (norm_nonneg _)]
  simp only [hterm, hsum, frame_squares hid x, Real.sqrt_sq (norm_nonneg _)] at hCS
  calc
    ‖U.symm x‖ = ‖∑ j, (weights j * ⟪v j, x⟫_ℝ) • U.symm (v j)‖ := by
      conv_lhs => rw [← rankOne_coordinates hid x, map_sum]
      simp only [map_smul]
    _ ≤ ∑ j, ‖(weights j * ⟪v j, x⟫_ℝ) • U.symm (v j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, weights j * ‖⟪x, v j⟫_ℝ‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (hw j).le, real_inner_comm (v j) x]
      exact mul_le_of_le_one_right (mul_nonneg (hw j).le (norm_nonneg _)) (hcols j)
    _ ≤ _ := hCS

noncomputable def synthesis {k : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (v : Fin k → Y) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Y := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ v

lemma synthesis_apply {k : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (v : Fin k → Y)
    (a : EuclideanSpace ℝ (Fin k)) : synthesis v a = ∑ j, a.ofLp j • v j := by
  rw [synthesis, Module.Basis.constr_apply]
  rw [Finsupp.sum_fintype _ (fun j r => r • v j) (fun j => zero_smul ℝ (v j))]
  rfl

lemma synthesis_single {k : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (v : Fin k → Y)
    (j : Fin k) : synthesis v (EuclideanSpace.single j 1) = v j := by
  simp [synthesis_apply, EuclideanSpace.single, Finset.sum_ite_eq']

lemma orthonormal_synthesis {k : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {v : Fin k → Y} (hv : Orthonormal ℝ v) (a : EuclideanSpace ℝ (Fin k)) :
    ‖synthesis v a‖ = ‖a‖ := by
  classical
  have hsq : ‖synthesis v a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _),
      ← real_inner_self_eq_norm_sq, synthesis_apply, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    have hh (j : Fin k) : ⟪a.ofLp i • v i, a.ofLp j • v j⟫_ℝ =
        if j = i then ‖a.ofLp i‖ ^ 2 else 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, (orthonormal_iff_ite.mp hv)]
      split_ifs with heq hrev hrev
      · subst j; rw [Real.norm_eq_abs, sq_abs]; ring
      · exact False.elim (hrev heq.symm)
      · exact False.elim (heq hrev.symm)
      · simp
    simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  nlinarith [norm_nonneg (synthesis v a), norm_nonneg a]

lemma small_dimension {n : ℕ} (hn : 0 < n) (hl : n < 32)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : X ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hU : ∀ x, ‖U x‖ ≤ ‖x‖) (hUinv : ∀ y, ‖U.symm y‖ ≤ Real.sqrt n * ‖y‖) :
    ∃ T : X ≃L[ℝ] ComparisonSpace n,
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤ 16 * Real.sqrt n := by
  let k := n - n / 2
  let idx : Fin k → Fin n := Fin.castLE (Nat.sub_le n (n / 2))
  let v : Fin k → EuclideanSpace ℝ (Fin n) := fun j => (EuclideanSpace.basisFun (Fin n) ℝ) (idx j)
  let c := (Real.sqrt (n : ℝ))⁻¹
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hlR : (n : ℝ) < 32 := by exact_mod_cast hl
  have hsmall : Real.sqrt (n : ℝ) ≤ 8 := by
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt (8 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 8 := Real.sqrt_sq (by norm_num)
  have hv : Orthonormal ℝ v := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp idx
    (Fin.castLE_injective _)
  refine geometry hn U hU hUinv (c • synthesis v) (fun a => ?_) (fun j => ?_)
  · change ‖a‖ ≤ 8 * ‖c • synthesis v a‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), orthonormal_synthesis hv,
      ← mul_assoc]
    apply le_mul_of_one_le_left (norm_nonneg _) ?_
    exact (le_div_iff₀ hs).mpr (by simpa [c, div_eq_mul_inv] using hsmall)
  · change ‖U.symm (c • synthesis v (EuclideanSpace.single j 1))‖ ≤ 1
    rw [synthesis_single]
    apply (hUinv _).trans
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), hv.1 j, mul_one]
    exact (mul_inv_cancel₀ hs.ne').le

lemma large_dimension {n : ℕ} (hn : 32 ≤ n)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : X ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    {m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin n)} {weights : Fin m → ℝ}
    (hw : ∀ i, 0 < weights i) (hsum : ∑ j, weights j = n)
    (hunit : ∀ j, ‖v j‖ = 1) (hcols : ∀ j, ‖U.symm (v j)‖ ≤ 1)
    (hid : ∑ j, weights j • rankOne ℝ (v j) (v j) = ContinuousLinearMap.id ℝ _) :
    ∃ T : X ≃L[ℝ] ComparisonSpace n,
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤ 16 * Real.sqrt n := by
  obtain ⟨f, hf⟩ := weighted_restricted_invertibility hunit hw hn hsum (frame_squares hid)
  refine geometry (by omega) U hU (frame_norm_bound U hw hsum hcols hid) (synthesis (v ∘ f))
    (fun a => ?_) (fun j => ?_)
  · have h : (1 / 64 : ℝ) * ∑ j, ‖a.ofLp j‖ ^ 2 ≤ ‖synthesis (v ∘ f) a‖ ^ 2 := by
      simpa only [synthesis_apply, Function.comp_apply] using hf a.ofLp
    have heq : ‖a‖ ^ 2 = ∑ j, ‖a.ofLp j‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    rw [← heq] at h
    nlinarith [norm_nonneg a, norm_nonneg (synthesis (v ∘ f) a)]
  · rw [synthesis_single]
    exact hcols (f j)

end Mo376590

open Mo376590

theorem OMA.solution : type_of% @OMA.S_mo_376590.main := by
  refine ⟨16, by norm_num, fun n hn X _ _ _ hX => ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial E := by dsimp [E, EuclideanSpace]; infer_instance
  let : ProperSpace X := FiniteDimensional.proper ℝ X
  obtain ⟨U, hUop, hopt⟩ := max_det_equiv hX
  have hU (x : X) : ‖U x‖ ≤ ‖x‖ := U.toContinuousLinearMap.le_opNorm x |>.trans
    (mul_le_of_le_one_left (norm_nonneg x) hUop)
  let K : Set E := U '' closedBall (0 : X) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : X) 1).image U.continuous
  have hball (u : E) (hu : u ∈ K) : ‖u‖ ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := hu
    exact (hU x).trans (mem_closedBall_zero_iff.mp hx)
  have hdet (F : E →L[ℝ] E) (hF : ∀ u ∈ K, ‖F u‖ ≤ 1) : |F.det| ≤ 1 :=
    hopt F (opNorm_le_one_of_unitBall _ fun x hx => hF (U x) ⟨x, hx, rfl⟩)
  obtain ⟨m, v, weights, hmem, hweights, hsum, hid⟩ := contact_decomposition hK hball hdet
  rw [finrank_euclideanSpace_fin] at hsum
  have hcols (j : Fin m) : ‖U.symm (v j)‖ ≤ 1 := by
    obtain ⟨x, hx, hxx⟩ := (hmem j).1
    rw [← hxx, U.symm_apply_apply]
    exact mem_closedBall_zero_iff.mp hx
  by_cases hl : n < 32
  · exact small_dimension hn hl U hU (frame_norm_bound U hweights hsum hcols hid)
  · exact large_dimension (by omega) U hU hweights hsum (fun j => (hmem j).2) hcols hid
