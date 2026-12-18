import OMAStatements.S_wpc_crouzeix_conjecture

-- Credit: @my-other-github-account

/-!
Reduction of Crouzeix's conjecture on the spectral-norm polynomial numerical-range inequality into
the 2 x 2 matrix case (n = 2, proved by Crouzeix in 2004) and the higher-dimensional matrix case
(3 <= n) for non-constant polynomials.

Unconditional results established before splitting:
1. Complete proof of the entire sharpness half (two_le_of_universalBound): for every constant C
   satisfying UniversalBound C, evaluating at n = 2, the 2 x 2 nilpotent Jordan block
   J = ![![0, 1], ![0, 0]], and p = X gives 1 <= norm(J) and sSup (norm '' numericalRange J) <= 1/2,
   proving 2 <= C unconditionally.
2. Diagonal membership, compact disk containment, and supremum boundedness
   (diag_mem_numericalRange, numericalRange_subset_closedBall, bddAbove_eval_numericalRange):
   every diagonal entry A i i belongs to numericalRange A, numericalRange A lies in the closed disk
   of radius norm(A), and (fun z => norm(p.eval z)) '' numericalRange A is bounded above.
3. Complete unconditional proofs of UniversalBound 2 for all constant polynomials across every
   dimension n >= 1 (crouzeix_of_natDegree_eq_zero) and for all polynomials on 1 x 1 matrices
   (crouzeix_one, with sharp constant 1 <= 2).
-/

open OMA.S_wpc_crouzeix_conjecture
open scoped Matrix.Norms.L2Operator BigOperators

namespace OMA.R_wpc_crouzeix_conjecture_R1

private lemma toEuclideanCLM_ofLp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u).ofLp i =
      ∑ j : Fin n, A i j * u.ofLp j := by
  simp [Matrix.toEuclideanCLM, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma diag_mem_numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    A i i ∈ numericalRange A := by
  let e : EuclideanSpace ℂ (Fin n) := PiLp.single 2 i (1 : ℂ)
  have he_norm : ‖e‖ = 1 := by
    simp [e, PiLp.norm_single]
  refine ⟨e, he_norm, ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, toEuclideanCLM_ofLp, e, PiLp.single_apply, Pi.single_apply]

private lemma numericalRange_subset_closedBall {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    numericalRange A ⊆ Metric.closedBall (0 : ℂ) ‖A‖ := by
  rintro z ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hop := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).le_opNorm u
  rw [hu, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hop
  calc ‖inner ℂ u (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u)‖
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u‖ := norm_inner_le_norm _ _
    _ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u‖ := by rw [hu, one_mul]
    _ ≤ ‖A‖ := hop

private lemma bddAbove_eval_numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (p : Polynomial ℂ) :
    BddAbove ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A) := by
  have hbdd : BddAbove ((fun z : ℂ => ‖p.eval z‖) '' Metric.closedBall (0 : ℂ) ‖A‖) :=
    (isCompact_closedBall (0 : ℂ) ‖A‖).bddAbove_image p.continuous.norm.continuousOn
  exact hbdd.mono (Set.image_mono (numericalRange_subset_closedBall A))

private lemma eval_diag_le_sSup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (p : Polynomial ℂ) (i : Fin n) :
    ‖p.eval (A i i)‖ ≤ sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A) :=
  le_csSup (bddAbove_eval_numericalRange A p) ⟨A i i, diag_mem_numericalRange A i, rfl⟩

private lemma crouzeix_of_natDegree_eq_zero {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) {p : Polynomial ℂ} (hp : p.natDegree = 0) :
    ‖Polynomial.aeval A p‖ ≤
      2 * sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A) := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
  let c : ℂ := p.coeff 0
  change ‖Polynomial.aeval A (Polynomial.C c)‖ ≤
    2 * sSup ((fun z : ℂ => ‖(Polynomial.C c).eval z‖) '' numericalRange A)
  have haeval : Polynomial.aeval A (Polynomial.C c) = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hnorm_le : ‖Polynomial.aeval A (Polynomial.C c)‖ ≤ ‖c‖ := by
    rw [haeval, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) (fun u => ?_)
    simp [norm_smul]
  let i₀ : Fin n := ⟨0, hn⟩
  have hsSup_ge : ‖c‖ ≤
      sSup ((fun z : ℂ => ‖(Polynomial.C c).eval z‖) '' numericalRange A) := by
    simpa [Polynomial.eval_C] using eval_diag_le_sSup A (Polynomial.C c) i₀
  have hsSup_nn : 0 ≤ sSup ((fun z : ℂ => ‖(Polynomial.C c).eval z‖) '' numericalRange A) :=
    le_trans (norm_nonneg c) hsSup_ge
  linarith

private lemma crouzeix_one (A : Matrix (Fin 1) (Fin 1) ℂ) (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p‖ ≤
      2 * sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A) := by
  let ev0 : Matrix (Fin 1) (Fin 1) ℂ →ₐ[ℂ] ℂ :=
    { toFun := fun M => M 0 0
      map_one' := rfl
      map_mul' := fun M N => by simp [Matrix.mul_apply]
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one] }
  have haeval : (Polynomial.aeval A p) 0 0 = p.eval (A 0 0) :=
    (Polynomial.aeval_algHom_apply ev0 A p).symm
  have hnorm_le : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, ‖M‖ ≤ ‖M 0 0‖ := by
    intro M
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (M 0 0)) (fun u => ?_)
    have hsq1 : ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) M u‖ ^ 2 =
        (‖M 0 0‖ * ‖u‖) ^ 2 := by
      have hL := EuclideanSpace.norm_sq_eq (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) M u)
      have hR := EuclideanSpace.norm_sq_eq u
      rw [Fin.sum_univ_one, toEuclideanCLM_ofLp, Fin.sum_univ_one, norm_mul, mul_pow] at hL
      rw [Fin.sum_univ_one] at hR
      rw [hL, mul_pow, hR]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).mp hsq1.le
  have hsSup_ge : ‖p.eval (A 0 0)‖ ≤ sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A) :=
    eval_diag_le_sSup A p 0
  have hsSup_nn : 0 ≤ sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A) :=
    le_trans (norm_nonneg _) hsSup_ge
  have h1 : ‖Polynomial.aeval A p‖ ≤ ‖p.eval (A 0 0)‖ := by
    simpa [haeval] using hnorm_le (Polynomial.aeval A p)
  linarith

private lemma two_le_of_universalBound {C : ℝ} (hC : UniversalBound C) : 2 ≤ C := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  have hCJ := hC 2 (by decide) J Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.eval_X] at hCJ
  have hJ_norm : (1 : ℝ) ≤ ‖J‖ := by
    let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 (1 : ℂ)
    have he₁ : ‖e₁‖ = 1 := by
      simp [e₁, PiLp.norm_single]
    have hJe₁_sq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) J e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [toEuclideanCLM_ofLp, J, e₁, PiLp.single_apply]
    have hJe₁ : (1 : ℝ) ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) J e₁‖ := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) J e₁)]
    have hop := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) J).le_opNorm e₁
    rw [he₁, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hop
    exact le_trans hJe₁ hop
  have h0_mem : (0 : ℝ) ∈ (fun z : ℂ => ‖z‖) '' numericalRange J := by
    refine ⟨J 0 0, diag_mem_numericalRange J 0, ?_⟩
    simp [J]
  have hbdy : BddAbove ((fun z : ℂ => ‖z‖) '' numericalRange J) := by
    simpa using bddAbove_eval_numericalRange J Polynomial.X
  have hsSup_nn : 0 ≤ sSup ((fun z : ℂ => ‖z‖) '' numericalRange J) :=
    le_csSup hbdy h0_mem
  have hsSup_le : sSup ((fun z : ℂ => ‖z‖) '' numericalRange J) ≤ 1 / 2 := by
    refine csSup_le ⟨0, h0_mem⟩ ?_
    rintro r ⟨z, ⟨u, hu, rfl⟩, rfl⟩
    have hu_sq : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_two] at h
      exact h.symm
    have hinner : inner ℂ u (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) J u) =
        star (u.ofLp 0) * u.ofLp 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, toEuclideanCLM_ofLp, J, mul_comm]
    dsimp only
    rw [hinner, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖u.ofLp 0‖ - ‖u.ofLp 1‖)]
  have hC_pos : 0 < C := by
    by_contra hle
    have hnonpos : C * sSup ((fun z : ℂ => ‖z‖) '' numericalRange J) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) hsSup_nn
    linarith
  have hC_half : C * sSup ((fun z : ℂ => ‖z‖) '' numericalRange J) ≤ C * (1 / 2) :=
    mul_le_mul_of_nonneg_left hsSup_le hC_pos.le
  linarith

def H1 : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (p : Polynomial ℂ),
    1 ≤ p.natDegree →
    BddAbove ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A) →
    ‖Polynomial.aeval A p‖ ≤
      2 * sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A)

def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (p : Polynomial ℂ),
    1 ≤ p.natDegree →
    BddAbove ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A) →
    ‖Polynomial.aeval A p‖ ≤
      2 * sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_crouzeix_conjecture.main := by
  intro h1 h2
  refine ⟨?_, fun C hC => two_le_of_universalBound hC⟩
  intro n hn A p
  by_cases hp0 : p.natDegree = 0
  · exact crouzeix_of_natDegree_eq_zero hn A hp0
  · have hp1 : 1 ≤ p.natDegree := by omega
    by_cases hn1 : n = 1
    · subst hn1
      exact crouzeix_one A p
    · by_cases hn2 : n = 2
      · subst hn2
        exact h1 A p hp1 (bddAbove_eval_numericalRange A p)
      · have hn3 : 3 ≤ n := by omega
        exact h2 n hn3 A p hp1 (bddAbove_eval_numericalRange A p)

end OMA.R_wpc_crouzeix_conjecture_R1
