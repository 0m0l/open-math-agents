import OMAStatements.S_mo_368964
import Mathlib

namespace OMA.Mo368964Proof

open OMA.S_mo_368964
open scoped BigOperators RealInnerProductSpace

/-! ### Part 1: Normed matrix wrapper with a single canonical topology and closedness of `G` -/

private abbrev Idx (n : ℕ) := Fin n ⊕ Unit

/-- A type wrapper around `Matrix (Idx n) (Idx n) ℝ` carrying the single canonical
`L∞`-operator normed ring structure, avoiding topology/norm instance diamonds with
`instTopologicalSpaceMatrix`. -/
private def NormMat (n : ℕ) : Type := Matrix (Idx n) (Idx n) ℝ

private def NormMat.ofMat {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) : NormMat n := M
private def NormMat.toMat {n : ℕ} (M : NormMat n) : Matrix (Idx n) (Idx n) ℝ := M

private noncomputable instance instNormedRingNormMat (n : ℕ) : NormedRing (NormMat n) :=
  open scoped Matrix.Norms.Operator in
  let R : NormedRing (Matrix (Idx n) (Idx n) ℝ) := inferInstance
  { toRing := R.toRing
    toNorm := R.toNorm
    toMetricSpace := R.toMetricSpace
    dist_eq := R.dist_eq
    norm_mul_le := R.norm_mul_le }

private noncomputable instance instNormedAlgebraRealNormMat (n : ℕ) : NormedAlgebra ℝ (NormMat n) :=
  open scoped Matrix.Norms.Operator in
  let A : NormedAlgebra ℝ (Matrix (Idx n) (Idx n) ℝ) := inferInstance
  { toAlgebra := A.toAlgebra
    norm_smul_le := A.norm_smul_le }

private noncomputable instance instNormedAlgebraRatNormMat (n : ℕ) : NormedAlgebra ℚ (NormMat n) :=
  open scoped Matrix.Norms.Operator in
  let A : NormedAlgebra ℚ (Matrix (Idx n) (Idx n) ℝ) := inferInstance
  { toAlgebra := A.toAlgebra
    norm_smul_le := A.norm_smul_le }

private def normMatAlgEquiv (n : ℕ) : NormMat n ≃ₐ[ℝ] Matrix (Idx n) (Idx n) ℝ where
  toFun := NormMat.toMat
  invFun := NormMat.ofMat
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private instance instFiniteDimensionalNormMat (n : ℕ) : FiniteDimensional ℝ (NormMat n) :=
  (normMatAlgEquiv n).toLinearEquiv.symm.finiteDimensional

private instance instCompleteSpaceNormMat (n : ℕ) : CompleteSpace (NormMat n) :=
  FiniteDimensional.complete ℝ (NormMat n)

private instance instProperSpaceNormMat (n : ℕ) : ProperSpace (NormMat n) :=
  FiniteDimensional.proper ℝ (NormMat n)

private noncomputable def normMatCLE (n : ℕ) : NormMat n ≃L[ℝ] Matrix (Idx n) (Idx n) ℝ :=
  (normMatAlgEquiv n).toLinearEquiv.toContinuousLinearEquiv

private lemma normMat_exp {n : ℕ} (L : NormMat n) :
    normMatAlgEquiv n (NormedSpace.exp L) = NormedSpace.exp (normMatAlgEquiv n L) := by
  have hL : NormedSpace.exp L = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • L ^ k :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) L
  have hM : NormedSpace.exp (normMatAlgEquiv n L) =
      ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (normMatAlgEquiv n L) ^ k := by
    rw [NormedSpace.exp_eq_tsum_rat]
    refine tsum_congr fun k => ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    simp
  rw [hL, hM]
  change (normMatCLE n) (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • L ^ k) = _
  rw [(normMatCLE n).map_tsum]
  refine tsum_congr fun k => ?_
  change (normMatAlgEquiv n) (((k.factorial : ℝ)⁻¹) • L ^ k) = _
  rw [map_smul, map_pow]

private lemma isEuclideanMatrix_fromBlocks {n : ℕ}
    {M : Matrix (Idx n) (Idx n) ℝ} (hM : IsEuclideanMatrix n M) :
    M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 1 := by
  rw [← hM.2.1, ← hM.2.2, Matrix.fromBlocks_toBlocks]

private def eucInv {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.fromBlocks M.toBlocks₁₁.transpose (-(M.toBlocks₁₁.transpose * M.toBlocks₁₂)) 0 1

private lemma eucInv_mul {n : ℕ} {M : Matrix (Idx n) (Idx n) ℝ} (hM : IsEuclideanMatrix n M) :
    eucInv M * M = 1 := by
  conv_rhs => rw [← Matrix.fromBlocks_one]
  conv_lhs => arg 2; rw [isEuclideanMatrix_fromBlocks hM]
  simp only [eucInv, Matrix.fromBlocks_multiply]
  have hT : M.toBlocks₁₁.transpose * M.toBlocks₁₁ = 1 := hM.1.1
  simp [hT]

private lemma mul_eucInv {n : ℕ} {M : Matrix (Idx n) (Idx n) ℝ} (hM : IsEuclideanMatrix n M) :
    M * eucInv M = 1 := by
  conv_rhs => rw [← Matrix.fromBlocks_one]
  conv_lhs => arg 1; rw [isEuclideanMatrix_fromBlocks hM]
  simp only [eucInv, Matrix.fromBlocks_multiply]
  have hT : M.toBlocks₁₁ * M.toBlocks₁₁.transpose = 1 := hM.1.2
  have hT2 : M.toBlocks₁₁ * (-(M.toBlocks₁₁.transpose * M.toBlocks₁₂)) + M.toBlocks₁₂ = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hT, Matrix.one_mul, neg_add_cancel]
  simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.zero_mul, zero_add]
  rw [hT, hT2]

private lemma continuous_toBlocks₁₁ {n : ℕ} :
    Continuous (Matrix.toBlocks₁₁ : Matrix (Idx n) (Idx n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inl i))

private lemma continuous_toBlocks₂₁ {n : ℕ} :
    Continuous (Matrix.toBlocks₂₁ : Matrix (Idx n) (Idx n) ℝ → Matrix Unit (Fin n) ℝ) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inr i))

private lemma continuous_toBlocks₂₂ {n : ℕ} :
    Continuous (Matrix.toBlocks₂₂ : Matrix (Idx n) (Idx n) ℝ → Matrix Unit Unit ℝ) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (Sum.inr j)).comp (continuous_apply (Sum.inr i))

private lemma continuous_eucInv {n : ℕ} :
    Continuous (eucInv : Matrix (Idx n) (Idx n) ℝ → Matrix (Idx n) (Idx n) ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      change Continuous fun M : Matrix (Idx n) (Idx n) ℝ => M (Sum.inl b) (Sum.inl a)
      exact (continuous_apply (Sum.inl a)).comp (continuous_apply (Sum.inl b))
    | inr b =>
      change Continuous fun M : Matrix (Idx n) (Idx n) ℝ =>
        -(∑ k : Fin n, M (Sum.inl k) (Sum.inl a) * M (Sum.inl k) (Sum.inr b))
      refine Continuous.neg (continuous_finsetSum _ fun k _ => Continuous.mul ?_ ?_)
      · exact (continuous_apply (Sum.inl a)).comp (continuous_apply (Sum.inl k))
      · exact (continuous_apply (Sum.inr b)).comp (continuous_apply (Sum.inl k))
  | inr a =>
    cases j with
    | inl b => simpa [eucInv, Matrix.fromBlocks] using continuous_const
    | inr b => simpa [eucInv, Matrix.fromBlocks] using continuous_const

private lemma isClosed_val_image {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Idx n) ℝ))
    (hGE : G ≤ euclideanGroup n)
    (hG_closed : IsClosed (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ))) :
    IsClosed (Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ))) := by
  have hhomeo : IsClosed ((normMatCLE n) ⁻¹' (Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)))) ↔
      IsClosed (Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ))) :=
    (normMatCLE n).toHomeomorph.isClosed_preimage
  rw [← hhomeo, ← isSeqClosed_iff_isClosed]
  intro uOp L huOp hlimOp
  let u : ℕ → Matrix (Idx n) (Idx n) ℝ := fun k => normMatCLE n (uOp k)
  let M : Matrix (Idx n) (Idx n) ℝ := normMatCLE n L
  have hlim : Filter.Tendsto u Filter.atTop (nhds M) :=
    (normMatCLE n).continuous.continuousAt.tendsto.comp hlimOp
  have hu : ∀ k, u k ∈ Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) := huOp
  choose g hgG hgval using hu
  have hEu : ∀ k, IsEuclideanMatrix n (u k) := fun k => by
    rw [← hgval k]
    exact hGE (hgG k)
  have hM₁₁_lim : Filter.Tendsto (fun k => (u k).toBlocks₁₁) Filter.atTop (nhds M.toBlocks₁₁) :=
    continuous_toBlocks₁₁.continuousAt.tendsto.comp hlim
  have htrans_cont : Continuous (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp (continuous_apply j)
  have hM₁₁T_lim : Filter.Tendsto (fun k => (u k).toBlocks₁₁.transpose) Filter.atTop
      (nhds M.toBlocks₁₁.transpose) :=
    htrans_cont.continuousAt.tendsto.comp hM₁₁_lim
  have hM₂₁_lim : Filter.Tendsto (fun k => (u k).toBlocks₂₁) Filter.atTop (nhds M.toBlocks₂₁) :=
    continuous_toBlocks₂₁.continuousAt.tendsto.comp hlim
  have hM₂₂_lim : Filter.Tendsto (fun k => (u k).toBlocks₂₂) Filter.atTop (nhds M.toBlocks₂₂) :=
    continuous_toBlocks₂₂.continuousAt.tendsto.comp hlim
  have hM_euc : IsEuclideanMatrix n M := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have h1 : Filter.Tendsto
          (fun k => (u k).toBlocks₁₁.transpose * (u k).toBlocks₁₁)
          Filter.atTop (nhds (M.toBlocks₁₁.transpose * M.toBlocks₁₁)) :=
        hM₁₁T_lim.mul hM₁₁_lim
      have h2 : (fun k => (u k).toBlocks₁₁.transpose * (u k).toBlocks₁₁) = fun _ => 1 := by
        funext k; exact (hEu k).1.1
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · have h1 : Filter.Tendsto
          (fun k => (u k).toBlocks₁₁ * (u k).toBlocks₁₁.transpose)
          Filter.atTop (nhds (M.toBlocks₁₁ * M.toBlocks₁₁.transpose)) :=
        hM₁₁_lim.mul hM₁₁T_lim
      have h2 : (fun k => (u k).toBlocks₁₁ * (u k).toBlocks₁₁.transpose) = fun _ => 1 := by
        funext k; exact (hEu k).1.2
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · have h2 : (fun k => (u k).toBlocks₂₁) = fun _ => 0 := by
        funext k; exact (hEu k).2.1
      rw [h2] at hM₂₁_lim
      exact tendsto_nhds_unique hM₂₁_lim tendsto_const_nhds
    · have h2 : (fun k => (u k).toBlocks₂₂) = fun _ => 1 := by
        funext k; exact (hEu k).2.2
      rw [h2] at hM₂₂_lim
      exact tendsto_nhds_unique hM₂₂_lim tendsto_const_nhds
  let gM : Matrix.GeneralLinearGroup (Idx n) ℝ :=
    ⟨M, eucInv M, mul_eucInv hM_euc, eucInv_mul hM_euc⟩
  have hinv_eq : ∀ k, (g k)⁻¹.val = eucInv (u k) := fun k => by
    have hmul := eucInv_mul (hEu k)
    have h1 : eucInv (u k) * (g k).val * (g k)⁻¹.val = (g k)⁻¹.val := by
      rw [hgval k, hmul, Matrix.one_mul]
    have h2 : (g k).val * (g k)⁻¹.val = 1 := (g k).mul_inv
    rw [Matrix.mul_assoc, h2, Matrix.mul_one] at h1
    exact h1.symm
  have hinv_lim : Filter.Tendsto (fun k => (g k)⁻¹.val) Filter.atTop (nhds gM⁻¹.val) := by
    have h1 : (fun k => (g k)⁻¹.val) = fun k => eucInv (u k) := funext hinv_eq
    rw [h1]
    exact continuous_eucInv.continuousAt.tendsto.comp hlim
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds gM) := by
    rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
    have hval_lim : Filter.Tendsto (fun k => (g k).val) Filter.atTop (nhds gM.val) := by
      simpa [hgval] using hlim
    exact hval_lim.prodMk_nhds (MulOpposite.continuous_op.continuousAt.tendsto.comp hinv_lim)
  have hgM_mem : gM ∈ G := hG_closed.mem_of_tendsto hg_lim (Filter.Eventually.of_forall hgG)
  exact ⟨gM, hgM_mem, rfl⟩

/-! ### Part 2: Cartan's Closed Connected Subgroup Generation Lemma (`G = ⟨exp(𝔤)⟩`) -/

private lemma exists_radius_exp_inter_eq_zero {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Idx n) ℝ))
    (hG_mat_closed : IsClosed (Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ))))
    (𝔤_sub : Submodule ℝ (Matrix (Idx n) (Idx n) ℝ))
    (h𝔤 : ∀ X, X ∈ 𝔤_sub ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈
      Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)))
    (𝔪_mat : Submodule ℝ (Matrix (Idx n) (Idx n) ℝ))
    (hdisj : ∀ Y ∈ 𝔪_mat, Y ∈ 𝔤_sub → Y = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ Y : NormMat n, normMatAlgEquiv n Y ∈ 𝔪_mat → ‖Y‖ < r →
      normMatAlgEquiv n (NormedSpace.exp Y) ∈
        Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) → Y = 0 := by
  have hG_op_closed : IsClosed
      ((normMatAlgEquiv n) ⁻¹' (Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)))) :=
    hG_mat_closed.preimage (normMatCLE n).continuous
  let 𝔪_set : Set (NormMat n) := (normMatAlgEquiv n) ⁻¹' (𝔪_mat : Set (Matrix (Idx n) (Idx n) ℝ))
  have h𝔪_closed : IsClosed 𝔪_set :=
    𝔪_mat.closed_of_finiteDimensional.preimage (normMatCLE n).continuous
  by_contra h
  push Not at h
  have hseq : ∀ k : ℕ, ∃ Y : NormMat n, Y ∈ 𝔪_set ∧ ‖Y‖ < 1 / ((k : ℝ) + 1) ∧
      normMatAlgEquiv n (NormedSpace.exp Y) ∈
        Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) ∧ Y ≠ 0 := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact h (1 / ((k : ℝ) + 1)) hk
  choose Y hYm hYnorm hYexp hYne using hseq
  let u : ℕ → NormMat n := fun k => (‖Y k‖)⁻¹ • Y k
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : NormMat n) 1 ∩ 𝔪_set := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hYne k))
    · change normMatAlgEquiv n ((‖Y k‖)⁻¹ • Y k) ∈ 𝔪_mat
      rw [map_smul]
      exact 𝔪_mat.smul_mem _ (hYm k)
  have hcomp : IsCompact (Metric.sphere (0 : NormMat n) 1 ∩ 𝔪_set) :=
    (isCompact_sphere (0 : NormMat n) 1).inter_right h𝔪_closed
  obtain ⟨Z, ⟨hZsphere, hZm⟩, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hu_mem
  have hZnorm : ‖Z‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hZsphere
  have hZne : Z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hZnorm
    norm_num at hZnorm
  have hZ_in_g : normMatAlgEquiv n Z ∈ 𝔤_sub := by
    rw [h𝔤]
    intro t
    let m : ℕ → ℤ := fun k => Int.floor (t / ‖Y (φ k)‖)
    have hYφ_pos : ∀ k, 0 < ‖Y (φ k)‖ := fun k => norm_pos_iff.mpr (hYne (φ k))
    have hYφ_tendsto : Filter.Tendsto (fun k => ‖Y (φ k)‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => (hYnorm (φ k)).le) ?_
      have h1 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp hφ_mono.tendsto_atTop
    have hcoef_tendsto : Filter.Tendsto (fun k => (m k : ℝ) * ‖Y (φ k)‖) Filter.atTop (nhds t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [Metric.tendsto_atTop] at hYφ_tendsto
      obtain ⟨N, hN⟩ := hYφ_tendsto ε hε
      refine ⟨N, fun k hk => ?_⟩
      have hlt : ‖Y (φ k)‖ < ε := by
        simpa [Real.dist_eq, abs_of_pos (hYφ_pos k)] using hN k hk
      have hfl1 : (m k : ℝ) ≤ t / ‖Y (φ k)‖ := Int.floor_le _
      have hfl2 : t / ‖Y (φ k)‖ - 1 < (m k : ℝ) := Int.sub_one_lt_floor _
      have hpos := hYφ_pos k
      have hb1 : (m k : ℝ) * ‖Y (φ k)‖ ≤ t := (le_div_iff₀ hpos).mp hfl1
      have hb2 : t - ‖Y (φ k)‖ < (m k : ℝ) * ‖Y (φ k)‖ := by
        have := (mul_lt_mul_iff_left₀ hpos).mpr hfl2
        have hcalc : (t / ‖Y (φ k)‖ - 1) * ‖Y (φ k)‖ = t - ‖Y (φ k)‖ := by
          field_simp [hpos.ne']
        linarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hsmul_eq : ∀ k, ((m k : ℝ) * ‖Y (φ k)‖) • u (φ k) = (m k) • Y (φ k) := by
      intro k
      have hpos : ‖Y (φ k)‖ ≠ 0 := (hYφ_pos k).ne'
      change ((m k : ℝ) * ‖Y (φ k)‖) • ((‖Y (φ k)‖)⁻¹ • Y (φ k)) = _
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpos, mul_one, ← Int.cast_smul_eq_zsmul ℝ]
    have hseq_lim : Filter.Tendsto (fun k => (m k) • Y (φ k))
        Filter.atTop (nhds (t • Z)) := by
      have h1 := hcoef_tendsto.smul hφ_lim
      rw [← funext hsmul_eq]
      exact h1
    have hexp_lim : Filter.Tendsto
        (fun k => NormedSpace.exp ((m k) • Y (φ k)))
        Filter.atTop (nhds (NormedSpace.exp (t • Z))) :=
      (NormedSpace.exp_continuous (𝔸 := NormMat n)).continuousAt.tendsto.comp hseq_lim
    have hexp_mem : ∀ k, NormedSpace.exp ((m k) • Y (φ k)) ∈
        (normMatAlgEquiv n) ⁻¹' (Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ))) := by
      intro k
      rw [Set.mem_preimage, normMat_exp, map_zsmul, Matrix.exp_zsmul, ← normMat_exp]
      obtain ⟨gk, hgkG, hgkval⟩ := hYexp (φ k)
      refine ⟨gk ^ (m k), G.zpow_mem hgkG (m k), ?_⟩
      rw [← hgkval]
      cases hmk : m k with
      | ofNat j =>
        simp [zpow_natCast]
      | negSucc j =>
        simp only [zpow_negSucc]
        rw [Matrix.nonsing_inv_eq_ringInverse]
        change ((gk ^ (j + 1))⁻¹).val = Ring.inverse ((gk ^ (j + 1)).val)
        exact (Ring.inverse_unit (gk ^ (j + 1))).symm
    have hmem_op := hG_op_closed.mem_of_tendsto hexp_lim (Filter.Eventually.of_forall hexp_mem)
    rw [Set.mem_preimage, normMat_exp, map_smul] at hmem_op
    exact hmem_op
  exact hZne ((normMatAlgEquiv n).injective (by rw [map_zero]; exact hdisj _ hZm hZ_in_g))

private lemma subgroup_le_closure_exp {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Idx n) ℝ))
    (hGE : G ≤ euclideanGroup n)
    (hG_closed : IsClosed (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)))
    (hG_conn : IsConnected (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)))
    (𝔤_sub : Submodule ℝ (Matrix (Idx n) (Idx n) ℝ))
    (h𝔤 : ∀ X, X ∈ 𝔤_sub ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈
      Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ))) :
    G ≤ Subgroup.closure
      {u : Matrix.GeneralLinearGroup (Idx n) ℝ | ∃ X ∈ 𝔤_sub, u.val = NormedSpace.exp X} := by
  let H : Subgroup (Matrix.GeneralLinearGroup (Idx n) ℝ) :=
    Subgroup.closure {u | ∃ X ∈ 𝔤_sub, u.val = NormedSpace.exp X}
  have hG_mat_closed := isClosed_val_image G hGE hG_closed
  obtain ⟨𝔪_mat, hcompl⟩ := Submodule.exists_isCompl 𝔤_sub
  let d₁ := Module.finrank ℝ 𝔤_sub
  let d₂ := Module.finrank ℝ 𝔪_mat
  let b₁ : Module.Basis (Fin d₁) ℝ 𝔤_sub := Module.finBasis ℝ 𝔤_sub
  let b₂ : Module.Basis (Fin d₂) ℝ 𝔪_mat := Module.finBasis ℝ 𝔪_mat
  let eProd : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃ₗ[ℝ] (↥𝔤_sub × ↥𝔪_mat) :=
    b₁.equivFun.symm.prodCongr b₂.equivFun.symm
  let eLin : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃ₗ[ℝ] NormMat n :=
    (eProd.trans (Submodule.prodEquivOfIsCompl 𝔤_sub 𝔪_mat hcompl)).trans
      (normMatAlgEquiv n).toLinearEquiv.symm
  let e : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃L[ℝ] NormMat n := eLin.toContinuousLinearEquiv
  let p1 : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) →L[ℝ] NormMat n :=
    ((normMatAlgEquiv n).toLinearEquiv.symm.toLinearMap.comp
      (𝔤_sub.subtype.comp (b₁.equivFun.symm.toLinearMap.comp
        (LinearMap.fst ℝ (Fin d₁ → ℝ) (Fin d₂ → ℝ))))).toContinuousLinearMap
  let p2 : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) →L[ℝ] NormMat n :=
    ((normMatAlgEquiv n).toLinearEquiv.symm.toLinearMap.comp
      (𝔪_mat.subtype.comp (b₂.equivFun.symm.toLinearMap.comp
        (LinearMap.snd ℝ (Fin d₁ → ℝ) (Fin d₂ → ℝ))))).toContinuousLinearMap
  let F : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) → NormMat n :=
    fun p => NormedSpace.exp (p1 p) * NormedSpace.exp (p2 p)
  have hF_deriv : HasStrictFDerivAt F (e : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) →L[ℝ] NormMat n) 0 := by
    have hexp1 : HasStrictFDerivAt NormedSpace.exp (1 : NormMat n →L[ℝ] NormMat n) (p1 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    have hexp2 : HasStrictFDerivAt NormedSpace.exp (1 : NormMat n →L[ℝ] NormMat n) (p2 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    have h1 := hexp1.comp (0 : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) p1.hasStrictFDerivAt
    have h2 := hexp2.comp (0 : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) p2.hasStrictFDerivAt
    have hmul : HasStrictFDerivAt F
        (NormedSpace.exp (p1 0) • (1 : NormMat n →L[ℝ] NormMat n).comp p2 +
          MulOpposite.op (NormedSpace.exp (p2 0)) • (1 : NormMat n →L[ℝ] NormMat n).comp p1) 0 :=
      h1.mul' h2
    have heq : NormedSpace.exp (p1 0) • (1 : NormMat n →L[ℝ] NormMat n).comp p2 +
        MulOpposite.op (NormedSpace.exp (p2 0)) • (1 : NormMat n →L[ℝ] NormMat n).comp p1 =
        (e : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) →L[ℝ] NormMat n) := by
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
      have hp10 : p1 0 = 0 := map_zero p1
      have hp20 : p2 0 = 0 := map_zero p2
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        one_apply_eq_self, hp10, hp20,
        NormedSpace.exp_zero, smul_eq_mul, one_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, mul_one]
      rw [add_comm]
      change p1 (x, y) + p2 (x, y) =
        (normMatAlgEquiv n).symm ((b₁.equivFun.symm x : Matrix (Idx n) (Idx n) ℝ) +
          (b₂.equivFun.symm y : Matrix (Idx n) (Idx n) ℝ))
      rw [map_add]
      rfl
    rw [← heq]
    exact hmul
  let φ := hF_deriv.toOpenPartialHomeomorph F
  have hdisj : ∀ Y ∈ 𝔪_mat, Y ∈ 𝔤_sub → Y = 0 := by
    intro Y hYm hYg
    have hmem : Y ∈ 𝔤_sub ⊓ 𝔪_mat := ⟨hYg, hYm⟩
    rw [hcompl.disjoint.eq_bot] at hmem
    exact hmem
  obtain ⟨r, hr_pos, hr_prop⟩ :=
    exists_radius_exp_inter_eq_zero G hG_mat_closed 𝔤_sub h𝔤 𝔪_mat hdisj
  let W : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) := φ.source ∩ {p | ‖p2 p‖ < r}
  have hW_open : IsOpen W :=
    φ.open_source.inter (isOpen_lt (continuous_norm.comp p2.continuous) continuous_const)
  have h0_mem_W : (0 : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ∈ W := by
    refine ⟨hF_deriv.mem_toOpenPartialHomeomorph_source, ?_⟩
    simpa [map_zero] using hr_pos
  have hV_op_open : IsOpen (φ '' W) := φ.isOpen_image_of_subset_source hW_open Set.inter_subset_left
  have hV_open : IsOpen ((normMatCLE n) '' (φ '' W)) :=
    (normMatCLE n).toHomeomorph.isOpenMap _ hV_op_open
  have h1_mem_V : (1 : Matrix (Idx n) (Idx n) ℝ) ∈ (normMatCLE n) '' (φ '' W) := by
    refine ⟨1, ⟨0, h0_mem_W, ?_⟩, ?_⟩
    · change F 0 = 1
      simp only [F, map_zero, NormedSpace.exp_zero, mul_one]
    · exact (normMatAlgEquiv n).map_one
  let U : Set (Matrix.GeneralLinearGroup (Idx n) ℝ) :=
    Units.val ⁻¹' ((normMatCLE n) '' (φ '' W))
  have hU_open : IsOpen U := hV_open.preimage Units.continuous_val
  have h1_mem_U : (1 : Matrix.GeneralLinearGroup (Idx n) ℝ) ∈ U := h1_mem_V
  have hUG_sub_H : U ∩ (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) ⊆
      (H : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) := by
    rintro g ⟨hgU, hgG⟩
    obtain ⟨L, ⟨p, ⟨_, hYlt⟩, hFxy⟩, hLg⟩ := hgU
    change NormedSpace.exp (p1 p) * NormedSpace.exp (p2 p) = L at hFxy
    have hp1_mem : normMatAlgEquiv n (p1 p) ∈ 𝔤_sub := (b₁.equivFun.symm p.1).2
    have hp2_mem : normMatAlgEquiv n (p2 p) ∈ 𝔪_mat := (b₂.equivFun.symm p.2).2
    have hMat_eq : normMatAlgEquiv n (NormedSpace.exp (p1 p)) *
        normMatAlgEquiv n (NormedSpace.exp (p2 p)) = g.val := by
      rw [← map_mul, hFxy]
      exact hLg
    have hX_mem : normMatAlgEquiv n (NormedSpace.exp (p1 p)) ∈
        Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) := by
      rw [normMat_exp]
      have := (h𝔤 (normMatAlgEquiv n (p1 p))).mp hp1_mem 1
      simpa using this
    obtain ⟨gx, hgxG, hgxval⟩ := hX_mem
    have hY_mem : normMatAlgEquiv n (NormedSpace.exp (p2 p)) ∈
        Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) := by
      refine ⟨gx⁻¹ * g, G.mul_mem (G.inv_mem hgxG) hgG, ?_⟩
      change (gx⁻¹).val * g.val = _
      rw [← hMat_eq, ← Matrix.mul_assoc, ← hgxval]
      have : (gx⁻¹).val * gx.val = 1 := gx.inv_mul
      rw [this, Matrix.one_mul]
    have hY0 : p2 p = 0 := hr_prop (p2 p) hp2_mem hYlt hY_mem
    have hg_eq : g.val = NormedSpace.exp (normMatAlgEquiv n (p1 p)) := by
      rw [← hMat_eq, hY0, NormedSpace.exp_zero, map_one, Matrix.mul_one, normMat_exp]
    exact Subgroup.subset_closure ⟨normMatAlgEquiv n (p1 p), hp1_mem, hg_eq⟩
  let O₁ : Set (Matrix.GeneralLinearGroup (Idx n) ℝ) :=
    ⋃ h ∈ (H : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)), (fun x => h * x) '' U
  let O₂ : Set (Matrix.GeneralLinearGroup (Idx n) ℝ) :=
    ⋃ g ∈ (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) \ (H : Set _), (fun x => g * x) '' U
  have hO₁_open : IsOpen O₁ := isOpen_biUnion fun h _ => (Homeomorph.mulLeft h).isOpenMap U hU_open
  have hO₂_open : IsOpen O₂ := isOpen_biUnion fun g _ => (Homeomorph.mulLeft g).isOpenMap U hU_open
  have hG_sub : (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) ⊆ O₁ ∪ O₂ := by
    intro g hgG
    by_cases hgH : g ∈ H
    · left
      exact Set.mem_biUnion hgH ⟨1, h1_mem_U, mul_one g⟩
    · right
      exact Set.mem_biUnion ⟨hgG, hgH⟩ ⟨1, h1_mem_U, mul_one g⟩
  have hdisj_G : (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) ∩ (O₁ ∩ O₂) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxG, hxO₁, hxO₂⟩
    rcases Set.mem_iUnion₂.mp hxO₁ with ⟨h, hhH, u₁, hu₁U, hhu₁⟩
    rcases Set.mem_iUnion₂.mp hxO₂ with ⟨g, ⟨hgG, hgnotH⟩, u₂, hu₂U, hgu₂⟩
    have hH_le_G : H ≤ G := by
      rw [Subgroup.closure_le]
      rintro u ⟨X, hXg, huval⟩
      obtain ⟨gu, hguG, hguval⟩ := (h𝔤 X).mp hXg 1
      have : u = gu := Units.ext (by simpa [huval] using hguval.symm)
      exact this ▸ hguG
    have hu₁G : u₁ ∈ G := by
      have : u₁ = h⁻¹ * x := eq_inv_mul_of_mul_eq hhu₁
      rw [this]
      exact G.mul_mem (G.inv_mem (hH_le_G hhH)) hxG
    have hu₁H : u₁ ∈ H := hUG_sub_H ⟨hu₁U, hu₁G⟩
    have hxH : x ∈ H := by
      rw [← hhu₁]
      exact H.mul_mem hhH hu₁H
    have hu₂G : u₂ ∈ G := by
      have : u₂ = g⁻¹ * x := eq_inv_mul_of_mul_eq hgu₂
      rw [this]
      exact G.mul_mem (G.inv_mem hgG) hxG
    have hu₂H : u₂ ∈ H := hUG_sub_H ⟨hu₂U, hu₂G⟩
    have hgH : g ∈ H := by
      have : g = x * u₂⁻¹ := eq_mul_inv_of_mul_eq hgu₂
      rw [this]
      exact H.mul_mem hxH (H.inv_mem hu₂H)
    exact hgnotH hgH
  have h1_in_GO₁ : ((G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) ∩ O₁).Nonempty :=
    ⟨1, G.one_mem, Set.mem_biUnion H.one_mem ⟨1, h1_mem_U, mul_one 1⟩⟩
  have hGO₂_empty : (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) ∩ O₂ = ∅ := by
    by_contra hne
    have hne' : ((G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) ∩ O₂).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne
    have hcontra := hG_conn.isPreconnected O₁ O₂ hO₁_open hO₂_open hG_sub h1_in_GO₁ hne'
    rw [hdisj_G] at hcontra
    exact Set.not_nonempty_empty hcontra
  intro g hgG
  by_contra hgnotH
  have hgO₂ : g ∈ O₂ := Set.mem_biUnion ⟨hgG, hgnotH⟩ ⟨1, h1_mem_U, mul_one g⟩
  have : g ∈ (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)) ∩ O₂ := ⟨hgG, hgO₂⟩
  rw [hGO₂_empty] at this
  exact this

/-! ### Part 3: Block form of Lie algebra elements `X ∈ 𝔤` -/

private lemma hasDerivAt_exp_smul_entry_zero {n : ℕ}
    (X : Matrix (Idx n) (Idx n) ℝ) (i j : Idx n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) i j) (X i j) 0 := by
  let L : NormMat n := (normMatAlgEquiv n).symm X
  have h1 : HasFDerivAt (fun A : NormMat n => NormedSpace.exp A)
      (ContinuousLinearMap.id ℝ (NormMat n)) ((0 : ℝ) • L) := by
    rw [zero_smul]
    exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := NormMat n)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t • L) L 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const L
  have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
  let evalIJ : NormMat n →L[ℝ] ℝ :=
    (LinearMap.mk (⟨fun A : NormMat n => normMatAlgEquiv n A i j, fun _ _ => rfl⟩)
      (fun c A => by
        change normMatAlgEquiv n (c • A) i j = c * normMatAlgEquiv n A i j
        rw [map_smul]; rfl)).toContinuousLinearMap
  have h4 := evalIJ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  have hfun : (fun t : ℝ => evalIJ (NormedSpace.exp (t • L))) =
      fun t : ℝ => NormedSpace.exp (t • X) i j := by
    funext t
    change normMatAlgEquiv n (NormedSpace.exp (t • L)) i j = _
    rw [normMat_exp, map_smul]
    rfl
  rw [hasDerivAt_iff_tendsto_slope_zero] at h4 ⊢
  have hpt : ∀ t : ℝ,
      t⁻¹ • ((evalIJ ∘ (fun A => NormedSpace.exp A) ∘ (fun t : ℝ => t • L)) t -
        (evalIJ ∘ (fun A => NormedSpace.exp A) ∘ (fun t : ℝ => t • L)) 0) =
      t⁻¹ • (NormedSpace.exp (t • X) i j - NormedSpace.exp ((0 : ℝ) • X) i j) := by
    intro t
    simp only [Function.comp_def, smul_eq_mul]
    rw [congrFun hfun t, congrFun hfun 0]
  have hlim_eq : evalIJ ((ContinuousLinearMap.id ℝ (NormMat n)) L) = X i j := rfl
  rw [← hlim_eq]
  exact h4.congr fun t => by simp only [zero_add]; exact hpt t

private lemma lie_mem_block_form {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Idx n) ℝ))
    (hGE : G ≤ euclideanGroup n)
    {X : Matrix (Idx n) (Idx n) ℝ}
    (hX : ∀ t : ℝ, NormedSpace.exp (t • X) ∈
      Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ))) :
    X.toBlocks₁₁.transpose = -X.toBlocks₁₁ ∧ X.toBlocks₂₁ = 0 ∧ X.toBlocks₂₂ = 0 := by
  have hE : ∀ t : ℝ, IsEuclideanMatrix n (NormedSpace.exp (t • X)) := by
    intro t
    obtain ⟨g, hgG, hgval⟩ := hX t
    rw [← hgval]
    exact hGE hgG
  have hentry := hasDerivAt_exp_smul_entry_zero X
  have h21 : X.toBlocks₂₁ = 0 := by
    ext i j
    have hconst : (fun t : ℝ => NormedSpace.exp (t • X) (Sum.inr i) (Sum.inl j)) = fun _ => 0 := by
      funext t
      have := (hE t).2.1
      exact congrFun (congrFun this i) j
    have hd := hentry (Sum.inr i) (Sum.inl j)
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const 0 0)
  have h22 : X.toBlocks₂₂ = 0 := by
    ext i j
    have hconst : (fun t : ℝ => NormedSpace.exp (t • X) (Sum.inr i) (Sum.inr j)) =
        fun _ => (1 : Matrix Unit Unit ℝ) i j := by
      funext t
      have := (hE t).2.2
      exact congrFun (congrFun this i) j
    have hd := hentry (Sum.inr i) (Sum.inr j)
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const 0 _)
  have h11 : X.toBlocks₁₁.transpose = -X.toBlocks₁₁ := by
    ext i j
    have hprod : (fun t : ℝ =>
        ∑ k : Fin n, NormedSpace.exp (t • X) (Sum.inl k) (Sum.inl i) *
          NormedSpace.exp (t • X) (Sum.inl k) (Sum.inl j)) =
        fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      funext t
      have hT := (hE t).1.1
      have hij := congrFun (congrFun hT i) j
      simpa [Matrix.mul_apply, Matrix.toBlocks₁₁] using hij
    have hd_sum : HasDerivAt
        (fun t : ℝ => ∑ k : Fin n,
          NormedSpace.exp (t • X) (Sum.inl k) (Sum.inl i) *
            NormedSpace.exp (t • X) (Sum.inl k) (Sum.inl j))
        (∑ k : Fin n,
          (X (Sum.inl k) (Sum.inl i) * NormedSpace.exp ((0 : ℝ) • X) (Sum.inl k) (Sum.inl j) +
           NormedSpace.exp ((0 : ℝ) • X) (Sum.inl k) (Sum.inl i) * X (Sum.inl k) (Sum.inl j)))
        0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hentry (Sum.inl k) (Sum.inl i)).mul (hentry (Sum.inl k) (Sum.inl j))
    rw [hprod] at hd_sum
    have hzero := hd_sum.unique (hasDerivAt_const 0 _)
    have hexp0 : NormedSpace.exp ((0 : ℝ) • X) = 1 := by simp [NormedSpace.exp_zero]
    rw [hexp0] at hzero
    have hsimp : (∑ k : Fin n,
        (X (Sum.inl k) (Sum.inl i) * (1 : Matrix (Idx n) (Idx n) ℝ) (Sum.inl k) (Sum.inl j) +
         (1 : Matrix (Idx n) (Idx n) ℝ) (Sum.inl k) (Sum.inl i) * X (Sum.inl k) (Sum.inl j))) =
        X (Sum.inl j) (Sum.inl i) + X (Sum.inl i) (Sum.inl j) := by
      rw [Finset.sum_add_distrib]
      have s1 : (∑ k : Fin n,
          X (Sum.inl k) (Sum.inl i) * (1 : Matrix (Idx n) (Idx n) ℝ) (Sum.inl k) (Sum.inl j)) =
          X (Sum.inl j) (Sum.inl i) := by
        simp [Matrix.one_apply]
      have s2 : (∑ k : Fin n,
          (1 : Matrix (Idx n) (Idx n) ℝ) (Sum.inl k) (Sum.inl i) * X (Sum.inl k) (Sum.inl j)) =
          X (Sum.inl i) (Sum.inl j) := by
        simp [Matrix.one_apply]
      rw [s1, s2]
    rw [hsimp] at hzero
    change X (Sum.inl j) (Sum.inl i) = -X (Sum.inl i) (Sum.inl j)
    linarith
  exact ⟨h11, h21, h22⟩

/-! ### Part 4: Pure Linear Algebra / Casimir Operator Proof -/

private lemma derivedSeries_one_eq_top_of_isSemisimple {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [LieAlgebra.IsSemisimple ℝ L] :
    LieAlgebra.derivedSeries ℝ L 1 = ⊤ := by
  rw [eq_top_iff, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := ℝ) (L := L)]
  refine sSup_le ?_
  intro I hI
  have hle : ⁅I, I⁆ ≤ I := LieSubmodule.lie_le_right I I
  rcases hI.le_iff.mp hle with hbot | heq
  · exfalso
    apply LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI
    constructor
    intro x y
    ext
    have hmem : ⁅(x : L), (y : L)⁆ ∈ ⁅I, I⁆ := LieSubmodule.lie_mem_lie x.2 y.2
    rw [hbot] at hmem
    exact hmem
  · rw [← heq]
    change ⁅I, I⁆ ≤ ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆
    rw [LieSubmodule.lie_le_iff]
    intro x _ y _
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

private lemma exists_fixed_point_of_semisimple {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Idx n) ℝ))
    (hGE : G ≤ euclideanGroup n)
    (𝔤 : @LieSubalgebra ℝ (Matrix (Idx n) (Idx n) ℝ) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈
      Units.val '' (G : Set (Matrix.GeneralLinearGroup (Idx n) ℝ)))
    (hss : @LieAlgebra.IsSemisimple ℝ 𝔤 _ _ _) :
    ∃ x₀ : Fin n → ℝ, ∀ X ∈ 𝔤,
      X.mulVec (Sum.elim x₀ (fun _ => 1)) = 0 := by
  let _ : LieRing (Matrix (Idx n) (Idx n) ℝ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ (Matrix (Idx n) (Idx n) ℝ) := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := LieAlgebra.ofAssociativeAlgebra
  have _ : LieAlgebra.IsSemisimple ℝ 𝔤 := hss
  have hblock : ∀ X : 𝔤,
      X.1.toBlocks₁₁.transpose = -X.1.toBlocks₁₁ ∧
        X.1.toBlocks₂₁ = 0 ∧ X.1.toBlocks₂₂ = 0 :=
    fun X => lie_mem_block_form G hGE ((h𝔤 X.1).mp X.2)
  have hfrom : ∀ X : 𝔤, X.1 = Matrix.fromBlocks X.1.toBlocks₁₁ X.1.toBlocks₁₂ 0 0 := by
    intro X
    have hb := hblock X
    rw [← hb.2.1, ← hb.2.2, Matrix.fromBlocks_toBlocks]
  have hmul_blocks : ∀ X Y : 𝔤,
      X.1 * Y.1 = Matrix.fromBlocks
        (X.1.toBlocks₁₁ * Y.1.toBlocks₁₁)
        (X.1.toBlocks₁₁ * Y.1.toBlocks₁₂) 0 0 := by
    intro X Y
    conv_lhs => rw [hfrom X, hfrom Y, Matrix.fromBlocks_multiply]
    simp
  -- Projection `π : 𝔤 →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ`
  let π : 𝔤 →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun X => X.1.toBlocks₁₁
      map_add' := fun X Y => by ext i j; rfl
      map_smul' := fun c X => by ext i j; rfl
      map_lie' := fun {X Y} => by
        change (X.1 * Y.1 - Y.1 * X.1).toBlocks₁₁ =
          X.1.toBlocks₁₁ * Y.1.toBlocks₁₁ - Y.1.toBlocks₁₁ * X.1.toBlocks₁₁
        ext i j
        change (X.1 * Y.1 - Y.1 * X.1) (Sum.inl i) (Sum.inl j) = _
        rw [Matrix.sub_apply, hmul_blocks X Y, hmul_blocks Y X]
        simp [Matrix.fromBlocks] }
  -- `ker π` is an abelian ideal of `𝔤`, hence `⊥` by semisimplicity
  have hπ_inj : Function.Injective π := by
    rw [← LieHom.ker_eq_bot]
    have htriv : LieAlgebra.HasTrivialRadical ℝ 𝔤 := inferInstance
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals] at htriv
    apply htriv π.ker
    constructor
    intro X Y
    ext : 2
    have hX0 : X.1.1.toBlocks₁₁ = 0 := X.2
    have hY0 : Y.1.1.toBlocks₁₁ = 0 := Y.2
    change X.1.1 * Y.1.1 - Y.1.1 * X.1.1 = 0
    rw [hmul_blocks X.1 Y.1, hmul_blocks Y.1 X.1, hX0, hY0]
    simp
  -- Embed `𝔤` into `EuclideanSpace ℝ (Fin n × Fin n)` via `π`
  let φ : 𝔤 →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
    { toFun := fun X => WithLp.toLp 2 (fun p : Fin n × Fin n => (π X) p.1 p.2)
      map_add' := fun X Y => by ext ⟨i, j⟩; rfl
      map_smul' := fun c X => by ext ⟨i, j⟩; rfl }
  have hφ_inj : Function.Injective φ := by
    intro X Y hXY
    apply hπ_inj
    ext i j
    exact congrFun (congrArg WithLp.ofLp hXY) (i, j)
  -- Inner product formula: `⟪φ X, φ Y⟫ = -trace (π X * π Y)`
  have hinner_trace : ∀ X Y : 𝔤, ⟪φ X, φ Y⟫ = -Matrix.trace (π X * π Y) := by
    intro X Y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fintype.sum_prod_type]
    have htr : Matrix.trace (π X * π Y) = ∑ i : Fin n, ∑ j : Fin n, (π X) i j * (π Y) j i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hskew : (π Y) j i = -(π Y) i j := congrFun (congrFun (hblock Y).1 i) j
    change (π Y) i j * (π X) i j = -((π X) i j * (π Y) j i)
    rw [hskew]
    ring
  -- `𝔤`-invariance of `B(X, Y) = ⟪φ X, φ Y⟫`
  have hinner_inv : ∀ Z X Y : 𝔤, ⟪φ ⁅Z, X⁆, φ Y⟫ = -⟪φ X, φ ⁅Z, Y⁆⟫ := by
    intro Z X Y
    rw [hinner_trace, hinner_trace, LieHom.map_lie, LieHom.map_lie]
    change -Matrix.trace ((π Z * π X - π X * π Z) * π Y) =
      -(-Matrix.trace (π X * (π Z * π Y - π Y * π Z)))
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
    have hcyc : Matrix.trace (π Z * (π X * π Y)) = Matrix.trace (π X * (π Y * π Z)) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    linarith
  -- Construct an orthonormal basis of `𝔤` w.r.t. `B`
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n)) := LinearMap.range φ
  let e : 𝔤 ≃ₗ[ℝ] W := LinearEquiv.ofInjective φ hφ_inj
  let d := Module.finrank ℝ W
  let bW : OrthonormalBasis (Fin d) ℝ W := stdOrthonormalBasis ℝ W
  let b : Fin d → 𝔤 := fun i => e.symm (bW i)
  have hφb : ∀ i, φ (b i) = (bW i : EuclideanSpace ℝ (Fin n × Fin n)) := by
    intro i
    change (e (e.symm (bW i)) : EuclideanSpace ℝ (Fin n × Fin n)) = _
    rw [LinearEquiv.apply_symm_apply]
  have hrepr : ∀ Z : 𝔤, Z = ∑ j : Fin d, ⟪φ Z, φ (b j)⟫ • b j := by
    intro Z
    apply e.injective
    rw [map_sum]
    have h1 := (bW.sum_repr (e Z)).symm
    refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul, LinearEquiv.apply_symm_apply, OrthonormalBasis.repr_apply_apply,
      real_inner_comm]
    congr 1
    rw [hφb j]
    rfl
  -- Define the Casimir matrix `C = ∑ i, (b i).1 * (b i).1`
  let C : Matrix (Idx n) (Idx n) ℝ := ∑ i : Fin d, (b i).1 * (b i).1
  -- Fact 1: `C` commutes with every `Y ∈ 𝔤`
  have hC_comm : ∀ Y : 𝔤, Y.1 * C = C * Y.1 := by
    intro Y
    have hdiff : Y.1 * C - C * Y.1 = 0 := by
      let c : Fin d → Fin d → ℝ := fun i j => ⟪φ ⁅Y, b i⁆, φ (b j)⟫
      have hc_skew : ∀ i j, c j i = -c i j := by
        intro i j
        dsimp only [c]
        rw [hinner_inv Y (b j) (b i), real_inner_comm]
      have hcomm_b : ∀ i, Y.1 * (b i).1 - (b i).1 * Y.1 = ∑ j : Fin d, c i j • (b j).1 := by
        intro i
        have h := congrArg Subtype.val (hrepr ⁅Y, b i⁆)
        have h' : Y.1 * (b i).1 - (b i).1 * Y.1 = (⁅Y, b i⁆ : 𝔤).1 := rfl
        rw [h', h]
        simp [c, AddSubmonoidClass.coe_finsetSum]
      have hcalc : Y.1 * C - C * Y.1 =
          ∑ i : Fin d, ∑ j : Fin d, c i j • ((b j).1 * (b i).1 + (b i).1 * (b j).1) := by
        simp only [C, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsplit : Y.1 * ((b i).1 * (b i).1) - (b i).1 * (b i).1 * Y.1 =
            (Y.1 * (b i).1 - (b i).1 * Y.1) * (b i).1 +
              (b i).1 * (Y.1 * (b i).1 - (b i).1 * Y.1) := by
          simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [hsplit, hcomm_b i, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [smul_add]
      rw [hcalc]
      set T := ∑ i : Fin d, ∑ j : Fin d, c i j • ((b j).1 * (b i).1 + (b i).1 * (b j).1)
      have hT_neg : T = -T := by
        calc T = ∑ j : Fin d, ∑ i : Fin d, c i j • ((b j).1 * (b i).1 + (b i).1 * (b j).1) :=
              Finset.sum_comm
          _ = ∑ i : Fin d, ∑ j : Fin d, c j i • ((b i).1 * (b j).1 + (b j).1 * (b i).1) := rfl
          _ = ∑ i : Fin d, ∑ j : Fin d, -(c i j • ((b j).1 * (b i).1 + (b i).1 * (b j).1)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hc_skew i j, neg_smul, add_comm]
          _ = -T := by
              simp only [Finset.sum_neg_distrib]
              rfl
      have h2T : T + T = 0 := by
        calc T + T = T + -T := by conv_rhs => rw [← hT_neg]
          _ = 0 := add_neg_cancel T
      ext r s
      have hrs := congrFun (congrFun h2T r) s
      simp only [Matrix.add_apply, Matrix.zero_apply] at hrs ⊢
      linarith
    exact sub_eq_zero.mp hdiff
  -- Fact 2: Block form of `C`: `C = fromBlocks S (col w) 0 0`
  let A : Fin d → Matrix (Fin n) (Fin n) ℝ := fun i => (b i).1.toBlocks₁₁
  let v : Fin d → Fin n → ℝ := fun i j => (b i).1 (Sum.inl j) (Sum.inr ())
  let S : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin d, A i * A i
  let w : Fin n → ℝ := ∑ i : Fin d, (A i).mulVec (v i)
  have hC_blocks : C = Matrix.fromBlocks S (Matrix.of fun r _ => w r) 0 0 := by
    have hterm : ∀ i : Fin d,
        (b i).1 * (b i).1 = Matrix.fromBlocks (A i * A i) (Matrix.of fun r _ => (A i).mulVec (v i) r) 0 0 := by
      intro i
      rw [hmul_blocks (b i) (b i)]
      ext r s
      cases r <;> cases s <;>
        simp [A, v, Matrix.fromBlocks, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂]
    calc C = ∑ i : Fin d,
          Matrix.fromBlocks (A i * A i) (Matrix.of fun r _ => (A i).mulVec (v i) r) 0 0 :=
        Finset.sum_congr rfl fun i _ => hterm i
      _ = Matrix.fromBlocks S (Matrix.of fun r _ => w r) 0 0 := by
        ext r s
        cases r <;> cases s <;>
          simp [S, w, Matrix.fromBlocks, Matrix.sum_apply, Finset.sum_apply]
  -- `S` is symmetric
  have hS_symm : S.transpose = S := by
    simp only [S, Matrix.transpose_sum, Matrix.transpose_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hskew : (A i).transpose = -A i := (hblock (b i)).1
    rw [hskew, neg_mul_neg]
  -- Kernel characterization of `S`: `S *ᵥ u = 0 ↔ ∀ i, A i *ᵥ u = 0`
  have hker_S : ∀ u : Fin n → ℝ, S.mulVec u = 0 → ∀ Y : 𝔤, (π Y).mulVec u = 0 := by
    intro u hSu
    have hdot : dotProduct u (S.mulVec u) = 0 := by rw [hSu, dotProduct_zero]
    have hsum : dotProduct u (S.mulVec u) = -∑ i : Fin d, dotProduct ((A i).mulVec u) ((A i).mulVec u) := by
      simp only [S, Matrix.sum_mulVec, dotProduct_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hskew : (A i).transpose = -A i := (hblock (b i)).1
      rw [hskew, Matrix.neg_mulVec, neg_dotProduct]
    rw [hsum, neg_eq_zero] at hdot
    have hall_i : ∀ i : Fin d, (A i).mulVec u = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ dotProduct ((A i).mulVec u) ((A i).mulVec u) := fun i _ =>
        Finset.sum_nonneg fun k _ => mul_self_nonneg _
      intro i
      have hi0 : dotProduct ((A i).mulVec u) ((A i).mulVec u) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot i (Finset.mem_univ i)
      ext k
      have hk0 : ((A i).mulVec u k) * ((A i).mulVec u k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg _).mp hi0 k (Finset.mem_univ k)
      exact mul_self_eq_zero.mp hk0
    intro Y
    rw [hrepr Y, map_sum]
    simp only [Matrix.sum_mulVec, map_smul, Matrix.smul_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    change _ • (A i).mulVec u = 0
    rw [hall_i i, smul_zero]
  -- Fact 3: `∃ x₀, S *ᵥ x₀ + w = 0` via `range T = (ker T)ᗮ` on `EuclideanSpace ℝ (Fin n)`
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => WithLp.toLp 2 (S.mulVec x.ofLp)
      map_add' := fun x y => by ext i; exact congrFun (Matrix.mulVec_add S x.ofLp y.ofLp) i
      map_smul' := fun c x => by ext i; exact congrFun (Matrix.mulVec_smul S c x.ofLp) i }
  have hR_le_Korth : LinearMap.range T ≤ (LinearMap.ker T)ᗮ := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hSu : S.mulVec u.ofLp = 0 := congrArg WithLp.ofLp hu
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct u.ofLp (S.mulVec x.ofLp) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm, hSu, zero_dotProduct]
  have hR_eq_Korth : LinearMap.range T = (LinearMap.ker T)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq hR_le_Korth ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
    omega
  have hw_mem_Korth : WithLp.toLp 2 (-w) ∈ (LinearMap.ker T)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hSu : S.mulVec u.ofLp = 0 := congrArg WithLp.ofLp hu
    have hall : ∀ i : Fin d, (A i).mulVec u.ofLp = 0 := fun i => hker_S u.ofLp hSu (b i)
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct u.ofLp (-w) = 0
    rw [dotProduct_neg, show w = ∑ i : Fin d, (A i).mulVec (v i) from rfl, dotProduct_sum]
    have hzero : ∑ i : Fin d, dotProduct u.ofLp ((A i).mulVec (v i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hblock (b i)).1,
        Matrix.neg_mulVec, hall i, neg_zero, zero_dotProduct]
    rw [hzero, neg_zero]
  rw [← hR_eq_Korth] at hw_mem_Korth
  obtain ⟨x₀e, hx₀e⟩ := hw_mem_Korth
  let x₀ : Fin n → ℝ := x₀e.ofLp
  have hx₀ : S.mulVec x₀ + w = 0 := by
    have h1 : S.mulVec x₀ = -w := congrArg WithLp.ofLp hx₀e
    rw [h1, neg_add_cancel]
  -- Fact 4: `Y *ᵥ (x₀, 1) = 0` for every `Y ∈ 𝔤`
  refine ⟨x₀, ?_⟩
  intro Y hYg
  let Yg : 𝔤 := ⟨Y, hYg⟩
  let p : Idx n → ℝ := Sum.elim x₀ (fun _ => 1)
  have hCp : C.mulVec p = 0 := by
    rw [hC_blocks]
    ext r
    cases r with
    | inl i =>
      have h1 : (Matrix.fromBlocks S (Matrix.of fun r _ => w r) 0 0 :
          Matrix (Idx n) (Idx n) ℝ).mulVec p (Sum.inl i) =
          S.mulVec x₀ i + w i := by
        simp [p, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
      rw [h1]
      exact congrFun hx₀ i
    | inr u =>
      simp [p, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  let u : Fin n → ℝ := (π Yg).mulVec x₀ + fun i => Y (Sum.inl i) (Sum.inr ())
  have hYp : Y.mulVec p = Sum.elim u 0 := by
    change Yg.1.mulVec p = _
    conv_lhs => rw [hfrom Yg]
    ext r
    cases r with
    | inl i =>
      simp [u, p, π, Yg, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
    | inr k =>
      simp [p, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  have hCYp : C.mulVec (Y.mulVec p) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hC_comm Yg, ← Matrix.mulVec_mulVec, hCp, Matrix.mulVec_zero]
  have hSu : S.mulVec u = 0 := by
    ext i
    have hi := congrFun hCYp (Sum.inl i)
    rw [hYp, hC_blocks] at hi
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hi
  have hall_u : ∀ Z : 𝔤, (π Z).mulVec u = 0 := hker_S u hSu
  -- Linear functional `ψ Z = u ⬝ᵥ trans(Z)` vanishes on `[𝔤, 𝔤] = 𝔤`
  let ψ : 𝔤 →ₗ[ℝ] ℝ :=
    { toFun := fun Z => dotProduct u (fun i => Z.1 (Sum.inl i) (Sum.inr ()))
      map_add' := fun Z₁ Z₂ => by
        simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Z => by
        simp [dotProduct, Finset.mul_sum, mul_left_comm] }
  have hψ_lie : ∀ Z₁ Z₂ : 𝔤, ψ ⁅Z₁, Z₂⁆ = 0 := by
    intro Z₁ Z₂
    have htrans : (fun i => (⁅Z₁, Z₂⁆ : 𝔤).1 (Sum.inl i) (Sum.inr ())) =
        (π Z₁).mulVec (fun i => Z₂.1 (Sum.inl i) (Sum.inr ())) -
          (π Z₂).mulVec (fun i => Z₁.1 (Sum.inl i) (Sum.inr ())) := by
      ext i
      change (Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1) (Sum.inl i) (Sum.inr ()) = _
      rw [hmul_blocks Z₁ Z₂, hmul_blocks Z₂ Z₁]
      simp [π, Matrix.fromBlocks, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂]
    have hskew1 : (π Z₁).transpose = -π Z₁ := (hblock Z₁).1
    have hskew2 : (π Z₂).transpose = -π Z₂ := (hblock Z₂).1
    change dotProduct u (fun i => (⁅Z₁, Z₂⁆ : 𝔤).1 (Sum.inl i) (Sum.inr ())) = 0
    rw [htrans, dotProduct_sub, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hskew1, hskew2,
      Matrix.neg_mulVec, Matrix.neg_mulVec, hall_u Z₁, hall_u Z₂, neg_zero]
    simp only [zero_dotProduct, sub_self]
  have hψ_zero : ψ Yg = 0 := by
    let Kψ : LieIdeal ℝ 𝔤 :=
      { __ := LinearMap.ker ψ
        lie_mem := fun {x y} _ => hψ_lie x y }
    have hle : LieAlgebra.derivedSeries ℝ 𝔤 1 ≤ Kψ := by
      change ⁅(⊤ : LieIdeal ℝ 𝔤), (⊤ : LieIdeal ℝ 𝔤)⁆ ≤ Kψ
      rw [LieSubmodule.lie_le_iff]
      intro x _ y _
      exact hψ_lie x y
    have hmem : Yg ∈ LieAlgebra.derivedSeries ℝ 𝔤 1 := by
      rw [derivedSeries_one_eq_top_of_isSemisimple]
      trivial
    exact hle hmem
  have hu_dot : dotProduct u u = 0 := by
    have hskewY : (π Yg).transpose = -π Yg := (hblock Yg).1
    have h1 : dotProduct u ((π Yg).mulVec x₀) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hskewY,
        Matrix.neg_mulVec, hall_u Yg, neg_zero, zero_dotProduct]
    have h2 : dotProduct u (fun i => Y (Sum.inl i) (Sum.inr ())) = 0 := hψ_zero
    calc dotProduct u u =
          dotProduct u ((π Yg).mulVec x₀) + dotProduct u (fun i => Y (Sum.inl i) (Sum.inr ())) :=
        dotProduct_add u _ _
      _ = 0 := by rw [h1, h2, add_zero]
  have hu0 : u = 0 := by
    ext k
    have hk : u k * u k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg _).mp hu_dot k (Finset.mem_univ k)
    exact mul_self_eq_zero.mp hk
  rw [hYp, hu0]
  ext r
  cases r <;> rfl

/-! ### Part 5: From infinitesimal fixed point `X p = 0` to `exp(X) p = p` and conjugation -/

private lemma exp_mulVec_eq_self_of_mulVec_zero {n : ℕ}
    {X : Matrix (Idx n) (Idx n) ℝ} {p : Idx n → ℝ}
    (hXp : X.mulVec p = 0) :
    (NormedSpace.exp X).mulVec p = p := by
  let L : NormMat n := (normMatAlgEquiv n).symm X
  have hpow : ∀ k : ℕ, (X ^ k).mulVec p = if k = 0 then p else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m _ =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hXp, Matrix.mulVec_zero]
      simp
  let ev : NormMat n →L[ℝ] (Idx n → ℝ) :=
    ((LinearMap.mk₂ ℝ (fun M v => M.mulVec v)
      (fun M₁ M₂ v => Matrix.add_mulVec M₁ M₂ v)
      (fun c M v => Matrix.smul_mulVec c M v)
      (fun M v₁ v₂ => Matrix.mulVec_add M v₁ v₂)
      (fun c M v => Matrix.mulVec_smul M c v)).flip p).toContinuousLinearMap.comp
      (normMatCLE n).toContinuousLinearMap
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • L ^ k) :=
    NormedSpace.expSeries_summable' L
  have hexpL : NormedSpace.exp L = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • L ^ k :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) L
  have hev_eq : (NormedSpace.exp X).mulVec p = ev (NormedSpace.exp L) := by
    change (NormedSpace.exp X).mulVec p = (normMatAlgEquiv n (NormedSpace.exp L)).mulVec p
    rw [normMat_exp, AlgEquiv.apply_symm_apply]
  rw [hev_eq, hexpL, ev.map_tsum hsum]
  have hterm : ∀ k : ℕ, ev (((k.factorial : ℝ)⁻¹) • L ^ k) = if k = 0 then p else 0 := by
    intro k
    rw [map_smul]
    change ((k.factorial : ℝ)⁻¹) • (normMatAlgEquiv n (L ^ k)).mulVec p = _
    rw [map_pow, AlgEquiv.apply_symm_apply, hpow k]
    split_ifs with hk
    · subst hk; simp
    · simp
  simp_rw [hterm]
  rw [tsum_ite_eq]

private def translationUnit {n : ℕ} (v : Fin n → ℝ) :
    Matrix.GeneralLinearGroup (Idx n) ℝ where
  val := Matrix.fromBlocks 1 (Matrix.of fun i _ => v i) 0 1
  inv := Matrix.fromBlocks 1 (Matrix.of fun i _ => -v i) 0 1
  val_inv := by
    rw [Matrix.fromBlocks_multiply]
    have h1 : Matrix.of (fun i (_ : Unit) => -v i) + Matrix.of (fun i (_ : Unit) => v i) = 0 := by
      ext i ⟨⟩; simp
    simp [h1, Matrix.fromBlocks_one]
  inv_val := by
    rw [Matrix.fromBlocks_multiply]
    have h1 : Matrix.of (fun i (_ : Unit) => v i) + Matrix.of (fun i (_ : Unit) => -v i) = 0 := by
      ext i ⟨⟩; simp
    simp [h1, Matrix.fromBlocks_one]

private lemma translationUnit_mem_euclideanGroup {n : ℕ} (v : Fin n → ℝ) :
    translationUnit v ∈ euclideanGroup n := by
  refine ⟨?_, ?_, ?_⟩
  · change (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) _ 0 1).toBlocks₁₁ ∈ _
    rw [Matrix.toBlocks_fromBlocks₁₁]
    exact Submonoid.one_mem _
  · change (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) _ 0 1).toBlocks₂₁ = 0
    rw [Matrix.toBlocks_fromBlocks₂₁]
  · change (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) _ 0 1).toBlocks₂₂ = 1
    rw [Matrix.toBlocks_fromBlocks₂₂]

end OMA.Mo368964Proof

theorem OMA.solution : type_of% @OMA.S_mo_368964.main := by
  intro n G hGE hG_closed hG_conn hss
  let _ : LieRing (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) := LieAlgebra.ofAssociativeAlgebra
  obtain ⟨𝔤, h𝔤, h𝔤_ss⟩ := hss
  obtain ⟨x₀, hx₀⟩ := OMA.Mo368964Proof.exists_fixed_point_of_semisimple G hGE 𝔤 h𝔤 h𝔤_ss
  have hG_le_H := OMA.Mo368964Proof.subgroup_le_closure_exp G hGE hG_closed hG_conn 𝔤.toSubmodule h𝔤
  let p : (Fin n ⊕ Unit) → ℝ := Sum.elim x₀ (fun _ => 1)
  let Stab : Subgroup (Matrix.GeneralLinearGroup (Fin n ⊕ Unit) ℝ) :=
    { carrier := {u | u.val.mulVec p = p}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change (a.val * b.val).mulVec p = p
        rw [← Matrix.mulVec_mulVec, hb, ha]
      inv_mem' := fun {a} ha => by
        change (a⁻¹).val.mulVec p = p
        have h1 : ((a⁻¹).val * a.val).mulVec p = p := by
          rw [a.inv_mul, Matrix.one_mulVec]
        rw [← Matrix.mulVec_mulVec, ha] at h1
        exact h1 }
  have hH_le_Stab : Subgroup.closure
      {u : Matrix.GeneralLinearGroup (Fin n ⊕ Unit) ℝ |
        ∃ X ∈ 𝔤.toSubmodule, u.val = NormedSpace.exp X} ≤ Stab := by
    rw [Subgroup.closure_le]
    rintro u ⟨X, hXg, huval⟩
    change u.val.mulVec p = p
    rw [huval]
    exact OMA.Mo368964Proof.exp_mulVec_eq_self_of_mulVec_zero (hx₀ X hXg)
  have hG_fixes_p : ∀ x ∈ G, x.val.mulVec p = p :=
    fun x hx => hH_le_Stab (hG_le_H hx)
  let g := OMA.Mo368964Proof.translationUnit (-x₀)
  refine ⟨g, OMA.Mo368964Proof.translationUnit_mem_euclideanGroup (-x₀), ?_⟩
  intro x hxG
  have hconj_euc : g * x * g⁻¹ ∈ OMA.S_mo_368964.euclideanGroup n :=
    (OMA.S_mo_368964.euclideanGroup n).mul_mem
      ((OMA.S_mo_368964.euclideanGroup n).mul_mem
        (OMA.Mo368964Proof.translationUnit_mem_euclideanGroup (-x₀)) (hGE hxG))
      ((OMA.S_mo_368964.euclideanGroup n).inv_mem
        (OMA.Mo368964Proof.translationUnit_mem_euclideanGroup (-x₀)))
  refine ⟨hconj_euc, ?_⟩
  let e₀ : (Fin n ⊕ Unit) → ℝ := Sum.elim 0 (fun _ => 1)
  have hginv_e₀ : (g⁻¹).val.mulVec e₀ = p := by
    ext r
    cases r with
    | inl i =>
      simp [g, OMA.Mo368964Proof.translationUnit, e₀, p, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
    | inr u =>
      simp [g, OMA.Mo368964Proof.translationUnit, e₀, p, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks]
  have hg_p : g.val.mulVec p = e₀ := by
    ext r
    cases r with
    | inl i =>
      simp [g, OMA.Mo368964Proof.translationUnit, e₀, p, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
    | inr u =>
      simp [g, OMA.Mo368964Proof.translationUnit, e₀, p, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks]
  have hfix : (g * x * g⁻¹).val.mulVec e₀ = e₀ := by
    change (g.val * x.val * (g⁻¹).val).mulVec e₀ = e₀
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hginv_e₀, hG_fixes_p x hxG, hg_p]
  ext i ⟨⟩
  have hi := congrFun hfix (Sum.inl i)
  simpa [e₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₂] using hi
