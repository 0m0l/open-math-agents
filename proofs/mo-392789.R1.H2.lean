import OMAReductions.R_mo_392789_R1

-- Step mo-392789.R1.H2: hypothesis H2 of reduction mo-392789.R1
-- Credit: @derek1403

open scoped RealInnerProductSpace BigOperators

section Helpers

private noncomputable def quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪M.toEuclideanLin v, v⟫

private lemma quad_eq_dot {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    quad M v = v.ofLp ⬝ᵥ M.mulVec v.ofLp := by
  simp [quad, PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪M.toEuclideanLin u, v⟫ = ⟪u, M.toEuclideanLin v⟫ := by
  have hsym : M.transpose = M := by simpa [Matrix.IsHermitian] using hM.eq
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  change (∑ i : Fin n, v.ofLp i * (∑ j : Fin n, M i j * u.ofLp j)) =
    ∑ j : Fin n, (∑ i : Fin n, M j i * v.ofLp i) * u.ofLp j
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : M j i = M i j := congrFun (congrFun hsym i) j
  rw [hij]
  ring

private lemma quad_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ quad M v := by
  rw [quad_eq_dot]
  simpa using hM.dotProduct_mulVec_nonneg v.ofLp

private lemma quad_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    quad (A + B) v = quad A v + quad B v := by
  simp [quad, map_add, inner_add_left]

private lemma quad_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    quad (c • A) v = c * quad A v := by
  simp [quad, map_smul, real_inner_smul_left]

private lemma quad_hermitian_expand {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    quad M v = ∑ i : Fin n, hM.eigenvalues i * ⟪hM.eigenvectorBasis i, v⟫ ^ 2 := by
  have heigen : ∀ i : Fin n,
      M.toEuclideanLin (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i := by
    intro i
    apply PiLp.ext
    intro j
    exact congrFun (hM.mulVec_eigenvectorBasis i) j
  calc
    quad M v = ⟪M.toEuclideanLin (∑ i, ⟪hM.eigenvectorBasis i, v⟫ • hM.eigenvectorBasis i), v⟫ := by
      unfold quad
      rw [hM.eigenvectorBasis.sum_repr' v]
    _ = ∑ i : Fin n, hM.eigenvalues i * ⟪hM.eigenvectorBasis i, v⟫ ^ 2 := by
      simp only [map_sum, map_smul, heigen, sum_inner, real_inner_smul_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

private lemma quad_le_trace_norm_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    quad M v ≤ M.trace * ‖v‖ ^ 2 := by
  rw [quad_hermitian_expand hM.1 v, hM.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id]
  have hle : ∀ i : Fin n,
      hM.1.eigenvalues i * ⟪hM.1.eigenvectorBasis i, v⟫ ^ 2 ≤
        (∑ j : Fin n, hM.1.eigenvalues j) * ⟪hM.1.eigenvectorBasis i, v⟫ ^ 2 := by
    intro i
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact Finset.single_le_sum (fun j _ => hM.eigenvalues_nonneg j) (Finset.mem_univ i)
  calc
    ∑ i, hM.1.eigenvalues i * ⟪hM.1.eigenvectorBasis i, v⟫ ^ 2
        ≤ ∑ i, (∑ j, hM.1.eigenvalues j) * ⟪hM.1.eigenvectorBasis i, v⟫ ^ 2 :=
      Finset.sum_le_sum fun i _ => hle i
    _ = (∑ j, hM.1.eigenvalues j) * ∑ i, ⟪hM.1.eigenvectorBasis i, v⟫ ^ 2 := by
      rw [← Finset.mul_sum]
    _ = (∑ j, hM.1.eigenvalues j) * ‖v‖ ^ 2 := by
      rw [hM.1.eigenvectorBasis.sum_sq_inner_right]

private lemma spectralEntropy_eq_sum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    OMA.S_mo_392789.spectralEntropy M =
      ∑ i : Fin n, hM.eigenvalues i * Real.log (hM.eigenvalues i) :=
  dif_pos hM

private lemma kerProjTrace_eq_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (B : Matrix (Fin n) (Fin n) ℝ) :
    OMA.S_mo_392789.kerProjTrace A B =
      ∑ i : Fin n, if hA.eigenvalues i = 0 then quad B (hA.eigenvectorBasis i) else 0 := by
  rw [OMA.S_mo_392789.kerProjTrace, dif_pos hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hz
  · exact (quad_eq_dot B (hA.eigenvectorBasis i)).symm
  · rfl

private lemma peierls_le_spectralEntropy {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.PosSemidef) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ j : Fin n, quad T (b j) * Real.log (quad T (b j)) ≤ OMA.S_mo_392789.spectralEntropy T := by
  let φ : ℝ → ℝ := fun x => x * Real.log x
  have hrow (j : Fin n) : ∑ i : Fin n, ⟪hT.1.eigenvectorBasis i, b j⟫ ^ 2 = 1 := by
    rw [hT.1.eigenvectorBasis.sum_sq_inner_right, b.orthonormal.1]
    norm_num
  have hcol (i : Fin n) : ∑ j : Fin n, ⟪hT.1.eigenvectorBasis i, b j⟫ ^ 2 = 1 := by
    have hswap : (∑ j : Fin n, ⟪hT.1.eigenvectorBasis i, b j⟫ ^ 2) =
        ∑ j : Fin n, ⟪b j, hT.1.eigenvectorBasis i⟫ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]
    rw [hswap, b.sum_sq_inner_right, hT.1.eigenvectorBasis.orthonormal.1]
    norm_num
  have hbound (j : Fin n) :
      φ (quad T (b j)) ≤ ∑ i : Fin n, ⟪hT.1.eigenvectorBasis i, b j⟫ ^ 2 * φ (hT.1.eigenvalues i) := by
    rw [quad_hermitian_expand hT.1 (b j)]
    have hsum_comm : (∑ i : Fin n, hT.1.eigenvalues i * ⟪hT.1.eigenvectorBasis i, b j⟫ ^ 2) =
        ∑ i : Fin n, ⟪hT.1.eigenvectorBasis i, b j⟫ ^ 2 • hT.1.eigenvalues i := by
      refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
    rw [hsum_comm]
    simpa [smul_eq_mul] using
      Real.convexOn_mul_log.map_sum_le (fun i _ => sq_nonneg _) (hrow j)
        (fun i _ => hT.eigenvalues_nonneg i)
  calc
    ∑ j : Fin n, φ (quad T (b j))
        ≤ ∑ j : Fin n, ∑ i : Fin n, ⟪hT.1.eigenvectorBasis i, b j⟫ ^ 2 * φ (hT.1.eigenvalues i) :=
      Finset.sum_le_sum fun j _ => hbound j
    _ = ∑ i : Fin n, (∑ j : Fin n, ⟪hT.1.eigenvectorBasis i, b j⟫ ^ 2) * φ (hT.1.eigenvalues i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    _ = OMA.S_mo_392789.spectralEntropy T := by
      rw [spectralEntropy_eq_sum hT.1]
      simp_rw [hcol, one_mul]
      rfl

private lemma spectralEntropy_le_of_le_diag {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.PosSemidef) (f : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : Fin n → ℝ) (hx : ∀ j, 0 < x j)
    (hTX : ∀ v, quad T v ≤ ∑ j : Fin n, x j * ⟪f j, v⟫ ^ 2) :
    OMA.S_mo_392789.spectralEntropy T ≤ ∑ j : Fin n, quad T (f j) * Real.log (x j) := by
  rw [spectralEntropy_eq_sum hT.1]
  have heigen : ∀ i : Fin n,
      T.toEuclideanLin (hT.1.eigenvectorBasis i) = hT.1.eigenvalues i • hT.1.eigenvectorBasis i := by
    intro i
    apply PiLp.ext
    intro j
    exact congrFun (hT.1.mulVec_eigenvectorBasis i) j
  have hpoint (i : Fin n) :
      hT.1.eigenvalues i * Real.log (hT.1.eigenvalues i) ≤
        ∑ j : Fin n, hT.1.eigenvalues i * ⟪hT.1.eigenvectorBasis i, f j⟫ ^ 2 * Real.log (x j) := by
    set lam := hT.1.eigenvalues i
    have hlam_nonneg : 0 ≤ lam := hT.eigenvalues_nonneg i
    rcases eq_or_lt_of_le hlam_nonneg with hzero | hlam_pos
    · rw [← hzero]
      simp
    · set u := hT.1.eigenvectorBasis i
      let p : Fin n → ℝ := fun j => ⟪u, f j⟫ ^ 2
      have hp_nonneg : ∀ j, 0 ≤ p j := fun j => sq_nonneg _
      have hp_sum : ∑ j : Fin n, p j = 1 := by
        dsimp only [p]
        have hswap : (∑ j : Fin n, ⟪u, f j⟫ ^ 2) = ∑ j : Fin n, ⟪f j, u⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_comm]
        rw [hswap, f.sum_sq_inner_right, hT.1.eigenvectorBasis.orthonormal.1]
        norm_num
      let q : ℝ := ∑ j : Fin n, p j / x j
      have hq_pos : 0 < q := by
        have hq_nonneg : 0 ≤ q :=
          Finset.sum_nonneg fun j _ => div_nonneg (hp_nonneg j) (hx j).le
        rcases eq_or_lt_of_le hq_nonneg with hqz | hqp
        · have hall : ∀ j : Fin n, p j = 0 := by
            intro j
            have hterm : p j / x j = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
                div_nonneg (hp_nonneg k) (hx k).le)).mp hqz.symm j (Finset.mem_univ j)
            exact (div_eq_zero_iff.mp hterm).resolve_right (hx j).ne'
          have hcontra : (0 : ℝ) = 1 := by
            calc
              (0 : ℝ) = ∑ j : Fin n, p j := by simp [hall]
              _ = 1 := hp_sum
          exact absurd hcontra zero_ne_one
        · exact hqp
      let w : EuclideanSpace ℝ (Fin n) := ∑ j : Fin n, (⟪f j, u⟫ / x j) • f j
      have huw : ⟪u, w⟫ = q := by
        simp only [w, inner_sum, real_inner_smul_right, q, p]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_comm (f j) u]
        ring
      have hfw (j : Fin n) : ⟪f j, w⟫ = ⟪f j, u⟫ / x j := by
        simp only [w, inner_sum, real_inner_smul_right]
        rw [Finset.sum_eq_single j]
        · rw [real_inner_self_eq_norm_sq, f.orthonormal.1]
          ring
        · intro k _ hkj
          rw [f.orthonormal.2 hkj.symm, mul_zero]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hTw : quad T w ≤ q := by
        calc
          quad T w ≤ ∑ j : Fin n, x j * ⟪f j, w⟫ ^ 2 := hTX w
          _ = q := by
            simp_rw [hfw, q, p]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [real_inner_comm (f j) u]
            field_simp [(hx j).ne']
      have hTu : quad T u = lam := by
        simp only [quad, u, heigen, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hT.1.eigenvectorBasis.orthonormal.1]
        norm_num [lam]
      have hTwu : ⟪T.toEuclideanLin w, u⟫ = lam * q := by
        rw [inner_toEuclideanLin_symm hT.1 w u]
        simp only [u, heigen, real_inner_smul_right]
        rw [real_inner_comm]
        change lam * ⟪u, w⟫ = lam * q
        rw [huw]
      have hwuT : ⟪T.toEuclideanLin u, w⟫ = lam * q := by
        rw [inner_toEuclideanLin_symm hT.1 u w, real_inner_comm]
        exact hTwu
      have hdiff_nonneg : 0 ≤ quad T (w - q • u) := quad_nonneg hT (w - q • u)
      have hexp : quad T (w - q • u) = quad T w - 2 * q * (lam * q) + q ^ 2 * lam := by
        simp only [quad, map_sub, map_smul, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right]
        change quad T w - q * ⟪T.toEuclideanLin u, w⟫ -
          (q * ⟪T.toEuclideanLin w, u⟫ - q * (q * quad T u)) = quad T w - 2 * q * (lam * q) + q ^ 2 * lam
        rw [hTwu, hwuT, hTu]
        ring
      have hlamq : lam * q ≤ 1 := by
        have hineq : 0 ≤ q - lam * q ^ 2 := by linarith [hdiff_nonneg, hexp, hTw]
        have hqpos' : 0 < q := hq_pos
        nlinarith [hqpos']
      have hlog_lam : Real.log lam ≤ -Real.log q := by
        rw [← Real.log_inv]
        apply Real.log_le_log hlam_pos
        rw [inv_eq_one_div, le_div_iff₀ hq_pos]
        exact hlamq
      have hjensen : ∑ j : Fin n, p j * Real.log (1 / x j) ≤ Real.log q := by
        have hterm : ∀ j : Fin n,
            p j * (Real.log (1 / x j) - Real.log q) ≤ p j * ((1 / x j) / q - 1) := by
          intro j
          apply mul_le_mul_of_nonneg_left _ (hp_nonneg j)
          rw [← Real.log_div (one_div_pos.mpr (hx j)).ne' hq_pos.ne']
          exact Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr (hx j)) hq_pos)
        have hsum_ineq :
            ∑ j : Fin n, p j * (Real.log (1 / x j) - Real.log q) ≤
              ∑ j : Fin n, p j * ((1 / x j) / q - 1) :=
          Finset.sum_le_sum fun j _ => hterm j
        have hlhs :
            ∑ j : Fin n, p j * (Real.log (1 / x j) - Real.log q) =
              (∑ j : Fin n, p j * Real.log (1 / x j)) - Real.log q := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
        have hrhs : ∑ j : Fin n, p j * ((1 / x j) / q - 1) = 0 := by
          have h1 : (∑ j : Fin n, p j * ((1 / x j) / q)) = 1 := by
            calc
              ∑ j : Fin n, p j * ((1 / x j) / q) = (∑ j : Fin n, p j / x j) / q := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ => by ring
              _ = q / q := rfl
              _ = 1 := div_self hq_pos.ne'
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h1, hp_sum, sub_self]
        linarith
      have hlog_bound : Real.log lam ≤ ∑ j : Fin n, p j * Real.log (x j) := by
        have hneg : ∑ j : Fin n, p j * Real.log (1 / x j) = -∑ j : Fin n, p j * Real.log (x j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [one_div, Real.log_inv]
          ring
        linarith
      calc
        lam * Real.log lam ≤ lam * ∑ j : Fin n, p j * Real.log (x j) :=
          mul_le_mul_of_nonneg_left hlog_bound hlam_nonneg
        _ = ∑ j : Fin n, lam * p j * Real.log (x j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  calc
    ∑ i : Fin n, hT.1.eigenvalues i * Real.log (hT.1.eigenvalues i)
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            hT.1.eigenvalues i * ⟪hT.1.eigenvectorBasis i, f j⟫ ^ 2 * Real.log (x j) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = ∑ j : Fin n,
          (∑ i : Fin n, hT.1.eigenvalues i * ⟪hT.1.eigenvectorBasis i, f j⟫ ^ 2) *
            Real.log (x j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    _ = ∑ j : Fin n, quad T (f j) * Real.log (x j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [quad_hermitian_expand hT.1 (f j)]

private lemma mul_log_ge_neg_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -(1 : ℝ) ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · norm_num
  · have hinv : Real.log (1 / x) ≤ 1 / x - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    rw [one_div, Real.log_inv] at hinv
    have hmul : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hinv hx0
    have hsimp : x * (x⁻¹ - 1) = 1 - x := by
      field_simp [hpos.ne']
    linarith

end Helpers

theorem OMA.solution : OMA.R_mo_392789_R1.H2 := by
  intro n A B hA hB hAtr hBtr
  set e := hA.1.eigenvectorBasis
  set μ := hA.1.eigenvalues
  let b : Fin n → ℝ := fun i => quad B (e i)
  have hμ_nonneg : ∀ i, 0 ≤ μ i := hA.eigenvalues_nonneg
  have hb_nonneg : ∀ i, 0 ≤ b i := fun i => quad_nonneg hB (e i)
  have hb_le_one : ∀ i, b i ≤ 1 := by
    intro i
    have hq := quad_le_trace_norm_sq hB (e i)
    have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
    rw [hBtr, hnorm] at hq
    linarith
  have hμ_le_one : ∀ i, μ i ≤ 1 := by
    intro i
    have htr : ∑ j : Fin n, μ j = 1 := by
      have h := hA.1.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id] at h
      rw [hAtr] at h
      exact h.symm
    exact Finset.single_le_sum (fun j _ => hμ_nonneg j) (Finset.mem_univ i) |>.trans htr.le
  let M_lo : ℝ := ∑ i : Fin n, if μ i = 0 then (1 : ℝ) else |Real.log (μ i)| + 1
  let M_hi : ℝ := ∑ i : Fin n, if μ i = 0 then (0 : ℝ) else |Real.log (μ i)| + (μ i)⁻¹
  refine ⟨M_lo + M_hi, 1, one_pos, ?_⟩
  intro t ht0 ht1
  let T : Matrix (Fin n) (Fin n) ℝ := A + t • (B - A)
  have hT_eq : T = (1 - t) • A + t • B := by
    ext i j
    simp [T]
    ring
  have hT_psd : T.PosSemidef := by
    rw [hT_eq]
    exact (hA.smul (sub_nonneg.mpr ht1.le)).add (hB.smul ht0.le)
  have hquad_T (v : EuclideanSpace ℝ (Fin n)) :
      quad T v = (1 - t) * quad A v + t * quad B v := by
    rw [hT_eq, quad_add, quad_smul, quad_smul]
  have hw (i : Fin n) : quad T (e i) = (1 - t) * μ i + t * b i := by
    have hAe : quad A (e i) = μ i := by
      rw [quad_hermitian_expand hA.1 (e i)]
      rw [Finset.sum_eq_single i]
      · have h1 : ⟪e i, e i⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, e.orthonormal.1]
          norm_num
        change μ i * ⟪e i, e i⟫ ^ 2 = μ i
        rw [h1]
        ring
      · intro j _ hji
        have h0 : ⟪e j, e i⟫ = 0 := e.orthonormal.2 hji
        change μ j * ⟪e j, e i⟫ ^ 2 = 0
        rw [h0]
        ring
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hquad_T (e i), hAe]
  let w : Fin n → ℝ := fun i => quad T (e i)
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i => quad_nonneg hT_psd (e i)
  have hw_le_one : ∀ i, w i ≤ 1 := by
    intro i
    dsimp [w]
    rw [hw i]
    nlinarith [hμ_le_one i, hb_le_one i]
  have hlo :
      OMA.S_mo_392789.spectralEntropy A + OMA.S_mo_392789.kerProjTrace A B * t * Real.log t - M_lo * t ≤
        OMA.S_mo_392789.spectralEntropy T := by
    have hp := peierls_le_spectralEntropy hT_psd e
    have hterm (i : Fin n) :
        (if μ i = 0 then (0 : ℝ) else μ i * Real.log (μ i)) +
          (if μ i = 0 then b i else 0) * t * Real.log t -
          (if μ i = 0 then (1 : ℝ) else |Real.log (μ i)| + 1) * t ≤
          w i * Real.log (w i) := by
      by_cases hz : μ i = 0
      · simp only [hz, ite_true]
        have hwi : w i = t * b i := by simp [w, hw i, hz]
        rw [hwi]
        rcases eq_or_lt_of_le (hb_nonneg i) with hbz | hbpos
        · simp [← hbz]
          linarith
        · rw [mul_comm t (b i), Real.log_mul hbpos.ne' ht0.ne']
          have hml := mul_log_ge_neg_one (hb_nonneg i) (hb_le_one i)
          have h1 : t * (b i * Real.log (b i)) ≥ t * (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left hml ht0.le
          nlinarith
      · have hμpos : 0 < μ i := lt_of_le_of_ne (hμ_nonneg i) (Ne.symm hz)
        simp only [hz, ite_false, zero_mul, add_zero]
        have hwpos : 0 < w i := by
          dsimp [w]
          rw [hw i]
          have h1 : 0 < (1 - t) * μ i := mul_pos (sub_pos.mpr ht1) hμpos
          have h2 : 0 ≤ t * b i := mul_nonneg ht0.le (hb_nonneg i)
          linarith
        have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hwpos hμpos)
        rw [Real.log_div hwpos.ne' hμpos.ne'] at hinv
        have hmul : w i * (1 - (w i / μ i)⁻¹) ≤ w i * (Real.log (w i) - Real.log (μ i)) :=
          mul_le_mul_of_nonneg_left hinv hwpos.le
        have hsimp : w i * (1 - (w i / μ i)⁻¹) = w i - μ i := by
          field_simp [hwpos.ne', hμpos.ne']
        rw [hsimp] at hmul
        have hdiff : w i - μ i = t * (b i - μ i) := by
          dsimp [w]
          rw [hw i]
          ring
        have hmain : μ i * Real.log (μ i) + t * (b i - μ i) * (Real.log (μ i) + 1) ≤
            w i * Real.log (w i) := by
          have h1 : w i * Real.log (w i) =
              w i * (Real.log (w i) - Real.log (μ i)) + w i * Real.log (μ i) := by ring
          have h2 : w i * Real.log (μ i) = μ i * Real.log (μ i) + (w i - μ i) * Real.log (μ i) := by
            ring
          have h3 : μ i * Real.log (μ i) + (w i - μ i) * (Real.log (μ i) + 1) =
              μ i * Real.log (μ i) + t * (b i - μ i) * (Real.log (μ i) + 1) := by
            rw [hdiff]
          linarith only [hmul, h1, h2, h3]
        have hbm : |b i - μ i| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hb_nonneg i, hb_le_one i, hμ_nonneg i, hμ_le_one i]
        have habs_coeff : -(t * (|Real.log (μ i)| + 1)) ≤ t * (b i - μ i) * (Real.log (μ i) + 1) := by
          have hle1 : |b i - μ i| * |Real.log (μ i) + 1| ≤ 1 * (|Real.log (μ i)| + 1) := by
            apply mul_le_mul hbm (abs_add_le _ _ |>.trans (by norm_num)) (abs_nonneg _) (by positivity)
          have hle2 : -(1 * (|Real.log (μ i)| + 1)) ≤ (b i - μ i) * (Real.log (μ i) + 1) := by
            have := neg_abs_le ((b i - μ i) * (Real.log (μ i) + 1))
            rw [abs_mul] at this
            linarith
          nlinarith
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    have hSA : OMA.S_mo_392789.spectralEntropy A =
        ∑ i : Fin n, if μ i = 0 then (0 : ℝ) else μ i * Real.log (μ i) := by
      rw [spectralEntropy_eq_sum hA.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hz
      · simp [μ, hz]
      · rfl
    rw [hSA, kerProjTrace_eq_sum hA.1 B]
    have hker :
        (∑ i : Fin n, if μ i = 0 then b i else 0) =
          ∑ i : Fin n, if hA.1.eigenvalues i = 0 then quad B (hA.1.eigenvectorBasis i) else 0 := rfl
    rw [← hker]
    exact hsum.trans hp
  let x : Fin n → ℝ := fun i => (1 - t) * μ i + t
  have hx_pos : ∀ i, 0 < x i := fun i => by
    dsimp [x]
    linarith [mul_nonneg (sub_nonneg.mpr ht1.le) (hμ_nonneg i)]
  have hTX : ∀ v, quad T v ≤ ∑ i : Fin n, x i * ⟪e i, v⟫ ^ 2 := by
    intro v
    have hAv : quad A v = ∑ i : Fin n, μ i * ⟪e i, v⟫ ^ 2 := quad_hermitian_expand hA.1 v
    have hBv : quad B v ≤ ∑ i : Fin n, 1 * ⟪e i, v⟫ ^ 2 := by
      have hq := quad_le_trace_norm_sq hB v
      rw [hBtr, one_mul, ← e.sum_sq_inner_right v] at hq
      simpa using hq
    calc
      quad T v = (1 - t) * quad A v + t * quad B v := hquad_T v
      _ ≤ (1 - t) * (∑ i : Fin n, μ i * ⟪e i, v⟫ ^ 2) +
          t * (∑ i : Fin n, 1 * ⟪e i, v⟫ ^ 2) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hAv.le (sub_nonneg.mpr ht1.le)
        · exact mul_le_mul_of_nonneg_left hBv ht0.le
      _ = ∑ i : Fin n, x i * ⟪e i, v⟫ ^ 2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [x]
        ring
  have hhi :
      OMA.S_mo_392789.spectralEntropy T ≤
        OMA.S_mo_392789.spectralEntropy A + OMA.S_mo_392789.kerProjTrace A B * t * Real.log t + M_hi * t := by
    have hrev := spectralEntropy_le_of_le_diag hT_psd e x hx_pos hTX
    have hterm (i : Fin n) :
        w i * Real.log (x i) ≤
          (if μ i = 0 then (0 : ℝ) else μ i * Real.log (μ i)) +
            (if μ i = 0 then b i else 0) * t * Real.log t +
            (if μ i = 0 then (0 : ℝ) else |Real.log (μ i)| + (μ i)⁻¹) * t := by
      by_cases hz : μ i = 0
      · simp only [hz, ite_true]
        have hwi : w i = t * b i := by simp [w, hw i, hz]
        have hxi : x i = t := by simp [x, hz]
        rw [hwi, hxi]
        ring_nf
        exact le_rfl
      · have hμpos : 0 < μ i := lt_of_le_of_ne (hμ_nonneg i) (Ne.symm hz)
        simp only [hz, ite_false, zero_mul, add_zero]
        have hlogx : Real.log (x i) ≤ Real.log (μ i) + t / μ i := by
          have hdiv : x i / μ i = 1 + t * (1 - μ i) / μ i := by
            dsimp [x]
            field_simp [hμpos.ne']
            ring
          have hlog_div : Real.log (x i) - Real.log (μ i) = Real.log (x i / μ i) :=
            (Real.log_div (hx_pos i).ne' hμpos.ne').symm
          have hsub1 : Real.log (x i / μ i) ≤ x i / μ i - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (hx_pos i) hμpos)
          have hratio : x i / μ i - 1 ≤ t / μ i := by
            rw [hdiv]
            have h1μ : 1 - μ i ≤ 1 := by linarith [hμ_nonneg i]
            have hm : t * (1 - μ i) ≤ t * 1 := mul_le_mul_of_nonneg_left h1μ ht0.le
            have hdivle : t * (1 - μ i) / μ i ≤ t / μ i := by
              apply div_le_div_of_nonneg_right (by linarith) hμpos.le
            linarith
          linarith
        have hmul1 : w i * Real.log (x i) ≤ w i * Real.log (μ i) + w i * (t / μ i) := by
          have := mul_le_mul_of_nonneg_left hlogx (hw_nonneg i)
          linarith
        have hmul2 : w i * (t / μ i) ≤ t / μ i := by
          have hle := mul_le_mul_of_nonneg_right (hw_le_one i) (div_nonneg ht0.le hμpos.le)
          linarith
        have hbm : |b i - μ i| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hb_nonneg i, hb_le_one i, hμ_nonneg i, hμ_le_one i]
        have hdiff : w i * Real.log (μ i) = μ i * Real.log (μ i) + t * (b i - μ i) * Real.log (μ i) := by
          dsimp [w]
          rw [hw i]
          ring
        have hlin : (b i - μ i) * Real.log (μ i) ≤ |Real.log (μ i)| := by
          calc
            (b i - μ i) * Real.log (μ i) ≤ |(b i - μ i) * Real.log (μ i)| := le_abs_self _
            _ = |b i - μ i| * |Real.log (μ i)| := abs_mul _ _
            _ ≤ 1 * |Real.log (μ i)| := mul_le_mul_of_nonneg_right hbm (abs_nonneg _)
            _ = |Real.log (μ i)| := one_mul _
        have hlin2 : t * (b i - μ i) * Real.log (μ i) ≤ t * |Real.log (μ i)| := by nlinarith
        have hinv : (μ i)⁻¹ * t = t / μ i := by ring
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    have hSA : OMA.S_mo_392789.spectralEntropy A =
        ∑ i : Fin n, if μ i = 0 then (0 : ℝ) else μ i * Real.log (μ i) := by
      rw [spectralEntropy_eq_sum hA.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hz
      · simp [μ, hz]
      · rfl
    rw [hSA, kerProjTrace_eq_sum hA.1 B]
    have hker :
        (∑ i : Fin n, if μ i = 0 then b i else 0) =
          ∑ i : Fin n, if hA.1.eigenvalues i = 0 then quad B (hA.1.eigenvectorBasis i) else 0 := rfl
    rw [← hker]
    exact hrev.trans hsum
  apply abs_le.mpr
  have hMlo_nonneg : 0 ≤ M_lo := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> positivity
  have hMhi_nonneg : 0 ≤ M_hi := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs with hz
    · norm_num
    · have := hμ_nonneg i
      positivity
  constructor <;> nlinarith
