import OMAStatements.S_mo_338468

/-!
# Proof of MathOverflow 338468: A curious switch in infinite dimensions

We prove `OMA.S_mo_338468.main` in eight self-contained sections:
1. Calkin algebra, Schauder compactness of adjoints, Atkinson's theorem, index-0 lifting,
   and local constancy & additivity of the Fredholm index.
2. Bartle–Graves continuous section, homotopy equivalences `Φ(E) ≃ₕ Q(E)ˣ` and
   `Φ₀(E) ≃ₕ Q(E)ˣ₀`, and the locally trivial principal `GL_c(E)`-bundle
   `GL_c(E) ↪ GL(E) → Q(E)ˣ₀`.
3. Finite-dimensional regime: collapse of `Q(V)` and `Φ(V)` vs non-path-connectedness of `GL(V)`.
4. Infinite-dimensional separable Hilbert spaces: countable Hilbert basis, unilateral shifts,
   surjectivity of `fredholmIndex`, and index splitting `Φ(H) ≃ₕ ℤ × Φ₀(H)`.
5. Kuiper's theorem (`ContractibleSpace (BoundedGL H)`) via the Eilenberg swindle, compact
   parameter nullhomotopy, and nerve/skeleton induction.
6. Classifying-space homotopy shift `π_{n+1}(Φ₀(H), I) ≃ π_n(GL_c(H), I)` via explicit group
   homotopy lifting.
7. Palais stabilization `π_n(GL_c(H), I) ≃ lim_{k→∞} π_n(GL(ℝ^k), I)`.
8. Concrete nontriviality `π₀(GL_c(H)) ≃ ℤ/2ℤ`, `π₁(Φ₀(H), I) ≃ ℤ/2ℤ`, and non-contractibility
   of `Φ₀(H)` and `Φ(H)`.
-/

namespace OMA.P_mo_338468

open scoped Topology ContinuousMap unitInterval RealInnerProductSpace
open OMA.S_mo_338468 Filter Set

universe u

/-! ### Section 1: Calkin Algebra, Atkinson's Theorem, and Fredholm Index -/

section Section1

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma calkinMk_norm_le (T : E →L[ℝ] E) : ‖calkinMk E T‖ ≤ ‖T‖ :=
  Submodule.Quotient.norm_mk_le (compactSubmodule E) T

lemma calkinMk_continuous : Continuous (calkinMk E) := by
  refine AddMonoidHomClass.continuous_of_bound (calkinMk E).toAddMonoidHom 1 ?_
  intro T
  simpa using calkinMk_norm_le T

lemma calkinMk_eq_zero_iff (T : E →L[ℝ] E) :
    calkinMk E T = 0 ↔ IsCompactOperator (T : E → E) := by
  change Submodule.Quotient.mk (p := compactSubmodule E) T = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

lemma calkinMk_eq_iff (S T : E →L[ℝ] E) :
    calkinMk E S = calkinMk E T ↔ IsCompactOperator ((S - T : E →L[ℝ] E) : E → E) := by
  rw [← sub_eq_zero, ← map_sub, calkinMk_eq_zero_iff]

lemma calkinMk_add_compact (T K : E →L[ℝ] E) (hK : IsCompactOperator (K : E → E)) :
    calkinMk E (T + K) = calkinMk E T := by
  rw [map_add, (calkinMk_eq_zero_iff K).mpr hK, add_zero]

omit [CompleteSpace E] in
/-- Every continuous linear operator with finite-dimensional range is compact. -/
lemma isCompactOperator_of_finiteDimensional_range {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E →L[ℝ] F) (hfin : FiniteDimensional ℝ (LinearMap.range K.toLinearMap)) :
    IsCompactOperator (K : E → F) := by
  let R := LinearMap.range K.toLinearMap
  have : FiniteDimensional ℝ R := hfin
  let K' : E →L[ℝ] R := K.codRestrict R (fun x => ⟨x, rfl⟩)
  have hid : IsCompactOperator (_root_.id : R → R) := isCompactOperator_id
  have hcomp : IsCompactOperator ((R.subtypeL.comp K' : E →L[ℝ] F) : E → F) :=
    (hid.comp_clm K').clm_comp R.subtypeL
  have heq : (R.subtypeL.comp K' : E → F) = (K : E → F) := by
    ext x; rfl
  rwa [heq] at hcomp

/-- Schauder's theorem on real Hilbert spaces: the adjoint of a compact operator is compact. -/
lemma isCompactOperator_adjoint {K : E →L[ℝ] E} (hK : IsCompactOperator (K : E → E)) :
    IsCompactOperator ((ContinuousLinearMap.adjoint K : E →L[ℝ] E) : E → E) := by
  set Ks : E →L[ℝ] E := ContinuousLinearMap.adjoint K
  have hiff := isCompactOperator_iff_isCompact_closure_image_closedBall (𝕜₁ := ℝ) (𝕜₂ := ℝ)
    (f := Ks.toLinearMap) (r := (1 : ℝ)) zero_lt_one
  change IsCompactOperator (Ks.toLinearMap : E → E)
  rw [hiff, isCompact_iff_isSeqCompact]
  intro y hy
  -- First approximate each `y n` in the closure by `K* (x n)` with `‖x n‖ ≤ 1`
  have hex : ∀ n : ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ ‖Ks x - y n‖ < 1 / (n + 1 : ℝ) := by
    intro n
    have hmem : y n ∈ closure ((Ks : E → E) '' Metric.closedBall 0 1) := hy n
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨z, ⟨x, hx, rfl⟩, hdist⟩ := hmem (1 / (n + 1 : ℝ)) (by positivity)
    refine ⟨x, by simpa [Metric.mem_closedBall] using hx, ?_⟩
    simpa [dist_eq_norm, norm_sub_rev] using hdist
  choose x hx_norm hx_approx using hex
  have hbound : ∀ n : ℕ, Ks (x n) ∈ Metric.closedBall (0 : E) (‖Ks‖ + 1) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖Ks (x n)‖ ≤ ‖Ks‖ * ‖x n‖ := Ks.le_opNorm (x n)
      _ ≤ ‖Ks‖ * 1 := mul_le_mul_of_nonneg_left (hx_norm n) (norm_nonneg _)
      _ ≤ ‖Ks‖ + 1 := by linarith
  obtain ⟨C, hC_comp, hC_sub⟩ := hK.image_closedBall_subset_compact (‖Ks‖ + 1)
  have hmemC : ∀ n : ℕ, K (Ks (x n)) ∈ C := fun n => hC_sub ⟨Ks (x n), hbound n, rfl⟩
  obtain ⟨z, -, φ, hφ_mono, hφ_tend⟩ := hC_comp.tendsto_subseq hmemC
  have hKKs_cauchy : CauchySeq (fun n => K (Ks (x (φ n)))) := hφ_tend.cauchySeq
  have hKs_cauchy : CauchySeq (fun n => Ks (x (φ n))) := by
    rw [Metric.cauchySeq_iff] at hKKs_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hKKs_cauchy (ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 : ‖K (Ks (x (φ m))) - K (Ks (x (φ n)))‖ < ε ^ 2 / 4 := by
      simpa [dist_eq_norm] using hN m hm n hn
    have hdiff : ‖Ks (x (φ m)) - Ks (x (φ n))‖ ^ 2 ≤
        2 * ‖K (Ks (x (φ m))) - K (Ks (x (φ n)))‖ := by
      have hsq : ‖Ks (x (φ m)) - Ks (x (φ n))‖ ^ 2 =
          ⟪Ks (x (φ m) - x (φ n)), Ks (x (φ m) - x (φ n))⟫ := by
        rw [← map_sub, real_inner_self_eq_norm_sq]
      rw [hsq]
      have hadj : ⟪Ks (x (φ m) - x (φ n)), Ks (x (φ m) - x (φ n))⟫ =
          ⟪x (φ m) - x (φ n), K (Ks (x (φ m) - x (φ n)))⟫ := by
        have h := ContinuousLinearMap.adjoint_inner_right K
          (Ks (x (φ m) - x (φ n))) (x (φ m) - x (φ n))
        exact h.trans (real_inner_comm _ _)
      rw [hadj]
      calc ⟪x (φ m) - x (φ n), K (Ks (x (φ m) - x (φ n)))⟫
          ≤ ‖x (φ m) - x (φ n)‖ * ‖K (Ks (x (φ m) - x (φ n)))‖ := real_inner_le_norm _ _
        _ ≤ 2 * ‖K (Ks (x (φ m))) - K (Ks (x (φ n)))‖ := by
          rw [map_sub, map_sub]
          have hx2 : ‖x (φ m) - x (φ n)‖ ≤ 2 := by
            calc ‖x (φ m) - x (φ n)‖ ≤ ‖x (φ m)‖ + ‖x (φ n)‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (hx_norm _) (hx_norm _)
              _ = 2 := by norm_num
          exact mul_le_mul_of_nonneg_right hx2 (norm_nonneg _)
    have hsq_lt : ‖Ks (x (φ m)) - Ks (x (φ n))‖ ^ 2 < ε ^ 2 := by nlinarith
    rw [dist_eq_norm]
    have hnn : 0 ≤ ‖Ks (x (φ m)) - Ks (x (φ n))‖ := norm_nonneg _
    nlinarith
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hKs_cauchy
  have hy_tend : Tendsto (fun n => y (φ n)) atTop (𝓝 w) := by
    have hdiff_zero : Tendsto (fun n => y (φ n) - Ks (x (φ n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
      rw [norm_sub_rev]
      exact (hx_approx (φ n)).le
    simpa using hdiff_zero.add hw
  have hw_mem : w ∈ closure ((Ks : E → E) '' Metric.closedBall 0 1) :=
    isClosed_closure.mem_of_tendsto hy_tend (Eventually.of_forall fun n => hy (φ n))
  exact ⟨w, hw_mem, φ, hφ_mono, hy_tend⟩

/-- Left regularizer implies finite-dimensional kernel, bounded below on `(ker T)ᗮ`,
closed range, and strictness. -/
lemma fredholm_left_part {T S : E →L[ℝ] E}
    (hST : IsCompactOperator ((S * T - 1 : E →L[ℝ] E) : E → E)) :
    FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) ∧
    (LinearMap.ker T.toLinearMap).ClosedComplemented ∧
    IsClosed (LinearMap.range T.toLinearMap : Set E) ∧
    Topology.IsStrictMap T := by
  set K₁ : E →L[ℝ] E := S * T - 1
  -- 1. Finite-dimensional kernel
  have hker_fin : FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) := by
    have hK1_ker : ∀ x : LinearMap.ker T.toLinearMap, (-K₁) x.1 = x.1 := fun x => by
      have hx : T x.1 = 0 := x.2
      change -(S (T x.1) - x.1) = x.1
      rw [hx, map_zero, zero_sub, neg_neg]
    have hid_eq : (_root_.id : LinearMap.ker T.toLinearMap → LinearMap.ker T.toLinearMap) =
        fun x => ⟨(-K₁) x.1, by rw [hK1_ker x]; exact x.2⟩ := by
      ext ⟨x, hx⟩
      exact (hK1_ker ⟨x, hx⟩).symm
    have hcomp_sub : IsCompactOperator
        (((-K₁).comp (LinearMap.ker T.toLinearMap).subtypeL : LinearMap.ker T.toLinearMap →L[ℝ] E) :
          LinearMap.ker T.toLinearMap → E) :=
      hST.neg.comp_clm (LinearMap.ker T.toLinearMap).subtypeL
    have hker_closed : IsClosed (LinearMap.ker T.toLinearMap : Set E) := by
      have : (LinearMap.ker T.toLinearMap : Set E) = T ⁻¹' {0} := rfl
      rw [this]
      exact isClosed_singleton.preimage T.continuous
    have hcomp_id : IsCompactOperator
        (_root_.id : LinearMap.ker T.toLinearMap → LinearMap.ker T.toLinearMap) := by
      rw [hid_eq]
      exact hcomp_sub.codRestrict (V := LinearMap.ker T.toLinearMap)
        (fun x => by change (-K₁) x.1 ∈ LinearMap.ker T.toLinearMap; rw [hK1_ker x]; exact x.2)
        hker_closed
    exact FiniteDimensional.of_isCompactOperator_id (𝕜 := ℝ) hcomp_id
  -- 2. Complemented kernel via orthogonal complement
  have : FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) := hker_fin
  have : CompleteSpace (LinearMap.ker T.toLinearMap) :=
    FiniteDimensional.complete ℝ _
  have hker_compl : (LinearMap.ker T.toLinearMap).ClosedComplemented :=
    ⟨(LinearMap.ker T.toLinearMap).orthogonalProjectionOnto,
      fun x => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  -- 3. T restricted to `(ker T)ᗮ` is bounded below
  set E₁ := (LinearMap.ker T.toLinearMap)ᗮ
  have hbb : ∃ c > 0, ∀ x : E₁, c * ‖x‖ ≤ ‖T x.1‖ := by
    by_contra h
    push Not at h
    have hex : ∀ n : ℕ, ∃ x : E₁, ‖x‖ = 1 ∧ ‖T x.1‖ < 1 / (n + 1 : ℝ) := by
      intro n
      obtain ⟨x, hx⟩ := h (1 / (n + 1 : ℝ)) (by positivity)
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0] at hx; simp at hx
      have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne']
      · change ‖T (‖x‖⁻¹ • x.1)‖ < 1 / (n + 1 : ℝ)
        rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ hnpos]
        simpa [mul_comm] using hx
    choose x hx_norm hx_small using hex
    have hTx_zero : Tendsto (fun n => T (x n).1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hx_small n).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hSTx_zero : Tendsto (fun n => (S * T) (x n).1) atTop (𝓝 0) := by
      have hS0 : Tendsto S (𝓝 0) (𝓝 0) := by
        simpa using S.continuous.continuousAt (x := (0 : E)) |>.tendsto
      exact hS0.comp hTx_zero
    obtain ⟨C, hC_comp, hC_sub⟩ := hST.image_closedBall_subset_compact 1
    have hmemC : ∀ n, K₁ (x n).1 ∈ C := fun n =>
      hC_sub ⟨(x n).1, by rw [Metric.mem_closedBall, dist_zero_right]; exact (hx_norm n).le, rfl⟩
    obtain ⟨y, -, φ, hφ_mono, hφ_tend⟩ := hC_comp.tendsto_subseq hmemC
    have hx_tend : Tendsto (fun n => (x (φ n)).1) atTop (𝓝 (-y)) := by
      have heq : (fun n => (x (φ n)).1) = fun n => (S * T) (x (φ n)).1 - K₁ (x (φ n)).1 := by
        ext n
        change (x (φ n)).1 = S (T (x (φ n)).1) - (S (T (x (φ n)).1) - (x (φ n)).1)
        abel
      rw [heq]
      have hsub := (hSTx_zero.comp hφ_mono.tendsto_atTop).sub hφ_tend
      rwa [zero_sub] at hsub
    have hy_mem_E₁ : -y ∈ E₁ :=
      (LinearMap.ker T.toLinearMap).isClosed_orthogonal.mem_of_tendsto hx_tend
        (Eventually.of_forall fun n => (x (φ n)).2)
    have hy_norm : ‖-y‖ = 1 := by
      have hnt := hx_tend.norm
      have hconst : (fun n => ‖(x (φ n)).1‖) = fun _ => (1 : ℝ) := funext fun n => hx_norm (φ n)
      rw [hconst] at hnt
      exact tendsto_nhds_unique hnt tendsto_const_nhds
    have hy_ker : -y ∈ LinearMap.ker T.toLinearMap := by
      change T (-y) = 0
      exact tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hx_tend)
        (hTx_zero.comp hφ_mono.tendsto_atTop)
    have hy_zero : -y = 0 := by
      have := Submodule.inner_right_of_mem_orthogonal hy_ker hy_mem_E₁
      exact inner_self_eq_zero.mp this
    rw [hy_zero, norm_zero] at hy_norm
    norm_num at hy_norm
  obtain ⟨c, hc_pos, hc⟩ := hbb
  -- 4. Closed range and strictness from bounded-below restriction on `(ker T)ᗮ`
  have hT_range_eq : (LinearMap.range T.toLinearMap : Set E) =
      Set.range (T.comp E₁.subtypeL) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      let p := (LinearMap.ker T.toLinearMap).orthogonalProjectionOnto x
      refine ⟨⟨x - p.1, Submodule.sub_starProjection_mem_orthogonal x⟩, ?_⟩
      change T (x - p.1) = T x
      rw [map_sub]
      have hp0 : T p.1 = 0 := p.2
      rw [hp0, sub_zero]
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
  have : CompleteSpace E₁ := (LinearMap.ker T.toLinearMap).isClosed_orthogonal.completeSpace_coe
  have hanti : AntilipschitzWith (NNReal.mk c⁻¹ (by positivity)) (T.comp E₁.subtypeL) := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro a b
    have h1 := hc (a - b)
    have h2 : c * ‖a - b‖ ≤ ‖(T.comp E₁.subtypeL) a - (T.comp E₁.subtypeL) b‖ := by
      simpa [map_sub] using h1
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖a - b‖ = c⁻¹ * (c * ‖a - b‖) := by field_simp
      _ ≤ c⁻¹ * ‖(T.comp E₁.subtypeL) a - (T.comp E₁.subtypeL) b‖ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  have hclosed_emb : Topology.IsClosedEmbedding (T.comp E₁.subtypeL) :=
    hanti.isClosedEmbedding (T.comp E₁.subtypeL).uniformContinuous
  have hrange_closed : IsClosed (LinearMap.range T.toLinearMap : Set E) := by
    rw [hT_range_eq]
    exact hclosed_emb.isClosed_range
  -- 5. Strictness: `Set.rangeFactorization T` admits a continuous right inverse
  have hstrict : Topology.IsStrictMap T := by
    have hreq : Set.range (T : E → E) = Set.range (T.comp E₁.subtypeL) := by
      simpa [LinearMap.coe_range] using hT_range_eq
    have hrf_emb : Topology.IsEmbedding (Set.rangeFactorization (T.comp E₁.subtypeL)) :=
      hclosed_emb.isEmbedding.codRestrict _ _
    let eRange : E₁ ≃ₜ Set.range (T.comp E₁.subtypeL) :=
      hrf_emb.toHomeomorphOfSurjective Set.rangeFactorization_surjective
    let sec : Set.range (T : E → E) → E := fun y => (eRange.symm ⟨y.1, hreq ▸ y.2⟩).1
    have hsec_cont : Continuous sec :=
      continuous_subtype_val.comp (eRange.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun y => hreq ▸ y.2))
    have hsec_ri : ∀ y : Set.range (T : E → E), Set.rangeFactorization T (sec y) = y := by
      intro y
      apply Subtype.ext
      have h1 : (eRange (eRange.symm ⟨y.1, hreq ▸ y.2⟩)).1 = y.1 :=
        congrArg Subtype.val (eRange.apply_symm_apply ⟨y.1, hreq ▸ y.2⟩)
      exact h1
    rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization]
    refine { surjective := Set.rangeFactorization_surjective, eq_coinduced := TopologicalSpace.ext_iff.mpr fun s => ?_ }
    change IsOpen s ↔ IsOpen (Set.rangeFactorization T ⁻¹' s)
    refine ⟨fun hs => hs.preimage T.continuous.rangeFactorization, fun hs => ?_⟩
    have heq : s = sec ⁻¹' (Set.rangeFactorization T ⁻¹' s) := by
      ext y; simp [hsec_ri y]
    rw [heq]
    exact hs.preimage hsec_cont
  exact ⟨hker_fin, hker_compl, hrange_closed, hstrict⟩

/-- Atkinson's theorem: `T : E →L[ℝ] E` is Fredholm iff its image in `Calkin E` is a unit. -/
theorem atkinson_iff (T : E →L[ℝ] E) : T.IsFredholm ↔ IsUnit (calkinMk E T) := by
  constructor
  · intro hT
    obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
    set S := pkg.quasiInverse
    obtain ⟨hleft_q, hright_q⟩ := pkg.isQuasiInverse
    have hST_fg : (LinearMap.range ((S * T - 1 : E →L[ℝ] E).toLinearMap)).FG := by
      have h : (S.toLinearMap.comp T.toLinearMap - LinearMap.id).HasNoetherianRange :=
        LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.mp hleft_q
      exact h.hasFiniteRange
    have hTS_fg : (LinearMap.range ((T * S - 1 : E →L[ℝ] E).toLinearMap)).FG := by
      have h : (T.toLinearMap.comp S.toLinearMap - LinearMap.id).HasNoetherianRange :=
        LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.mp hright_q
      exact h.hasFiniteRange
    have hST_fin : FiniteDimensional ℝ (LinearMap.range ((S * T - 1 : E →L[ℝ] E).toLinearMap)) :=
      Module.Finite.of_fg hST_fg
    have hTS_fin : FiniteDimensional ℝ (LinearMap.range ((T * S - 1 : E →L[ℝ] E).toLinearMap)) :=
      Module.Finite.of_fg hTS_fg
    have hST_comp : IsCompactOperator ((S * T - 1 : E →L[ℝ] E) : E → E) :=
      isCompactOperator_of_finiteDimensional_range _ hST_fin
    have hTS_comp : IsCompactOperator ((T * S - 1 : E →L[ℝ] E) : E → E) :=
      isCompactOperator_of_finiteDimensional_range _ hTS_fin
    have hleft : calkinMk E S * calkinMk E T = 1 := by
      rw [← map_mul, ← map_one (calkinMk E)]
      exact (calkinMk_eq_iff _ _).mpr hST_comp
    have hright : calkinMk E T * calkinMk E S = 1 := by
      rw [← map_mul, ← map_one (calkinMk E)]
      exact (calkinMk_eq_iff _ _).mpr hTS_comp
    exact ⟨⟨calkinMk E T, calkinMk E S, hright, hleft⟩, rfl⟩
  · rintro ⟨u, hu⟩
    obtain ⟨S, hS⟩ := Submodule.Quotient.mk_surjective (compactSubmodule E) u.inv
    have hS' : calkinMk E S = u.inv := hS
    have hT' : calkinMk E T = u.val := hu.symm
    have hST : IsCompactOperator ((S * T - 1 : E →L[ℝ] E) : E → E) := by
      rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, hS', hT', u.inv_val, sub_self]
    have hTS : IsCompactOperator ((T * S - 1 : E →L[ℝ] E) : E → E) := by
      rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, hS', hT', u.val_inv, sub_self]
    obtain ⟨hker_fin, hker_compl, hrange_closed, hstrict⟩ := fredholm_left_part hST
    -- Adjoint gives finite-dimensional cokernel
    have hTS_adj : IsCompactOperator
        ((ContinuousLinearMap.adjoint S * ContinuousLinearMap.adjoint T - 1 : E →L[ℝ] E) : E → E) := by
      have heq : ContinuousLinearMap.adjoint S * ContinuousLinearMap.adjoint T - 1 =
          ContinuousLinearMap.adjoint (T * S - 1) := by
        rw [map_sub]
        have hid : ContinuousLinearMap.adjoint (1 : E →L[ℝ] E) = 1 := ContinuousLinearMap.adjoint_id
        rw [hid]
        congr 1
        exact (ContinuousLinearMap.adjoint_comp T S).symm
      rw [heq]
      exact isCompactOperator_adjoint hTS
    obtain ⟨hker_adj_fin, -, -, -⟩ := fredholm_left_part hTS_adj
    -- Identify `ker T*` with `(range T)ᗮ`
    have hker_adj_eq : LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap =
        (LinearMap.range T.toLinearMap)ᗮ := by
      ext y
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
      constructor
      · intro hy z ⟨x, hx⟩
        subst hx
        have h1 := ContinuousLinearMap.adjoint_inner_right T x y
        change ⟪T x, y⟫ = 0
        rw [← h1, hy, inner_zero_right]
      · intro hy
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        have h1 := ContinuousLinearMap.adjoint_inner_left T (ContinuousLinearMap.adjoint T y) y
        rw [h1, real_inner_comm]
        exact hy (T (ContinuousLinearMap.adjoint T y)) ⟨ContinuousLinearMap.adjoint T y, rfl⟩
    have : FiniteDimensional ℝ (LinearMap.range T.toLinearMap)ᗮ := by
      rwa [← hker_adj_eq]
    have : CompleteSpace (LinearMap.range T.toLinearMap) := hrange_closed.completeSpace_coe
    have hcoker_equiv : (E ⧸ LinearMap.range T.toLinearMap) ≃ₗ[ℝ]
        (LinearMap.range T.toLinearMap)ᗮ :=
      (LinearMap.range T.toLinearMap).quotientEquivOfIsCompl _
        (LinearMap.range T.toLinearMap).isCompl_orthogonal
    have hcoker_fin : (LinearMap.range T.toLinearMap).CoFG :=
      hcoker_equiv.symm.finiteDimensional
    exact ⟨hstrict, hrange_closed, hker_fin, hcoker_fin, hker_compl⟩

lemma isFredholm_comp {S T : E →L[ℝ] E} (hS : S.IsFredholm) (hT : T.IsFredholm) :
    (S.comp T).IsFredholm := by
  rw [atkinson_iff] at hS hT ⊢
  change IsUnit (calkinMk E (S * T))
  rw [map_mul]
  exact hS.mul hT

lemma isFredholm_of_isUnit {A : E →L[ℝ] E} (hA : IsUnit A) : A.IsFredholm := by
  rw [atkinson_iff]
  exact hA.map (calkinMk E)

lemma fredholmIndex_of_isUnit (A : BoundedGL E) :
    fredholmIndex ⟨A.1, isFredholm_of_isUnit A.isUnit⟩ = 0 := by
  unfold fredholmIndex
  have hker : LinearMap.ker A.1.toLinearMap = ⊥ := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_bot]
    constructor
    · intro hx
      have h1 : A⁻¹.1 (A.1 x) = x :=
        congrArg (fun f : E →L[ℝ] E => f x) A.inv_mul
      rw [hx, map_zero] at h1
      exact h1.symm
    · rintro rfl; simp
  have hrange : LinearMap.range A.1.toLinearMap = ⊤ := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_top, iff_true]
    refine ⟨A⁻¹.1 y, ?_⟩
    exact congrArg (fun f : E →L[ℝ] E => f y) A.mul_inv
  rw [hker, hrange, finrank_bot]
  have : Subsingleton (E ⧸ (⊤ : Submodule ℝ E)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  rw [Module.finrank_zero_of_subsingleton]
  rfl

/-- Characterization of `CalkinUnitsZero E` as the Calkin images of index-0 Fredholm operators. -/
theorem mem_calkinUnitsZero_iff (u : CalkinUnits E) :
    u ∈ CalkinUnitsZero E ↔ ∃ T : FredholmZero E, calkinMk E T.1.1 = u.1 := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨⟨⟨A.1, isFredholm_of_isUnit A.isUnit⟩, fredholmIndex_of_isUnit A⟩, rfl⟩
  · rintro ⟨⟨⟨T, hT⟩, hind⟩, hTu⟩
    have : FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) := hT.finite_ker
    have : CompleteSpace (LinearMap.ker T.toLinearMap) := FiniteDimensional.complete ℝ _
    have : CompleteSpace (LinearMap.range T.toLinearMap) := hT.isClosed_range.completeSpace_coe
    have hcoker_equiv : (E ⧸ LinearMap.range T.toLinearMap) ≃ₗ[ℝ]
        (LinearMap.range T.toLinearMap)ᗮ :=
      (LinearMap.range T.toLinearMap).quotientEquivOfIsCompl _
        (LinearMap.range T.toLinearMap).isCompl_orthogonal
    have : FiniteDimensional ℝ (E ⧸ LinearMap.range T.toLinearMap) := hT.finite_coker
    have : FiniteDimensional ℝ (LinearMap.range T.toLinearMap)ᗮ :=
      hcoker_equiv.finiteDimensional
    have hdim : Module.finrank ℝ (LinearMap.ker T.toLinearMap) =
        Module.finrank ℝ (LinearMap.range T.toLinearMap)ᗮ := by
      have h1 : (Module.finrank ℝ (LinearMap.ker T.toLinearMap) : ℤ) =
          (Module.finrank ℝ (E ⧸ LinearMap.range T.toLinearMap) : ℤ) := sub_eq_zero.mp hind
      have h2 : Module.finrank ℝ (LinearMap.ker T.toLinearMap) =
          Module.finrank ℝ (E ⧸ LinearMap.range T.toLinearMap) := Int.ofNat.inj h1
      rw [h2, hcoker_equiv.finrank_eq]
    obtain ⟨e⟩ := Nonempty.intro (LinearEquiv.ofFinrankEq _ _ hdim)
    let eC : LinearMap.ker T.toLinearMap ≃L[ℝ] (LinearMap.range T.toLinearMap)ᗮ :=
      e.toContinuousLinearEquiv
    let K : E →L[ℝ] E :=
      (LinearMap.range T.toLinearMap)ᗮ.subtypeL.comp
        (eC.toContinuousLinearMap.comp (LinearMap.ker T.toLinearMap).orthogonalProjectionOnto)
    have hK_comp : IsCompactOperator (K : E → E) := by
      have hsub : LinearMap.range K.toLinearMap ≤ (LinearMap.range T.toLinearMap)ᗮ := by
        rintro _ ⟨x, rfl⟩; exact (eC _).2
      exact isCompactOperator_of_finiteDimensional_range K (Submodule.finiteDimensional_of_le hsub)
    let A : E →L[ℝ] E := T + K
    have hA_bij : Function.Bijective A := by
      constructor
      · intro x y hxy
        have hsub0 : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        have hT0 : T (x - y) ∈ LinearMap.range T.toLinearMap := ⟨x - y, rfl⟩
        have hK0 : K (x - y) ∈ (LinearMap.range T.toLinearMap)ᗮ := (eC _).2
        have horth : ⟪T (x - y), K (x - y)⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal hT0 hK0
        have hsum0 : T (x - y) + K (x - y) = 0 := hsub0
        have hnorm : ‖T (x - y)‖ ^ 2 + ‖K (x - y)‖ ^ 2 = 0 := by
          have := congrArg (fun v : E => ‖v‖ ^ 2) hsum0
          rw [norm_add_sq_real, horth, norm_zero] at this
          linarith
        have hTz : T (x - y) = 0 := by
          have : ‖T (x - y)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖T (x - y)‖, sq_nonneg ‖K (x - y)‖]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        have hKz : K (x - y) = 0 := by
          have : ‖K (x - y)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖T (x - y)‖, sq_nonneg ‖K (x - y)‖]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        have hmemker : x - y ∈ LinearMap.ker T.toLinearMap := hTz
        have hproj : (LinearMap.ker T.toLinearMap).orthogonalProjectionOnto (x - y) =
            ⟨x - y, hmemker⟩ :=
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - y, hmemker⟩
        have hez : eC ⟨x - y, hmemker⟩ = 0 := by
          apply Subtype.ext
          change K (x - y) = 0 at hKz
          simpa [K, hproj] using hKz
        have hxy0 : (⟨x - y, hmemker⟩ : LinearMap.ker T.toLinearMap) = 0 := eC.injective (by simpa using hez)
        exact sub_eq_zero.mp (congrArg Subtype.val hxy0)
      · intro y
        let y₁ := (LinearMap.range T.toLinearMap).orthogonalProjectionOnto y
        let y₂ := (LinearMap.range T.toLinearMap)ᗮ.orthogonalProjectionOnto y
        obtain ⟨x₁, hx₁⟩ := y₁.2
        let x₁' : E := x₁ - ((LinearMap.ker T.toLinearMap).orthogonalProjectionOnto x₁).1
        have hx₁'_orth : x₁' ∈ (LinearMap.ker T.toLinearMap)ᗮ :=
          Submodule.sub_starProjection_mem_orthogonal x₁
        have hx₁'_T : T x₁' = y₁.1 := by
          change T (x₁ - ((LinearMap.ker T.toLinearMap).orthogonalProjectionOnto x₁).1) = y₁.1
          rw [map_sub]
          have hp0 : T ((LinearMap.ker T.toLinearMap).orthogonalProjectionOnto x₁).1 = 0 :=
            ((LinearMap.ker T.toLinearMap).orthogonalProjectionOnto x₁).2
          rw [hp0, sub_zero]
          exact hx₁
        have hx₁'_K : K x₁' = 0 := by
          have hp0 : (LinearMap.ker T.toLinearMap).orthogonalProjectionOnto x₁' = 0 :=
            (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := LinearMap.ker T.toLinearMap)).mpr hx₁'_orth
          simp [K, hp0]
        let x₂ : LinearMap.ker T.toLinearMap := eC.symm y₂
        have hx₂_T : T x₂.1 = 0 := x₂.2
        have hx₂_K : K x₂.1 = y₂.1 := by
          have hp : (LinearMap.ker T.toLinearMap).orthogonalProjectionOnto x₂.1 = x₂ :=
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x₂
          simp [K, hp, x₂]
        refine ⟨x₁' + x₂.1, ?_⟩
        change T (x₁' + x₂.1) + K (x₁' + x₂.1) = y
        rw [map_add, map_add, hx₁'_T, hx₂_T, hx₁'_K, hx₂_K, add_zero, zero_add]
        have hdecomp := Submodule.starProjection_add_starProjection_orthogonal
          (K := LinearMap.range T.toLinearMap) y
        exact hdecomp
    let eA : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hA_bij.1) (LinearMap.range_eq_top.mpr hA_bij.2)
    let uA : BoundedGL E :=
      ⟨eA.toContinuousLinearMap, eA.symm.toContinuousLinearMap,
        by ext x; simp, by ext x; simp⟩
    refine ⟨uA, ?_⟩
    ext
    change calkinMk E (T + K) = u.1
    rw [map_add, (calkinMk_eq_zero_iff K).mpr hK_comp, add_zero, hTu]

/-- Local constancy of the Fredholm index via Schur complement in a neighborhood of `T`. -/
theorem fredholmIndex_continuous : Continuous (fredholmIndex (E := E)) := by
  rw [continuous_discrete_rng]
  intro k
  rw [isOpen_iff_forall_mem_open]
  intro T hTk
  -- Decompose domain `E = Kᗮ ⊕ K` and codomain `E = R ⊕ Rᗮ`
  set K := LinearMap.ker T.1.toLinearMap
  set R := LinearMap.range T.1.toLinearMap
  have : FiniteDimensional ℝ K := T.2.finite_ker
  have : CompleteSpace K := FiniteDimensional.complete ℝ _
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  have : CompleteSpace R := T.2.isClosed_range.completeSpace_coe
  have : CompleteSpace Rᗮ := R.isClosed_orthogonal.completeSpace_coe
  have hcoker_equiv : (E ⧸ R) ≃ₗ[ℝ] Rᗮ :=
    R.quotientEquivOfIsCompl Rᗮ R.isCompl_orthogonal
  have : FiniteDimensional ℝ (E ⧸ R) := T.2.finite_coker
  have : FiniteDimensional ℝ Rᗮ := hcoker_equiv.finiteDimensional
  -- Restriction `T₁₁ : Kᗮ →L[ℝ] R` is bijective, hence a `ContinuousLinearEquiv`
  let block11 (S : E →L[ℝ] E) : Kᗮ →L[ℝ] R :=
    R.orthogonalProjectionOnto.comp (S.comp Kᗮ.subtypeL)
  have hT11_bij : Function.Bijective (block11 T.1) := by
    constructor
    · intro a b hab
      have hTa : T.1 (a.1 - b.1) = 0 := by
        have hmem : T.1 (a.1 - b.1) ∈ R := ⟨a.1 - b.1, rfl⟩
        have hproj : R.orthogonalProjectionOnto (T.1 (a.1 - b.1)) = ⟨T.1 (a.1 - b.1), hmem⟩ :=
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T.1 (a.1 - b.1), hmem⟩
        have h0 : R.orthogonalProjectionOnto (T.1 (a.1 - b.1)) = 0 := by
          simpa [block11, map_sub, sub_eq_zero] using hab
        exact congrArg Subtype.val (hproj.symm.trans h0)
      have hker : a.1 - b.1 ∈ K := hTa
      have horth : a.1 - b.1 ∈ Kᗮ := Kᗮ.sub_mem a.2 b.2
      have : a.1 - b.1 = 0 := inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hker horth)
      exact Subtype.ext (sub_eq_zero.mp this)
    · rintro ⟨y, ⟨x, hx⟩⟩
      let x' : Kᗮ := ⟨x - (K.orthogonalProjectionOnto x).1, Submodule.sub_starProjection_mem_orthogonal x⟩
      refine ⟨x', ?_⟩
      have hTx' : T.1 x'.1 = y := by
        change T.1 (x - (K.orthogonalProjectionOnto x).1) = y
        rw [map_sub]
        have hp0 : T.1 (K.orthogonalProjectionOnto x).1 = 0 := (K.orthogonalProjectionOnto x).2
        rw [hp0, sub_zero]
        exact hx
      apply Subtype.ext
      change (R.orthogonalProjectionOnto (T.1 x'.1)).1 = y
      have hyR : y ∈ R := ⟨x, hx⟩
      rw [hTx', Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hyR⟩]
  let T11 : Kᗮ ≃L[ℝ] R := ContinuousLinearEquiv.ofBijective (block11 T.1)
    (LinearMap.ker_eq_bot.mpr hT11_bij.1) (LinearMap.range_eq_top.mpr hT11_bij.2)
  -- Map `S ↦ T11⁻¹ ∘ block11 S : Kᗮ →L[ℝ] Kᗮ` is continuous and sends `T` to `1`
  let Φ : Fredholm E → (Kᗮ →L[ℝ] Kᗮ) := fun S => T11.symm.toContinuousLinearMap.comp (block11 S.1)
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous (fun S : Fredholm E => S.1) := continuous_subtype_val
    have h2 : Continuous (fun S : Fredholm E => S.1.comp Kᗮ.subtypeL) :=
      ((ContinuousLinearMap.compL ℝ Kᗮ E E).flip Kᗮ.subtypeL).continuous.comp h1
    have h3 : Continuous (fun S : Fredholm E => block11 S.1) :=
      (ContinuousLinearMap.compL ℝ Kᗮ E R R.orthogonalProjectionOnto).continuous.comp h2
    exact (ContinuousLinearMap.compL ℝ Kᗮ R Kᗮ T11.symm.toContinuousLinearMap).continuous.comp h3
  let U : Set (Fredholm E) := Φ ⁻¹' {A : Kᗮ →L[ℝ] Kᗮ | IsUnit A}
  have hU_open : IsOpen U := (Units.isOpen (R := Kᗮ →L[ℝ] Kᗮ)).preimage hΦ_cont
  have hT_mem : T ∈ U := by
    show IsUnit (Φ T)
    have : Φ T = 1 := by ext x; simp [Φ, T11]
    rw [this]; exact isUnit_one
  refine ⟨U, ?_, hU_open, hT_mem⟩
  intro S hSU
  change fredholmIndex S = k
  rw [← hTk]
  -- Extract invertibility of `block11 S.1`
  obtain ⟨u, hu⟩ := hSU
  have hS11_bij : Function.Bijective (block11 S.1) := by
    constructor
    · intro a b hab
      have h1 : u.1 a = u.1 b := by
        rw [hu]; simp [Φ, hab]
      have h2 : u.inv (u.1 a) = a := congrArg (fun f : Kᗮ →L[ℝ] Kᗮ => f a) u.inv_mul
      have h3 : u.inv (u.1 b) = b := congrArg (fun f : Kᗮ →L[ℝ] Kᗮ => f b) u.inv_mul
      rw [← h2, ← h3, h1]
    · intro y
      refine ⟨u.inv (T11.symm y), ?_⟩
      apply T11.symm.injective
      have h1 : Φ S (u.inv (T11.symm y)) = T11.symm y := by
        rw [← hu]
        exact congrArg (fun f : Kᗮ →L[ℝ] Kᗮ => f (T11.symm y)) u.mul_inv
      simpa [Φ] using h1
  let S11 : Kᗮ ≃L[ℝ] R := ContinuousLinearEquiv.ofBijective (block11 S.1)
    (LinearMap.ker_eq_bot.mpr hS11_bij.1) (LinearMap.range_eq_top.mpr hS11_bij.2)
  -- Block components of S and Schur complement `D : K →ₗ[ℝ] Rᗮ`
  let S10 : K →L[ℝ] R := R.orthogonalProjectionOnto.comp (S.1.comp K.subtypeL)
  let S01 : Kᗮ →L[ℝ] Rᗮ := Rᗮ.orthogonalProjectionOnto.comp (S.1.comp Kᗮ.subtypeL)
  let S00 : K →L[ℝ] Rᗮ := Rᗮ.orthogonalProjectionOnto.comp (S.1.comp K.subtypeL)
  let D : K →L[ℝ] Rᗮ := S00 - S01.comp (S11.symm.toContinuousLinearMap.comp S10)
  -- 1. `ker S ≃ₗ[ℝ] ker D`
  have hker_eq : LinearMap.ker S.1.toLinearMap ≃ₗ[ℝ] LinearMap.ker D.toLinearMap :=
    { toFun := fun x =>
        ⟨K.orthogonalProjectionOnto x.1, by
          have hx : S.1 x.1 = 0 := x.2
          have hx_dec : x.1 = (Kᗮ.orthogonalProjectionOnto x.1).1 + (K.orthogonalProjectionOnto x.1).1 := by
            have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := K) x.1
            rw [add_comm] at h1
            exact h1.symm
          have hR : S11 (Kᗮ.orthogonalProjectionOnto x.1) + S10 (K.orthogonalProjectionOnto x.1) = 0 := by
            have h := congrArg R.orthogonalProjectionOnto (by rw [← hx_dec, hx] :
              S.1 ((Kᗮ.orthogonalProjectionOnto x.1).1 + (K.orthogonalProjectionOnto x.1).1) = 0)
            simpa [S11, block11, S10, map_add] using h
          have hRo : S01 (Kᗮ.orthogonalProjectionOnto x.1) + S00 (K.orthogonalProjectionOnto x.1) = 0 := by
            have h := congrArg Rᗮ.orthogonalProjectionOnto (by rw [← hx_dec, hx] :
              S.1 ((Kᗮ.orthogonalProjectionOnto x.1).1 + (K.orthogonalProjectionOnto x.1).1) = 0)
            simpa [S01, S00, map_add] using h
          have h1 : Kᗮ.orthogonalProjectionOnto x.1 = -S11.symm (S10 (K.orthogonalProjectionOnto x.1)) := by
            apply S11.injective
            rw [map_neg, S11.apply_symm_apply]
            exact eq_neg_of_add_eq_zero_left hR
          change D (K.orthogonalProjectionOnto x.1) = 0
          simp only [D, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe]
          rw [h1, map_neg] at hRo
          exact sub_eq_zero.mpr (eq_of_neg_add_eq_zero hRo).symm⟩
      map_add' := fun a b => by ext; simp [map_add]
      map_smul' := fun c a => by ext; simp [map_smul]
      invFun := fun k₀ =>
        ⟨k₀.1.1 - (S11.symm (S10 k₀.1)).1, by
          have hkD : D k₀.1 = 0 := k₀.2
          have h1 : R.orthogonalProjectionOnto (S.1 (k₀.1.1 - (S11.symm (S10 k₀.1)).1)) = 0 := by
            rw [map_sub, map_sub]
            have hA : R.orthogonalProjectionOnto (S.1 (S11.symm (S10 k₀.1)).1) = S10 k₀.1 := by
              change S11 (S11.symm (S10 k₀.1)) = S10 k₀.1
              exact S11.apply_symm_apply _
            change S10 k₀.1 - R.orthogonalProjectionOnto (S.1 (S11.symm (S10 k₀.1)).1) = 0
            rw [hA, sub_self]
          have h2 : Rᗮ.orthogonalProjectionOnto (S.1 (k₀.1.1 - (S11.symm (S10 k₀.1)).1)) = 0 := by
            rw [map_sub, map_sub]
            exact hkD
          have hdec := Submodule.starProjection_add_starProjection_orthogonal (K := R)
            (S.1 (k₀.1.1 - (S11.symm (S10 k₀.1)).1))
          change S.1 (k₀.1.1 - (S11.symm (S10 k₀.1)).1) = 0
          rw [← hdec, Submodule.starProjection_apply, Submodule.starProjection_apply, h1, h2]
          simp⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hx : S.1 x.1 = 0 := x.2
        have hx_dec : x.1 = (Kᗮ.orthogonalProjectionOnto x.1).1 + (K.orthogonalProjectionOnto x.1).1 := by
          have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := K) x.1
          rw [add_comm] at h1
          exact h1.symm
        have hR : S11 (Kᗮ.orthogonalProjectionOnto x.1) + S10 (K.orthogonalProjectionOnto x.1) = 0 := by
          have h := congrArg R.orthogonalProjectionOnto (by rw [← hx_dec, hx] :
            S.1 ((Kᗮ.orthogonalProjectionOnto x.1).1 + (K.orthogonalProjectionOnto x.1).1) = 0)
          simpa [S11, block11, S10, map_add] using h
        have h1 : Kᗮ.orthogonalProjectionOnto x.1 = -S11.symm (S10 (K.orthogonalProjectionOnto x.1)) := by
          apply S11.injective
          rw [map_neg, S11.apply_symm_apply]
          exact eq_neg_of_add_eq_zero_left hR
        change (K.orthogonalProjectionOnto x.1).1 - (S11.symm (S10 (K.orthogonalProjectionOnto x.1))).1 = x.1
        have h1' : (S11.symm (S10 (K.orthogonalProjectionOnto x.1))).1 = -(Kᗮ.orthogonalProjectionOnto x.1).1 := by
          have h2 : (Kᗮ.orthogonalProjectionOnto x.1).1 = -(S11.symm (S10 (K.orthogonalProjectionOnto x.1))).1 :=
            congrArg Subtype.val h1
          rw [h2, neg_neg]
        rw [h1', sub_neg_eq_add, add_comm]
        exact hx_dec.symm
      right_inv := fun k₀ => by
        apply Subtype.ext
        change K.orthogonalProjectionOnto (k₀.1.1 - (S11.symm (S10 k₀.1)).1) = k₀.1
        rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self k₀.1,
          (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := K)).mpr (S11.symm (S10 k₀.1)).2, sub_zero] }
  -- 2. `(E ⧸ range S) ≃ₗ[ℝ] (Rᗮ ⧸ range D)`
  let ψ : E →ₗ[ℝ] Rᗮ ⧸ LinearMap.range D.toLinearMap :=
    (LinearMap.range D.toLinearMap).mkQ.comp
      ((Rᗮ.orthogonalProjectionOnto - S01.comp (S11.symm.toContinuousLinearMap.comp R.orthogonalProjectionOnto)).toLinearMap)
  have hψ_ker : LinearMap.ker ψ = LinearMap.range S.1.toLinearMap := by
    ext y
    simp only [LinearMap.mem_ker, ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨k₀, hk₀⟩
      let x₁ : Kᗮ := S11.symm (R.orthogonalProjectionOnto y - S10 k₀)
      refine ⟨x₁.1 + k₀.1, ?_⟩
      have hR : R.orthogonalProjectionOnto (S.1 (x₁.1 + k₀.1)) = R.orthogonalProjectionOnto y := by
        rw [map_add, map_add]
        change S11 x₁ + S10 k₀ = R.orthogonalProjectionOnto y
        simp [x₁]
      have hRo : Rᗮ.orthogonalProjectionOnto (S.1 (x₁.1 + k₀.1)) = Rᗮ.orthogonalProjectionOnto y := by
        rw [map_add, map_add]
        change S01 x₁ + S00 k₀ = Rᗮ.orthogonalProjectionOnto y
        have hD : S00 k₀ - S01 (S11.symm (S10 k₀)) =
            Rᗮ.orthogonalProjectionOnto y - S01 (S11.symm (R.orthogonalProjectionOnto y)) := hk₀
        have hx1 : S01 x₁ = S01 (S11.symm (R.orthogonalProjectionOnto y)) - S01 (S11.symm (S10 k₀)) := by
          simp [x₁, map_sub]
        rw [hx1]
        have := eq_add_of_sub_eq hD
        rw [this]; abel
      have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := R) (S.1 (x₁.1 + k₀.1))
      have h2 := Submodule.starProjection_add_starProjection_orthogonal (K := R) y
      rw [← h1, ← h2, Submodule.starProjection_apply, Submodule.starProjection_apply,
        Submodule.starProjection_apply, Submodule.starProjection_apply, hR, hRo]
    · rintro ⟨x, rfl⟩
      refine ⟨K.orthogonalProjectionOnto x, ?_⟩
      have hx_dec : x = (Kᗮ.orthogonalProjectionOnto x).1 + (K.orthogonalProjectionOnto x).1 := by
        have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
        rw [add_comm] at h1
        exact h1.symm
      have hR : R.orthogonalProjectionOnto (S.1 x) =
          S11 (Kᗮ.orthogonalProjectionOnto x) + S10 (K.orthogonalProjectionOnto x) := by
        conv_lhs => rw [hx_dec]
        rw [map_add, map_add]; rfl
      have hRo : Rᗮ.orthogonalProjectionOnto (S.1 x) =
          S01 (Kᗮ.orthogonalProjectionOnto x) + S00 (K.orthogonalProjectionOnto x) := by
        conv_lhs => rw [hx_dec]
        rw [map_add, map_add]; rfl
      change S00 (K.orthogonalProjectionOnto x) - S01 (S11.symm (S10 (K.orthogonalProjectionOnto x))) =
        Rᗮ.orthogonalProjectionOnto (S.1 x) - S01 (S11.symm (R.orthogonalProjectionOnto (S.1 x)))
      rw [hR, hRo, map_add, S11.symm_apply_apply, map_add]
      abel
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨w.1, ?_⟩
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    have hRw : R.orthogonalProjectionOnto w.1 = 0 :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := R)).mpr w.2
    have hRow : Rᗮ.orthogonalProjectionOnto w.1 = w :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
    rw [hRw, hRow, map_zero, map_zero, sub_zero]
  have hcoker_eq : (E ⧸ LinearMap.range S.1.toLinearMap) ≃ₗ[ℝ]
      (Rᗮ ⧸ LinearMap.range D.toLinearMap) := by
    rw [← hψ_ker]
    exact LinearMap.quotKerEquivOfSurjective ψ hψ_surj
  -- 3. Rank-nullity on the finite-dimensional map `D : K →ₗ[ℝ] Rᗮ`
  have hD_rn : Module.finrank ℝ (LinearMap.range D.toLinearMap) +
      Module.finrank ℝ (LinearMap.ker D.toLinearMap) = Module.finrank ℝ K :=
    LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  have hR_rn : Module.finrank ℝ (Rᗮ ⧸ LinearMap.range D.toLinearMap) +
      Module.finrank ℝ (LinearMap.range D.toLinearMap) = Module.finrank ℝ Rᗮ :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range D.toLinearMap)
  have hER : Module.finrank ℝ (E ⧸ R) = Module.finrank ℝ Rᗮ := hcoker_equiv.finrank_eq
  unfold fredholmIndex
  rw [hker_eq.finrank_eq, hcoker_eq.finrank_eq]
  change (Module.finrank ℝ (LinearMap.ker D.toLinearMap) : ℤ) -
      (Module.finrank ℝ (Rᗮ ⧸ LinearMap.range D.toLinearMap) : ℤ) =
    (Module.finrank ℝ K : ℤ) - (Module.finrank ℝ (E ⧸ R) : ℤ)
  omega

/-- Rotation homotopy on `WithLp 2 (E × E)` proving additivity of the Fredholm index. -/
theorem fredholmIndex_comp (S T : Fredholm E) :
    fredholmIndex ⟨S.1.comp T.1, isFredholm_comp S.2 T.2⟩ =
      fredholmIndex S + fredholmIndex T := by
  let fstL : WithLp 2 (E × E) →L[ℝ] E := LinearMap.mkContinuous
    { toFun := fun x => x.ofLp.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by
      rw [one_mul]
      have hsq : ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
      have hle : ‖x.ofLp.1‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x.ofLp.2‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle)
  let sndL : WithLp 2 (E × E) →L[ℝ] E := LinearMap.mkContinuous
    { toFun := fun x => x.ofLp.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by
      rw [one_mul]
      have hsq : ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
      have hle : ‖x.ofLp.2‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x.ofLp.1‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle)
  let inlL : E →L[ℝ] WithLp 2 (E × E) := LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (x, (0 : E))
      map_add' := fun _ _ => by apply WithLp.ofLp_injective; simp
      map_smul' := fun _ _ => by apply WithLp.ofLp_injective; simp } 1
    (fun x => by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (x, (0 : E))‖ ^ 2 = ‖x‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, (0 : E)))
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)
  let inrL : E →L[ℝ] WithLp 2 (E × E) := LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 ((0 : E), x)
      map_add' := fun _ _ => by apply WithLp.ofLp_injective; simp
      map_smul' := fun _ _ => by apply WithLp.ofLp_injective; simp } 1
    (fun x => by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 ((0 : E), x)‖ ^ 2 = ‖x‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((0 : E), x))
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)
  let diagOp (A B : E →L[ℝ] E) : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E) :=
    inlL.comp (A.comp fstL) + inrL.comp (B.comp sndL)
  let rotOp (θ : ℝ) : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E) :=
    Real.cos θ • (inlL.comp fstL + inrL.comp sndL) +
      Real.sin θ • (inrL.comp fstL - inlL.comp sndL)
  have hdiag_apply : ∀ (A B : E →L[ℝ] E) (x : WithLp 2 (E × E)),
      (diagOp A B x).ofLp = (A x.ofLp.1, B x.ofLp.2) := by
    intro A B x
    ext <;> simp [diagOp, inlL, inrL, fstL, sndL]
  have hrot_apply : ∀ (θ : ℝ) (x : WithLp 2 (E × E)),
      (rotOp θ x).ofLp =
        (Real.cos θ • x.ofLp.1 - Real.sin θ • x.ofLp.2,
         Real.sin θ • x.ofLp.1 + Real.cos θ • x.ofLp.2) := by
    intro θ x
    apply Prod.ext
    · simp only [rotOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
        inlL, inrL, fstL, sndL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.fst_add, Prod.smul_fst, Prod.fst_sub, add_zero, zero_sub, smul_neg]
      abel
    · simp only [rotOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
        inlL, inrL, fstL, sndL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sub, zero_add, sub_zero]
      exact add_comm _ _
  have hrot_mul : ∀ θ : ℝ, rotOp θ * rotOp (-θ) = 1 := by
    intro θ
    ext1 x
    apply WithLp.ofLp_injective
    change (rotOp θ (rotOp (-θ) x)).ofLp = x.ofLp
    rw [hrot_apply, hrot_apply, Real.cos_neg, Real.sin_neg]
    apply Prod.ext
    · change Real.cos θ • (Real.cos θ • x.ofLp.1 - (-Real.sin θ) • x.ofLp.2) -
        Real.sin θ • ((-Real.sin θ) • x.ofLp.1 + Real.cos θ • x.ofLp.2) = x.ofLp.1
      have hcs := Real.cos_sq_add_sin_sq θ
      calc Real.cos θ • (Real.cos θ • x.ofLp.1 - (-Real.sin θ) • x.ofLp.2) -
              Real.sin θ • ((-Real.sin θ) • x.ofLp.1 + Real.cos θ • x.ofLp.2)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • x.ofLp.1 := by
            module
        _ = x.ofLp.1 := by rw [hcs, one_smul]
    · change Real.sin θ • (Real.cos θ • x.ofLp.1 - (-Real.sin θ) • x.ofLp.2) +
        Real.cos θ • ((-Real.sin θ) • x.ofLp.1 + Real.cos θ • x.ofLp.2) = x.ofLp.2
      have hcs := Real.cos_sq_add_sin_sq θ
      calc Real.sin θ • (Real.cos θ • x.ofLp.1 - (-Real.sin θ) • x.ofLp.2) +
              Real.cos θ • ((-Real.sin θ) • x.ofLp.1 + Real.cos θ • x.ofLp.2)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • x.ofLp.2 := by
            module
        _ = x.ofLp.2 := by rw [hcs, one_smul]
  have hrot_fred : ∀ θ : ℝ, (rotOp θ).IsFredholm := fun θ =>
    isFredholm_of_isUnit ⟨⟨rotOp θ, rotOp (-θ), hrot_mul θ, by simpa using hrot_mul (-θ)⟩, rfl⟩
  have hdiag_fred : ∀ (A B : Fredholm E), (diagOp A.1 B.1).IsFredholm := by
    intro A B
    obtain ⟨uA, huA⟩ := (atkinson_iff A.1).mp A.2
    obtain ⟨uB, huB⟩ := (atkinson_iff B.1).mp B.2
    obtain ⟨SA, hSA⟩ := Submodule.Quotient.mk_surjective (compactSubmodule E) uA.inv
    obtain ⟨SB, hSB⟩ := Submodule.Quotient.mk_surjective (compactSubmodule E) uB.inv
    have hSA' : calkinMk E SA = uA.inv := hSA
    have hSB' : calkinMk E SB = uB.inv := hSB
    have hA' : calkinMk E A.1 = uA.val := huA.symm
    have hB' : calkinMk E B.1 = uB.val := huB.symm
    have h1 : IsCompactOperator ((SA * A.1 - 1 : E →L[ℝ] E) : E → E) := by
      rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, hSA', hA', uA.inv_val, sub_self]
    have h2 : IsCompactOperator ((SB * B.1 - 1 : E →L[ℝ] E) : E → E) := by
      rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, hSB', hB', uB.inv_val, sub_self]
    have h3 : IsCompactOperator ((A.1 * SA - 1 : E →L[ℝ] E) : E → E) := by
      rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, hSA', hA', uA.val_inv, sub_self]
    have h4 : IsCompactOperator ((B.1 * SB - 1 : E →L[ℝ] E) : E → E) := by
      rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, hSB', hB', uB.val_inv, sub_self]
    rw [atkinson_iff]
    have hleft : calkinMk (WithLp 2 (E × E)) (diagOp SA SB) *
        calkinMk (WithLp 2 (E × E)) (diagOp A.1 B.1) = 1 := by
      rw [← map_mul, ← map_one (calkinMk _), calkinMk_eq_iff]
      have heq : diagOp SA SB * diagOp A.1 B.1 - 1 =
          inlL.comp ((SA * A.1 - 1).comp fstL) + inrL.comp ((SB * B.1 - 1).comp sndL) := by
        ext1 x; apply WithLp.ofLp_injective
        apply Prod.ext
        · change (diagOp SA SB (diagOp A.1 B.1 x)).ofLp.1 - x.ofLp.1 =
            (SA (A.1 x.ofLp.1) - x.ofLp.1) + 0
          rw [hdiag_apply, hdiag_apply, add_zero]
        · change (diagOp SA SB (diagOp A.1 B.1 x)).ofLp.2 - x.ofLp.2 =
            0 + (SB (B.1 x.ofLp.2) - x.ofLp.2)
          rw [hdiag_apply, hdiag_apply, zero_add]
      rw [heq]
      exact ((h1.comp_clm fstL).clm_comp inlL).add ((h2.comp_clm sndL).clm_comp inrL)
    have hright : calkinMk (WithLp 2 (E × E)) (diagOp A.1 B.1) *
        calkinMk (WithLp 2 (E × E)) (diagOp SA SB) = 1 := by
      rw [← map_mul, ← map_one (calkinMk _), calkinMk_eq_iff]
      have heq : diagOp A.1 B.1 * diagOp SA SB - 1 =
          inlL.comp ((A.1 * SA - 1).comp fstL) + inrL.comp ((B.1 * SB - 1).comp sndL) := by
        ext1 x; apply WithLp.ofLp_injective
        apply Prod.ext
        · change (diagOp A.1 B.1 (diagOp SA SB x)).ofLp.1 - x.ofLp.1 =
            (A.1 (SA x.ofLp.1) - x.ofLp.1) + 0
          rw [hdiag_apply, hdiag_apply, add_zero]
        · change (diagOp A.1 B.1 (diagOp SA SB x)).ofLp.2 - x.ofLp.2 =
            0 + (B.1 (SB x.ofLp.2) - x.ofLp.2)
          rw [hdiag_apply, hdiag_apply, zero_add]
      rw [heq]
      exact ((h3.comp_clm fstL).clm_comp inlL).add ((h4.comp_clm sndL).clm_comp inrL)
    exact ⟨⟨calkinMk _ (diagOp A.1 B.1), calkinMk _ (diagOp SA SB), hright, hleft⟩, rfl⟩
  have hdiag_index : ∀ (A B : Fredholm E),
      fredholmIndex ⟨diagOp A.1 B.1, hdiag_fred A B⟩ = fredholmIndex A + fredholmIndex B := by
    intro A B
    have hker : LinearMap.ker (diagOp A.1 B.1).toLinearMap ≃ₗ[ℝ]
        LinearMap.ker A.1.toLinearMap × LinearMap.ker B.1.toLinearMap :=
      { toFun := fun x =>
          (⟨x.1.ofLp.1, by
              have h := congrArg (fun v : WithLp 2 (E × E) => v.ofLp.1) x.2
              change (diagOp A.1 B.1 x.1).ofLp.1 = 0 at h
              rwa [hdiag_apply] at h⟩,
           ⟨x.1.ofLp.2, by
              have h := congrArg (fun v : WithLp 2 (E × E) => v.ofLp.2) x.2
              change (diagOp A.1 B.1 x.1).ofLp.2 = 0 at h
              rwa [hdiag_apply] at h⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun p =>
          ⟨WithLp.toLp 2 (p.1.1, p.2.1), by
            change diagOp A.1 B.1 (WithLp.toLp 2 (p.1.1, p.2.1)) = 0
            apply WithLp.ofLp_injective
            rw [hdiag_apply]
            exact Prod.ext p.1.2 p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let qmap : WithLp 2 (E × E) →ₗ[ℝ]
        (E ⧸ LinearMap.range A.1.toLinearMap) × (E ⧸ LinearMap.range B.1.toLinearMap) :=
      { toFun := fun x => (Submodule.Quotient.mk x.ofLp.1, Submodule.Quotient.mk x.ofLp.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hq_ker : LinearMap.ker qmap = LinearMap.range (diagOp A.1 B.1).toLinearMap := by
      ext y
      constructor
      · intro hy
        rw [LinearMap.mem_ker] at hy
        have h1 : Submodule.Quotient.mk (p := LinearMap.range A.1.toLinearMap) y.ofLp.1 = 0 :=
          congrArg Prod.fst hy
        have h2 : Submodule.Quotient.mk (p := LinearMap.range B.1.toLinearMap) y.ofLp.2 = 0 :=
          congrArg Prod.snd hy
        rw [Submodule.Quotient.mk_eq_zero] at h1 h2
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        refine ⟨WithLp.toLp 2 (a, b), ?_⟩
        apply WithLp.ofLp_injective
        change (diagOp A.1 B.1 (WithLp.toLp 2 (a, b))).ofLp = y.ofLp
        rw [hdiag_apply]
        exact Prod.ext ha hb
      · rintro ⟨x, hx⟩
        rw [LinearMap.mem_ker]
        apply Prod.ext
        · change Submodule.Quotient.mk (p := LinearMap.range A.1.toLinearMap) y.ofLp.1 = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨x.ofLp.1, ?_⟩
          have := congrArg (fun v : WithLp 2 (E × E) => v.ofLp.1) hx
          change (diagOp A.1 B.1 x).ofLp.1 = y.ofLp.1 at this
          rwa [hdiag_apply] at this
        · change Submodule.Quotient.mk (p := LinearMap.range B.1.toLinearMap) y.ofLp.2 = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨x.ofLp.2, ?_⟩
          have := congrArg (fun v : WithLp 2 (E × E) => v.ofLp.2) hx
          change (diagOp A.1 B.1 x).ofLp.2 = y.ofLp.2 at this
          rwa [hdiag_apply] at this
    have hq_surj : Function.Surjective qmap := by
      rintro ⟨qa, qb⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ qa
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ qb
      exact ⟨WithLp.toLp 2 (a, b), rfl⟩
    have hcoker : (WithLp 2 (E × E) ⧸ LinearMap.range (diagOp A.1 B.1).toLinearMap) ≃ₗ[ℝ]
        (E ⧸ LinearMap.range A.1.toLinearMap) × (E ⧸ LinearMap.range B.1.toLinearMap) := by
      rw [← hq_ker]
      exact LinearMap.quotKerEquivOfSurjective qmap hq_surj
    have : FiniteDimensional ℝ (LinearMap.ker A.1.toLinearMap) := A.2.finite_ker
    have : FiniteDimensional ℝ (LinearMap.ker B.1.toLinearMap) := B.2.finite_ker
    have : FiniteDimensional ℝ (E ⧸ LinearMap.range A.1.toLinearMap) := A.2.finite_coker
    have : FiniteDimensional ℝ (E ⧸ LinearMap.range B.1.toLinearMap) := B.2.finite_coker
    unfold fredholmIndex
    rw [hker.finrank_eq, hcoker.finrank_eq, Module.finrank_prod, Module.finrank_prod]
    push_cast
    ring
  -- Continuous path `γ : I → Fredholm (WithLp 2 (E × E))` from `diag(S, T)` to `diag(S ∘ T, 1)`
  let γ_op : I → (WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E)) := fun t =>
    (diagOp S.1 (ContinuousLinearMap.id ℝ E)).comp
      ((rotOp (-(Real.pi / 2 * (t : ℝ)))).comp
        ((diagOp (ContinuousLinearMap.id ℝ E) T.1).comp (rotOp (Real.pi / 2 * (t : ℝ)))))
  have hγ_fred : ∀ t : I, (γ_op t).IsFredholm := fun t =>
    isFredholm_comp (hdiag_fred S (idFredholm E))
      (isFredholm_comp (hrot_fred _)
        (isFredholm_comp (hdiag_fred (idFredholm E) T) (hrot_fred _)))
  have hrot_cont : Continuous rotOp := by
    unfold rotOp
    fun_prop
  have hγ_cont : Continuous (fun t : I => (⟨γ_op t, hγ_fred t⟩ : Fredholm (WithLp 2 (E × E)))) := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun t : I => rotOp (Real.pi / 2 * (t : ℝ))) :=
      hrot_cont.comp (continuous_const.mul continuous_subtype_val)
    have h2 : Continuous (fun t : I => rotOp (-(Real.pi / 2 * (t : ℝ)))) :=
      hrot_cont.comp (continuous_const.mul continuous_subtype_val).neg
    have h3 : Continuous (fun t : I =>
        (diagOp (ContinuousLinearMap.id ℝ E) T.1).comp (rotOp (Real.pi / 2 * (t : ℝ)))) :=
      (ContinuousLinearMap.compL ℝ (WithLp 2 (E × E)) (WithLp 2 (E × E)) (WithLp 2 (E × E))
        (diagOp (ContinuousLinearMap.id ℝ E) T.1)).continuous.comp h1
    have h4 : Continuous (fun t : I =>
        (rotOp (-(Real.pi / 2 * (t : ℝ)))).comp
          ((diagOp (ContinuousLinearMap.id ℝ E) T.1).comp (rotOp (Real.pi / 2 * (t : ℝ))))) :=
      (ContinuousLinearMap.compL ℝ (WithLp 2 (E × E)) (WithLp 2 (E × E)) (WithLp 2 (E × E))).continuous₂.comp
        (h2.prodMk h3)
    exact (ContinuousLinearMap.compL ℝ (WithLp 2 (E × E)) (WithLp 2 (E × E)) (WithLp 2 (E × E))
      (diagOp S.1 (ContinuousLinearMap.id ℝ E))).continuous.comp h4
  have hind_const : fredholmIndex ⟨γ_op 0, hγ_fred 0⟩ = fredholmIndex ⟨γ_op 1, hγ_fred 1⟩ := by
    have hcont : Continuous (fun t : I => fredholmIndex ⟨γ_op t, hγ_fred t⟩) :=
      fredholmIndex_continuous.comp hγ_cont
    exact IsPreconnected.subsingleton (isPreconnected_univ.image _ hcont.continuousOn)
      ⟨0, Set.mem_univ _, rfl⟩ ⟨1, Set.mem_univ _, rfl⟩
  have h0 : γ_op 0 = diagOp S.1 T.1 := by
    refine ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 ?_
    change (diagOp S.1 (ContinuousLinearMap.id ℝ E)
      (rotOp (-(Real.pi / 2 * 0))
        (diagOp (ContinuousLinearMap.id ℝ E) T.1 (rotOp (Real.pi / 2 * 0) x)))).ofLp =
      (diagOp S.1 T.1 x).ofLp
    rw [mul_zero, neg_zero, hdiag_apply, hrot_apply, hdiag_apply, hrot_apply, hdiag_apply,
      Real.cos_zero, Real.sin_zero]
    simp
  have h1 : γ_op 1 = diagOp (S.1.comp T.1) (ContinuousLinearMap.id ℝ E) := by
    refine ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 ?_
    change (diagOp S.1 (ContinuousLinearMap.id ℝ E)
      (rotOp (-(Real.pi / 2 * 1))
        (diagOp (ContinuousLinearMap.id ℝ E) T.1 (rotOp (Real.pi / 2 * 1) x)))).ofLp =
      (diagOp (S.1.comp T.1) (ContinuousLinearMap.id ℝ E) x).ofLp
    rw [mul_one, hdiag_apply, hrot_apply, hdiag_apply, hrot_apply, hdiag_apply,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [ContinuousLinearMap.comp_apply]
  have heq0 : (⟨γ_op 0, hγ_fred 0⟩ : Fredholm (WithLp 2 (E × E))) =
      ⟨diagOp S.1 T.1, hdiag_fred S T⟩ := Subtype.ext h0
  have heq1 : (⟨γ_op 1, hγ_fred 1⟩ : Fredholm (WithLp 2 (E × E))) =
      ⟨diagOp (⟨S.1.comp T.1, isFredholm_comp S.2 T.2⟩ : Fredholm E).1 (idFredholm E).1,
        hdiag_fred ⟨S.1.comp T.1, isFredholm_comp S.2 T.2⟩ (idFredholm E)⟩ :=
    Subtype.ext h1
  rw [heq0, heq1, hdiag_index S T,
    hdiag_index ⟨S.1.comp T.1, isFredholm_comp S.2 T.2⟩ (idFredholm E)] at hind_const
  have hid0 : fredholmIndex (idFredholm E) = 0 := (idFredholmZero E).2
  linarith

end Section1

/-! ### Section 2: Bartle–Graves Theorem, Homotopy Equivalences, and Principal Bundle -/

section Section2

/-- Bartle–Graves continuous right inverse for the quotient of a Banach space by a closed
subspace. -/
theorem bartle_graves {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (K : Submodule ℝ B) [IsClosed (K : Set B)] :
    ∃ s : C(B ⧸ K, B), (∀ q : B ⧸ K, Submodule.Quotient.mk (p := K) (s q) = q) ∧ s 0 = 0 := by
  let Q := B ⧸ K
  let π : B →L[ℝ] Q := K.mkQ.mkContinuous 1 (fun x => by
    simpa using Submodule.Quotient.norm_mk_le K x)
  have hπ_apply : ∀ x : B, π x = Submodule.Quotient.mk (p := K) x := fun _ => rfl
  -- Step 1: approximate continuous lift `g : Q → B` with `‖g y‖ ≤ 3 ‖y‖` and `‖y - π(g y)‖ ≤ ‖y‖ / 3`
  let X := { q : Q // q ≠ 0 }
  have hball_open : ∀ q : X, IsOpen (Metric.ball q (‖q.1‖ / 4)) := fun _ => Metric.isOpen_ball
  have hcover : Set.univ ⊆ ⋃ q : X, Metric.ball q (‖q.1‖ / 4) := by
    intro q _
    refine Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self ?_⟩
    exact div_pos (norm_pos_iff.mpr q.2) (by norm_num)
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate (X := X) (s := Set.univ)
    isClosed_univ (fun q : X => Metric.ball q (‖q.1‖ / 4)) hball_open hcover
  have hpick : ∀ q : X, ∃ b : B, π b = q.1 ∧ ‖b‖ < 2 * ‖q.1‖ := by
    intro q
    obtain ⟨b, hb_eq, hb_lt⟩ := Submodule.Quotient.norm_mk_lt (S := K) q.1 (norm_pos_iff.mpr q.2)
    exact ⟨b, hb_eq, by linarith⟩
  choose b hb_eq hb_lt using hpick
  let gX : X → B := fun y => ∑ᶠ q : X, ρ q y • b q
  have hgX_cont : Continuous gX :=
    ρ.continuous_finsum_smul (fun _ _ _ => continuousAt_const)
  have hgX_fin : ∀ y : X, gX y = ∑ q ∈ ρ.finsupport y, ρ q y • b q := fun y => by
    simp only [gX]
    refine finsum_eq_sum_of_support_subset _ (fun q hq => ?_)
    rw [Finset.mem_coe, PartitionOfUnity.mem_finsupport]
    intro h0; simp [h0] at hq
  have hgX_norm : ∀ y : X, ‖gX y‖ ≤ 3 * ‖y.1‖ := by
    intro y
    rw [hgX_fin y]
    calc ‖∑ q ∈ ρ.finsupport y, ρ q y • b q‖
        ≤ ∑ q ∈ ρ.finsupport y, ‖ρ q y • b q‖ := norm_sum_le _ _
      _ = ∑ q ∈ ρ.finsupport y, ρ q y * ‖b q‖ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg q y)]
      _ ≤ ∑ q ∈ ρ.finsupport y, ρ q y * (3 * ‖y.1‖) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hy_mem : y ∈ Metric.ball q (‖q.1‖ / 4) :=
          hρ_sub q (subset_closure (by simpa [PartitionOfUnity.mem_finsupport] using hq))
        have hdist : ‖y.1 - q.1‖ < ‖q.1‖ / 4 := by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hy_mem
          exact hy_mem
        have hq_le : ‖q.1‖ ≤ 4 / 3 * ‖y.1‖ := by
          have hsub : ‖q.1‖ - ‖y.1‖ ≤ ‖y.1 - q.1‖ := by
            simpa [norm_sub_rev] using norm_sub_norm_le q.1 y.1
          linarith
        have hblt : ‖b q‖ < 2 * ‖q.1‖ := hb_lt q
        have hq_le' : ‖(q.1 : B ⧸ K)‖ ≤ 4 / 3 * ‖(y.1 : B ⧸ K)‖ := hq_le
        have hb_le : ‖b q‖ ≤ 3 * ‖(y.1 : B ⧸ K)‖ := by linarith [norm_nonneg (y.1 : B ⧸ K)]
        exact mul_le_mul_of_nonneg_left hb_le (ρ.nonneg q y)
      _ = (∑ q ∈ ρ.finsupport y, ρ q y) * (3 * ‖y.1‖) := (Finset.sum_mul _ _ _).symm
      _ = 3 * ‖y.1‖ := by
        rw [PartitionOfUnity.sum_finsupport ρ (Set.mem_univ y), one_mul]
  have hgX_err : ∀ y : X, ‖y.1 - π (gX y)‖ ≤ (1 / 3 : ℝ) * ‖y.1‖ := by
    intro y
    have hsum1 : ∑ q ∈ ρ.finsupport y, ρ q y = 1 :=
      PartitionOfUnity.sum_finsupport ρ (Set.mem_univ y)
    have hπg : π (gX y) = ∑ q ∈ ρ.finsupport y, ρ q y • q.1 := by
      rw [hgX_fin y, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, hb_eq q]
    have hdiff : y.1 - π (gX y) = ∑ q ∈ ρ.finsupport y, ρ q y • (y.1 - q.1) := by
      rw [hπg]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
    rw [hdiff]
    calc ‖∑ q ∈ ρ.finsupport y, ρ q y • (y.1 - q.1)‖
        ≤ ∑ q ∈ ρ.finsupport y, ‖ρ q y • (y.1 - q.1)‖ := norm_sum_le _ _
      _ = ∑ q ∈ ρ.finsupport y, ρ q y * ‖y.1 - q.1‖ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg q y)]
      _ ≤ ∑ q ∈ ρ.finsupport y, ρ q y * ((1 / 3 : ℝ) * ‖y.1‖) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hy_mem : y ∈ Metric.ball q (‖q.1‖ / 4) :=
          hρ_sub q (subset_closure (by simpa [PartitionOfUnity.mem_finsupport] using hq))
        have hdist : ‖y.1 - q.1‖ < ‖q.1‖ / 4 := by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hy_mem
          exact hy_mem
        have hq_le : ‖q.1‖ ≤ 4 / 3 * ‖y.1‖ := by
          have : ‖q.1‖ - ‖y.1‖ ≤ ‖y.1 - q.1‖ := by
            simpa [norm_sub_rev] using norm_sub_norm_le q.1 y.1
          linarith
        exact mul_le_mul_of_nonneg_left (by linarith) (ρ.nonneg q y)
      _ = (∑ q ∈ ρ.finsupport y, ρ q y) * ((1 / 3 : ℝ) * ‖y.1‖) := (Finset.sum_mul _ _ _).symm
      _ = (1 / 3 : ℝ) * ‖y.1‖ := by rw [hsum1, one_mul]
  -- Extend `gX` to `g : Q → B` with `g 0 = 0`
  classical
  let g : Q → B := fun y => if h : y = 0 then 0 else gX ⟨y, h⟩
  have hg_zero : g 0 = 0 := dif_pos rfl
  have hg_norm : ∀ y : Q, ‖g y‖ ≤ 3 * ‖y‖ := by
    intro y
    by_cases h : y = 0
    · simp [g, h]
    · simp only [g, dif_neg h]
      exact hgX_norm ⟨y, h⟩
  have hg_err : ∀ y : Q, ‖y - π (g y)‖ ≤ (1 / 3 : ℝ) * ‖y‖ := by
    intro y
    by_cases h : y = 0
    · simp [g, h]
    · simp only [g, dif_neg h]
      exact hgX_err ⟨y, h⟩
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h : y = 0
    · subst h
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 4, by positivity, fun z hz => ?_⟩
      rw [dist_eq_norm, hg_zero, sub_zero]
      have hzn : ‖z‖ < ε / 4 := by
        simpa [dist_eq_norm, sub_zero] using hz
      have hgn : ‖g z‖ ≤ 3 * ‖z‖ := hg_norm z
      linarith
    · have hcomp : ContinuousAt (fun z : X => gX z) ⟨y, h⟩ := hgX_cont.continuousAt
      rw [Metric.continuousAt_iff] at hcomp ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := hcomp ε hε
      refine ⟨min δ ‖y‖, lt_min hδ (norm_pos_iff.mpr h), fun z hz => ?_⟩
      have hz_ne : z ≠ 0 := by
        intro h0; subst h0
        rw [dist_zero_left] at hz
        linarith [min_le_right δ ‖y‖]
      simp only [g, dif_neg h, dif_neg hz_ne]
      have hz_lt : dist (⟨z, hz_ne⟩ : X) ⟨y, h⟩ < δ :=
        lt_of_lt_of_le (by simpa [Subtype.dist_eq] using hz) (min_le_left δ ‖y‖)
      exact hδ_prop hz_lt
  -- Step 2: iterate `r 0 y = y`, `r (n+1) y = r n y - π (g (r n y))`
  let r : ℕ → Q → Q := Nat.rec id (fun _ prev y => prev y - π (g (prev y)))
  have hr_cont : ∀ n, Continuous (r n) := by
    intro n; induction n with
    | zero => exact continuous_id
    | succ n ih => exact ih.sub (π.continuous.comp (hg_cont.comp ih))
  have hr_zero : ∀ n, r n 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [r, ih, hg_zero]
  have hr_norm : ∀ n y, ‖r n y‖ ≤ (1 / 3 : ℝ) ^ n * ‖y‖ := by
    intro n; induction n with
    | zero => intro y; simp [r]
    | succ n ih =>
      intro y
      calc ‖r (n + 1) y‖ = ‖r n y - π (g (r n y))‖ := rfl
        _ ≤ (1 / 3 : ℝ) * ‖r n y‖ := hg_err (r n y)
        _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (ih y) (by norm_num)
        _ = (1 / 3 : ℝ) ^ (n + 1) * ‖y‖ := by ring
  let sFun : Q → B := fun y => ∑' n : ℕ, g (r n y)
  have hs_summable : ∀ y : Q, Summable (fun n : ℕ => g (r n y)) := by
    intro y
    refine Summable.of_norm_bounded (g := fun n : ℕ => (3 * ‖y‖) * (1 / 3 : ℝ) ^ n) ?_ ?_
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 * ‖y‖)
    · intro n
      calc ‖g (r n y)‖ ≤ 3 * ‖r n y‖ := hg_norm (r n y)
        _ ≤ 3 * ((1 / 3 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hr_norm n y) (by norm_num)
        _ = (3 * ‖y‖) * (1 / 3 : ℝ) ^ n := by ring
  have hs_cont : Continuous sFun := by
    rw [continuous_iff_continuousAt]
    intro y₀
    -- Uniform Weierstrass M-test on the closed ball `B(y₀, 1)`
    let M := 3 * (‖y₀‖ + 1)
    have hcont_ball : ContinuousOn sFun (Metric.ball y₀ 1) := by
      have h1 : Continuous (fun y : Metric.ball y₀ 1 => ∑' n : ℕ, g (r n y.1)) := by
        refine continuous_tsum (fun n => hg_cont.comp ((hr_cont n).comp continuous_subtype_val))
          (u := fun n => M * (1 / 3 : ℝ) ^ n)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M)
          (fun n y => ?_)
        have hy_norm : ‖y.1‖ ≤ ‖y₀‖ + 1 := by
          have hy : ‖y.1 - y₀‖ < 1 := by
            have hy' := y.2
            rwa [Metric.mem_ball, dist_eq_norm] at hy'
          have := norm_sub_norm_le y.1 y₀
          linarith
        calc ‖g (r n y.1)‖ ≤ 3 * ‖r n y.1‖ := hg_norm _
          _ ≤ 3 * ((1 / 3 : ℝ) ^ n * ‖y.1‖) := mul_le_mul_of_nonneg_left (hr_norm n y.1) (by norm_num)
          _ ≤ 3 * ((1 / 3 : ℝ) ^ n * (‖y₀‖ + 1)) := by
            gcongr
          _ = M * (1 / 3 : ℝ) ^ n := by ring
      exact continuousOn_iff_continuous_restrict.mpr h1
    exact hcont_ball.continuousAt (Metric.ball_mem_nhds y₀ zero_lt_one)
  refine ⟨⟨sFun, hs_cont⟩, ?_, ?_⟩
  · intro y
    have hπs : π (sFun y) = ∑' n : ℕ, π (g (r n y)) := π.map_tsum (hs_summable y)
    have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, π (g (r n y)) = y - r N y := by
      intro N; induction N with
      | zero => simp [r]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have : r (N + 1) y = r N y - π (g (r N y)) := rfl
        rw [this]; abel
    have hlim : Tendsto (fun N => ∑ n ∈ Finset.range N, π (g (r n y))) atTop (𝓝 y) := by
      simp_rw [htel]
      have hr_zero_lim : Tendsto (fun N => r N y) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun N => hr_norm N y) ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_const ‖y‖
      simpa using tendsto_const_nhds.sub hr_zero_lim
    have hhasSum : HasSum (fun n => π (g (r n y))) (π (sFun y)) := by
      rw [hπs]
      exact ((hs_summable y).map π.toLinearMap π.continuous).hasSum
    exact tendsto_nhds_unique hhasSum.tendsto_sum_nat hlim
  · change ∑' n : ℕ, g (r n 0) = 0
    simp [hr_zero, hg_zero]

section CalkinBundle

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Continuous section of `calkinMk E` mapping `1` to `1`. -/
lemma exists_calkin_section_one :
    ∃ s : C(Calkin E, E →L[ℝ] E), (∀ q : Calkin E, calkinMk E (s q) = q) ∧ s 1 = 1 := by
  obtain ⟨s₀, hs₀, -⟩ := bartle_graves (compactSubmodule E)
  let s₀' : C(Calkin E, E →L[ℝ] E) := s₀
  let oneQ : Calkin E := 1
  refine ⟨⟨fun q => s₀' q - s₀' oneQ + 1, (s₀'.continuous.sub continuous_const).add continuous_const⟩, ?_, ?_⟩
  · intro q
    change calkinMk E (s₀' q - s₀' oneQ + 1) = q
    rw [map_add (calkinMk E), map_sub (calkinMk E), map_one (calkinMk E)]
    have h1 : calkinMk E (s₀' q) = q := hs₀ q
    have h2 : calkinMk E (s₀' oneQ) = oneQ := hs₀ oneQ
    rw [h1, h2]
    change q - 1 + 1 = q
    abel
  · change s₀' oneQ - s₀' oneQ + 1 = 1
    simp

/-- Pointed homotopy equivalence `Fredholm E ≃ₕ CalkinUnits E` (and `FredholmZero E ≃ₕ CalkinUnitsZero E`). -/
theorem fredholm_hequiv_calkinUnits :
    Nonempty (Fredholm E ≃ₕ CalkinUnits E) := by
  obtain ⟨s, hs, _⟩ := exists_calkin_section_one (E := E)
  let fFun : Fredholm E → CalkinUnits E := fun T => ((atkinson_iff T.1).mp T.2).unit
  have hf_val : ∀ T : Fredholm E, (fFun T : Calkin E) = calkinMk E T.1 :=
    fun T => ((atkinson_iff T.1).mp T.2).unit_spec
  have hf_cont : Continuous fFun := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    have : ((Units.val : CalkinUnits E → Calkin E) ∘ fFun) = fun T => calkinMk E T.1 :=
      funext hf_val
    rw [this]
    exact calkinMk_continuous.comp continuous_subtype_val
  let gFun : CalkinUnits E → Fredholm E := fun u =>
    ⟨s u.1, (atkinson_iff _).mpr (by rw [hs u.1]; exact u.isUnit)⟩
  have hg_cont : Continuous gFun :=
    (s.continuous.comp Units.isOpenEmbedding_val.continuous).subtype_mk _
  let f : C(Fredholm E, CalkinUnits E) := ⟨fFun, hf_cont⟩
  let g : C(CalkinUnits E, Fredholm E) := ⟨gFun, hg_cont⟩
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_ }⟩
  · -- Straight-line homotopy `H(t, T) = (1 - t) • s(π(T)) + t • T`
    refine ⟨{
      toFun := fun p =>
        ⟨(1 - (p.1 : ℝ)) • s (calkinMk E p.2.1) + (p.1 : ℝ) • p.2.1, by
          have hK : IsCompactOperator ((s (calkinMk E p.2.1) - p.2.1 : E →L[ℝ] E) : E → E) :=
            (calkinMk_eq_iff _ _).mp (hs (calkinMk E p.2.1))
          have heq : (1 - (p.1 : ℝ)) • s (calkinMk E p.2.1) + (p.1 : ℝ) • p.2.1 =
              p.2.1 + (1 - (p.1 : ℝ)) • (s (calkinMk E p.2.1) - p.2.1) := by
            module
          rw [heq, atkinson_iff, calkinMk_add_compact _ _ (hK.smul _)]
          exact (atkinson_iff p.2.1).mp p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hc1 : Continuous (fun p : I × Fredholm E => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hc2 : Continuous (fun p : I × Fredholm E => p.2.1) :=
          continuous_subtype_val.comp continuous_snd
        have hc3 : Continuous (fun p : I × Fredholm E => s (calkinMk E p.2.1)) :=
          s.continuous.comp (calkinMk_continuous.comp hc2)
        exact ((continuous_const.sub hc1).smul hc3).add (hc1.smul hc2)
      map_zero_left := fun T => by
        apply Subtype.ext
        change (1 - (0 : ℝ)) • s (calkinMk E T.1) + (0 : ℝ) • T.1 = s (fFun T).1
        rw [hf_val]; simp
      map_one_left := fun T => by
        apply Subtype.ext
        change (1 - (1 : ℝ)) • s (calkinMk E T.1) + (1 : ℝ) • T.1 = T.1
        simp }⟩
  · -- `f ∘ g = id` on the nose
    have hfg : f.comp g = ContinuousMap.id (CalkinUnits E) := by
      ext u
      change ((fFun (gFun u) : CalkinUnits E) : Calkin E) = u.1
      rw [hf_val]
      exact hs u.1
    rw [hfg]

/-- Pointed homotopy equivalence `FredholmZero E ≃ₕ CalkinUnitsZero E` sending `idFredholmZero E ↦ 1`
and `1 ↦ idFredholmZero E`, with basepoint-fixing homotopies. -/
theorem exists_pointed_hequiv_fredholmZero_calkinUnitsZero :
    ∃ (f : C(FredholmZero E, CalkinUnitsZero E)) (g : C(CalkinUnitsZero E, FredholmZero E)),
      f (idFredholmZero E) = 1 ∧
      g 1 = idFredholmZero E ∧
      f.comp g = ContinuousMap.id _ ∧
      ∃ H : (g.comp f).HomotopyRel (ContinuousMap.id _) {idFredholmZero E}, True := by
  obtain ⟨s, hs, hs1⟩ := exists_calkin_section_one (E := E)
  have hind_compact : ∀ (T : Fredholm E) (K : E →L[ℝ] E),
      IsCompactOperator (K : E → E) →
      ∀ hTK : (T.1 + K).IsFredholm, fredholmIndex ⟨T.1 + K, hTK⟩ = fredholmIndex T := by
    intro T K hK hTK
    let γ : I → Fredholm E := fun t =>
      ⟨T.1 + (t : ℝ) • K, by
        rw [atkinson_iff, calkinMk_add_compact _ _ (hK.smul _)]
        exact (atkinson_iff T.1).mp T.2⟩
    have hγ_cont : Continuous γ :=
      (continuous_const.add ((continuous_subtype_val.smul continuous_const))).subtype_mk _
    have hcont : Continuous (fun t : I => fredholmIndex (γ t)) :=
      fredholmIndex_continuous.comp hγ_cont
    have heq := IsPreconnected.subsingleton (isPreconnected_univ.image _ hcont.continuousOn)
      ⟨1, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩
    have h1 : γ 1 = ⟨T.1 + K, hTK⟩ := by apply Subtype.ext; simp [γ]
    have h0 : γ 0 = T := by apply Subtype.ext; simp [γ]
    simpa [h1, h0] using heq
  let fFun : FredholmZero E → CalkinUnitsZero E := fun T =>
    ⟨((atkinson_iff T.1.1).mp T.1.2).unit,
      (mem_calkinUnitsZero_iff _).mpr ⟨T, (((atkinson_iff T.1.1).mp T.1.2).unit_spec).symm⟩⟩
  have hf_val : ∀ T : FredholmZero E, ((fFun T).1 : Calkin E) = calkinMk E T.1.1 :=
    fun T => ((atkinson_iff T.1.1).mp T.1.2).unit_spec
  have hf_cont : Continuous fFun := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    have : ((Units.val : CalkinUnits E → Calkin E) ∘ fun T => (fFun T).1) =
        fun T => calkinMk E T.1.1 := funext hf_val
    rw [this]
    exact calkinMk_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hg_index : ∀ u : CalkinUnitsZero E,
      fredholmIndex ⟨s u.1.1, (atkinson_iff _).mpr (by rw [hs u.1.1]; exact u.1.isUnit)⟩ = 0 := by
    intro u
    obtain ⟨A, hA⟩ := u.2
    have hdiff : IsCompactOperator ((s u.1.1 - A.1 : E →L[ℝ] E) : E → E) := by
      rw [← calkinMk_eq_iff, hs u.1.1]
      exact (congrArg Units.val hA).symm
    have heq : A.1 + (s u.1.1 - A.1) = s u.1.1 := add_sub_cancel _ _
    have h := hind_compact ⟨A.1, isFredholm_of_isUnit A.isUnit⟩ (s u.1.1 - A.1) hdiff
      (by rw [heq]; exact (atkinson_iff _).mpr (by rw [hs u.1.1]; exact u.1.isUnit))
    have hsub : (⟨A.1 + (s u.1.1 - A.1),
        by rw [heq]; exact (atkinson_iff _).mpr (by rw [hs u.1.1]; exact u.1.isUnit)⟩ : Fredholm E) =
        ⟨s u.1.1, (atkinson_iff _).mpr (by rw [hs u.1.1]; exact u.1.isUnit)⟩ := Subtype.ext heq
    rw [hsub] at h
    rw [h, fredholmIndex_of_isUnit A]
  let gFun : CalkinUnitsZero E → FredholmZero E := fun u =>
    ⟨⟨s u.1.1, (atkinson_iff _).mpr (by rw [hs u.1.1]; exact u.1.isUnit)⟩, hg_index u⟩
  have hg_cont : Continuous gFun :=
    ((s.continuous.comp (Units.isOpenEmbedding_val.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  let f : C(FredholmZero E, CalkinUnitsZero E) := ⟨fFun, hf_cont⟩
  let g : C(CalkinUnitsZero E, FredholmZero E) := ⟨gFun, hg_cont⟩
  have hf1 : f (idFredholmZero E) = 1 := by
    apply Subtype.ext; apply Units.ext
    change ((fFun (idFredholmZero E)).1 : Calkin E) = 1
    rw [hf_val]; rfl
  have hg1 : g 1 = idFredholmZero E := by
    apply Subtype.ext; apply Subtype.ext
    exact hs1
  have hfg : f.comp g = ContinuousMap.id _ := by
    ext u
    change ((fFun (gFun u)).1 : Calkin E) = u.1.1
    rw [hf_val]
    exact hs u.1.1
  refine ⟨f, g, hf1, hg1, hfg, ?_, trivial⟩
  refine {
    toFun := fun p =>
      ⟨⟨(1 - (p.1 : ℝ)) • s (calkinMk E p.2.1.1) + (p.1 : ℝ) • p.2.1.1, by
        have hK : IsCompactOperator ((s (calkinMk E p.2.1.1) - p.2.1.1 : E →L[ℝ] E) : E → E) :=
          (calkinMk_eq_iff _ _).mp (hs (calkinMk E p.2.1.1))
        have heq : (1 - (p.1 : ℝ)) • s (calkinMk E p.2.1.1) + (p.1 : ℝ) • p.2.1.1 =
            p.2.1.1 + (1 - (p.1 : ℝ)) • (s (calkinMk E p.2.1.1) - p.2.1.1) := by
          module
        rw [heq, atkinson_iff, calkinMk_add_compact _ _ (hK.smul _)]
        exact (atkinson_iff p.2.1.1).mp p.2.1.2⟩, by
        have hdiff : IsCompactOperator
            (((1 - (p.1 : ℝ)) • (s (calkinMk E p.2.1.1) - p.2.1.1) : E →L[ℝ] E) : E → E) :=
          ((calkinMk_eq_iff _ _).mp (hs (calkinMk E p.2.1.1))).smul _
        have heq : p.2.1.1 + (1 - (p.1 : ℝ)) • (s (calkinMk E p.2.1.1) - p.2.1.1) =
            (1 - (p.1 : ℝ)) • s (calkinMk E p.2.1.1) + (p.1 : ℝ) • p.2.1.1 := by
          module
        have hF1 : (p.2.1.1 + (1 - (p.1 : ℝ)) • (s (calkinMk E p.2.1.1) - p.2.1.1)).IsFredholm := by
          rw [atkinson_iff, calkinMk_add_compact _ _ hdiff]
          exact (atkinson_iff p.2.1.1).mp p.2.1.2
        have hF2 : ((1 - (p.1 : ℝ)) • s (calkinMk E p.2.1.1) + (p.1 : ℝ) • p.2.1.1).IsFredholm := by
          rwa [← heq]
        have h := hind_compact p.2.1 _ hdiff hF1
        have hsub : (⟨p.2.1.1 + (1 - (p.1 : ℝ)) • (s (calkinMk E p.2.1.1) - p.2.1.1), hF1⟩ : Fredholm E) =
            ⟨(1 - (p.1 : ℝ)) • s (calkinMk E p.2.1.1) + (p.1 : ℝ) • p.2.1.1, hF2⟩ := Subtype.ext heq
        rw [hsub] at h
        rw [h, p.2.2]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have hc1 : Continuous (fun p : I × FredholmZero E => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hc2 : Continuous (fun p : I × FredholmZero E => p.2.1.1) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      have hc3 : Continuous (fun p : I × FredholmZero E => s (calkinMk E p.2.1.1)) :=
        s.continuous.comp (calkinMk_continuous.comp hc2)
      exact ((continuous_const.sub hc1).smul hc3).add (hc1.smul hc2)
    map_zero_left := fun T => by
      apply Subtype.ext; apply Subtype.ext
      change (1 - (0 : ℝ)) • s (calkinMk E T.1.1) + (0 : ℝ) • T.1.1 = s (fFun T).1.1
      rw [hf_val]; simp
    map_one_left := fun T => by
      apply Subtype.ext; apply Subtype.ext
      change (1 - (1 : ℝ)) • s (calkinMk E T.1.1) + (1 : ℝ) • T.1.1 = T.1.1
      simp
    prop' := fun t T hT => by
      rw [Set.mem_singleton_iff] at hT
      subst hT
      apply Subtype.ext; apply Subtype.ext
      change (1 - (t : ℝ)) • s (calkinMk E (1 : E →L[ℝ] E)) + (t : ℝ) • (1 : E →L[ℝ] E) =
        s (fFun (idFredholmZero E)).1.1
      rw [hf_val, show (idFredholmZero E).1.1 = (1 : E →L[ℝ] E) from rfl,
        map_one, hs1, ← add_smul, sub_add_cancel, one_smul] }

theorem fredholmZero_hequiv_calkinUnitsZero :
    Nonempty (FredholmZero E ≃ₕ CalkinUnitsZero E) := by
  obtain ⟨f, g, _, _, hfg, H, _⟩ := exists_pointed_hequiv_fredholmZero_calkinUnitsZero (E := E)
  exact ⟨⟨f, g, ⟨H.toHomotopy⟩, by rw [hfg]⟩⟩

/-- Existence of a continuous local section of `calkinProjGL E` near `1` mapping `1` to `1`. -/
theorem exists_local_section_calkinProjGL :
    ∃ (U₀ : Set (CalkinUnitsZero E)) (hU₀ : IsOpen U₀) (h1 : (1 : CalkinUnitsZero E) ∈ U₀)
      (σ₀ : C(U₀, BoundedGL E)),
      (∀ u : U₀, calkinProjGL E (σ₀ u) = u.1) ∧ σ₀ ⟨1, h1⟩ = 1 := by
  obtain ⟨s, hs, hs1⟩ := exists_calkin_section_one (E := E)
  let s_map : C(CalkinUnitsZero E, E →L[ℝ] E) :=
    ⟨fun u => s u.1.1, s.continuous.comp (Units.isOpenEmbedding_val.continuous.comp continuous_subtype_val)⟩
  let U₀ : Set (CalkinUnitsZero E) := s_map ⁻¹' {A | IsUnit A}
  have hU₀ : IsOpen U₀ := Units.isOpen.preimage s_map.continuous
  have h1 : (1 : CalkinUnitsZero E) ∈ U₀ := by
    change IsUnit (s 1)
    rw [hs1]; exact isUnit_one
  let σ₀Fun : U₀ → BoundedGL E := fun u => u.2.unit
  have hσ₀_val : ∀ u : U₀, (σ₀Fun u : E →L[ℝ] E) = s u.1.1.1 := fun u => u.2.unit_spec
  have hσ₀_cont : Continuous σ₀Fun := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    have : ((Units.val : BoundedGL E → E →L[ℝ] E) ∘ σ₀Fun) = fun u => s u.1.1.1 :=
      funext hσ₀_val
    rw [this]
    exact s_map.continuous.comp continuous_subtype_val
  refine ⟨U₀, hU₀, h1, ⟨σ₀Fun, hσ₀_cont⟩, ?_, ?_⟩
  · intro u
    apply Subtype.ext; apply Units.ext
    change calkinMk E (σ₀Fun u).1 = u.1.1.1
    rw [hσ₀_val, hs]
  · apply Units.ext
    change (σ₀Fun ⟨1, h1⟩ : E →L[ℝ] E) = 1
    rw [hσ₀_val]
    exact hs1

/-- Universal locally trivial principal `GL_c(E)`-bundle `GL_c(E) ↪ GL(E) → Q(E)ˣ₀`. -/
theorem isPrincipalGroupBundle_calkinProjGL :
    IsPrincipalGroupBundle (GLc E).subtype (calkinProjGL E) := by
  have hp_cont : Continuous (calkinProjGL E) := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    change Continuous (fun A : BoundedGL E => calkinMk E A.1)
    exact calkinMk_continuous.comp Units.isOpenEmbedding_val.continuous
  have hp_surj : Function.Surjective (calkinProjGL E) :=
    MonoidHom.rangeRestrict_surjective _
  obtain ⟨U₀, hU₀, h1, sec₀, hsec₀, _⟩ := exists_local_section_calkinProjGL (E := E)
  refine ⟨hp_cont, hp_surj, fun b => ?_⟩
  obtain ⟨A, hA⟩ := hp_surj b
  let U : Set (CalkinUnitsZero E) := (fun q => b⁻¹ * q) ⁻¹' U₀
  have hU_open : IsOpen U := hU₀.preimage (continuous_const.mul continuous_id)
  have hb_mem : b ∈ U := by simpa [U] using h1
  let sec : C(U, BoundedGL E) :=
    ⟨fun u => A * sec₀ ⟨b⁻¹ * u.1, u.2⟩,
      continuous_const.mul (sec₀.continuous.comp
        ((continuous_const.mul continuous_subtype_val).subtype_mk _))⟩
  have hsec_sec : ∀ u : U, calkinProjGL E (sec u) = u.1 := fun u => by
    change calkinProjGL E (A * sec₀ ⟨b⁻¹ * u.1, u.2⟩) = u.1
    rw [map_mul, hA, hsec₀ ⟨b⁻¹ * u.1, u.2⟩, mul_inv_cancel_left]
  refine ⟨U, hU_open, hb_mem, ?_⟩
  let Φ : (calkinProjGL E ⁻¹' U) ≃ₜ U × GLc E :=
    { toFun := fun x =>
        (⟨calkinProjGL E x.1, x.2⟩,
         ⟨(sec ⟨calkinProjGL E x.1, x.2⟩)⁻¹ * x.1, by
           show Units.map (calkinMk E).toMonoidHom ((sec ⟨calkinProjGL E x.1, x.2⟩)⁻¹ * x.1) = 1
           have hproj : calkinProjGL E ((sec ⟨calkinProjGL E x.1, x.2⟩)⁻¹ * x.1) = 1 := by
             rw [map_mul, map_inv, hsec_sec, inv_mul_cancel]
           exact congrArg Subtype.val hproj⟩)
      invFun := fun p =>
        ⟨sec p.1 * p.2.1, by
          show calkinProjGL E (sec p.1 * p.2.1) ∈ U
          rw [map_mul, hsec_sec]
          have hg1 : calkinProjGL E p.2.1 = 1 := Subtype.ext p.2.2
          rw [hg1, mul_one]
          exact p.1.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        simp
      right_inv := fun p => by
        apply Prod.ext
        · apply Subtype.ext
          change calkinProjGL E (sec p.1 * p.2.1) = p.1.1
          rw [map_mul, hsec_sec]
          have hg1 : calkinProjGL E p.2.1 = 1 := Subtype.ext p.2.2
          rw [hg1, mul_one]
        · apply Subtype.ext
          have hg1 : calkinProjGL E p.2.1 = 1 := Subtype.ext p.2.2
          have hval : calkinProjGL E (sec p.1 * p.2.1) = p.1.1 := by
            rw [map_mul, hsec_sec, hg1, mul_one]
          have hmem : calkinProjGL E (sec p.1 * p.2.1) ∈ U := hval ▸ p.1.2
          have hproj : (⟨calkinProjGL E (sec p.1 * p.2.1), hmem⟩ : U) = p.1 :=
            Subtype.ext hval
          have hsec_eq : sec ⟨calkinProjGL E (sec p.1 * p.2.1), hmem⟩ = sec p.1 :=
            congrArg sec hproj
          change (sec ⟨calkinProjGL E (sec p.1 * p.2.1), hmem⟩)⁻¹ * (sec p.1 * p.2.1) = p.2.1
          rw [hsec_eq, inv_mul_cancel_left]
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (hp_cont.comp continuous_subtype_val).subtype_mk _
        · refine Continuous.subtype_mk ?_ _
          exact ((sec.continuous.comp ((hp_cont.comp continuous_subtype_val).subtype_mk _)).inv).mul
            continuous_subtype_val
      continuous_invFun :=
        ((sec.continuous.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk fun p => by
            show calkinProjGL E (sec p.1 * p.2.1) ∈ U
            rw [map_mul, hsec_sec]
            have hg1 : calkinProjGL E p.2.1 = 1 := Subtype.ext p.2.2
            rw [hg1, mul_one]
            exact p.1.2 }
  refine ⟨Φ, fun _ => rfl, ?_⟩
  intro x g hxg
  have hg1 : calkinProjGL E g.1 = 1 := Subtype.ext g.2
  have hp_eq : calkinProjGL E (x.1 * g.1) = calkinProjGL E x.1 := by
    rw [map_mul, hg1, mul_one]
  apply Prod.ext
  · apply Subtype.ext
    exact hp_eq
  · apply Subtype.ext
    change (sec ⟨calkinProjGL E (x.1 * g.1), hxg⟩)⁻¹ * (x.1 * g.1) =
      (sec ⟨calkinProjGL E x.1, x.2⟩)⁻¹ * x.1 * g.1
    have hsub : (⟨calkinProjGL E (x.1 * g.1), hxg⟩ : U) = ⟨calkinProjGL E x.1, x.2⟩ :=
      Subtype.ext hp_eq
    rw [hsub, mul_assoc]

end CalkinBundle

end Section2

/-! ### Section 3: Finite-Dimensional Regime -/

section Section3

theorem finite_dim_regime (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V] (hpos : 0 < Module.finrank ℝ V) :
    Subsingleton (Calkin V) ∧
    GLc V = ⊤ ∧
    (∀ T : V →L[ℝ] V, T.IsFredholm) ∧
    (∀ T : Fredholm V, fredholmIndex T = 0) ∧
    ContractibleSpace (Fredholm V) ∧
    ¬ PathConnectedSpace (BoundedGL V) ∧
    ¬ ContractibleSpace (BoundedGL V) := by
  have hall_comp : ∀ T : V →L[ℝ] V, IsCompactOperator (T : V → V) := fun T =>
    (isCompactOperator_id (E := V)).comp_clm T
  have hsub_calkin : Subsingleton (Calkin V) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨S, rfl⟩ := Submodule.Quotient.mk_surjective (compactSubmodule V) x
    obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (compactSubmodule V) y
    change calkinMk V S = calkinMk V T
    exact (calkinMk_eq_iff S T).mpr (hall_comp (S - T))
  have hGLc_top : GLc V = ⊤ := by
    ext A
    simp only [Subgroup.mem_top, iff_true]
    change Units.map (calkinMk V).toMonoidHom A = 1
    ext
    exact Subsingleton.elim _ _
  have hall_fred : ∀ T : V →L[ℝ] V, T.IsFredholm := fun T => by
    rw [atkinson_iff]
    exact ⟨⟨calkinMk V T, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  have hind_zero : ∀ T : Fredholm V, fredholmIndex T = 0 := fun T => by
    unfold fredholmIndex
    have h1 := LinearMap.finrank_range_add_finrank_ker T.1.toLinearMap
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range T.1.toLinearMap)
    omega
  have hfred_contr : ContractibleSpace (Fredholm V) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨⟨0, hall_fred 0⟩, ⟨{
      toFun := fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1, hall_fred _⟩
      continuous_toFun :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := fun T => by apply Subtype.ext; simp
      map_one_left := fun T => by apply Subtype.ext; simp }⟩⟩
  have hGL_not_pc : ¬ PathConnectedSpace (BoundedGL V) := by
    intro hpc
    set n := Module.finrank ℝ V
    let b : OrthonormalBasis (Fin n) ℝ V := stdOrthonormalBasis ℝ V
    -- Continuous determinant `GL(V) → ℝ` via `LinearMap.toMatrix`
    let detMap : (V →L[ℝ] V) → ℝ := fun T =>
      (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).det
    have hdet_cont : Continuous detMap := by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      have hentry : ∀ T : V →L[ℝ] V,
          LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap i j = ⟪b i, T (b j)⟫ := by
        intro T
        rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
        rfl
      have hfun : (fun T : V →L[ℝ] V => LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap i j) =
          fun T => ⟪b i, T (b j)⟫ := funext hentry
      rw [hfun]
      exact (innerSL ℝ (b i)).continuous.comp
        ((ContinuousLinearMap.apply ℝ V (b j)).continuous)
    have hdet_one : detMap 1 = 1 := by
      change (LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.id : V →ₗ[ℝ] V)).det = 1
      rw [LinearMap.toMatrix_id, Matrix.det_one]
    -- Reflection negating `b ⟨0, hpos⟩` and fixing all other basis vectors
    let idx0 : Fin n := ⟨0, hpos⟩
    let R_op : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - (2 : ℝ) • (innerSL ℝ (b idx0)).smulRight (b idx0)
    have hR_sq : R_op * R_op = 1 := by
      ext x
      have hb0 : ⟪b idx0, b idx0⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 idx0]; norm_num
      change R_op (R_op x) = x
      simp only [R_op, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        map_sub, map_smul, inner_sub_right, inner_smul_right, hb0]
      module
    let R : BoundedGL V := ⟨R_op, R_op, hR_sq, hR_sq⟩
    have hdet_R : detMap R.1 = -1 := by
      have hmat : LinearMap.toMatrix b.toBasis b.toBasis R.1.toLinearMap =
          Matrix.diagonal (fun i : Fin n => if i = idx0 then (-1 : ℝ) else 1) := by
        ext i j
        rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
        have horth : ⟪b i, b j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal i j
        have horth0 : ⟪b idx0, b j⟫ = if idx0 = j then 1 else 0 :=
          orthonormal_iff_ite.mp b.orthonormal idx0 j
        have horth1 : ⟪b i, b idx0⟫ = if i = idx0 then 1 else 0 :=
          orthonormal_iff_ite.mp b.orthonormal i idx0
        change ⟪b i, b j - (2 : ℝ) • (⟪b idx0, b j⟫ • b idx0)⟫ = _
        rw [inner_sub_right, inner_smul_right, inner_smul_right, horth, horth0, horth1,
          Matrix.diagonal_apply]
        split_ifs with hij hi0 hj0 <;> simp_all <;> ring
      simp only [detMap, hmat, Matrix.det_diagonal]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hcard : (Finset.filter (fun i : Fin n => i = idx0) Finset.univ).card = 1 := by
        rw [Finset.filter_eq', if_pos (Finset.mem_univ idx0), Finset.card_singleton]
      rw [hcard, pow_one]
    have hdet_ne_zero : ∀ A : BoundedGL V, detMap A.1 ≠ 0 := by
      intro A h0
      have hmul : detMap (A.1 * A⁻¹.1) = detMap A.1 * detMap A⁻¹.1 := by
        change (LinearMap.toMatrix b.toBasis b.toBasis (A.1.toLinearMap.comp A⁻¹.1.toLinearMap)).det = _
        rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, Matrix.det_mul]
      rw [A.mul_inv, hdet_one, h0, zero_mul] at hmul
      norm_num at hmul
    obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : BoundedGL V) R
    let g : I → ℝ := fun t => detMap (γ t).1
    have hg_cont : Continuous g :=
      hdet_cont.comp (Units.isOpenEmbedding_val.continuous.comp γ.continuous)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
      simp [g, γ.source, γ.target, hdet_one, hdet_R]
    have hconn : Set.Icc (g 1) (g 0) ⊆ g '' Set.univ :=
      IsPreconnected.Icc_subset (isPreconnected_univ.image g hg_cont.continuousOn)
        ⟨1, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩
    obtain ⟨t, -, ht⟩ := hconn h0_mem
    exact hdet_ne_zero (γ t) ht
  have hGL_not_contr : ¬ ContractibleSpace (BoundedGL V) := fun h =>
    hGL_not_pc inferInstance
  exact ⟨hsub_calkin, hGLc_top, hall_fred, hind_zero, hfred_contr, hGL_not_pc, hGL_not_contr⟩

end Section3

/-! ### Section 4: Countable Hilbert Basis, Shifts, and Index Splitting -/

section Section4

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every infinite-dimensional separable real Hilbert space admits a `HilbertBasis ℕ ℝ H`. -/
theorem exists_nat_hilbertBasis [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    Nonempty (HilbertBasis ℕ ℝ H) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
  -- `w` is countable because `H` is separable and distinct elements of `w` are at distance `√2`
  have hw_count : Countable w := by
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
    have hex : ∀ x : w, ∃ d : D, dist x.1 d.1 < (1 / 2 : ℝ) := by
      intro x
      obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.mp (hD_dense x.1) (1 / 2) (by norm_num)
      exact ⟨⟨d, hdD⟩, hd⟩
    choose f hf using hex
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hdist : dist x.1 y.1 = Real.sqrt 2 := by
        have h1 : ‖b x‖ = 1 := b.orthonormal.1 x
        have h2 : ‖b y‖ = 1 := b.orthonormal.1 y
        have h3 : ⟪b x, b y⟫ = 0 := b.orthonormal.2 hne
        rw [hb] at h1 h2 h3
        rw [dist_eq_norm]
        have hsq : ‖x.1 - y.1‖ ^ 2 = 2 := by
          rw [norm_sub_sq_real, h1, h2, h3]; norm_num
        rw [← Real.sqrt_sq (norm_nonneg (x.1 - y.1)), hsq]
      have htri : dist x.1 y.1 ≤ dist x.1 (f x).1 + dist (f y).1 y.1 := by
        rw [hxy]; exact dist_triangle x.1 (f y).1 y.1
      have hlt : dist x.1 y.1 < 1 := by
        have := hf x; have := hf y
        rw [dist_comm] at this
        linarith
      have hge : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    haveI : Countable D := hD_count.to_subtype
    exact hf_inj.countable
  -- `w` is infinite because `H` is infinite-dimensional
  have hw_inf : Infinite w := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Finite w := hfin
    have hfin_range : (Set.range b).Finite := Set.finite_range b
    haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℝ hfin_range
    have hspan_closed : IsClosed (Submodule.span ℝ (Set.range b) : Set H) :=
      Submodule.closed_of_finiteDimensional _
    have htop : Submodule.span ℝ (Set.range b) = ⊤ := by
      rw [← hspan_closed.submodule_topologicalClosure_eq]
      exact b.dense_span
    have hfd' : FiniteDimensional ℝ H := by
      have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := by rw [← htop]; infer_instance
      exact Module.Finite.equiv Submodule.topEquiv
    exact hinf hfd'
  have hcard : Cardinal.mk w = Cardinal.aleph0 :=
    le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk_iff.mpr hw_inf)
  have hcard_ulift : Cardinal.mk (ULift.{u} ℕ) = Cardinal.mk w := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, hcard]
  obtain ⟨e₀⟩ := Cardinal.eq.mp hcard_ulift
  let e : ℕ ≃ w := Equiv.ulift.symm.trans e₀
  have hortho : Orthonormal ℝ (fun n : ℕ => b (e n)) := b.orthonormal.comp e e.injective
  have hspan : ⊤ ≤ (Submodule.span ℝ (Set.range fun n : ℕ => b (e n))).topologicalClosure := by
    have hrange : Set.range (fun n : ℕ => b (e n)) = Set.range b :=
      e.surjective.range_comp b
    rw [hrange, b.dense_span]
  exact ⟨HilbertBasis.mk hortho hspan⟩

private lemma memℓp_two_iff {α : Type*} {F : Type*} [NormedAddCommGroup F] (f : α → F) :
    Memℓp f 2 ↔ Summable (fun i => ‖f i‖ ^ 2) := by
  have h := memℓp_gen_iff (p := (2 : ENNReal)) (E := fun _ : α => F) (by norm_num) (f := f)
  simpa [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two] using h

private lemma lp_norm_sq_eq' {α : Type*} {F : Type*} [NormedAddCommGroup F]
    (v : lp (fun _ : α => F) 2) :
    ‖v‖ ^ 2 = ∑' i : α, ‖v i‖ ^ 2 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hnonneg : 0 ≤ ∑' i : α, ‖v i‖ ^ (2 : ℝ) :=
    tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [show ((2 : ENNReal).toReal) = 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- Unilateral right shift on `ℓ²(ℕ, ℝ)`. -/
noncomputable def lpShiftRight : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun n => match n with | 0 => 0 | k + 1 => x k, (memℓp_two_iff _).mpr (by
          have hx : Summable (fun n : ℕ => ‖x n‖ ^ 2) := (memℓp_two_iff (fun n => x n)).mp (lp.memℓp x)
          rw [← summable_nat_add_iff 1]
          simpa using hx)⟩
      map_add' := fun x y => by
        ext n
        cases n with
        | zero => exact (add_zero (0 : ℝ)).symm
        | succ _ => rfl
      map_smul' := fun c x => by
        ext n
        cases n with
        | zero => exact (smul_zero c).symm
        | succ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      let y : lp (fun _ : ℕ => ℝ) 2 :=
        ⟨fun n => match n with | 0 => 0 | k + 1 => x k, (memℓp_two_iff _).mpr (by
          have hx : Summable (fun n : ℕ => ‖x n‖ ^ 2) := (memℓp_two_iff (fun n => x n)).mp (lp.memℓp x)
          rw [← summable_nat_add_iff 1]
          simpa using hx)⟩
      have hsum_y : Summable (fun n : ℕ => ‖y n‖ ^ 2) := (memℓp_two_iff (fun n => y n)).mp (lp.memℓp y)
      have heq_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [lp_norm_sq_eq' y, lp_norm_sq_eq' x, hsum_y.tsum_eq_zero_add]
        simp [y]
      change ‖y‖ ≤ ‖x‖
      exact (sq_le_sq₀ (norm_nonneg y) (norm_nonneg x)).mp heq_sq.le)

/-- Unilateral left shift on `ℓ²(ℕ, ℝ)`. -/
noncomputable def lpShiftLeft : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun n => x (n + 1), (memℓp_two_iff _).mpr (by
          have hx : Summable (fun n : ℕ => ‖x n‖ ^ 2) := (memℓp_two_iff (fun n => x n)).mp (lp.memℓp x)
          exact (summable_nat_add_iff 1).mpr hx)⟩
      map_add' := fun x y => by ext n; rfl
      map_smul' := fun c x => by ext n; rfl }
    1
    (fun x => by
      rw [one_mul]
      let y : lp (fun _ : ℕ => ℝ) 2 :=
        ⟨fun n => x (n + 1), (memℓp_two_iff _).mpr (by
          have hx : Summable (fun n : ℕ => ‖x n‖ ^ 2) := (memℓp_two_iff (fun n => x n)).mp (lp.memℓp x)
          exact (summable_nat_add_iff 1).mpr hx)⟩
      have hsum_x : Summable (fun n : ℕ => ‖x n‖ ^ 2) := (memℓp_two_iff (fun n => x n)).mp (lp.memℓp x)
      have hle : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [lp_norm_sq_eq' y, lp_norm_sq_eq' x, hsum_x.tsum_eq_zero_add]
        change ∑' n : ℕ, ‖x (n + 1)‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ∑' n : ℕ, ‖x (n + 1)‖ ^ 2
        linarith [sq_nonneg ‖x 0‖]
      change ‖y‖ ≤ ‖x‖
      exact (sq_le_sq₀ (norm_nonneg y) (norm_nonneg x)).mp hle)

/-- Unilateral right shift `b n ↦ b (n + 1)`. -/
noncomputable def rightShift (b : HilbertBasis ℕ ℝ H) : H →L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (lpShiftRight.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Unilateral left shift `b 0 ↦ 0, b (n + 1) ↦ b n`. -/
noncomputable def leftShift (b : HilbertBasis ℕ ℝ H) : H →L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (lpShiftLeft.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

lemma leftShift_mul_rightShift (b : HilbertBasis ℕ ℝ H) :
    leftShift b * rightShift b = 1 := by
  ext x
  apply b.repr.injective
  ext n
  have h1 : b.repr ((leftShift b * rightShift b) x) = lpShiftLeft (lpShiftRight (b.repr x)) := by
    simp [leftShift, rightShift]
  rw [h1]
  rfl

lemma one_sub_rightShift_mul_leftShift (b : HilbertBasis ℕ ℝ H) :
    1 - rightShift b * leftShift b = (innerSL ℝ (b 0)).smulRight (b 0) := by
  ext x
  apply b.repr.injective
  ext n
  have h1 : b.repr ((1 - rightShift b * leftShift b) x) =
      b.repr x - lpShiftRight (lpShiftLeft (b.repr x)) := by
    simp [leftShift, rightShift, map_sub]
  rw [h1]
  change (b.repr x) n - (lpShiftRight (lpShiftLeft (b.repr x))) n =
    (b.repr (⟪b 0, x⟫ • b 0)) n
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
  cases n with
  | zero =>
    change (b.repr x) 0 - 0 = ⟪b 0, x⟫ * (EuclideanSpace.single 0 1).ofLp 0
    simp [b.repr_apply_apply]
  | succ k =>
    change (b.repr x) (k + 1) - (b.repr x) (k + 1) =
      ⟪b 0, x⟫ * (EuclideanSpace.single 0 1).ofLp (k + 1)
    simp

lemma leftShift_isFredholm (b : HilbertBasis ℕ ℝ H) : (leftShift b).IsFredholm := by
  rw [atkinson_iff]
  have h1 : calkinMk H (leftShift b) * calkinMk H (rightShift b) = 1 := by
    rw [← map_mul, leftShift_mul_rightShift, map_one]
  have h2 : calkinMk H (rightShift b) * calkinMk H (leftShift b) = 1 := by
    rw [← map_mul, ← map_one (calkinMk H), calkinMk_eq_iff]
    have hsub : rightShift b * leftShift b - 1 = -((innerSL ℝ (b 0)).smulRight (b 0)) := by
      rw [← one_sub_rightShift_mul_leftShift b]; abel
    rw [hsub]
    refine (isCompactOperator_of_finiteDimensional_range _ ?_).neg
    have hle : LinearMap.range ((innerSL ℝ (b 0)).smulRight (b 0)).toLinearMap ≤
        Submodule.span ℝ {b 0} := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact Submodule.finiteDimensional_of_le hle
  exact ⟨⟨calkinMk H (leftShift b), calkinMk H (rightShift b), h1, h2⟩, rfl⟩

lemma rightShift_isFredholm (b : HilbertBasis ℕ ℝ H) : (rightShift b).IsFredholm := by
  rw [atkinson_iff]
  have h1 : calkinMk H (leftShift b) * calkinMk H (rightShift b) = 1 := by
    rw [← map_mul, leftShift_mul_rightShift, map_one]
  have h2 : calkinMk H (rightShift b) * calkinMk H (leftShift b) = 1 := by
    rw [← map_mul, ← map_one (calkinMk H), calkinMk_eq_iff]
    have hsub : rightShift b * leftShift b - 1 = -((innerSL ℝ (b 0)).smulRight (b 0)) := by
      rw [← one_sub_rightShift_mul_leftShift b]; abel
    rw [hsub]
    refine (isCompactOperator_of_finiteDimensional_range _ ?_).neg
    have hle : LinearMap.range ((innerSL ℝ (b 0)).smulRight (b 0)).toLinearMap ≤
        Submodule.span ℝ {b 0} := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact Submodule.finiteDimensional_of_le hle
  exact ⟨⟨calkinMk H (rightShift b), calkinMk H (leftShift b), h2, h1⟩, rfl⟩

lemma fredholmIndex_leftShift (b : HilbertBasis ℕ ℝ H) :
    fredholmIndex ⟨leftShift b, leftShift_isFredholm b⟩ = 1 := by
  have hker : LinearMap.ker (leftShift b).toLinearMap = Submodule.span ℝ {b 0} := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨⟪b 0, x⟫, ?_⟩
      apply b.repr.injective
      ext n
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
      cases n with
      | zero =>
        change ⟪b 0, x⟫ * (EuclideanSpace.single 0 1).ofLp 0 = (b.repr x).1 0
        simp [b.repr_apply_apply]
      | succ k =>
        have hk : (b.repr x) (k + 1) = 0 := by
          have h1 : b.repr (leftShift b x) = lpShiftLeft (b.repr x) := by simp [leftShift]
          have h2 := congrArg (fun v : H => (b.repr v) k) hx
          rw [h1, map_zero] at h2
          exact h2
        change ⟪b 0, x⟫ * (EuclideanSpace.single 0 1).ofLp (k + 1) = (b.repr x) (k + 1)
        simp [hk]
    · rintro ⟨c, rfl⟩
      apply b.repr.injective
      ext n
      have h1 : b.repr (leftShift b (c • b 0)) = lpShiftLeft (b.repr (c • b 0)) := by
        simp [leftShift]
      have h0 : (b.repr 0) n = 0 := by simp
      rw [h1, h0]
      change (b.repr (c • b 0)) (n + 1) = 0
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
      simp
  have hrange : LinearMap.range (leftShift b).toLinearMap = ⊤ := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_top, iff_true]
    refine ⟨rightShift b y, ?_⟩
    exact congrArg (fun f : H →L[ℝ] H => f y) (leftShift_mul_rightShift b)
  unfold fredholmIndex
  rw [hker, hrange]
  have hb0_ne : b 0 ≠ 0 := by
    intro h0; have := b.orthonormal.1 0; rw [h0, norm_zero] at this; norm_num at this
  rw [finrank_span_singleton hb0_ne]
  have : Subsingleton (H ⧸ (⊤ : Submodule ℝ H)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  rw [Module.finrank_zero_of_subsingleton]
  rfl

lemma fredholmIndex_rightShift (b : HilbertBasis ℕ ℝ H) :
    fredholmIndex ⟨rightShift b, rightShift_isFredholm b⟩ = -1 := by
  have hcomp := fredholmIndex_comp ⟨leftShift b, leftShift_isFredholm b⟩
    ⟨rightShift b, rightShift_isFredholm b⟩
  have heq : (⟨(leftShift b).comp (rightShift b),
      isFredholm_comp (leftShift_isFredholm b) (rightShift_isFredholm b)⟩ : Fredholm H) =
      idFredholm H := Subtype.ext (leftShift_mul_rightShift b)
  have hid0 : fredholmIndex (idFredholm H) = 0 := (idFredholmZero H).2
  rw [heq, hid0, fredholmIndex_leftShift b] at hcomp
  linarith

theorem fredholmIndex_surjective (b : HilbertBasis ℕ ℝ H) :
    Function.Surjective (fredholmIndex (E := H)) := by
  have hpow : ∀ (T : Fredholm H) (n : ℕ),
      ∃ h : (T.1 ^ n).IsFredholm, fredholmIndex ⟨T.1 ^ n, h⟩ = (n : ℤ) * fredholmIndex T := by
    intro T n; induction n with
    | zero =>
      refine ⟨(idFredholm H).2, ?_⟩
      have h0 : fredholmIndex (idFredholm H) = 0 := (idFredholmZero H).2
      change fredholmIndex (idFredholm H) = (0 : ℤ) * fredholmIndex T
      rw [h0, zero_mul]
    | succ n ih =>
      obtain ⟨hn, hval⟩ := ih
      have hsucc : (T.1 ^ (n + 1)).IsFredholm := by
        rw [pow_succ']
        exact isFredholm_comp T.2 hn
      refine ⟨hsucc, ?_⟩
      have heq : (⟨T.1 ^ (n + 1), hsucc⟩ : Fredholm H) =
          ⟨T.1.comp (⟨T.1 ^ n, hn⟩ : Fredholm H).1, isFredholm_comp T.2 hn⟩ := by
        apply Subtype.ext; exact pow_succ' T.1 n
      rw [heq, fredholmIndex_comp T ⟨T.1 ^ n, hn⟩, hval]
      push_cast; ring
  intro k
  cases k with
  | ofNat n =>
    obtain ⟨h, hind⟩ := hpow ⟨leftShift b, leftShift_isFredholm b⟩ n
    refine ⟨⟨leftShift b ^ n, h⟩, ?_⟩
    rw [hind, fredholmIndex_leftShift b, mul_one]
    rfl
  | negSucc n =>
    obtain ⟨h, hind⟩ := hpow ⟨rightShift b, rightShift_isFredholm b⟩ (n + 1)
    refine ⟨⟨rightShift b ^ (n + 1), h⟩, ?_⟩
    rw [hind, fredholmIndex_rightShift b]
    omega

/-- Index splitting `Fredholm H ≃ₕ ℤ × FredholmZero H`. -/
theorem fredholm_hequiv_int_prod_fredholmZero (b : HilbertBasis ℕ ℝ H) :
    Nonempty (Fredholm H ≃ₕ ℤ × FredholmZero H) := by
  obtain ⟨s, hs, _⟩ := exists_calkin_section_one (E := H)
  -- Continuous index homomorphism `calkinIndex : CalkinUnits H → ℤ`
  have hind_lift : ∀ T₁ T₂ : Fredholm H, calkinMk H T₁.1 = calkinMk H T₂.1 →
      fredholmIndex T₁ = fredholmIndex T₂ := by
    intro T₁ T₂ heq
    have hK : IsCompactOperator ((T₂.1 - T₁.1 : H →L[ℝ] H) : H → H) :=
      (calkinMk_eq_iff _ _).mp heq.symm
    let γ : I → Fredholm H := fun t =>
      ⟨T₁.1 + (t : ℝ) • (T₂.1 - T₁.1), by
        rw [atkinson_iff, calkinMk_add_compact _ _ (hK.smul _)]
        exact (atkinson_iff T₁.1).mp T₁.2⟩
    have hγ_cont : Continuous γ :=
      (continuous_const.add (continuous_subtype_val.smul continuous_const)).subtype_mk _
    have hcont : Continuous (fun t : I => fredholmIndex (γ t)) :=
      fredholmIndex_continuous.comp hγ_cont
    have h01 := IsPreconnected.subsingleton (isPreconnected_univ.image _ hcont.continuousOn)
      ⟨0, Set.mem_univ _, rfl⟩ ⟨1, Set.mem_univ _, rfl⟩
    have h0 : γ 0 = T₁ := by apply Subtype.ext; simp [γ]
    have h1 : γ 1 = T₂ := by apply Subtype.ext; simp [γ]
    simpa [h0, h1] using h01
  let calkinIndex : CalkinUnits H → ℤ := fun u =>
    fredholmIndex ⟨s u.1, (atkinson_iff _).mpr (by rw [hs u.1]; exact u.isUnit)⟩
  have hcalkinIndex_cont : Continuous calkinIndex :=
    fredholmIndex_continuous.comp
      ((s.continuous.comp Units.isOpenEmbedding_val.continuous).subtype_mk _)
  have hcalkinIndex_mul : ∀ u v : CalkinUnits H,
      calkinIndex (u * v) = calkinIndex u + calkinIndex v := by
    intro u v
    have hSu : (s u.1).IsFredholm := (atkinson_iff _).mpr (by rw [hs u.1]; exact u.isUnit)
    have hSv : (s v.1).IsFredholm := (atkinson_iff _).mpr (by rw [hs v.1]; exact v.isUnit)
    have hSuv : (s (u * v).1).IsFredholm := (atkinson_iff _).mpr (by rw [hs]; exact (u * v).isUnit)
    have hmk : calkinMk H (s (u * v).1) = calkinMk H ((s u.1).comp (s v.1)) := by
      change calkinMk H (s (u.1 * v.1)) = calkinMk H (s u.1 * s v.1)
      rw [map_mul (calkinMk H), hs (u.1 * v.1), hs u.1, hs v.1]
    change fredholmIndex ⟨s (u * v).1, hSuv⟩ =
      fredholmIndex ⟨s u.1, hSu⟩ + fredholmIndex ⟨s v.1, hSv⟩
    have hcomp := fredholmIndex_comp ⟨s u.1, hSu⟩ ⟨s v.1, hSv⟩
    rw [hind_lift _ ⟨(s u.1).comp (s v.1), isFredholm_comp hSu hSv⟩ hmk]
    exact hcomp
  have hcalkinIndex_one : calkinIndex 1 = 0 := by
    have := hcalkinIndex_mul 1 1
    simp at this; exact this
  have hcalkinIndex_inv : ∀ u : CalkinUnits H, calkinIndex u⁻¹ = -calkinIndex u := by
    intro u
    have := hcalkinIndex_mul u u⁻¹
    rw [mul_inv_cancel, hcalkinIndex_one] at this
    linarith
  have hcalkinIndex_zpow : ∀ (u : CalkinUnits H) (k : ℤ),
      calkinIndex (u ^ k) = k * calkinIndex u := by
    intro u k
    have hnat : ∀ n : ℕ, calkinIndex (u ^ n) = (n : ℤ) * calkinIndex u := by
      intro n; induction n with
      | zero => simp [hcalkinIndex_one]
      | succ n ih =>
        rw [pow_succ, hcalkinIndex_mul, ih]; push_cast; ring
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [zpow_negSucc, hcalkinIndex_inv, hnat (n + 1), Int.negSucc_eq]
      push_cast; ring
  have hmem0_iff : ∀ u : CalkinUnits H, u ∈ CalkinUnitsZero H ↔ calkinIndex u = 0 := by
    intro u
    rw [mem_calkinUnitsZero_iff]
    constructor
    · rintro ⟨T, hT⟩
      have h1 := hind_lift ⟨s u.1, (atkinson_iff _).mpr (by rw [hs u.1]; exact u.isUnit)⟩ T.1
        (by rw [hs u.1, hT])
      rw [← T.2]; exact h1
    · intro h0
      exact ⟨⟨⟨s u.1, (atkinson_iff _).mpr (by rw [hs u.1]; exact u.isUnit)⟩, h0⟩, hs u.1⟩
  let shiftU : CalkinUnits H := ((atkinson_iff (leftShift b)).mp (leftShift_isFredholm b)).unit
  have hshiftU_idx : calkinIndex shiftU = 1 := by
    have h1 := hind_lift ⟨s shiftU.1, (atkinson_iff _).mpr (by rw [hs]; exact shiftU.isUnit)⟩
      ⟨leftShift b, leftShift_isFredholm b⟩
      (by rw [hs]; exact ((atkinson_iff (leftShift b)).mp (leftShift_isFredholm b)).unit_spec)
    exact h1.trans (fredholmIndex_leftShift b)
  -- Homeomorphism `CalkinUnits H ≃ₜ ℤ × CalkinUnitsZero H`
  let eCalkin : CalkinUnits H ≃ₜ ℤ × CalkinUnitsZero H :=
    { toFun := fun u =>
        (calkinIndex u, ⟨shiftU ^ (-calkinIndex u) * u,
          (hmem0_iff _).mpr (by rw [hcalkinIndex_mul, hcalkinIndex_zpow, hshiftU_idx]; ring)⟩)
      invFun := fun p => shiftU ^ p.1 * p.2.1
      left_inv := fun u => by
        simp [← mul_assoc, ← zpow_add]
      right_inv := fun p => by
        have hp2 : calkinIndex p.2.1 = 0 := (hmem0_iff _).mp p.2.2
        have hidx : calkinIndex (shiftU ^ p.1 * p.2.1) = p.1 := by
          rw [hcalkinIndex_mul, hcalkinIndex_zpow, hshiftU_idx, hp2]; ring
        apply Prod.ext
        · exact hidx
        · apply Subtype.ext
          change shiftU ^ (-calkinIndex (shiftU ^ p.1 * p.2.1)) * (shiftU ^ p.1 * p.2.1) = p.2.1
          rw [hidx, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      continuous_toFun := by
        refine Continuous.prodMk hcalkinIndex_cont ?_
        refine Continuous.subtype_mk ?_ _
        have hpow_cont : Continuous (fun u : CalkinUnits H => shiftU ^ (-calkinIndex u)) :=
          continuous_of_discreteTopology.comp hcalkinIndex_cont.neg
        exact hpow_cont.mul continuous_id
      continuous_invFun :=
        (continuous_of_discreteTopology.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd) }
  obtain ⟨e1⟩ := fredholm_hequiv_calkinUnits (E := H)
  obtain ⟨e2⟩ := fredholmZero_hequiv_calkinUnitsZero (E := H)
  exact ⟨e1.trans (eCalkin.toHomotopyEquiv.trans ((ContinuousMap.HomotopyEquiv.refl ℤ).prodCongr e2.symm))⟩

end Section4

/-! ### Section 5: Kuiper's Theorem (`ContractibleSpace (BoundedGL H)`) -/

section Section5

section BlockSwindle

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma lp_norm_sq_eq (v : lp (fun _ : ℕ => W) 2) :
    ‖v‖ ^ 2 = ∑' n : ℕ, ‖v.1 n‖ ^ 2 :=
  lp_norm_sq_eq' v

private lemma lp_summable_sq (v : lp (fun _ : ℕ => W) 2) :
    Summable (fun n : ℕ => ‖v.1 n‖ ^ 2) :=
  (memℓp_two_iff (fun n => v n)).mp (lp.memℓp v)

private lemma summable_of_even_odd {f : ℕ → ℝ} (hnn : ∀ n, 0 ≤ f n)
    (he : Summable (fun k : ℕ => f (2 * k)))
    (ho : Summable (fun k : ℕ => f (2 * k + 1))) : Summable f := by
  refine summable_of_sum_range_le hnn (c := (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1))) ?_
  intro N
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range (2 * M), f n =
      (∑ k ∈ Finset.range M, f (2 * k)) + (∑ k ∈ Finset.range M, f (2 * k + 1)) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hle1 : ∑ n ∈ Finset.range N, f n ≤ ∑ n ∈ Finset.range (2 * N), f n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => hnn _)
  rw [hpart N] at hle1
  have hle2 : ∑ k ∈ Finset.range N, f (2 * k) ≤ ∑' k : ℕ, f (2 * k) :=
    he.sum_le_tsum (Finset.range N) (fun _ _ => hnn _)
  have hle3 : ∑ k ∈ Finset.range N, f (2 * k + 1) ≤ ∑' k : ℕ, f (2 * k + 1) :=
    ho.sum_le_tsum (Finset.range N) (fun _ _ => hnn _)
  linarith

private lemma tsum_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = ∑' n : ℕ, f n := by
  have he : Summable (fun k : ℕ => f (2 * k)) :=
    hf.comp_injective (fun a b h => by omega)
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf.comp_injective (fun a b h => by omega)
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range (2 * M), f n =
      (∑ k ∈ Finset.range M, f (2 * k)) + (∑ k ∈ Finset.range M, f (2 * k + 1)) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hlim1 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (2 * M), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hlim2 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range M, f (2 * k)) +
      (∑ k ∈ Finset.range M, f (2 * k + 1))) atTop
      (𝓝 ((∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)))) :=
    he.hasSum.tendsto_sum_nat.add ho.hasSum.tendsto_sum_nat
  simp_rw [hpart] at hlim1
  exact tendsto_nhds_unique hlim2 hlim1

private lemma tsum_zero_add_odd_even {f : ℕ → ℝ} (hf : Summable f) :
    f 0 + ((∑' k : ℕ, f (2 * k + 1)) + (∑' k : ℕ, f (2 * k + 2))) = ∑' n : ℕ, f n := by
  rw [hf.tsum_eq_zero_add]
  congr 1
  have hf1 : Summable (fun n : ℕ => f (n + 1)) := (summable_nat_add_iff 1).mpr hf
  have h := tsum_even_add_odd hf1
  simpa [add_assoc] using h

/-- Apply a 2×2 block operator `(a, b; c, d)` on every pair `(2k, 2k+1)` of `lp (fun _ : ℕ => W) 2`. -/
noncomputable def block2Even (a b c d : W →L[ℝ] W) :
    lp (fun _ : ℕ => W) 2 →L[ℝ] lp (fun _ : ℕ => W) 2 :=
  let C : ℝ := 2 * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖)
  have hC_nn : 0 ≤ C := by positivity
  have hmem : ∀ v : lp (fun _ : ℕ => W) 2,
      Memℓp (fun n : ℕ =>
        if n % 2 = 0 then a (v.1 n) + b (v.1 (n + 1))
        else c (v.1 (n - 1)) + d (v.1 n)) 2 ∧
      (∑' n : ℕ, ‖if n % 2 = 0 then a (v.1 n) + b (v.1 (n + 1))
        else c (v.1 (n - 1)) + d (v.1 n)‖ ^ 2) ≤ C ^ 2 * ‖v‖ ^ 2 := by
    intro v
    set f : ℕ → W := fun n =>
      if n % 2 = 0 then a (v.1 n) + b (v.1 (n + 1))
      else c (v.1 (n - 1)) + d (v.1 n)
    have hv_sum : Summable (fun n : ℕ => ‖v.1 n‖ ^ 2) := lp_summable_sq v
    have hve : Summable (fun k : ℕ => ‖v.1 (2 * k)‖ ^ 2) :=
      hv_sum.comp_injective (fun x y h => by omega)
    have hvo : Summable (fun k : ℕ => ‖v.1 (2 * k + 1)‖ ^ 2) :=
      hv_sum.comp_injective (fun x y h => by omega)
    have hbd_e : ∀ k : ℕ, ‖f (2 * k)‖ ^ 2 ≤
        (C ^ 2 / 2) * (‖v.1 (2 * k)‖ ^ 2 + ‖v.1 (2 * k + 1)‖ ^ 2) := by
      intro k
      have hf2k : f (2 * k) = a (v.1 (2 * k)) + b (v.1 (2 * k + 1)) := by
        simp [f]
      rw [hf2k]
      have h1 : ‖a (v.1 (2 * k)) + b (v.1 (2 * k + 1))‖ ≤
          ‖a‖ * ‖v.1 (2 * k)‖ + ‖b‖ * ‖v.1 (2 * k + 1)‖ :=
        (norm_add_le _ _).trans (add_le_add (a.le_opNorm _) (b.le_opNorm _))
      have h2 : ‖a‖ * ‖v.1 (2 * k)‖ + ‖b‖ * ‖v.1 (2 * k + 1)‖ ≤
          (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) * (‖v.1 (2 * k)‖ + ‖v.1 (2 * k + 1)‖) := by
        nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d,
          norm_nonneg (v.1 (2 * k)), norm_nonneg (v.1 (2 * k + 1))]
      have h3 : ‖a (v.1 (2 * k)) + b (v.1 (2 * k + 1))‖ ^ 2 ≤
          ((‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) * (‖v.1 (2 * k)‖ + ‖v.1 (2 * k + 1)‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      have h4 : (‖v.1 (2 * k)‖ + ‖v.1 (2 * k + 1)‖) ^ 2 ≤
          2 * (‖v.1 (2 * k)‖ ^ 2 + ‖v.1 (2 * k + 1)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖v.1 (2 * k)‖ - ‖v.1 (2 * k + 1)‖)]
      have hCeq : C ^ 2 / 2 = 2 * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := by
        dsimp only [C]; ring
      rw [hCeq]
      calc ‖a (v.1 (2 * k)) + b (v.1 (2 * k + 1))‖ ^ 2
          ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (‖v.1 (2 * k)‖ + ‖v.1 (2 * k + 1)‖) ^ 2 := by
            simpa [mul_pow] using h3
        _ ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (2 * (‖v.1 (2 * k)‖ ^ 2 + ‖v.1 (2 * k + 1)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = 2 * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (‖v.1 (2 * k)‖ ^ 2 + ‖v.1 (2 * k + 1)‖ ^ 2) := by
            ring
    have hbd_o : ∀ k : ℕ, ‖f (2 * k + 1)‖ ^ 2 ≤
        (C ^ 2 / 2) * (‖v.1 (2 * k)‖ ^ 2 + ‖v.1 (2 * k + 1)‖ ^ 2) := by
      intro k
      have hf2k : f (2 * k + 1) = c (v.1 (2 * k)) + d (v.1 (2 * k + 1)) := by
        have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        simp [f, hmod]
      rw [hf2k]
      have h1 : ‖c (v.1 (2 * k)) + d (v.1 (2 * k + 1))‖ ≤
          ‖c‖ * ‖v.1 (2 * k)‖ + ‖d‖ * ‖v.1 (2 * k + 1)‖ :=
        (norm_add_le _ _).trans (add_le_add (c.le_opNorm _) (d.le_opNorm _))
      have h2 : ‖c‖ * ‖v.1 (2 * k)‖ + ‖d‖ * ‖v.1 (2 * k + 1)‖ ≤
          (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) * (‖v.1 (2 * k)‖ + ‖v.1 (2 * k + 1)‖) := by
        nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d,
          norm_nonneg (v.1 (2 * k)), norm_nonneg (v.1 (2 * k + 1))]
      have h3 : ‖c (v.1 (2 * k)) + d (v.1 (2 * k + 1))‖ ^ 2 ≤
          ((‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) * (‖v.1 (2 * k)‖ + ‖v.1 (2 * k + 1)‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      have h4 : (‖v.1 (2 * k)‖ + ‖v.1 (2 * k + 1)‖) ^ 2 ≤
          2 * (‖v.1 (2 * k)‖ ^ 2 + ‖v.1 (2 * k + 1)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖v.1 (2 * k)‖ - ‖v.1 (2 * k + 1)‖)]
      have hCeq : C ^ 2 / 2 = 2 * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := by
        dsimp only [C]; ring
      rw [hCeq]
      calc ‖c (v.1 (2 * k)) + d (v.1 (2 * k + 1))‖ ^ 2
          ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (‖v.1 (2 * k)‖ + ‖v.1 (2 * k + 1)‖) ^ 2 := by
            simpa [mul_pow] using h3
        _ ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (2 * (‖v.1 (2 * k)‖ ^ 2 + ‖v.1 (2 * k + 1)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = 2 * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (‖v.1 (2 * k)‖ ^ 2 + ‖v.1 (2 * k + 1)‖ ^ 2) := by
            ring
    have hsum_e : Summable (fun k : ℕ => ‖f (2 * k)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbd_e ((hve.add hvo).mul_left _)
    have hsum_o : Summable (fun k : ℕ => ‖f (2 * k + 1)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbd_o ((hve.add hvo).mul_left _)
    have hsum_all : Summable (fun n : ℕ => ‖f n‖ ^ 2) :=
      summable_of_even_odd (fun _ => sq_nonneg _) hsum_e hsum_o
    refine ⟨(memℓp_two_iff f).mpr hsum_all, ?_⟩
    rw [← tsum_even_add_odd hsum_all, lp_norm_sq_eq, ← tsum_even_add_odd hv_sum]
    have hle_e := hsum_e.tsum_le_tsum hbd_e ((hve.add hvo).mul_left _)
    have hle_o := hsum_o.tsum_le_tsum hbd_o ((hve.add hvo).mul_left _)
    rw [tsum_mul_left, hve.tsum_add hvo] at hle_e hle_o
    linarith
  LinearMap.mkContinuous
    { toFun := fun v => ⟨_, (hmem v).1⟩
      map_add' := fun u v => by
        ext n
        change (if n % 2 = 0 then a (u.1 n + v.1 n) + b (u.1 (n + 1) + v.1 (n + 1))
          else c (u.1 (n - 1) + v.1 (n - 1)) + d (u.1 n + v.1 n)) =
          (if n % 2 = 0 then a (u.1 n) + b (u.1 (n + 1)) else c (u.1 (n - 1)) + d (u.1 n)) +
          (if n % 2 = 0 then a (v.1 n) + b (v.1 (n + 1)) else c (v.1 (n - 1)) + d (v.1 n))
        split_ifs <;> simp [map_add] <;> abel
      map_smul' := fun r v => by
        ext n
        change (if n % 2 = 0 then a (r • v.1 n) + b (r • v.1 (n + 1))
          else c (r • v.1 (n - 1)) + d (r • v.1 n)) =
          r • (if n % 2 = 0 then a (v.1 n) + b (v.1 (n + 1)) else c (v.1 (n - 1)) + d (v.1 n))
        split_ifs <;> simp [map_smul, smul_add] }
    C
    (fun v => by
      let y : lp (fun _ : ℕ => W) 2 := ⟨_, (hmem v).1⟩
      have hsq : ‖y‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
        rw [lp_norm_sq_eq y, mul_pow]
        exact (hmem v).2
      exact (sq_le_sq₀ (norm_nonneg y) (mul_nonneg hC_nn (norm_nonneg v))).mp hsq)

lemma block2Even_apply_even (a b c d : W →L[ℝ] W) (v : lp (fun _ : ℕ => W) 2) (k : ℕ) :
    (block2Even a b c d v).1 (2 * k) = a (v.1 (2 * k)) + b (v.1 (2 * k + 1)) := by
  simp [block2Even]

lemma block2Even_apply_odd (a b c d : W →L[ℝ] W) (v : lp (fun _ : ℕ => W) 2) (k : ℕ) :
    (block2Even a b c d v).1 (2 * k + 1) = c (v.1 (2 * k)) + d (v.1 (2 * k + 1)) := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp [block2Even, hmod]

lemma block2Even_norm_le (a b c d : W →L[ℝ] W) :
    ‖block2Even a b c d‖ ≤ 2 * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) := by
  unfold block2Even
  apply LinearMap.mkContinuous_norm_le
  positivity

lemma block2Even_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : W →L[ℝ] W) :
    block2Even a₁ b₁ c₁ d₁ - block2Even a₂ b₂ c₂ d₂ =
      block2Even (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext v n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [block2Even_apply_even, map_sub]; abel
  · simp [block2Even_apply_odd, map_sub]; abel

lemma block2Even_continuous :
    Continuous (fun p : (W →L[ℝ] W) × (W →L[ℝ] W) × (W →L[ℝ] W) × (W →L[ℝ] W) =>
      block2Even p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 9, by positivity, fun q hq => ?_⟩
  rw [dist_eq_norm, block2Even_sub]
  have hq1 : dist q.1 p.1 < ε / 9 := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hq)
  have hq23 : dist q.2 p.2 < ε / 9 := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hq)
  have hq2 : dist q.2.1 p.2.1 < ε / 9 := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hq23)
  have hq34 : dist q.2.2 p.2.2 < ε / 9 := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hq23)
  have hq3 : dist q.2.2.1 p.2.2.1 < ε / 9 := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hq34)
  have hq4 : dist q.2.2.2 p.2.2.2 < ε / 9 := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hq34)
  rw [dist_eq_norm] at hq1 hq2 hq3 hq4
  linarith [block2Even_norm_le (q.1 - p.1) (q.2.1 - p.2.1) (q.2.2.1 - p.2.2.1) (q.2.2.2 - p.2.2.2)]

lemma block2Even_one :
    block2Even (1 : W →L[ℝ] W) 0 0 1 = 1 := by
  ext v n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [block2Even_apply_even]
  · simp [block2Even_apply_odd]

lemma block2Even_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : W →L[ℝ] W) :
    block2Even a₁ b₁ c₁ d₁ * block2Even a₂ b₂ c₂ d₂ =
      block2Even (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
                 (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext v n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · change (block2Even a₁ b₁ c₁ d₁ (block2Even a₂ b₂ c₂ d₂ v)).1 (2 * k) = _
    rw [block2Even_apply_even, block2Even_apply_even, block2Even_apply_odd, block2Even_apply_even]
    simp only [map_add, ContinuousLinearMap.add_apply]
    change a₁ (a₂ (v.1 (2 * k))) + a₁ (b₂ (v.1 (2 * k + 1))) +
      (b₁ (c₂ (v.1 (2 * k))) + b₁ (d₂ (v.1 (2 * k + 1)))) =
      a₁ (a₂ (v.1 (2 * k))) + b₁ (c₂ (v.1 (2 * k))) +
      (a₁ (b₂ (v.1 (2 * k + 1))) + b₁ (d₂ (v.1 (2 * k + 1))))
    abel
  · change (block2Even a₁ b₁ c₁ d₁ (block2Even a₂ b₂ c₂ d₂ v)).1 (2 * k + 1) = _
    rw [block2Even_apply_odd, block2Even_apply_even, block2Even_apply_odd, block2Even_apply_odd]
    simp only [map_add, ContinuousLinearMap.add_apply]
    change c₁ (a₂ (v.1 (2 * k))) + c₁ (b₂ (v.1 (2 * k + 1))) +
      (d₁ (c₂ (v.1 (2 * k))) + d₁ (d₂ (v.1 (2 * k + 1)))) =
      c₁ (a₂ (v.1 (2 * k))) + d₁ (c₂ (v.1 (2 * k))) +
      (c₁ (b₂ (v.1 (2 * k + 1))) + d₁ (d₂ (v.1 (2 * k + 1))))
    abel

/-- Apply `u` on coordinate `0` and a 2×2 block `(a, b; c, d)` on every pair `(2k+1, 2k+2)`. -/
noncomputable def block2Odd (u a b c d : W →L[ℝ] W) :
    lp (fun _ : ℕ => W) 2 →L[ℝ] lp (fun _ : ℕ => W) 2 :=
  let C : ℝ := 2 * (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖)
  have hC_nn : 0 ≤ C := by positivity
  have hmem : ∀ v : lp (fun _ : ℕ => W) 2,
      Memℓp (fun n : ℕ =>
        match n with
        | 0 => u (v.1 0)
        | m + 1 =>
          if m % 2 = 0 then a (v.1 (m + 1)) + b (v.1 (m + 2))
          else c (v.1 m) + d (v.1 (m + 1))) 2 ∧
      (∑' n : ℕ, ‖match n with
        | 0 => u (v.1 0)
        | m + 1 =>
          if m % 2 = 0 then a (v.1 (m + 1)) + b (v.1 (m + 2))
          else c (v.1 m) + d (v.1 (m + 1))‖ ^ 2) ≤ C ^ 2 * ‖v‖ ^ 2 := by
    intro v
    set f : ℕ → W := fun n =>
      match n with
      | 0 => u (v.1 0)
      | m + 1 =>
        if m % 2 = 0 then a (v.1 (m + 1)) + b (v.1 (m + 2))
        else c (v.1 m) + d (v.1 (m + 1))
    have hv_sum : Summable (fun n : ℕ => ‖v.1 n‖ ^ 2) := lp_summable_sq v
    have hvo : Summable (fun k : ℕ => ‖v.1 (2 * k + 1)‖ ^ 2) :=
      hv_sum.comp_injective (fun x y h => by omega)
    have hve2 : Summable (fun k : ℕ => ‖v.1 (2 * k + 2)‖ ^ 2) :=
      hv_sum.comp_injective (fun x y h => by omega)
    have hbd_0 : ‖f 0‖ ^ 2 ≤ C ^ 2 * ‖v.1 0‖ ^ 2 := by
      have h1 : ‖u (v.1 0)‖ ≤ C * ‖v.1 0‖ := by
        calc ‖u (v.1 0)‖ ≤ ‖u‖ * ‖v.1 0‖ := u.le_opNorm _
          _ ≤ C * ‖v.1 0‖ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [norm_nonneg u, norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d]) (norm_nonneg _)
      simpa [f, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hbd_1 : ∀ k : ℕ, ‖f (2 * k + 1)‖ ^ 2 ≤
        (C ^ 2 / 2) * (‖v.1 (2 * k + 1)‖ ^ 2 + ‖v.1 (2 * k + 2)‖ ^ 2) := by
      intro k
      have hf1 : f (2 * k + 1) = a (v.1 (2 * k + 1)) + b (v.1 (2 * k + 2)) := by
        simp [f]
      rw [hf1]
      have h1 : ‖a (v.1 (2 * k + 1)) + b (v.1 (2 * k + 2))‖ ≤
          ‖a‖ * ‖v.1 (2 * k + 1)‖ + ‖b‖ * ‖v.1 (2 * k + 2)‖ :=
        (norm_add_le _ _).trans (add_le_add (a.le_opNorm _) (b.le_opNorm _))
      have h2 : ‖a‖ * ‖v.1 (2 * k + 1)‖ + ‖b‖ * ‖v.1 (2 * k + 2)‖ ≤
          (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) * (‖v.1 (2 * k + 1)‖ + ‖v.1 (2 * k + 2)‖) := by
        nlinarith [norm_nonneg u, norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d,
          norm_nonneg (v.1 (2 * k + 1)), norm_nonneg (v.1 (2 * k + 2))]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      have h4 : (‖v.1 (2 * k + 1)‖ + ‖v.1 (2 * k + 2)‖) ^ 2 ≤
          2 * (‖v.1 (2 * k + 1)‖ ^ 2 + ‖v.1 (2 * k + 2)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖v.1 (2 * k + 1)‖ - ‖v.1 (2 * k + 2)‖)]
      have hCeq : C ^ 2 / 2 = 2 * (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := by dsimp only [C]; ring
      rw [hCeq]
      calc ‖a (v.1 (2 * k + 1)) + b (v.1 (2 * k + 2))‖ ^ 2
          ≤ (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (‖v.1 (2 * k + 1)‖ + ‖v.1 (2 * k + 2)‖) ^ 2 := by
            simpa [mul_pow] using h3
        _ ≤ (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (2 * (‖v.1 (2 * k + 1)‖ ^ 2 + ‖v.1 (2 * k + 2)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = 2 * (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (‖v.1 (2 * k + 1)‖ ^ 2 + ‖v.1 (2 * k + 2)‖ ^ 2) := by ring
    have hbd_2 : ∀ k : ℕ, ‖f (2 * k + 2)‖ ^ 2 ≤
        (C ^ 2 / 2) * (‖v.1 (2 * k + 1)‖ ^ 2 + ‖v.1 (2 * k + 2)‖ ^ 2) := by
      intro k
      have hf2 : f (2 * k + 2) = c (v.1 (2 * k + 1)) + d (v.1 (2 * k + 2)) := by
        have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        simp [f, hmod]
      rw [hf2]
      have h1 : ‖c (v.1 (2 * k + 1)) + d (v.1 (2 * k + 2))‖ ≤
          ‖c‖ * ‖v.1 (2 * k + 1)‖ + ‖d‖ * ‖v.1 (2 * k + 2)‖ :=
        (norm_add_le _ _).trans (add_le_add (c.le_opNorm _) (d.le_opNorm _))
      have h2 : ‖c‖ * ‖v.1 (2 * k + 1)‖ + ‖d‖ * ‖v.1 (2 * k + 2)‖ ≤
          (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) * (‖v.1 (2 * k + 1)‖ + ‖v.1 (2 * k + 2)‖) := by
        nlinarith [norm_nonneg u, norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d,
          norm_nonneg (v.1 (2 * k + 1)), norm_nonneg (v.1 (2 * k + 2))]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      have h4 : (‖v.1 (2 * k + 1)‖ + ‖v.1 (2 * k + 2)‖) ^ 2 ≤
          2 * (‖v.1 (2 * k + 1)‖ ^ 2 + ‖v.1 (2 * k + 2)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖v.1 (2 * k + 1)‖ - ‖v.1 (2 * k + 2)‖)]
      have hCeq : C ^ 2 / 2 = 2 * (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := by dsimp only [C]; ring
      rw [hCeq]
      calc ‖c (v.1 (2 * k + 1)) + d (v.1 (2 * k + 2))‖ ^ 2
          ≤ (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (‖v.1 (2 * k + 1)‖ + ‖v.1 (2 * k + 2)‖) ^ 2 := by
            simpa [mul_pow] using h3
        _ ≤ (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (2 * (‖v.1 (2 * k + 1)‖ ^ 2 + ‖v.1 (2 * k + 2)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = 2 * (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 * (‖v.1 (2 * k + 1)‖ ^ 2 + ‖v.1 (2 * k + 2)‖ ^ 2) := by ring
    have hsum_1 : Summable (fun k : ℕ => ‖f (2 * k + 1)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbd_1 ((hvo.add hve2).mul_left _)
    have hsum_2 : Summable (fun k : ℕ => ‖f (2 * k + 2)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbd_2 ((hvo.add hve2).mul_left _)
    have hsum_tail : Summable (fun n : ℕ => ‖f (n + 1)‖ ^ 2) :=
      summable_of_even_odd (fun _ => sq_nonneg _) hsum_1 hsum_2
    have hsum_all : Summable (fun n : ℕ => ‖f n‖ ^ 2) :=
      (summable_nat_add_iff 1).mp hsum_tail
    refine ⟨(memℓp_two_iff f).mpr hsum_all, ?_⟩
    rw [← tsum_zero_add_odd_even hsum_all, lp_norm_sq_eq, ← tsum_zero_add_odd_even hv_sum]
    have hle_1 := hsum_1.tsum_le_tsum hbd_1 ((hvo.add hve2).mul_left _)
    have hle_2 := hsum_2.tsum_le_tsum hbd_2 ((hvo.add hve2).mul_left _)
    rw [tsum_mul_left, hvo.tsum_add hve2] at hle_1 hle_2
    linarith
  LinearMap.mkContinuous
    { toFun := fun v => ⟨_, (hmem v).1⟩
      map_add' := fun x y => by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply]
        cases n with
        | zero => simp [map_add]
        | succ m => dsimp only; split_ifs <;> simp [map_add] <;> abel
      map_smul' := fun r x => by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply]
        cases n with
        | zero => simp [map_smul]
        | succ m => dsimp only; split_ifs <;> simp [map_smul, smul_add] }
    C
    (fun v => by
      let y : lp (fun _ : ℕ => W) 2 := ⟨_, (hmem v).1⟩
      have hsq : ‖y‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
        rw [lp_norm_sq_eq y, mul_pow]
        exact (hmem v).2
      exact (sq_le_sq₀ (norm_nonneg y) (mul_nonneg hC_nn (norm_nonneg v))).mp hsq)

lemma block2Odd_apply_zero (u a b c d : W →L[ℝ] W) (v : lp (fun _ : ℕ => W) 2) :
    (block2Odd u a b c d v).1 0 = u (v.1 0) := rfl

lemma block2Odd_apply_odd (u a b c d : W →L[ℝ] W) (v : lp (fun _ : ℕ => W) 2) (k : ℕ) :
    (block2Odd u a b c d v).1 (2 * k + 1) = a (v.1 (2 * k + 1)) + b (v.1 (2 * k + 2)) := by
  simp [block2Odd]

lemma block2Odd_apply_even (u a b c d : W →L[ℝ] W) (v : lp (fun _ : ℕ => W) 2) (k : ℕ) :
    (block2Odd u a b c d v).1 (2 * k + 2) = c (v.1 (2 * k + 1)) + d (v.1 (2 * k + 2)) := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp [block2Odd, hmod]

lemma block2Odd_norm_le (u a b c d : W →L[ℝ] W) :
    ‖block2Odd u a b c d‖ ≤ 2 * (‖u‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) := by
  unfold block2Odd
  apply LinearMap.mkContinuous_norm_le
  positivity

lemma block2Odd_sub (u₁ a₁ b₁ c₁ d₁ u₂ a₂ b₂ c₂ d₂ : W →L[ℝ] W) :
    block2Odd u₁ a₁ b₁ c₁ d₁ - block2Odd u₂ a₂ b₂ c₂ d₂ =
      block2Odd (u₁ - u₂) (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext v n
  cases n with
  | zero => simp [block2Odd_apply_zero, map_sub]
  | succ m =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · simp [block2Odd_apply_odd, map_sub]; abel
    · change (block2Odd u₁ a₁ b₁ c₁ d₁ v).1 (2 * k + 2) -
        (block2Odd u₂ a₂ b₂ c₂ d₂ v).1 (2 * k + 2) =
        (block2Odd (u₁ - u₂) (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) v).1 (2 * k + 2)
      simp [block2Odd_apply_even, map_sub]; abel

lemma block2Odd_continuous :
    Continuous (fun p : (W →L[ℝ] W) × (W →L[ℝ] W) × (W →L[ℝ] W) × (W →L[ℝ] W) × (W →L[ℝ] W) =>
      block2Odd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 11, by positivity, fun q hq => ?_⟩
  rw [dist_eq_norm, block2Odd_sub]
  have hq1 : dist q.1 p.1 < ε / 11 := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hq)
  have hq2' : dist q.2 p.2 < ε / 11 := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hq)
  have hq2 : dist q.2.1 p.2.1 < ε / 11 := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hq2')
  have hq3' : dist q.2.2 p.2.2 < ε / 11 := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hq2')
  have hq3 : dist q.2.2.1 p.2.2.1 < ε / 11 := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hq3')
  have hq4' : dist q.2.2.2 p.2.2.2 < ε / 11 := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hq3')
  have hq4 : dist q.2.2.2.1 p.2.2.2.1 < ε / 11 := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hq4')
  have hq5 : dist q.2.2.2.2 p.2.2.2.2 < ε / 11 := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hq4')
  rw [dist_eq_norm] at hq1 hq2 hq3 hq4 hq5
  linarith [block2Odd_norm_le (q.1 - p.1) (q.2.1 - p.2.1) (q.2.2.1 - p.2.2.1) (q.2.2.2.1 - p.2.2.2.1) (q.2.2.2.2 - p.2.2.2.2)]

lemma block2Odd_one :
    block2Odd (1 : W →L[ℝ] W) 1 0 0 1 = 1 := by
  ext v n
  cases n with
  | zero => rfl
  | succ m =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · simp [block2Odd_apply_odd]
    · change (block2Odd (1 : W →L[ℝ] W) 1 0 0 1 v).1 (2 * k + 2) = v.1 (2 * k + 2)
      simp [block2Odd_apply_even]

lemma block2Odd_mul (u₁ a₁ b₁ c₁ d₁ u₂ a₂ b₂ c₂ d₂ : W →L[ℝ] W) :
    block2Odd u₁ a₁ b₁ c₁ d₁ * block2Odd u₂ a₂ b₂ c₂ d₂ =
      block2Odd (u₁ * u₂) (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
                (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext v n
  cases n with
  | zero => rfl
  | succ m =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · change (block2Odd u₁ a₁ b₁ c₁ d₁ (block2Odd u₂ a₂ b₂ c₂ d₂ v)).1 (2 * k + 1) = _
      rw [block2Odd_apply_odd, block2Odd_apply_odd, block2Odd_apply_even, block2Odd_apply_odd]
      simp only [map_add, ContinuousLinearMap.add_apply]
      change a₁ (a₂ (v.1 (2 * k + 1))) + a₁ (b₂ (v.1 (2 * k + 2))) +
        (b₁ (c₂ (v.1 (2 * k + 1))) + b₁ (d₂ (v.1 (2 * k + 2)))) =
        a₁ (a₂ (v.1 (2 * k + 1))) + b₁ (c₂ (v.1 (2 * k + 1))) +
        (a₁ (b₂ (v.1 (2 * k + 2))) + b₁ (d₂ (v.1 (2 * k + 2))))
      abel
    · change (block2Odd u₁ a₁ b₁ c₁ d₁ (block2Odd u₂ a₂ b₂ c₂ d₂ v)).1 (2 * k + 2) = _
      rw [block2Odd_apply_even, block2Odd_apply_odd, block2Odd_apply_even, block2Odd_apply_even]
      simp only [map_add, ContinuousLinearMap.add_apply]
      change c₁ (a₂ (v.1 (2 * k + 1))) + c₁ (b₂ (v.1 (2 * k + 2))) +
        (d₁ (c₂ (v.1 (2 * k + 1))) + d₁ (d₂ (v.1 (2 * k + 2)))) =
        c₁ (a₂ (v.1 (2 * k + 1))) + d₁ (c₂ (v.1 (2 * k + 1))) +
        (c₁ (b₂ (v.1 (2 * k + 2))) + d₁ (d₂ (v.1 (2 * k + 2))))
      abel

/-- Key regrouping identity of the Eilenberg swindle:
`diag(u, u⁻¹, u, u⁻¹, ...)` equals both `block2Odd u u⁻¹ 0 0 u` and `block2Even u 0 0 u⁻¹`. -/
lemma block2Odd_eq_block2Even_diag (u v : W →L[ℝ] W) :
    block2Odd u v 0 0 u = block2Even u 0 0 v := by
  ext x n
  cases n with
  | zero =>
    change (block2Odd u v 0 0 u x).1 0 = (block2Even u 0 0 v x).1 (2 * 0)
    rw [block2Odd_apply_zero, block2Even_apply_even]; simp
  | succ m =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [block2Odd_apply_odd, block2Even_apply_odd]; simp
    · change (block2Odd u v 0 0 u x).1 (2 * k + 2) = (block2Even u 0 0 v x).1 (2 * (k + 1))
      rw [block2Odd_apply_even, block2Even_apply_even, show 2 * k + 2 = 2 * (k + 1) by omega]; simp

/-- Explicit Eilenberg swindle nullhomotopy for `u ↦ block2Odd u 1 0 0 1` on `lp (fun _ : ℕ => W) 2`. -/
theorem eilenberg_swindle_lp [CompleteSpace W] {K : Type*} [TopologicalSpace K]
    (d : C(K, BoundedGL W)) :
    let F : C(K, BoundedGL (lp (fun _ : ℕ => W) 2)) :=
      ⟨fun x => ⟨block2Odd (d x).1 1 0 0 1, block2Odd (d x)⁻¹.1 1 0 0 1,
        by rw [block2Odd_mul]; simp [(d x).mul_inv, block2Odd_one],
        by rw [block2Odd_mul]; simp [(d x).inv_mul, block2Odd_one]⟩, by
        rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
        change Continuous (fun x : K => block2Odd (d x).1 1 0 0 1)
        have hd : Continuous (fun x : K => (d x).1) :=
          Units.isOpenEmbedding_val.continuous.comp d.continuous
        exact block2Odd_continuous.comp
          (hd.prodMk (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_const))))⟩
    F.Homotopic (ContinuousMap.const K 1) := by
  intro F
  let rotEven (θ : ℝ) : BoundedGL (lp (fun _ : ℕ => W) 2) :=
    ⟨block2Even (Real.cos θ • 1) ((-Real.sin θ) • 1) (Real.sin θ • 1) (Real.cos θ • 1),
     block2Even (Real.cos θ • 1) (Real.sin θ • 1) ((-Real.sin θ) • 1) (Real.cos θ • 1), by
      rw [block2Even_mul]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h1 : (Real.cos θ • (1 : W →L[ℝ] W)) * (Real.cos θ • 1) +
          ((-Real.sin θ) • 1) * ((-Real.sin θ) • 1) = 1 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul, neg_mul_neg, ← sq, ← sq, hcs, one_smul]
      have h2 : (Real.cos θ • (1 : W →L[ℝ] W)) * (Real.sin θ • 1) +
          ((-Real.sin θ) • 1) * (Real.cos θ • 1) = 0 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul,
          show Real.cos θ * Real.sin θ + -Real.sin θ * Real.cos θ = 0 by ring, zero_smul]
      have h3 : (Real.sin θ • (1 : W →L[ℝ] W)) * (Real.cos θ • 1) +
          (Real.cos θ • 1) * ((-Real.sin θ) • 1) = 0 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul,
          show Real.sin θ * Real.cos θ + Real.cos θ * -Real.sin θ = 0 by ring, zero_smul]
      have h4 : (Real.sin θ • (1 : W →L[ℝ] W)) * (Real.sin θ • 1) +
          (Real.cos θ • 1) * (Real.cos θ • 1) = 1 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul, ← sq, ← sq, add_comm, hcs, one_smul]
      rw [h1, h2, h3, h4, block2Even_one], by
      rw [block2Even_mul]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h1 : (Real.cos θ • (1 : W →L[ℝ] W)) * (Real.cos θ • 1) +
          (Real.sin θ • 1) * (Real.sin θ • 1) = 1 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul, ← sq, ← sq, hcs, one_smul]
      have h2 : (Real.cos θ • (1 : W →L[ℝ] W)) * ((-Real.sin θ) • 1) +
          (Real.sin θ • 1) * (Real.cos θ • 1) = 0 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul,
          show Real.cos θ * -Real.sin θ + Real.sin θ * Real.cos θ = 0 by ring, zero_smul]
      have h3 : ((-Real.sin θ) • (1 : W →L[ℝ] W)) * (Real.cos θ • 1) +
          (Real.cos θ • 1) * (Real.sin θ • 1) = 0 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul,
          show -Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ = 0 by ring, zero_smul]
      have h4 : ((-Real.sin θ) • (1 : W →L[ℝ] W)) * ((-Real.sin θ) • 1) +
          (Real.cos θ • 1) * (Real.cos θ • 1) = 1 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul, neg_mul_neg, ← sq, ← sq, add_comm, hcs, one_smul]
      rw [h1, h2, h3, h4, block2Even_one]⟩
  have hrotEven_cont : Continuous rotEven := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    change Continuous (fun θ : ℝ =>
      block2Even (Real.cos θ • (1 : W →L[ℝ] W)) ((-Real.sin θ) • 1) (Real.sin θ • 1) (Real.cos θ • 1))
    exact block2Even_continuous.comp
      ((Real.continuous_cos.smul continuous_const).prodMk
        ((Real.continuous_sin.neg.smul continuous_const).prodMk
          ((Real.continuous_sin.smul continuous_const).prodMk (Real.continuous_cos.smul continuous_const))))
  let rotOdd (θ : ℝ) : BoundedGL (lp (fun _ : ℕ => W) 2) :=
    ⟨block2Odd 1 (Real.cos θ • 1) ((-Real.sin θ) • 1) (Real.sin θ • 1) (Real.cos θ • 1),
     block2Odd 1 (Real.cos θ • 1) (Real.sin θ • 1) ((-Real.sin θ) • 1) (Real.cos θ • 1), by
      rw [block2Odd_mul]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h1 : (Real.cos θ • (1 : W →L[ℝ] W)) * (Real.cos θ • 1) +
          ((-Real.sin θ) • 1) * ((-Real.sin θ) • 1) = 1 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul, neg_mul_neg, ← sq, ← sq, hcs, one_smul]
      have h2 : (Real.cos θ • (1 : W →L[ℝ] W)) * (Real.sin θ • 1) +
          ((-Real.sin θ) • 1) * (Real.cos θ • 1) = 0 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul,
          show Real.cos θ * Real.sin θ + -Real.sin θ * Real.cos θ = 0 by ring, zero_smul]
      have h3 : (Real.sin θ • (1 : W →L[ℝ] W)) * (Real.cos θ • 1) +
          (Real.cos θ • 1) * ((-Real.sin θ) • 1) = 0 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul,
          show Real.sin θ * Real.cos θ + Real.cos θ * -Real.sin θ = 0 by ring, zero_smul]
      have h4 : (Real.sin θ • (1 : W →L[ℝ] W)) * (Real.sin θ • 1) +
          (Real.cos θ • 1) * (Real.cos θ • 1) = 1 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul, ← sq, ← sq, add_comm, hcs, one_smul]
      rw [mul_one, h1, h2, h3, h4, block2Odd_one], by
      rw [block2Odd_mul]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h1 : (Real.cos θ • (1 : W →L[ℝ] W)) * (Real.cos θ • 1) +
          (Real.sin θ • 1) * (Real.sin θ • 1) = 1 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul, ← sq, ← sq, hcs, one_smul]
      have h2 : (Real.cos θ • (1 : W →L[ℝ] W)) * ((-Real.sin θ) • 1) +
          (Real.sin θ • 1) * (Real.cos θ • 1) = 0 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul,
          show Real.cos θ * -Real.sin θ + Real.sin θ * Real.cos θ = 0 by ring, zero_smul]
      have h3 : ((-Real.sin θ) • (1 : W →L[ℝ] W)) * (Real.cos θ • 1) +
          (Real.cos θ • 1) * (Real.sin θ • 1) = 0 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul,
          show -Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ = 0 by ring, zero_smul]
      have h4 : ((-Real.sin θ) • (1 : W →L[ℝ] W)) * ((-Real.sin θ) • 1) +
          (Real.cos θ • 1) * (Real.cos θ • 1) = 1 := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul, neg_mul_neg, ← sq, ← sq, add_comm, hcs, one_smul]
      rw [mul_one, h1, h2, h3, h4, block2Odd_one]⟩
  have hrotOdd_cont : Continuous rotOdd := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    change Continuous (fun θ : ℝ =>
      block2Odd 1 (Real.cos θ • (1 : W →L[ℝ] W)) ((-Real.sin θ) • 1) (Real.sin θ • 1) (Real.cos θ • 1))
    exact block2Odd_continuous.comp
      (continuous_const.prodMk
        ((Real.continuous_cos.smul continuous_const).prodMk
          ((Real.continuous_sin.neg.smul continuous_const).prodMk
            ((Real.continuous_sin.smul continuous_const).prodMk (Real.continuous_cos.smul continuous_const)))))
  let oddDiag1 (u v : BoundedGL W) : BoundedGL (lp (fun _ : ℕ => W) 2) :=
    ⟨block2Odd u.1 v.1 0 0 1, block2Odd u⁻¹.1 v⁻¹.1 0 0 1,
      by rw [block2Odd_mul]; simp [u.mul_inv, v.mul_inv, block2Odd_one],
      by rw [block2Odd_mul]; simp [u.inv_mul, v.inv_mul, block2Odd_one]⟩
  let evenDiag1 (u : BoundedGL W) : BoundedGL (lp (fun _ : ℕ => W) 2) :=
    ⟨block2Even u.1 0 0 1, block2Even u⁻¹.1 0 0 1,
      by rw [block2Even_mul]; simp [u.mul_inv, block2Even_one],
      by rw [block2Even_mul]; simp [u.inv_mul, block2Even_one]⟩
  have hoddDiag1_cont : Continuous (fun p : BoundedGL W × BoundedGL W => oddDiag1 p.1 p.2) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    change Continuous (fun p : BoundedGL W × BoundedGL W => block2Odd p.1.1 p.2.1 0 0 1)
    exact block2Odd_continuous.comp
      ((Units.isOpenEmbedding_val.continuous.comp continuous_fst).prodMk
        ((Units.isOpenEmbedding_val.continuous.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_const.prodMk continuous_const))))
  have hevenDiag1_cont : Continuous evenDiag1 := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    change Continuous (fun u : BoundedGL W => block2Even u.1 0 0 1)
    exact block2Even_continuous.comp
      (Units.isOpenEmbedding_val.continuous.prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_const)))
  -- Midpoint map `M x = block2Even (d x) 0 0 (d x)⁻¹`
  let M : C(K, BoundedGL (lp (fun _ : ℕ => W) 2)) :=
    ⟨fun x => ⟨block2Even (d x).1 0 0 (d x)⁻¹.1, block2Even (d x)⁻¹.1 0 0 (d x).1,
      by rw [block2Even_mul]; simp [(d x).mul_inv, (d x).inv_mul, block2Even_one],
      by rw [block2Even_mul]; simp [(d x).mul_inv, (d x).inv_mul, block2Even_one]⟩, by
      rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
      change Continuous (fun x : K => block2Even (d x).1 0 0 (d x)⁻¹.1)
      have hd1 : Continuous (fun x : K => (d x).1) := Units.isOpenEmbedding_val.continuous.comp d.continuous
      have hd2 : Continuous (fun x : K => (d x)⁻¹.1) := Units.isOpenEmbedding_val.continuous.comp d.continuous.inv
      exact block2Even_continuous.comp (hd1.prodMk (continuous_const.prodMk (continuous_const.prodMk hd2)))⟩
  -- Homotopy 1: `F ≃ M` via `oddDiag1 (d x) (d x)⁻¹ * rotOdd (π/2 * t) * oddDiag1 1 (d x) * (rotOdd (π/2 * t))⁻¹`
  have h1 : F.Homotopic M := by
    refine ⟨{
      toFun := fun p =>
        oddDiag1 (d p.2) (d p.2)⁻¹ * rotOdd (Real.pi / 2 * (p.1 : ℝ)) *
          oddDiag1 1 (d p.2) * (rotOdd (Real.pi / 2 * (p.1 : ℝ)))⁻¹
      continuous_toFun := by
        have hθ : Continuous (fun p : I × K => Real.pi / 2 * (p.1 : ℝ)) :=
          continuous_const.mul (continuous_subtype_val.comp continuous_fst)
        have hA : Continuous (fun p : I × K => oddDiag1 (d p.2) (d p.2)⁻¹) :=
          hoddDiag1_cont.comp ((d.continuous.comp continuous_snd).prodMk (d.continuous.inv.comp continuous_snd))
        have hB : Continuous (fun p : I × K => oddDiag1 1 (d p.2)) :=
          hoddDiag1_cont.comp (continuous_const.prodMk (d.continuous.comp continuous_snd))
        have hR : Continuous (fun p : I × K => rotOdd (Real.pi / 2 * (p.1 : ℝ))) :=
          hrotOdd_cont.comp hθ
        exact ((hA.mul hR).mul hB).mul hR.inv
      map_zero_left := fun x => by
        apply Units.ext
        change (oddDiag1 (d x) (d x)⁻¹ * rotOdd (Real.pi / 2 * 0) *
          oddDiag1 1 (d x) * (rotOdd (Real.pi / 2 * 0))⁻¹).1 = block2Odd (d x).1 1 0 0 1
        have hR0 : rotOdd (Real.pi / 2 * 0) = 1 := by
          apply Units.ext; simp [rotOdd, block2Odd_one]
        rw [hR0, inv_one, mul_one, mul_one]
        change block2Odd (d x).1 (d x)⁻¹.1 0 0 1 * block2Odd 1 (d x).1 0 0 1 = block2Odd (d x).1 1 0 0 1
        rw [block2Odd_mul]; simp [(d x).inv_mul]
      map_one_left := fun x => by
        apply Units.ext
        change (oddDiag1 (d x) (d x)⁻¹ * rotOdd (Real.pi / 2 * 1) *
          oddDiag1 1 (d x) * (rotOdd (Real.pi / 2 * 1))⁻¹).1 = block2Even (d x).1 0 0 (d x)⁻¹.1
        have hcalc : (oddDiag1 (d x) (d x)⁻¹ * rotOdd (Real.pi / 2 * 1) *
            oddDiag1 1 (d x) * (rotOdd (Real.pi / 2 * 1))⁻¹).1 =
            block2Odd (d x).1 (d x)⁻¹.1 0 0 (d x).1 := by
          change block2Odd (d x).1 (d x)⁻¹.1 0 0 1 *
            block2Odd 1 (Real.cos (Real.pi / 2 * 1) • 1) ((-Real.sin (Real.pi / 2 * 1)) • 1)
              (Real.sin (Real.pi / 2 * 1) • 1) (Real.cos (Real.pi / 2 * 1) • 1) *
            block2Odd 1 (d x).1 0 0 1 *
            block2Odd 1 (Real.cos (Real.pi / 2 * 1) • 1) (Real.sin (Real.pi / 2 * 1) • 1)
              ((-Real.sin (Real.pi / 2 * 1)) • 1) (Real.cos (Real.pi / 2 * 1) • 1) = _
          rw [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp only [zero_smul, one_smul, neg_smul, block2Odd_mul]
          simp
        rw [hcalc]
        exact block2Odd_eq_block2Even_diag (d x).1 (d x)⁻¹.1 }⟩
  -- Homotopy 2: `M ≃ 1` via `evenDiag1 (d x) * rotEven (π/2 * (1 - t)) * evenDiag1 (d x)⁻¹ * (rotEven (π/2 * (1 - t)))⁻¹`
  have h2 : M.Homotopic (ContinuousMap.const K 1) := by
    refine ⟨{
      toFun := fun p =>
        evenDiag1 (d p.2) * rotEven (Real.pi / 2 * (1 - (p.1 : ℝ))) *
          evenDiag1 (d p.2)⁻¹ * (rotEven (Real.pi / 2 * (1 - (p.1 : ℝ))))⁻¹
      continuous_toFun := by
        have hθ : Continuous (fun p : I × K => Real.pi / 2 * (1 - (p.1 : ℝ))) :=
          continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        have hA : Continuous (fun p : I × K => evenDiag1 (d p.2)) :=
          hevenDiag1_cont.comp (d.continuous.comp continuous_snd)
        have hB : Continuous (fun p : I × K => evenDiag1 (d p.2)⁻¹) :=
          hevenDiag1_cont.comp (d.continuous.inv.comp continuous_snd)
        have hR : Continuous (fun p : I × K => rotEven (Real.pi / 2 * (1 - (p.1 : ℝ)))) :=
          hrotEven_cont.comp hθ
        exact ((hA.mul hR).mul hB).mul hR.inv
      map_zero_left := fun x => by
        apply Units.ext
        change (evenDiag1 (d x) * rotEven (Real.pi / 2 * (1 - 0)) *
          evenDiag1 (d x)⁻¹ * (rotEven (Real.pi / 2 * (1 - 0)))⁻¹).1 =
          block2Even (d x).1 0 0 (d x)⁻¹.1
        change block2Even (d x).1 0 0 1 *
          block2Even (Real.cos (Real.pi / 2 * (1 - 0)) • 1) ((-Real.sin (Real.pi / 2 * (1 - 0))) • 1)
            (Real.sin (Real.pi / 2 * (1 - 0)) • 1) (Real.cos (Real.pi / 2 * (1 - 0)) • 1) *
          block2Even (d x)⁻¹.1 0 0 1 *
          block2Even (Real.cos (Real.pi / 2 * (1 - 0)) • 1) (Real.sin (Real.pi / 2 * (1 - 0)) • 1)
            ((-Real.sin (Real.pi / 2 * (1 - 0))) • 1) (Real.cos (Real.pi / 2 * (1 - 0)) • 1) = _
        rw [sub_zero, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp only [zero_smul, one_smul, neg_smul, block2Even_mul]
        simp
      map_one_left := fun x => by
        apply Units.ext
        change (evenDiag1 (d x) * rotEven (Real.pi / 2 * (1 - 1)) *
          evenDiag1 (d x)⁻¹ * (rotEven (Real.pi / 2 * (1 - 1)))⁻¹).1 = 1
        have hR0 : rotEven (Real.pi / 2 * (1 - 1)) = 1 := by
          apply Units.ext; simp [rotEven, block2Even_one]
        rw [hR0, inv_one, mul_one, mul_one]
        change block2Even (d x).1 0 0 1 * block2Even (d x)⁻¹.1 0 0 1 = 1
        rw [block2Even_mul]; simp [(d x).mul_inv, block2Even_one] }⟩
  exact h1.trans h2

end BlockSwindle

/-- Isometric isomorphism `lp (fun _ : ℕ × ℕ => ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ => lp (fun _ : ℕ => ℝ) 2) 2`. -/
noncomputable def curryL2 :
    lp (fun _ : ℕ × ℕ => ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ => lp (fun _ : ℕ => ℝ) 2) 2 := by
  have hmem_row : ∀ (v : lp (fun _ : ℕ × ℕ => ℝ) 2) (n : ℕ), Memℓp (fun j : ℕ => v (n, j)) 2 := by
    intro v n
    rw [memℓp_two_iff]
    have hv : Summable (fun p : ℕ × ℕ => ‖v p‖ ^ 2) := (memℓp_two_iff (fun p => v p)).mp (lp.memℓp v)
    exact hv.comp_injective (fun j₁ j₂ h => (Prod.mk.inj h).2)
  have hmem_outer : ∀ v : lp (fun _ : ℕ × ℕ => ℝ) 2,
      Memℓp (fun n : ℕ => (⟨fun j => v (n, j), hmem_row v n⟩ : lp (fun _ : ℕ => ℝ) 2)) 2 ∧
      (∑' n : ℕ, ‖(⟨fun j => v (n, j), hmem_row v n⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ^ 2) = ‖v‖ ^ 2 := by
    intro v
    have hv_sum : Summable (fun p : ℕ × ℕ => ‖v p‖ ^ 2) :=
      (memℓp_two_iff (fun p => v p)).mp (lp.memℓp v)
    have hrow_sq : ∀ n : ℕ,
        ‖(⟨fun j => v (n, j), hmem_row v n⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ^ 2 =
          ∑' j : ℕ, ‖v (n, j)‖ ^ 2 := fun n => lp_norm_sq_eq' _
    have hprod_sum : Summable (fun n : ℕ => ∑' j : ℕ, ‖v (n, j)‖ ^ 2) :=
      ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖v p‖ ^ 2)
        (fun _ => sq_nonneg _)).mp hv_sum).2
    refine ⟨?_, ?_⟩
    · rw [memℓp_two_iff]
      simpa [hrow_sq] using hprod_sum
    · simp_rw [hrow_sq]
      rw [lp_norm_sq_eq' v, hv_sum.tsum_prod]
  have hmem_uncurry : ∀ w : lp (fun _ : ℕ => lp (fun _ : ℕ => ℝ) 2) 2,
      Memℓp (fun p : ℕ × ℕ => (w p.1) p.2) 2 := by
    intro w
    rw [memℓp_two_iff]
    have houter : Summable (fun n : ℕ => ‖w n‖ ^ 2) := (memℓp_two_iff (fun n => w n)).mp (lp.memℓp w)
    have hinner : ∀ n : ℕ, Summable (fun j : ℕ => ‖(w n) j‖ ^ 2) := fun n =>
      (memℓp_two_iff (fun j => (w n) j)).mp (lp.memℓp (w n))
    have houter' : Summable (fun n : ℕ => ∑' j : ℕ, ‖(w n) j‖ ^ 2) := by
      have heq : (fun n : ℕ => ∑' j : ℕ, ‖(w n) j‖ ^ 2) = fun n : ℕ => ‖w n‖ ^ 2 :=
        funext fun n => (lp_norm_sq_eq' (w n)).symm
      rw [heq]; exact houter
    exact (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖(w p.1) p.2‖ ^ 2)
      (fun _ => sq_nonneg _)).mpr ⟨hinner, houter'⟩
  exact
    { toFun := fun v => ⟨fun n => ⟨fun j => v (n, j), hmem_row v n⟩, (hmem_outer v).1⟩
      map_add' := fun u v => by ext n j; rfl
      map_smul' := fun c v => by ext n j; rfl
      invFun := fun w => ⟨fun p => (w p.1) p.2, hmem_uncurry w⟩
      left_inv := fun v => by ext ⟨n, j⟩; rfl
      right_inv := fun w => by ext n j; rfl
      norm_map' := fun v => by
        let y : lp (fun _ : ℕ => lp (fun _ : ℕ => ℝ) 2) 2 :=
          ⟨fun n => ⟨fun j => v (n, j), hmem_row v n⟩, (hmem_outer v).1⟩
        have hsq : ‖y‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [lp_norm_sq_eq' y]; exact (hmem_outer v).2
        have h1 : ‖y‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg y) (norm_nonneg v)).mp hsq.le
        have h2 : ‖v‖ ≤ ‖y‖ := (sq_le_sq₀ (norm_nonneg v) (norm_nonneg y)).mp hsq.ge
        exact le_antisymm h1 h2 }

/-- Step 5.1: If a continuous family `f : C(K, BoundedGL H)` fixes an infinite-dimensional
closed subspace `A` whose orthogonal complement `Aᗮ` is also infinite-dimensional, then `f` is
homotopic to the constant map `1`. -/
theorem nullhomotopic_of_fixes_infdim_subspace
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {K : Type*} [TopologicalSpace K] (f : C(K, BoundedGL H))
    (A : Submodule ℝ H) (hA_closed : IsClosed (A : Set H))
    (hA_inf : ¬ FiniteDimensional ℝ A) (hAp_inf : ¬ FiniteDimensional ℝ Aᗮ)
    (hfix : ∀ (x : K) (a : A), (f x).1 a.1 = a.1) :
    f.Homotopic (ContinuousMap.const K 1) := by
  have : CompleteSpace A := hA_closed.completeSpace_coe
  have : CompleteSpace Aᗮ := A.isClosed_orthogonal.completeSpace_coe
  set P_A : H →L[ℝ] H := A.starProjection
  set P_p : H →L[ℝ] H := Aᗮ.starProjection
  have hPA_add_Pp : P_A + P_p = 1 := by
    ext x; exact Submodule.starProjection_add_starProjection_orthogonal (K := A) x
  have hPA_idem : P_A * P_A = P_A := by
    ext x
    change A.starProjection (A.starProjection x) = A.starProjection x
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (A.orthogonalProjectionOnto x))
  have hPp_idem : P_p * P_p = P_p := by
    ext x
    change Aᗮ.starProjection (Aᗮ.starProjection x) = Aᗮ.starProjection x
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (Aᗮ.orthogonalProjectionOnto x))
  have hPp_PA : P_p * P_A = 0 := by
    ext x
    change (Aᗮ.orthogonalProjectionOnto (A.orthogonalProjectionOnto x).1).1 = 0
    have hmem : (A.orthogonalProjectionOnto x).1 ∈ Aᗮᗮ :=
      A.le_orthogonal_orthogonal (A.orthogonalProjectionOnto x).2
    rw [(Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Aᗮ)).mpr hmem]; rfl
  have hPA_Pp : P_A * P_p = 0 := by
    ext x
    change (A.orthogonalProjectionOnto (Aᗮ.orthogonalProjectionOnto x).1).1 = 0
    rw [(Submodule.orthogonalProjectionOnto_eq_zero_iff (K := A)).mpr (Aᗮ.orthogonalProjectionOnto x).2]; rfl
  have hf_PA : ∀ x : K, (f x).1 * P_A = P_A := fun x => by
    ext v; exact hfix x (A.orthogonalProjectionOnto v)
  have hfinv_PA : ∀ x : K, (f x)⁻¹.1 * P_A = P_A := fun x => by
    ext v
    have h1 := congrArg (fun g : H →L[ℝ] H => g (A.orthogonalProjectionOnto v).1) (f x).inv_mul
    change (f x)⁻¹.1 ((f x).1 (A.orthogonalProjectionOnto v).1) = (A.orthogonalProjectionOnto v).1 at h1
    rwa [hfix x (A.orthogonalProjectionOnto v)] at h1
  -- Block diagonal part `D x = P_A + P_p * (f x).1 * P_p` and off-diagonal `C x = P_A * (f x).1 * P_p`
  let D (x : K) : H →L[ℝ] H := P_A + P_p * (f x).1 * P_p
  let Dinv (x : K) : H →L[ℝ] H := P_A + P_p * (f x)⁻¹.1 * P_p
  let C (x : K) : H →L[ℝ] H := P_A * (f x).1 * P_p
  have hPp_f : ∀ x : K, P_p * (f x).1 = P_p * (f x).1 * P_p := fun x => by
    calc P_p * (f x).1 = P_p * (f x).1 * (P_A + P_p) := by rw [hPA_add_Pp, mul_one]
      _ = P_p * ((f x).1 * P_A) + P_p * (f x).1 * P_p := by noncomm_ring
      _ = P_p * P_A + P_p * (f x).1 * P_p := by rw [hf_PA]
      _ = P_p * (f x).1 * P_p := by rw [hPp_PA, zero_add]
  have hPp_finv : ∀ x : K, P_p * (f x)⁻¹.1 = P_p * (f x)⁻¹.1 * P_p := fun x => by
    calc P_p * (f x)⁻¹.1 = P_p * (f x)⁻¹.1 * (P_A + P_p) := by rw [hPA_add_Pp, mul_one]
      _ = P_p * ((f x)⁻¹.1 * P_A) + P_p * (f x)⁻¹.1 * P_p := by noncomm_ring
      _ = P_p * P_A + P_p * (f x)⁻¹.1 * P_p := by rw [hfinv_PA]
      _ = P_p * (f x)⁻¹.1 * P_p := by rw [hPp_PA, zero_add]
  have hD_mul_inv : ∀ x : K, D x * Dinv x = 1 := fun x => by
    dsimp only [D, Dinv]
    calc (P_A + P_p * (f x).1 * P_p) * (P_A + P_p * (f x)⁻¹.1 * P_p)
        = P_A * P_A + P_A * P_p * (f x)⁻¹.1 * P_p +
          P_p * (f x).1 * (P_p * P_A) +
          (P_p * (f x).1 * P_p) * (P_p * (f x)⁻¹.1 * P_p) := by noncomm_ring
      _ = P_A + (P_p * (f x).1) * (P_p * (f x)⁻¹.1) := by
          rw [hPA_idem, hPA_Pp, hPp_PA, ← hPp_f, ← hPp_finv]; simp
      _ = P_A + P_p * ((f x).1 * (f x)⁻¹.1) := by
          have : (P_p * (f x).1) * (P_p * (f x)⁻¹.1) = P_p * ((f x).1 * (f x)⁻¹.1) := by
            rw [← mul_assoc (P_p * (f x).1) P_p, ← hPp_f, mul_assoc]
          exact congrArg (P_A + ·) this
      _ = 1 := by rw [(f x).mul_inv, mul_one, hPA_add_Pp]
  have hDinv_mul : ∀ x : K, Dinv x * D x = 1 := fun x => by
    dsimp only [D, Dinv]
    calc (P_A + P_p * (f x)⁻¹.1 * P_p) * (P_A + P_p * (f x).1 * P_p)
        = P_A * P_A + P_A * P_p * (f x).1 * P_p +
          P_p * (f x)⁻¹.1 * (P_p * P_A) +
          (P_p * (f x)⁻¹.1 * P_p) * (P_p * (f x).1 * P_p) := by noncomm_ring
      _ = P_A + (P_p * (f x)⁻¹.1) * (P_p * (f x).1) := by
          rw [hPA_idem, hPA_Pp, hPp_PA, ← hPp_f, ← hPp_finv]; simp
      _ = P_A + P_p * ((f x)⁻¹.1 * (f x).1) := by
          have : (P_p * (f x)⁻¹.1) * (P_p * (f x).1) = P_p * ((f x)⁻¹.1 * (f x).1) := by
            rw [← mul_assoc (P_p * (f x)⁻¹.1) P_p, ← hPp_finv, mul_assoc]
          exact congrArg (P_A + ·) this
      _ = 1 := by rw [(f x).inv_mul, mul_one, hPA_add_Pp]
  have hf_eq_DC : ∀ x : K, (f x).1 = D x + C x := fun x => by
    dsimp only [D, C]
    calc (f x).1 = (P_A + P_p) * (f x).1 * (P_A + P_p) := by rw [hPA_add_Pp, one_mul, mul_one]
      _ = P_A * ((f x).1 * P_A) + P_p * ((f x).1 * P_A) +
          P_A * (f x).1 * P_p + P_p * (f x).1 * P_p := by noncomm_ring
      _ = P_A * P_A + P_p * P_A + P_A * (f x).1 * P_p + P_p * (f x).1 * P_p := by rw [hf_PA]
      _ = P_A + P_p * (f x).1 * P_p + P_A * (f x).1 * P_p := by rw [hPA_idem, hPp_PA]; abel
  have hCC : ∀ x : K, C x * C x = 0 := fun x => by
    dsimp only [C]
    calc P_A * (f x).1 * P_p * (P_A * (f x).1 * P_p)
        = P_A * (f x).1 * (P_p * P_A) * (f x).1 * P_p := by noncomm_ring
      _ = 0 := by rw [hPp_PA]; simp
  have hDC : ∀ x : K, D x * C x = C x := fun x => by
    dsimp only [D, C]
    calc (P_A + P_p * (f x).1 * P_p) * (P_A * (f x).1 * P_p)
        = (P_A * P_A) * (f x).1 * P_p + P_p * (f x).1 * (P_p * P_A) * (f x).1 * P_p := by noncomm_ring
      _ = P_A * (f x).1 * P_p := by rw [hPA_idem, hPp_PA]; simp
  have hDinvC : ∀ x : K, Dinv x * C x = C x := fun x => by
    dsimp only [Dinv, C]
    calc (P_A + P_p * (f x)⁻¹.1 * P_p) * (P_A * (f x).1 * P_p)
        = (P_A * P_A) * (f x).1 * P_p + P_p * (f x)⁻¹.1 * (P_p * P_A) * (f x).1 * P_p := by noncomm_ring
      _ = P_A * (f x).1 * P_p := by rw [hPA_idem, hPp_PA]; simp
  have hCDinvC : ∀ x : K, C x * Dinv x * C x = 0 := fun x => by
    rw [mul_assoc, hDinvC, hCC]
  let hD_unit : K → BoundedGL H := fun x => ⟨D x, Dinv x, hD_mul_inv x, hDinv_mul x⟩
  have hD_cont : Continuous hD_unit := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    have heq : ((Units.val : BoundedGL H → H →L[ℝ] H) ∘ hD_unit) =
        fun x : K => P_A + P_p * (f x).1 * P_p := rfl
    rw [heq]
    exact continuous_const.add ((continuous_const.mul (Units.isOpenEmbedding_val.continuous.comp f.continuous)).mul continuous_const)
  let Dmap : C(K, BoundedGL H) := ⟨hD_unit, hD_cont⟩
  -- Homotopy 1: `f ≃ Dmap` via `D x + (1 - t) • C x`
  have hf_hom_D : f.Homotopic Dmap := by
    refine ⟨{
      toFun := fun p =>
        ⟨D p.2 + (1 - (p.1 : ℝ)) • C p.2, Dinv p.2 - (1 - (p.1 : ℝ)) • (C p.2 * Dinv p.2), by
          set s : ℝ := 1 - (p.1 : ℝ)
          calc (D p.2 + s • C p.2) * (Dinv p.2 - s • (C p.2 * Dinv p.2))
              = D p.2 * Dinv p.2 - s • ((D p.2 * C p.2) * Dinv p.2) +
                s • (C p.2 * Dinv p.2) - (s * s) • ((C p.2 * C p.2) * Dinv p.2) := by
                simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
                  smul_smul, mul_assoc]
                abel
            _ = 1 := by rw [hD_mul_inv, hDC, hCC, zero_mul, smul_zero, sub_zero, sub_add_cancel], by
          set s : ℝ := 1 - (p.1 : ℝ)
          calc (Dinv p.2 - s • (C p.2 * Dinv p.2)) * (D p.2 + s • C p.2)
              = Dinv p.2 * D p.2 + s • (Dinv p.2 * C p.2) -
                s • (C p.2 * (Dinv p.2 * D p.2)) - (s * s) • ((C p.2 * Dinv p.2 * C p.2)) := by
                simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
                  smul_smul, mul_assoc]
                abel
            _ = 1 := by rw [hDinv_mul, hDinvC, hCDinvC, mul_one, smul_zero, sub_zero, add_sub_cancel_right]⟩
      continuous_toFun := by
        rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
        change Continuous (fun p : I × K => P_A + P_p * (f p.2).1 * P_p +
          (1 - (p.1 : ℝ)) • (P_A * (f p.2).1 * P_p))
        have hfval : Continuous (fun p : I × K => (f p.2).1) :=
          Units.isOpenEmbedding_val.continuous.comp (f.continuous.comp continuous_snd)
        have ht : Continuous (fun p : I × K => 1 - (p.1 : ℝ)) :=
          continuous_const.sub (continuous_subtype_val.comp continuous_fst)
        exact (continuous_const.add ((continuous_const.mul hfval).mul continuous_const)).add
          (ht.smul ((continuous_const.mul hfval).mul continuous_const))
      map_zero_left := fun x => by
        apply Units.ext
        change D x + (1 - (0 : ℝ)) • C x = (f x).1
        rw [sub_zero, one_smul, hf_eq_DC]
      map_one_left := fun x => by
        apply Units.ext
        change D x + (1 - (1 : ℝ)) • C x = D x
        simp }⟩
  -- Build isometric isomorphism `Ψ : H ≃ₗᵢ[ℝ] lp (fun _ : ℕ => lp (fun _ : ℕ => ℝ) 2) 2`
  -- mapping `Aᗮ` to coordinate `0` and `A` to coordinates `n + 1`
  obtain ⟨b₀⟩ := exists_nat_hilbertBasis (H := Aᗮ) hAp_inf
  obtain ⟨bA⟩ := exists_nat_hilbertBasis (H := A) hA_inf
  let eFun : ℕ × ℕ → H := fun p =>
    match p.1 with
    | 0 => (b₀ p.2).1
    | n + 1 => (bA (Nat.pair n p.2)).1
  have he_ortho : Orthonormal ℝ eFun := by
    rw [orthonormal_iff_ite]
    rintro ⟨n₁, j₁⟩ ⟨n₂, j₂⟩
    cases n₁ with
    | zero =>
      cases n₂ with
      | zero =>
        change ⟪(b₀ j₁).1, (b₀ j₂).1⟫ = if (0, j₁) = (0, j₂) then 1 else 0
        have h := orthonormal_iff_ite.mp b₀.orthonormal j₁ j₂
        simpa using h
      | succ m₂ =>
        change ⟪(b₀ j₁).1, (bA (Nat.pair m₂ j₂)).1⟫ = if (0, j₁) = (m₂ + 1, j₂) then 1 else 0
        have h0 : ⟪(b₀ j₁).1, (bA (Nat.pair m₂ j₂)).1⟫ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (bA (Nat.pair m₂ j₂)).2 (b₀ j₁).2
        simp [h0]
    | succ m₁ =>
      cases n₂ with
      | zero =>
        change ⟪(bA (Nat.pair m₁ j₁)).1, (b₀ j₂).1⟫ = if (m₁ + 1, j₁) = (0, j₂) then 1 else 0
        have h0 : ⟪(bA (Nat.pair m₁ j₁)).1, (b₀ j₂).1⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (bA (Nat.pair m₁ j₁)).2 (b₀ j₂).2
        simp [h0]
      | succ m₂ =>
        change ⟪(bA (Nat.pair m₁ j₁)).1, (bA (Nat.pair m₂ j₂)).1⟫ =
          if (m₁ + 1, j₁) = (m₂ + 1, j₂) then 1 else 0
        have h := orthonormal_iff_ite.mp bA.orthonormal (Nat.pair m₁ j₁) (Nat.pair m₂ j₂)
        have hinj : Nat.pair m₁ j₁ = Nat.pair m₂ j₂ ↔ (m₁ + 1, j₁) = (m₂ + 1, j₂) := by
          constructor
          · intro hp
            have h1 := congrArg Nat.unpair hp
            simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
            simp [h1.1, h1.2]
          · intro hp; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at hp
            rw [hp.1, hp.2]
        simpa [hinj] using h
  have he_span : ⊤ ≤ (Submodule.span ℝ (Set.range eFun)).topologicalClosure := by
    intro x _
    have hdec := (Submodule.starProjection_add_starProjection_orthogonal (K := A) x).symm
    rw [hdec]
    refine Submodule.add_mem _ ?_ ?_
    · -- `A.starProjection x ∈ (span (range eFun)).topologicalClosure`
      have hA_in : A.orthogonalProjectionOnto x ∈
          (Submodule.span ℝ (Set.range bA)).topologicalClosure := by
        rw [bA.dense_span]; trivial
      have hsub : A.subtypeL '' (Submodule.span ℝ (Set.range bA) : Set A) ⊆
          (Submodule.span ℝ (Set.range eFun) : Set H) := by
        rintro _ ⟨y, hy, rfl⟩
        have hy' : A.subtype y ∈ Submodule.map A.subtype (Submodule.span ℝ (Set.range bA)) :=
          ⟨y, hy, rfl⟩
        have hle : Submodule.map A.subtype (Submodule.span ℝ (Set.range bA)) ≤
            Submodule.span ℝ (Set.range eFun) := by
          rw [Submodule.map_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
          refine ⟨(k.unpair.1 + 1, k.unpair.2), ?_⟩
          simp [eFun, Nat.pair_unpair]
        exact hle hy'
      have hmem1 : (A.orthogonalProjectionOnto x).1 ∈
          closure (A.subtypeL '' (Submodule.span ℝ (Set.range bA) : Set A)) :=
        image_closure_subset_closure_image A.subtypeL.continuous ⟨A.orthogonalProjectionOnto x, hA_in, rfl⟩
      exact closure_mono hsub hmem1
    · -- `Aᗮ.starProjection x ∈ (span (range eFun)).topologicalClosure`
      have hAp_in : Aᗮ.orthogonalProjectionOnto x ∈
          (Submodule.span ℝ (Set.range b₀)).topologicalClosure := by
        rw [b₀.dense_span]; trivial
      have hsub : Aᗮ.subtypeL '' (Submodule.span ℝ (Set.range b₀) : Set Aᗮ) ⊆
          (Submodule.span ℝ (Set.range eFun) : Set H) := by
        rintro _ ⟨y, hy, rfl⟩
        have hy' : Aᗮ.subtype y ∈ Submodule.map Aᗮ.subtype (Submodule.span ℝ (Set.range b₀)) :=
          ⟨y, hy, rfl⟩
        have hle : Submodule.map Aᗮ.subtype (Submodule.span ℝ (Set.range b₀)) ≤
            Submodule.span ℝ (Set.range eFun) := by
          rw [Submodule.map_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨(0, j), rfl⟩
        exact hle hy'
      have hmem1 : (Aᗮ.orthogonalProjectionOnto x).1 ∈
          closure (Aᗮ.subtypeL '' (Submodule.span ℝ (Set.range b₀) : Set Aᗮ)) :=
        image_closure_subset_closure_image Aᗮ.subtypeL.continuous ⟨Aᗮ.orthogonalProjectionOnto x, hAp_in, rfl⟩
      exact closure_mono hsub hmem1
  let e : HilbertBasis (ℕ × ℕ) ℝ H := HilbertBasis.mk he_ortho he_span
  let W := lp (fun _ : ℕ => ℝ) 2
  let Ψ : H ≃ₗᵢ[ℝ] lp (fun _ : ℕ => W) 2 := e.repr.trans curryL2
  -- Conjugation homeomorphism `BoundedGL (lp (fun _ : ℕ => W) 2) → BoundedGL H`
  let conjGL : BoundedGL (lp (fun _ : ℕ => W) 2) → BoundedGL H := fun u =>
    ⟨Ψ.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (u.1.comp Ψ.toContinuousLinearEquiv.toContinuousLinearMap),
     Ψ.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (u⁻¹.1.comp Ψ.toContinuousLinearEquiv.toContinuousLinearMap), by
      ext x
      have hu : u.1 (u⁻¹.1 (Ψ x)) = Ψ x := congrArg (fun g : _ →L[ℝ] _ => g (Ψ x)) u.mul_inv
      change Ψ.symm (u.1 (Ψ (Ψ.symm (u⁻¹.1 (Ψ x))))) = x
      simp [hu], by
      ext x
      have hu : u⁻¹.1 (u.1 (Ψ x)) = Ψ x := congrArg (fun g : _ →L[ℝ] _ => g (Ψ x)) u.inv_mul
      change Ψ.symm (u⁻¹.1 (Ψ (Ψ.symm (u.1 (Ψ x))))) = x
      simp [hu]⟩
  have hconjGL_cont : Continuous conjGL := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    change Continuous (fun u : BoundedGL (lp (fun _ : ℕ => W) 2) =>
      Ψ.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (u.1.comp Ψ.toContinuousLinearEquiv.toContinuousLinearMap))
    have h1 := (ContinuousLinearMap.compL ℝ H (lp (fun _ : ℕ => W) 2) (lp (fun _ : ℕ => W) 2)).flip
      Ψ.toContinuousLinearEquiv.toContinuousLinearMap |>.continuous.comp Units.isOpenEmbedding_val.continuous
    exact (ContinuousLinearMap.compL ℝ H (lp (fun _ : ℕ => W) 2) H
      Ψ.symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp h1
  let conjGLC : C(BoundedGL (lp (fun _ : ℕ => W) 2), BoundedGL H) := ⟨conjGL, hconjGL_cont⟩
  -- Operator `d(x) ∈ BoundedGL W` representing `D x` on `Aᗮ` via `b₀.repr`
  let dOp (x : K) : W →L[ℝ] W :=
    b₀.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((Aᗮ.orthogonalProjectionOnto.comp ((f x).1.comp Aᗮ.subtypeL)).comp
        b₀.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let dInvOp (x : K) : W →L[ℝ] W :=
    b₀.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((Aᗮ.orthogonalProjectionOnto.comp ((f x)⁻¹.1.comp Aᗮ.subtypeL)).comp
        b₀.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let d : C(K, BoundedGL W) :=
    ⟨fun x => ⟨dOp x, dInvOp x, by
      ext1 v
      apply b₀.repr.symm.injective
      apply Subtype.ext
      change (b₀.repr.symm (dOp x (dInvOp x v))).1 = (b₀.repr.symm v).1
      have h1 : (P_p * (f x).1 * P_p) ((P_p * (f x)⁻¹.1 * P_p) (b₀.repr.symm v).1) =
          (b₀.repr.symm v).1 := by
        have hD1 := congrArg (fun g : H →L[ℝ] H => g (b₀.repr.symm v).1) (hD_mul_inv x)
        have hPA0 : P_A (b₀.repr.symm v).1 = 0 := by
          change (A.orthogonalProjectionOnto (b₀.repr.symm v).1).1 = 0
          rw [(Submodule.orthogonalProjectionOnto_eq_zero_iff (K := A)).mpr (b₀.repr.symm v).2]; rfl
        have hPA1 : P_A (P_p ((f x)⁻¹.1 (P_p (b₀.repr.symm v).1))) = 0 :=
          congrArg (fun g : H →L[ℝ] H => g ((f x)⁻¹.1 (P_p (b₀.repr.symm v).1))) hPA_Pp
        change (P_A + P_p * (f x).1 * P_p) ((P_A + P_p * (f x)⁻¹.1 * P_p) (b₀.repr.symm v).1) =
          (b₀.repr.symm v).1 at hD1
        simpa [hPA0, hPA1] using hD1
      have hPp0 : P_p (b₀.repr.symm v).1 = (b₀.repr.symm v).1 := by
        change (Aᗮ.orthogonalProjectionOnto (b₀.repr.symm v).1).1 = (b₀.repr.symm v).1
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      have hPp_id : ∀ y : H, (Aᗮ.orthogonalProjectionOnto y).1 = P_p y := fun _ => rfl
      have hPp_idem_v : ∀ y : H, P_p (P_p y) = P_p y := fun y =>
        congrArg (fun g : H →L[ℝ] H => g y) hPp_idem
      simpa [dOp, dInvOp, hPp_id, hPp0, hPp_idem_v] using h1, by
      ext1 v
      apply b₀.repr.symm.injective
      apply Subtype.ext
      change (b₀.repr.symm (dInvOp x (dOp x v))).1 = (b₀.repr.symm v).1
      have h1 : (P_p * (f x)⁻¹.1 * P_p) ((P_p * (f x).1 * P_p) (b₀.repr.symm v).1) =
          (b₀.repr.symm v).1 := by
        have hD1 := congrArg (fun g : H →L[ℝ] H => g (b₀.repr.symm v).1) (hDinv_mul x)
        have hPA0 : P_A (b₀.repr.symm v).1 = 0 := by
          change (A.orthogonalProjectionOnto (b₀.repr.symm v).1).1 = 0
          rw [(Submodule.orthogonalProjectionOnto_eq_zero_iff (K := A)).mpr (b₀.repr.symm v).2]; rfl
        have hPA1 : P_A (P_p ((f x).1 (P_p (b₀.repr.symm v).1))) = 0 :=
          congrArg (fun g : H →L[ℝ] H => g ((f x).1 (P_p (b₀.repr.symm v).1))) hPA_Pp
        change (P_A + P_p * (f x)⁻¹.1 * P_p) ((P_A + P_p * (f x).1 * P_p) (b₀.repr.symm v).1) =
          (b₀.repr.symm v).1 at hD1
        simpa [hPA0, hPA1] using hD1
      have hPp0 : P_p (b₀.repr.symm v).1 = (b₀.repr.symm v).1 := by
        change (Aᗮ.orthogonalProjectionOnto (b₀.repr.symm v).1).1 = (b₀.repr.symm v).1
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      have hPp_id : ∀ y : H, (Aᗮ.orthogonalProjectionOnto y).1 = P_p y := fun _ => rfl
      have hPp_idem_v : ∀ y : H, P_p (P_p y) = P_p y := fun y =>
        congrArg (fun g : H →L[ℝ] H => g y) hPp_idem
      simpa [dOp, dInvOp, hPp_id, hPp0, hPp_idem_v] using h1⟩, by
      rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
      change Continuous (fun x : K => dOp x)
      unfold dOp
      have hf1 : Continuous (fun x : K => (f x).1) := Units.isOpenEmbedding_val.continuous.comp f.continuous
      have hf2 := ((ContinuousLinearMap.compL ℝ Aᗮ H H).flip Aᗮ.subtypeL).continuous.comp hf1
      have hf3 := (ContinuousLinearMap.compL ℝ Aᗮ H Aᗮ Aᗮ.orthogonalProjectionOnto).continuous.comp hf2
      have hf4 := ((ContinuousLinearMap.compL ℝ W Aᗮ Aᗮ).flip
        b₀.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp hf3
      exact (ContinuousLinearMap.compL ℝ W Aᗮ W
        b₀.repr.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp hf4⟩
  -- Check `Dmap = conjGLC ∘ F` where `F x = block2Odd (d x) 1 0 0 1`
  let F : C(K, BoundedGL (lp (fun _ : ℕ => W) 2)) :=
    ⟨fun x => ⟨block2Odd (d x).1 1 0 0 1, block2Odd (d x)⁻¹.1 1 0 0 1,
      by rw [block2Odd_mul]; simp [(d x).mul_inv, block2Odd_one],
      by rw [block2Odd_mul]; simp [(d x).inv_mul, block2Odd_one]⟩, by
      rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
      change Continuous (fun x : K => block2Odd (d x).1 1 0 0 1)
      have hd : Continuous (fun x : K => (d x).1) :=
        Units.isOpenEmbedding_val.continuous.comp d.continuous
      exact block2Odd_continuous.comp
        (hd.prodMk (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk continuous_const))))⟩
  have hD_eq : Dmap = conjGLC.comp F := by
    ext1 x
    apply Units.ext
    ext1 v
    apply Ψ.injective
    ext n j
    have hconj_apply : (conjGLC (F x)).1 v = Ψ.symm ((F x).1 (Ψ v)) := rfl
    change ((Ψ (D x v)).1 n).1 j = ((Ψ ((conjGLC (F x)).1 v)).1 n).1 j
    rw [hconj_apply, Ψ.apply_symm_apply]
    have hΨ_coord : ∀ (y : H) (a b : ℕ), ((Ψ y).1 a).1 b = ⟪e (a, b), y⟫ := fun y a b => by
      change (e.repr y).1 (a, b) = ⟪e (a, b), y⟫
      exact e.repr_apply_apply y (a, b)
    have hPA_mem : ∀ y : H, P_A y ∈ A := fun y => (A.orthogonalProjectionOnto y).2
    have hPp_mem : ∀ y : H, P_p y ∈ Aᗮ := fun y => (Aᗮ.orthogonalProjectionOnto y).2
    have hD_e_zero : ∀ j : ℕ, ⟪e (0, j), D x v⟫ = ⟪b₀ j, Aᗮ.orthogonalProjectionOnto ((f x).1 (Aᗮ.orthogonalProjectionOnto v).1)⟫ := fun j => by
      have he0 : e (0, j) = (b₀ j).1 := congrFun (HilbertBasis.coe_mk he_ortho he_span) (0, j)
      rw [he0]
      change ⟪(b₀ j).1, P_A v + P_p ((f x).1 (P_p v))⟫ = _
      rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal (hPA_mem v) (b₀ j).2, zero_add]
      rfl
    have hD_e_succ : ∀ n j : ℕ, ⟪e (n + 1, j), D x v⟫ = ⟪e (n + 1, j), v⟫ := fun n j => by
      have hes : e (n + 1, j) = (bA (Nat.pair n j)).1 := congrFun (HilbertBasis.coe_mk he_ortho he_span) (n + 1, j)
      rw [hes]
      change ⟪(bA (Nat.pair n j)).1, P_A v + P_p ((f x).1 (P_p v))⟫ = _
      rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal (bA (Nat.pair n j)).2
        (hPp_mem _), add_zero]
      have hdec : v = P_A v + P_p v := (Submodule.starProjection_add_starProjection_orthogonal (K := A) v).symm
      conv_rhs => rw [hdec]
      rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal (bA (Nat.pair n j)).2
        (hPp_mem v), add_zero]
    cases n with
    | zero =>
      rw [hΨ_coord, hD_e_zero]
      change _ = (block2Odd (d x).1 1 0 0 1 (Ψ v) |>.1 0).1 j
      rw [block2Odd_apply_zero]
      have hrow0 : (Ψ v).1 0 = b₀.repr (Aᗮ.orthogonalProjectionOnto v) := by
        ext k
        rw [hΨ_coord, b₀.repr_apply_apply]
        have he0 : e (0, k) = (b₀ k).1 := congrFun (HilbertBasis.coe_mk he_ortho he_span) (0, k)
        rw [he0]
        have hdec : v = P_A v + P_p v := (Submodule.starProjection_add_starProjection_orthogonal (K := A) v).symm
        conv_lhs => rw [hdec]
        rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal (hPA_mem v) (b₀ k).2, zero_add]
        rfl
      rw [hrow0]
      change ⟪b₀ j, Aᗮ.orthogonalProjectionOnto ((f x).1 (Aᗮ.orthogonalProjectionOnto v).1)⟫ =
        (b₀.repr (Aᗮ.orthogonalProjectionOnto ((f x).1 (b₀.repr.symm (b₀.repr (Aᗮ.orthogonalProjectionOnto v))).1))).1 j
      rw [b₀.repr.symm_apply_apply, b₀.repr_apply_apply]
    | succ m =>
      rw [hΨ_coord, hD_e_succ]
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · change ⟪e (2 * k + 1, j), v⟫ = (block2Odd (d x).1 1 0 0 1 (Ψ v) |>.1 (2 * k + 1)).1 j
        rw [block2Odd_apply_odd]
        simp [hΨ_coord]
      · change ⟪e (2 * k + 2, j), v⟫ = (block2Odd (d x).1 1 0 0 1 (Ψ v) |>.1 (2 * k + 2)).1 j
        rw [block2Odd_apply_even]
        simp [hΨ_coord]
  have hF_null : F.Homotopic (ContinuousMap.const K 1) := eilenberg_swindle_lp d
  have hconj1 : conjGLC.comp (ContinuousMap.const K 1) = ContinuousMap.const K 1 := by
    ext1 x; apply Units.ext; ext1 v
    change Ψ.symm (Ψ v) = v
    simp
  exact hf_hom_D.trans (by
    rw [hD_eq, ← hconj1]
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl conjGLC) hF_null)

/-! ### Step 5.2: Compact Kuiper (`C(K, GL(H))` is nullhomotopic for compact metric `K`) -/

/-- Nearby-operator norm estimate: if `‖x - y‖ < (1/3) * ‖y⁻¹‖⁻¹`, then `‖x⁻¹ * (y - x)‖ ≤ 1/2`. -/
private lemma norm_inv_mul_sub_le_half {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Nontrivial H] (x y : BoundedGL H)
    (hxy : ‖x.1 - y.1‖ < (1 / 3 : ℝ) * ‖y⁻¹.1‖⁻¹) :
    ‖x⁻¹.1 * (y.1 - x.1)‖ ≤ (1 / 2 : ℝ) := by
  have hy_pos : 0 < ‖y⁻¹.1‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : (1 : H →L[ℝ] H) = 0 := by
      calc (1 : H →L[ℝ] H) = y⁻¹.1 * y.1 := y.inv_mul.symm
        _ = 0 * y.1 := by rw [h0]
        _ = 0 := zero_mul _
    exact one_ne_zero h1
  let u : BoundedGL H := y⁻¹ * x
  have hu_sub : ‖u.1 - 1‖ < (1 / 3 : ℝ) := by
    have heq : u.1 - 1 = y⁻¹.1 * (x.1 - y.1) := by
      change y⁻¹.1 * x.1 - 1 = y⁻¹.1 * (x.1 - y.1)
      rw [mul_sub, y.inv_mul]
    rw [heq]
    calc ‖y⁻¹.1 * (x.1 - y.1)‖ ≤ ‖y⁻¹.1‖ * ‖x.1 - y.1‖ := norm_mul_le _ _
      _ < ‖y⁻¹.1‖ * ((1 / 3 : ℝ) * ‖y⁻¹.1‖⁻¹) := mul_lt_mul_of_pos_left hxy hy_pos
      _ = 1 / 3 := by field_simp [hy_pos.ne']
  have hu_inv_le : ‖u⁻¹.1‖ ≤ (3 / 2 : ℝ) := by
    have heq : u⁻¹.1 = 1 - u⁻¹.1 * (u.1 - 1) := by
      rw [mul_sub, mul_one, u.inv_mul, sub_sub_cancel]
    have h1 : ‖(1 : H →L[ℝ] H)‖ = 1 := ContinuousLinearMap.norm_id
    have hle : ‖u⁻¹.1‖ ≤ 1 + ‖u⁻¹.1‖ * (1 / 3 : ℝ) := by
      calc ‖u⁻¹.1‖ = ‖1 - u⁻¹.1 * (u.1 - 1)‖ := congrArg norm heq
        _ ≤ ‖(1 : H →L[ℝ] H)‖ + ‖u⁻¹.1 * (u.1 - 1)‖ := norm_sub_le _ _
        _ ≤ 1 + ‖u⁻¹.1‖ * ‖u.1 - 1‖ := by rw [h1]; gcongr; exact norm_mul_le _ _
        _ ≤ 1 + ‖u⁻¹.1‖ * (1 / 3 : ℝ) := by gcongr
    linarith
  have hx_inv_eq : x⁻¹ = u⁻¹ * y⁻¹ := by simp [u, mul_assoc]
  have hx_inv_le : ‖x⁻¹.1‖ ≤ (3 / 2 : ℝ) * ‖y⁻¹.1‖ := by
    rw [hx_inv_eq]
    calc ‖u⁻¹.1 * y⁻¹.1‖ ≤ ‖u⁻¹.1‖ * ‖y⁻¹.1‖ := norm_mul_le _ _
      _ ≤ (3 / 2 : ℝ) * ‖y⁻¹.1‖ := mul_le_mul_of_nonneg_right hu_inv_le (norm_nonneg _)
  have hsub_eq : ‖y.1 - x.1‖ = ‖x.1 - y.1‖ := norm_sub_rev _ _
  calc ‖x⁻¹.1 * (y.1 - x.1)‖ ≤ ‖x⁻¹.1‖ * ‖y.1 - x.1‖ := norm_mul_le _ _
    _ = ‖x⁻¹.1‖ * ‖x.1 - y.1‖ := by rw [hsub_eq]
    _ ≤ ((3 / 2 : ℝ) * ‖y⁻¹.1‖) * ((1 / 3 : ℝ) * ‖y⁻¹.1‖⁻¹) := by
      exact mul_le_mul hx_inv_le hxy.le (norm_nonneg _) (by positivity)
    _ = 1 / 2 := by field_simp [hy_pos.ne']

/-- If `‖x⁻¹ * (T - x)‖ < 1`, then `T` is a unit in `H →L[ℝ] H`. -/
private lemma isUnit_of_norm_inv_mul_sub_lt_one {H : Type u} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (x : BoundedGL H) (T : H →L[ℝ] H)
    (h : ‖x⁻¹.1 * (T - x.1)‖ < 1) : IsUnit T := by
  have hu : IsUnit (1 - (-(x⁻¹.1 * (T - x.1)))) := by
    have hnorm : ‖-(x⁻¹.1 * (T - x.1))‖ < 1 := by simpa using h
    exact (Units.oneSub (-(x⁻¹.1 * (T - x.1))) hnorm).isUnit
  have hmul : T = x.1 * (1 - (-(x⁻¹.1 * (T - x.1)))) := by
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, x.mul_inv, one_mul, add_sub_cancel]
  rw [hmul]
  exact x.isUnit.mul hu

/-- Algebraic `2 × 2` rotation operator on `range S' ⊕ B_sub`, used in `compact_kuiper`. -/
private noncomputable def kuipRotOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A_sub B_sub : Submodule ℝ H) [CompleteSpace A_sub] [CompleteSpace B_sub]
    (J : A_sub ≃ₗᵢ[ℝ] B_sub)
    (S' : A_sub →L[ℝ] H) (T' : H →L[ℝ] A_sub) (θ : ℝ) : H →L[ℝ] H :=
  let P' : H →L[ℝ] H := S'.comp T'
  let P_B : H →L[ℝ] H := B_sub.starProjection
  let L' : H →L[ℝ] H := (B_sub.subtypeL.comp J.toContinuousLinearEquiv.toContinuousLinearMap).comp T'
  let M' : H →L[ℝ] H := S'.comp (J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    B_sub.orthogonalProjectionOnto)
  (1 - P' - P_B) + Real.cos θ • (P' + P_B) + Real.sin θ • (L' - M')

private lemma kuipRotOp_mul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A_sub B_sub : Submodule ℝ H) [CompleteSpace A_sub] [CompleteSpace B_sub]
    (J : A_sub ≃ₗᵢ[ℝ] B_sub)
    (S' : A_sub →L[ℝ] H) (T' : H →L[ℝ] A_sub)
    (hTS' : T'.comp S' = ContinuousLinearMap.id ℝ A_sub)
    (hTB' : T'.comp B_sub.subtypeL = 0)
    (hBS' : B_sub.orthogonalProjectionOnto.comp S' = 0) (θ : ℝ) :
    kuipRotOp A_sub B_sub J S' T' θ * kuipRotOp A_sub B_sub J S' T' (-θ) = 1 := by
  set P' : H →L[ℝ] H := S'.comp T'
  set P_B : H →L[ℝ] H := B_sub.starProjection
  set L' : H →L[ℝ] H := (B_sub.subtypeL.comp J.toContinuousLinearEquiv.toContinuousLinearMap).comp T'
  set M' : H →L[ℝ] H := S'.comp (J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    B_sub.orthogonalProjectionOnto)
  have hTSa : ∀ a, T' (S' a) = a := fun a => congrArg (fun f : A_sub →L[ℝ] A_sub => f a) hTS'
  have hTBa : ∀ b : B_sub, T' b.1 = 0 := fun b => congrArg (fun f : B_sub →L[ℝ] A_sub => f b) hTB'
  have hBSa : ∀ a : A_sub, B_sub.orthogonalProjectionOnto (S' a) = 0 := fun a =>
    congrArg (fun f : A_sub →L[ℝ] B_sub => f a) hBS'
  have hBB : ∀ b : B_sub, B_sub.orthogonalProjectionOnto b.1 = b :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
  have hPP : P' * P' = P' := by ext v; change S' (T' (S' (T' v))) = S' (T' v); rw [hTSa]
  have hPBPB : P_B * P_B = P_B := by
    ext v; change (B_sub.orthogonalProjectionOnto (B_sub.orthogonalProjectionOnto v).1).1 = _; rw [hBB]; rfl
  have hPPB : P' * P_B = 0 := by
    ext v; change S' (T' (B_sub.orthogonalProjectionOnto v).1) = 0; rw [hTBa, map_zero]
  have hPBP : P_B * P' = 0 := by
    ext v; change (B_sub.orthogonalProjectionOnto (S' (T' v))).1 = 0; rw [hBSa]; rfl
  have hLL : L' * L' = 0 := by
    ext v; change (J (T' (J (T' v)).1)).1 = 0; rw [hTBa, map_zero]; rfl
  have hMM : M' * M' = 0 := by
    ext v; change S' (J.symm (B_sub.orthogonalProjectionOnto (S' _))) = 0; rw [hBSa, map_zero, map_zero]
  have hLM : L' * M' = P_B := by
    ext v; change (J (T' (S' (J.symm (B_sub.orthogonalProjectionOnto v))))).1 = _
    rw [hTSa, J.apply_symm_apply]; rfl
  have hML : M' * L' = P' := by
    ext v; change S' (J.symm (B_sub.orthogonalProjectionOnto (J (T' v)).1)) = S' (T' v)
    rw [hBB, J.symm_apply_apply]
  have hPL : P' * L' = 0 := by
    ext v; change S' (T' (J (T' v)).1) = 0; rw [hTBa, map_zero]
  have hLP : L' * P' = L' := by
    ext v; change (J (T' (S' (T' v)))).1 = (J (T' v)).1; rw [hTSa]
  have hPBL : P_B * L' = L' := by
    ext v; change (B_sub.orthogonalProjectionOnto (J (T' v)).1).1 = (J (T' v)).1; rw [hBB]
  have hLPB : L' * P_B = 0 := by
    ext v; change (J (T' (B_sub.orthogonalProjectionOnto v).1)).1 = 0; rw [hTBa, map_zero]; rfl
  have hPM : P' * M' = M' := by
    ext v; change S' (T' (S' (J.symm (B_sub.orthogonalProjectionOnto v)))) = _; rw [hTSa]; rfl
  have hMP : M' * P' = 0 := by
    ext v; change S' (J.symm (B_sub.orthogonalProjectionOnto (S' (T' v)))) = 0; rw [hBSa, map_zero, map_zero]
  have hPBM : P_B * M' = 0 := by
    ext v; change (B_sub.orthogonalProjectionOnto (S' _)).1 = 0; rw [hBSa]; rfl
  have hMPB : M' * P_B = M' := by
    ext v; change S' (J.symm (B_sub.orthogonalProjectionOnto (B_sub.orthogonalProjectionOnto v).1)) = _
    rw [hBB]; rfl
  have hQ2 : (P' + P_B) * (P' + P_B) = P' + P_B := by
    simp [add_mul, mul_add, hPP, hPBPB, hPPB, hPBP]
  have hD2 : (L' - M') * (L' - M') = -(P' + P_B) := by
    simp [sub_mul, mul_sub, hLL, hMM, hLM, hML]; abel
  have hQD : (P' + P_B) * (L' - M') = L' - M' := by
    simp [add_mul, mul_sub, hPL, hPM, hPBL, hPBM]
  have hDQ : (L' - M') * (P' + P_B) = L' - M' := by
    simp [sub_mul, mul_add, hLP, hLPB, hMP, hMPB]; abel
  have h1Q : (1 - P' - P_B) * (P' + P_B) = 0 := by
    have : 1 - P' - P_B = 1 - (P' + P_B) := by abel
    rw [this, sub_mul, one_mul, hQ2, sub_self]
  have hQ1 : (P' + P_B) * (1 - P' - P_B) = 0 := by
    have : 1 - P' - P_B = 1 - (P' + P_B) := by abel
    rw [this, mul_sub, mul_one, hQ2, sub_self]
  have h1D : (1 - P' - P_B) * (L' - M') = 0 := by
    have : 1 - P' - P_B = 1 - (P' + P_B) := by abel
    rw [this, sub_mul, one_mul, hQD, sub_self]
  have hD1 : (L' - M') * (1 - P' - P_B) = 0 := by
    have : 1 - P' - P_B = 1 - (P' + P_B) := by abel
    rw [this, mul_sub, mul_one, hDQ, sub_self]
  have h11 : (1 - P' - P_B) * (1 - P' - P_B) = 1 - P' - P_B := by
    have : 1 - P' - P_B = 1 - (P' + P_B) := by abel
    rw [this]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hQ2]; abel
  change ((1 - P' - P_B) + Real.cos θ • (P' + P_B) + Real.sin θ • (L' - M')) *
    ((1 - P' - P_B) + Real.cos (-θ) • (P' + P_B) + Real.sin (-θ) • (L' - M')) = 1
  rw [Real.cos_neg, Real.sin_neg, neg_smul]
  set c := Real.cos θ
  set s := Real.sin θ
  set E := (1 : H →L[ℝ] H) - P' - P_B
  set Qp := P' + P_B
  set Dp := L' - M'
  calc (E + c • Qp + s • Dp) * (E + c • Qp + -(s • Dp))
      = E * E + c • (E * Qp) - s • (E * Dp) +
        (c • (Qp * E) + (c * c) • (Qp * Qp) - (s * c) • (Qp * Dp)) +
        (s • (Dp * E) + (c * s) • (Dp * Qp) - (s * s) • (Dp * Dp)) := by
          simp only [add_mul, mul_add, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
            sub_eq_add_neg]
          abel
    _ = E + (c * c + s * s) • Qp := by
          rw [h11, h1Q, h1D, hQ1, hQ2, hQD, hD1, hDQ, hD2, smul_neg, sub_neg_eq_add]
          simp only [smul_zero, add_zero, sub_zero, zero_add]
          rw [mul_comm c s, add_smul]
          abel
    _ = 1 := by
          have hcs : c * c + s * s = 1 := by
            rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
          rw [hcs, one_smul]
          simp only [E, Qp]; abel

private lemma kuipRotOp_continuous_comp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A_sub B_sub : Submodule ℝ H) [CompleteSpace A_sub] [CompleteSpace B_sub]
    (J : A_sub ≃ₗᵢ[ℝ] B_sub) {X : Type*} [TopologicalSpace X]
    {S' : X → A_sub →L[ℝ] H} {T' : X → H →L[ℝ] A_sub} {θ : X → ℝ}
    (hS : Continuous S') (hT : Continuous T') (hθ : Continuous θ) :
    Continuous (fun x => kuipRotOp A_sub B_sub J (S' x) (T' x) (θ x)) := by
  have hP : Continuous (fun x => (S' x).comp (T' x)) :=
    (ContinuousLinearMap.compL ℝ H A_sub H).continuous₂.comp (hS.prodMk hT)
  have hL : Continuous (fun x =>
      (B_sub.subtypeL.comp J.toContinuousLinearEquiv.toContinuousLinearMap).comp (T' x)) :=
    (ContinuousLinearMap.compL ℝ H A_sub H
      (B_sub.subtypeL.comp J.toContinuousLinearEquiv.toContinuousLinearMap)).continuous.comp hT
  have hM : Continuous (fun x =>
      (S' x).comp (J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        B_sub.orthogonalProjectionOnto)) :=
    ((ContinuousLinearMap.compL ℝ H A_sub H).flip
      (J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        B_sub.orthogonalProjectionOnto)).continuous.comp hS
  exact (((continuous_const.sub hP).sub continuous_const).add
    ((Real.continuous_cos.comp hθ).smul (hP.add continuous_const))).add
    ((Real.continuous_sin.comp hθ).smul (hL.sub hM))

/-- If `S : A →L[ℝ] H` is bounded below (`c * ‖a‖ ≤ ‖S a‖`), then `S* ∘ S` is a unit. -/
private lemma coercive_adjoint_comp_isUnit {A H : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : A →L[ℝ] H) {c₀ : ℝ} (hc₀ : 0 < c₀) (hS : ∀ a : A, c₀ * ‖a‖ ≤ ‖S a‖) :
    IsUnit ((ContinuousLinearMap.adjoint S).comp S) := by
  let Q : A →L[ℝ] A := (ContinuousLinearMap.adjoint S).comp S
  let c : ℝ := c₀ ^ 2
  have hc_pos : 0 < c := by positivity
  have hcoerc : ∀ a : A, c * ‖a‖ ≤ ‖Q a‖ := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hinner : ⟪a, Q a⟫ = ‖S a‖ ^ 2 := by
      change ⟪a, (ContinuousLinearMap.adjoint S) (S a)⟫ = _
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hcs : ‖S a‖ ^ 2 ≤ ‖a‖ * ‖Q a‖ := by
      rw [← hinner]
      exact (le_abs_self _).trans (abs_real_inner_le_norm a (Q a))
    have hsq : c * ‖a‖ ^ 2 ≤ ‖S a‖ ^ 2 := by
      change c₀ ^ 2 * ‖a‖ ^ 2 ≤ ‖S a‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hS a) 2
    nlinarith
  have hker : LinearMap.ker Q.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    have hQa : Q a = 0 := LinearMap.mem_ker.mp ha
    have h0 : ‖Q a‖ = 0 := by rw [hQa]; simp
    have hle := hcoerc a
    rw [h0] at hle
    have : ‖a‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg a)
    exact norm_eq_zero.mp this
  have hrange_closed : IsClosed (LinearMap.range Q.toLinearMap : Set A) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hy
    choose a ha' using hu
    have ha : ∀ n, Q (a n) = u n := ha'
    have hcauchy : CauchySeq a := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (c * ε) (mul_pos hc_pos hε)
      refine ⟨N, fun m hm k hk => ?_⟩
      rw [dist_eq_norm]
      have h1 := hcoerc (a m - a k)
      rw [map_sub, ha m, ha k, ← dist_eq_norm, ← dist_eq_norm] at h1
      have h2 := hN m hm k hk
      rw [← dist_eq_norm]
      nlinarith
    obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim : Filter.Tendsto (fun n => Q (a n)) Filter.atTop (nhds (Q a₀)) :=
      (Q.continuous.tendsto a₀).comp ha₀
    have heq : Q a₀ = y := tendsto_nhds_unique hlim (by simpa only [ha] using hy)
    exact ⟨a₀, heq⟩
  have hrange : LinearMap.range Q.toLinearMap = ⊤ := by
    haveI : CompleteSpace (LinearMap.range Q.toLinearMap) := hrange_closed.completeSpace_coe
    have hbot : (LinearMap.range Q.toLinearMap)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro b hb
      have h0 : ⟪b, Q b⟫ = 0 := by
        rw [real_inner_comm]
        exact hb (Q b) ⟨b, rfl⟩
      change ⟪b, (ContinuousLinearMap.adjoint S) (S b)⟫ = 0 at h0
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at h0
      have hSb : S b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hb0 : Q b = 0 := by change (ContinuousLinearMap.adjoint S) (S b) = 0; rw [hSb, map_zero]
      rw [Submodule.eq_bot_iff] at hker
      exact hker b hb0
    have hsup := (LinearMap.range Q.toLinearMap).isCompl_orthogonal.sup_eq_top
    rwa [hbot, sup_bot_eq] at hsup
  let eQ : A ≃L[ℝ] A := ContinuousLinearEquiv.ofBijective Q hker hrange
  exact ⟨⟨eQ.toContinuousLinearMap, eQ.symm.toContinuousLinearMap,
    by ext1 a; exact eQ.apply_symm_apply a, by ext1 a; exact eQ.symm_apply_apply a⟩, rfl⟩

/-- If `g : C(K, BoundedGL H)` maps a closed infinite-dimensional subspace `A_sub` orthogonally
to an isometric closed subspace `B_sub ⊥ A_sub`, then `g` is nullhomotopic. -/
private lemma nullhomotopic_of_orth_subspaces {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {K : Type*} [TopologicalSpace K] (g : C(K, BoundedGL H))
    (A_sub B_sub : Submodule ℝ H)
    (hA_closed : IsClosed (A_sub : Set H)) (hB_closed : IsClosed (B_sub : Set H))
    (hA_inf : ¬ FiniteDimensional ℝ A_sub) (hAp_inf : ¬ FiniteDimensional ℝ A_subᗮ)
    (hAB_orth : ∀ a ∈ A_sub, ∀ b ∈ B_sub, ⟪a, b⟫ = 0)
    (hgAB_orth : ∀ (x : K), ∀ a ∈ A_sub, ∀ b ∈ B_sub, ⟪(g x).1 a, b⟫ = 0)
    (J : A_sub ≃ₗᵢ[ℝ] B_sub) :
    g.Homotopic (ContinuousMap.const K 1) := by
  haveI : CompleteSpace A_sub := hA_closed.completeSpace_coe
  haveI : CompleteSpace B_sub := hB_closed.completeSpace_coe
  haveI : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hA_inf inferInstance
  let S : K → (A_sub →L[ℝ] H) := fun x => (g x).1.comp A_sub.subtypeL
  let Q : K → (A_sub →L[ℝ] A_sub) := fun x => (ContinuousLinearMap.adjoint (S x)).comp (S x)
  have hQ_unit : ∀ x : K, IsUnit (Q x) := by
    intro x
    have hpos : 0 < ‖(g x)⁻¹.1‖ := by
      rw [norm_pos_iff]; intro h0
      have h1 : (1 : H →L[ℝ] H) = 0 := by
        calc (1 : H →L[ℝ] H) = (g x)⁻¹.1 * (g x).1 := (g x).inv_mul.symm
          _ = 0 * (g x).1 := by rw [h0]
          _ = 0 := zero_mul _
      exact one_ne_zero h1
    refine coercive_adjoint_comp_isUnit (S x) (inv_pos.mpr hpos) fun a => ?_
    rw [inv_mul_le_iff₀ hpos]
    have ha_eq : a.1 = (g x)⁻¹.1 (S x a) := by
      change a.1 = (g x)⁻¹.1 ((g x).1 a.1)
      exact (congrArg (fun f : H →L[ℝ] H => f a.1) (g x).inv_mul).symm
    calc ‖a‖ = ‖a.1‖ := rfl
      _ = ‖(g x)⁻¹.1 (S x a)‖ := congrArg norm ha_eq
      _ ≤ ‖(g x)⁻¹.1‖ * ‖S x a‖ := ContinuousLinearMap.le_opNorm _ _
  let Qu : K → BoundedGL A_sub := fun x => (hQ_unit x).unit
  have hQu_val : ∀ x : K, (Qu x).1 = Q x := fun x => (hQ_unit x).unit_spec
  have hS_cont : Continuous S :=
    ((ContinuousLinearMap.compL ℝ A_sub H H).flip A_sub.subtypeL).continuous.comp
      (Units.isOpenEmbedding_val.continuous.comp g.continuous)
  have hSadj_cont : Continuous (fun x : K => ContinuousLinearMap.adjoint (S x)) :=
    (ContinuousLinearMap.adjoint (E := A_sub) (F := H)).continuous.comp hS_cont
  have hQ_cont : Continuous Q :=
    ((ContinuousLinearMap.compL ℝ A_sub H A_sub).continuous₂).comp (hSadj_cont.prodMk hS_cont)
  have hQu_cont : Continuous Qu := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    have heq : (Units.val ∘ Qu) = Q := funext hQu_val
    exact heq ▸ hQ_cont
  let T : K → (H →L[ℝ] A_sub) := fun x => (Qu x)⁻¹.1.comp (ContinuousLinearMap.adjoint (S x))
  have hT_cont : Continuous T :=
    ((ContinuousLinearMap.compL ℝ H A_sub A_sub).continuous₂).comp
      ((Units.isOpenEmbedding_val.continuous.comp (continuous_inv.comp hQu_cont)).prodMk hSadj_cont)
  have hTS : ∀ x : K, (T x).comp (S x) = ContinuousLinearMap.id ℝ A_sub := fun x => by
    calc (T x).comp (S x) = (Qu x)⁻¹.1.comp (Q x) := by ext a; rfl
      _ = (Qu x)⁻¹.1 * (Qu x).1 := by rw [← hQu_val x]; rfl
      _ = 1 := (Qu x).inv_mul
  have hTB : ∀ x : K, (T x).comp B_sub.subtypeL = 0 := fun x => by
    have hSadjB : (ContinuousLinearMap.adjoint (S x)).comp B_sub.subtypeL = 0 := by
      ext1 b
      apply ext_inner_left ℝ
      intro a
      change ⟪a, (ContinuousLinearMap.adjoint (S x)) b.1⟫ = ⟪a, 0⟫
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact hgAB_orth x a.1 a.2 b.1 b.2
    ext1 b
    change (Qu x)⁻¹.1 (((ContinuousLinearMap.adjoint (S x)).comp B_sub.subtypeL) b) = 0
    rw [hSadjB]; simp
  have hBS : ∀ x : K, B_sub.orthogonalProjectionOnto.comp (S x) = 0 := fun x => by
    ext1 a
    have hmem : S x a ∈ B_subᗮ := fun w hw => by
      rw [real_inner_comm]; exact hgAB_orth x a.1 a.2 w hw
    exact (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := B_sub)).mpr hmem
  let rotOp := kuipRotOp A_sub B_sub J
  have hrot_mul := kuipRotOp_mul A_sub B_sub J
  have hTA0 : A_sub.orthogonalProjectionOnto.comp A_sub.subtypeL = ContinuousLinearMap.id ℝ A_sub := by
    ext1 a; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self a
  have hTB0 : A_sub.orthogonalProjectionOnto.comp B_sub.subtypeL = 0 := by
    ext1 b
    exact (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := A_sub)).mpr
      (fun a ha => hAB_orth a ha b.1 b.2)
  have hBA0 : B_sub.orthogonalProjectionOnto.comp A_sub.subtypeL = 0 := by
    ext1 a
    exact (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := B_sub)).mpr
      (fun b hb => by rw [real_inner_comm]; exact hAB_orth a.1 a.2 b hb)
  let Uunit : I → K → BoundedGL H := fun t x =>
    ⟨rotOp (S x) (T x) ((t : ℝ) * (Real.pi / 2)),
     rotOp (S x) (T x) (-((t : ℝ) * (Real.pi / 2))),
     hrot_mul (S x) (T x) (hTS x) (hTB x) (hBS x) _,
     (by simpa using hrot_mul (S x) (T x) (hTS x) (hTB x) (hBS x) (-((t : ℝ) * (Real.pi / 2))))⟩
  let Vunit : I → BoundedGL H := fun t =>
    ⟨rotOp A_sub.subtypeL A_sub.orthogonalProjectionOnto (-((t : ℝ) * (Real.pi / 2))),
     rotOp A_sub.subtypeL A_sub.orthogonalProjectionOnto ((t : ℝ) * (Real.pi / 2)),
     by
       have h := hrot_mul A_sub.subtypeL A_sub.orthogonalProjectionOnto hTA0 hTB0 hBA0 (-((t : ℝ) * (Real.pi / 2)))
       simpa using h,
     hrot_mul A_sub.subtypeL A_sub.orthogonalProjectionOnto hTA0 hTB0 hBA0 ((t : ℝ) * (Real.pi / 2))⟩
  have hU_cont : Continuous (fun p : I × K => Uunit p.1 p.2) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    change Continuous (fun p : I × K => kuipRotOp A_sub B_sub J (S p.2) (T p.2) ((p.1 : ℝ) * (Real.pi / 2)))
    exact kuipRotOp_continuous_comp A_sub B_sub J (hS_cont.comp continuous_snd)
      (hT_cont.comp continuous_snd)
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hV_cont : Continuous Vunit := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    change Continuous (fun t : I =>
      kuipRotOp A_sub B_sub J A_sub.subtypeL A_sub.orthogonalProjectionOnto (-((t : ℝ) * (Real.pi / 2))))
    exact kuipRotOp_continuous_comp A_sub B_sub J continuous_const continuous_const
      ((continuous_subtype_val.mul continuous_const).neg)
  let g₂ : C(K, BoundedGL H) :=
    ⟨fun x => Vunit 1 * Uunit 1 x * g x,
      (continuous_const.mul (hU_cont.comp (continuous_const.prodMk continuous_id))).mul g.continuous⟩
  have hg_hom_g₂ : g.Homotopic g₂ := by
    refine ⟨{
      toFun := fun p => Vunit p.1 * Uunit p.1 p.2 * g p.2
      continuous_toFun :=
        ((hV_cont.comp continuous_fst).mul hU_cont).mul (g.continuous.comp continuous_snd)
      map_zero_left := fun x => by
        apply Units.ext
        have hV0 : (Vunit 0).1 = 1 := by
          change kuipRotOp A_sub B_sub J A_sub.subtypeL A_sub.orthogonalProjectionOnto (-(0 * (Real.pi / 2))) = 1
          simp [kuipRotOp]
        have hU0 : (Uunit 0 x).1 = 1 := by
          change kuipRotOp A_sub B_sub J (S x) (T x) (0 * (Real.pi / 2)) = 1
          simp [kuipRotOp]
        change (Vunit 0).1 * (Uunit 0 x).1 * (g x).1 = (g x).1
        rw [hV0, hU0, one_mul, one_mul]
      map_one_left := fun x => rfl }⟩
  have hg₂_fix : ∀ (x : K) (a : A_sub), (g₂ x).1 a.1 = a.1 := by
    intro x a
    have hU_apply : (Uunit 1 x).1 ((g x).1 a.1) = (J a).1 := by
      have hTSa : T x (S x a) = a := congrArg (fun f : A_sub →L[ℝ] A_sub => f a) (hTS x)
      have hBSa : B_sub.orthogonalProjectionOnto (S x a) = 0 :=
        congrArg (fun f : A_sub →L[ℝ] B_sub => f a) (hBS x)
      change kuipRotOp A_sub B_sub J (S x) (T x) (1 * (Real.pi / 2)) (S x a) = (J a).1
      simp only [kuipRotOp, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul,
        add_zero]
      change (S x a - S x (T x (S x a)) - (B_sub.orthogonalProjectionOnto (S x a)).1) +
        ((J (T x (S x a))).1 - S x (J.symm (B_sub.orthogonalProjectionOnto (S x a)))) = (J a).1
      rw [hTSa, hBSa]
      simp
    have hV_apply : (Vunit 1).1 (J a).1 = a.1 := by
      have hTBb : A_sub.orthogonalProjectionOnto (J a).1 = 0 :=
        congrArg (fun f : B_sub →L[ℝ] A_sub => f (J a)) hTB0
      have hBBb : B_sub.orthogonalProjectionOnto (J a).1 = J a :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (J a)
      change kuipRotOp A_sub B_sub J A_sub.subtypeL A_sub.orthogonalProjectionOnto (-(1 * (Real.pi / 2))) (J a).1 = a.1
      simp only [kuipRotOp, one_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
        zero_smul, neg_smul, one_smul, add_zero]
      change ((J a).1 - (A_sub.orthogonalProjectionOnto (J a).1).1 -
        (B_sub.orthogonalProjectionOnto (J a).1).1) +
        -((J (A_sub.orthogonalProjectionOnto (J a).1)).1 -
          (J.symm (B_sub.orthogonalProjectionOnto (J a).1)).1) = a.1
      rw [hTBb, hBBb, J.symm_apply_apply]
      simp
    change (Vunit 1).1 ((Uunit 1 x).1 ((g x).1 a.1)) = a.1
    rw [hU_apply, hV_apply]
  exact hg_hom_g₂.trans
    (nullhomotopic_of_fixes_infdim_subspace g₂ A_sub hA_closed hA_inf hAp_inf hg₂_fix)

/-- Every continuous map from a compact metric space `K` into `BoundedGL H` is nullhomotopic. -/
theorem compact_kuiper {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    {K : Type*} [MetricSpace K] [CompactSpace K] (f : C(K, BoundedGL H)) :
    f.Homotopic (ContinuousMap.const K 1) := by
  classical
  by_cases hKne : Nonempty K
  swap
  · have hfeq : f = ContinuousMap.const K 1 := by
      ext x; exact (hKne ⟨x⟩).elim
    rw [hfeq]
  haveI : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  -- Step 1: Finite open cover of `K` and partition of unity approximating `f` by `g(x) = ∑ ρ_i(x) A_i`
  let U : K → Set K := fun y => { x : K | ‖(f x).1 - (f y).1‖ < (1 / 3 : ℝ) * ‖(f y)⁻¹.1‖⁻¹ }
  have hU_open : ∀ y : K, IsOpen (U y) := fun y => by
    have hc : Continuous (fun x : K => ‖(f x).1 - (f y).1‖) :=
      ((Units.isOpenEmbedding_val.continuous.comp f.continuous).sub continuous_const).norm
    exact isOpen_lt hc continuous_const
  have hU_mem : ∀ y : K, y ∈ U y := fun y => by
    change ‖(f y).1 - (f y).1‖ < (1 / 3 : ℝ) * ‖(f y)⁻¹.1‖⁻¹
    rw [sub_self, norm_zero]
    have hpos : 0 < ‖(f y)⁻¹.1‖ := by
      rw [norm_pos_iff]; intro h0
      have h1 : (1 : H →L[ℝ] H) = 0 := by
        calc (1 : H →L[ℝ] H) = (f y)⁻¹.1 * (f y).1 := (f y).inv_mul.symm
          _ = 0 * (f y).1 := by rw [h0]
          _ = 0 := zero_mul _
      exact one_ne_zero h1
    positivity
  have hU_cover : (Set.univ : Set K) ⊆ ⋃ y : K, U y := fun y _ => Set.mem_iUnion.mpr ⟨y, hU_mem y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let m := Fintype.card s
  let eFin : Fin m ≃ s := (Fintype.equivFin s).symm
  let A : Fin m → BoundedGL H := fun i => f (eFin i).1
  let V : Fin m → Set K := fun i => U (eFin i).1
  have hV_open : ∀ i : Fin m, IsOpen (V i) := fun i => hU_open (eFin i).1
  have hV_cover : (Set.univ : Set K) ⊆ ⋃ i : Fin m, V i := by
    intro x _
    have hx := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨y, hy, hxy⟩
    refine ⟨eFin.symm ⟨y, hy⟩, ?_⟩
    simpa [V] using hxy
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV_open hV_cover
  have hρ_sum : ∀ x : K, ∑ i : Fin m, ρ i x = 1 := fun x => by
    have := ρ.sum_eq_one (Set.mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at this
  let gOp : K → H →L[ℝ] H := fun x => ∑ i : Fin m, ρ i x • (A i).1
  have hconv_unit : ∀ (t : I) (x : K),
      IsUnit ((1 - (t : ℝ)) • (f x).1 + (t : ℝ) • gOp x) := by
    intro t x
    apply isUnit_of_norm_inv_mul_sub_lt_one (f x)
    have hsub : (1 - (t : ℝ)) • (f x).1 + (t : ℝ) • gOp x - (f x).1 =
        (t : ℝ) • ∑ i : Fin m, ρ i x • ((A i).1 - (f x).1) := by
      have h1 : gOp x - (f x).1 = ∑ i : Fin m, ρ i x • ((A i).1 - (f x).1) := by
        simp only [gOp, smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, hρ_sum x, one_smul]
      rw [← h1, sub_smul, one_smul]
      module
    rw [hsub, mul_smul_comm, norm_smul, Real.norm_of_nonneg t.2.1]
    have hmul_sum : (f x)⁻¹.1 * ∑ i : Fin m, ρ i x • ((A i).1 - (f x).1) =
        ∑ i : Fin m, ρ i x • ((f x)⁻¹.1 * ((A i).1 - (f x).1)) := by
      rw [Finset.mul_sum]
      congr 1; ext i; rw [mul_smul_comm]
    rw [hmul_sum]
    have hsum_le : ‖∑ i : Fin m, ρ i x • ((f x)⁻¹.1 * ((A i).1 - (f x).1))‖ ≤ (1 / 2 : ℝ) := by
      calc ‖∑ i : Fin m, ρ i x • ((f x)⁻¹.1 * ((A i).1 - (f x).1))‖
          ≤ ∑ i : Fin m, ‖ρ i x • ((f x)⁻¹.1 * ((A i).1 - (f x).1))‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ρ i x * (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg i x)]
            by_cases h0 : ρ i x = 0
            · simp [h0]
            · have hxV : x ∈ V i := hρ_sub i (subset_closure h0)
              exact mul_le_mul_of_nonneg_left (norm_inv_mul_sub_le_half (f x) (A i) hxV)
                (ρ.nonneg i x)
        _ = 1 / 2 := by rw [← Finset.sum_mul, hρ_sum x, one_mul]
    calc (t : ℝ) * ‖∑ i : Fin m, ρ i x • ((f x)⁻¹.1 * ((A i).1 - (f x).1))‖
        ≤ 1 * (1 / 2 : ℝ) := mul_le_mul t.2.2 hsum_le (norm_nonneg _) zero_le_one
      _ < 1 := by norm_num
  have hgOp_cont : Continuous gOp :=
    continuous_finset_sum _ fun i _ => (ρ i).continuous.smul continuous_const
  let g : C(K, BoundedGL H) :=
    ⟨fun x => (hconv_unit 1 x).unit, by
      rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
      change Continuous (fun x : K => (hconv_unit 1 x).unit.1)
      have heq : (fun x : K => (hconv_unit 1 x).unit.1) = gOp :=
        funext fun x => by rw [IsUnit.unit_spec]; simp
      rw [heq]; exact hgOp_cont⟩
  have hg_val : ∀ x : K, (g x).1 = gOp x := fun x => by
    change (hconv_unit 1 x).unit.1 = gOp x
    rw [IsUnit.unit_spec]; simp
  have hf_hom_g : f.Homotopic g := by
    refine ⟨{
      toFun := fun p => (hconv_unit p.1 p.2).unit
      continuous_toFun := by
        rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
        change Continuous (fun p : I × K => (hconv_unit p.1 p.2).unit.1)
        have heq : (fun p : I × K => (hconv_unit p.1 p.2).unit.1) =
            fun p : I × K => (1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • gOp p.2 :=
          funext fun p => (hconv_unit p.1 p.2).unit_spec
        rw [heq]
        have hf1 : Continuous (fun p : I × K => (f p.2).1) :=
          Units.isOpenEmbedding_val.continuous.comp (f.continuous.comp continuous_snd)
        have ht : Continuous (fun p : I × K => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub ht).smul hf1).add (ht.smul (hgOp_cont.comp continuous_snd))
      map_zero_left := fun x => by
        apply Units.ext; change (hconv_unit 0 x).unit.1 = (f x).1
        rw [IsUnit.unit_spec]; simp
      map_one_left := fun x => rfl }⟩
  -- Step 2: Inductively build orthonormal `v : ℕ → H` with pairwise orthogonal `E_k`
  let stepSet (w : H) : Finset H :=
    {w} ∪ Finset.univ.image (fun i : Fin m => (A i).1 w) ∪
      Finset.univ.image (fun i : Fin m => (ContinuousLinearMap.adjoint (A i).1) w) ∪
      (Finset.univ.product Finset.univ).image (fun p : Fin m × Fin m =>
        (ContinuousLinearMap.adjoint (A p.2).1) ((A p.1).1 w))
  have hex_orth : ∀ (S : Finset H), ∃ u : H, ‖u‖ = 1 ∧ ∀ w ∈ S, ⟪w, u⟫ = 0 := by
    intro S
    let M : Submodule ℝ H := Submodule.span ℝ (S : Set H)
    haveI : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ S.finite_toSet
    have hM_ne : Mᗮ ≠ ⊥ := by
      intro hbot
      have htop : M = ⊤ := by
        have hsup := M.isCompl_orthogonal.sup_eq_top
        rwa [hbot, sup_bot_eq] at hsup
      have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ inferInstance
      exact hinf (Module.Finite.equiv Submodule.topEquiv)
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
    have hnorm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    refine ⟨‖u₀‖⁻¹ • u₀, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne'], fun w hw => ?_⟩
    rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hw) hu₀_mem,
      mul_zero]
  let chooseNext {n : ℕ} (prev : Fin n → H) : H :=
    Classical.choose (hex_orth (Finset.univ.biUnion fun j : Fin n => stepSet (prev j)))
  have hchooseNext_spec : ∀ {n : ℕ} (prev : Fin n → H),
      ‖chooseNext prev‖ = 1 ∧
      ∀ w ∈ (Finset.univ.biUnion fun j : Fin n => stepSet (prev j)), ⟪w, chooseNext prev⟫ = 0 :=
    fun prev => Classical.choose_spec (hex_orth _)
  let prefixVec : (n : ℕ) → (Fin n → H) :=
    Nat.rec Fin.elim0 (fun _ prev => Fin.snoc (α := fun _ => H) prev (chooseNext prev))
  let v : ℕ → H := fun k => prefixVec (k + 1) (Fin.last k)
  have hprefix_eq : ∀ (n : ℕ) (j : Fin n), prefixVec n j = v j.1 := by
    intro n
    induction n with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rfl
      · change Fin.snoc (α := fun _ => H) (prefixVec k) (chooseNext (prefixVec k)) i.castSucc = v i.1
        rw [Fin.snoc_castSucc]
        exact ih i
  have hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k => by
    change ‖Fin.snoc (α := fun _ => H) (prefixVec k) (chooseNext (prefixVec k)) (Fin.last k)‖ = 1
    rw [Fin.snoc_last]
    exact (hchooseNext_spec (prefixVec k)).1
  have hv_orth_step : ∀ {j k : ℕ}, j < k → ∀ w ∈ stepSet (v j), ⟪w, v k⟫ = 0 := by
    intro j k hjk w hw
    change ⟪w, Fin.snoc (α := fun _ => H) (prefixVec k) (chooseNext (prefixVec k)) (Fin.last k)⟫ = 0
    rw [Fin.snoc_last]
    refine (hchooseNext_spec (prefixVec k)).2 w ?_
    rw [Finset.mem_biUnion]
    refine ⟨⟨j, hjk⟩, Finset.mem_univ _, ?_⟩
    rwa [hprefix_eq k ⟨j, hjk⟩]
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j k
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [if_neg hlt.ne]
      exact hv_orth_step hlt (v j) (by simp [stepSet])
    · rw [if_pos rfl, real_inner_self_eq_norm_sq, hv_norm j]; norm_num
    · rw [if_neg hgt.ne', real_inner_comm]
      exact hv_orth_step hgt (v k) (by simp [stepSet])
  have hv_g_orth : ∀ (x : K) {j k : ℕ}, j ≠ k → ⟪(g x).1 (v j), v k⟫ = 0 := by
    intro x j k hne
    rw [hg_val x]
    change ⟪(∑ i : Fin m, ρ i x • (A i).1) (v j), v k⟫ = 0
    rw [ContinuousLinearMap.sum_apply, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_left]
    have h0 : ⟪(A i).1 (v j), v k⟫ = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hv_orth_step hlt ((A i).1 (v j)) (by simp [stepSet])
      · rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left]
        exact hv_orth_step hgt ((ContinuousLinearMap.adjoint (A i).1) (v k)) (by simp [stepSet])
    rw [h0, mul_zero]
  -- Step 3: Closed subspaces `A_sub = clSpan {v (2k)}`, `B_sub = clSpan {v (2k+1)}`, and isometry `J`
  let vEven : ℕ → H := fun k => v (2 * k)
  let vOdd : ℕ → H := fun k => v (2 * k + 1)
  let A_sub : Submodule ℝ H := (Submodule.span ℝ (Set.range vEven)).topologicalClosure
  let B_sub : Submodule ℝ H := (Submodule.span ℝ (Set.range vOdd)).topologicalClosure
  have hA_closed : IsClosed (A_sub : Set H) := Submodule.isClosed_topologicalClosure _
  have hB_closed : IsClosed (B_sub : Set H) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace A_sub := hA_closed.completeSpace_coe
  haveI : CompleteSpace B_sub := hB_closed.completeSpace_coe
  have hvEven_mem : ∀ k : ℕ, vEven k ∈ A_sub := fun k =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  have hvOdd_mem : ∀ k : ℕ, vOdd k ∈ B_sub := fun k =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  have hAB_orth : ∀ a ∈ A_sub, ∀ b ∈ B_sub, ⟪a, b⟫ = 0 := by
    have hstep1 : ∀ (k : ℕ), ∀ a ∈ A_sub, ⟪a, vOdd k⟫ = 0 := by
      intro k
      have hker_closed : IsClosed { a : H | ⟪a, vOdd k⟫ = 0 } :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hspan : Submodule.span ℝ (Set.range vEven) ≤
          (LinearMap.ker (innerSL ℝ (vOdd k)).toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        change ⟪v (2 * k + 1), v (2 * j)⟫ = 0
        rw [orthonormal_iff_ite.mp hv_ortho, if_neg (by omega)]
      intro a ha
      have ha' : a ∈ closure (Submodule.span ℝ (Set.range vEven) : Set H) := ha
      exact hker_closed.closure_subset_iff.mpr (fun x hx => by
        have hx' := hspan hx
        simpa [real_inner_comm] using hx') ha'
    intro a ha b hb
    have hker_closed : IsClosed { b : H | ⟪a, b⟫ = 0 } :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hspan : (Submodule.span ℝ (Set.range vOdd) : Set H) ⊆ { b : H | ⟪a, b⟫ = 0 } := by
      intro x hx
      have hx' : x ∈ LinearMap.ker (innerSL ℝ a).toLinearMap := by
        refine (Submodule.span_le.mpr ?_) hx
        rintro _ ⟨k, rfl⟩
        exact hstep1 k a ha
      exact hx'
    exact hker_closed.closure_subset_iff.mpr hspan hb
  have hgAB_orth : ∀ (x : K), ∀ a ∈ A_sub, ∀ b ∈ B_sub, ⟪(g x).1 a, b⟫ = 0 := by
    intro x
    have hstep1 : ∀ (k : ℕ), ∀ a ∈ A_sub, ⟪(g x).1 a, vOdd k⟫ = 0 := by
      intro k
      have hker_closed : IsClosed { a : H | ⟪(g x).1 a, vOdd k⟫ = 0 } :=
        isClosed_eq ((g x).1.continuous.inner continuous_const) continuous_const
      have hspan : (Submodule.span ℝ (Set.range vEven) : Set H) ⊆ { a : H | ⟪(g x).1 a, vOdd k⟫ = 0 } := by
        intro w hw
        have hw' : w ∈ LinearMap.ker ((innerSL ℝ (vOdd k)).comp (g x).1).toLinearMap := by
          refine (Submodule.span_le.mpr ?_) hw
          rintro _ ⟨j, rfl⟩
          change ⟪v (2 * k + 1), (g x).1 (v (2 * j))⟫ = 0
          rw [real_inner_comm]
          exact hv_g_orth x (by omega)
        change ⟪v (2 * k + 1), (g x).1 w⟫ = 0 at hw'
        change ⟪(g x).1 w, v (2 * k + 1)⟫ = 0
        rwa [real_inner_comm]
      intro a ha
      exact hker_closed.closure_subset_iff.mpr hspan ha
    intro a ha b hb
    have hker_closed : IsClosed { b : H | ⟪(g x).1 a, b⟫ = 0 } :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hspan : (Submodule.span ℝ (Set.range vOdd) : Set H) ⊆ { b : H | ⟪(g x).1 a, b⟫ = 0 } := by
      intro w hw
      have hw' : w ∈ LinearMap.ker (innerSL ℝ ((g x).1 a)).toLinearMap := by
        refine (Submodule.span_le.mpr ?_) hw
        rintro _ ⟨k, rfl⟩
        exact hstep1 k a ha
      exact hw'
    exact hker_closed.closure_subset_iff.mpr hspan hb
  -- Hilbert bases for `A_sub` and `B_sub` and isometric equiv `J : A_sub ≃ₗᵢ[ℝ] B_sub`
  let bAFun : ℕ → A_sub := fun k => ⟨vEven k, hvEven_mem k⟩
  let bBFun : ℕ → B_sub := fun k => ⟨vOdd k, hvOdd_mem k⟩
  have hbA_ortho : Orthonormal ℝ bAFun := by
    rw [orthonormal_iff_ite]; intro j k
    change ⟪v (2 * j), v (2 * k)⟫ = if j = k then 1 else 0
    rw [orthonormal_iff_ite.mp hv_ortho]; simp
  have hbB_ortho : Orthonormal ℝ bBFun := by
    rw [orthonormal_iff_ite]; intro j k
    change ⟪v (2 * j + 1), v (2 * k + 1)⟫ = if j = k then 1 else 0
    rw [orthonormal_iff_ite.mp hv_ortho]; simp
  have hbA_span : ⊤ ≤ (Submodule.span ℝ (Set.range bAFun)).topologicalClosure := by
    intro a _
    have hcl_sub : closure ((A_sub.subtype) '' (Submodule.span ℝ (Set.range bAFun) : Set A_sub)) =
        (A_sub : Set H) := by
      have himg : (A_sub.subtype) '' (Submodule.span ℝ (Set.range bAFun) : Set A_sub) =
          (Submodule.span ℝ (Set.range vEven) : Set H) := by
        rw [← Submodule.map_coe, Submodule.map_span]
        congr 2; ext w; simp [bAFun]
      rw [himg]; rfl
    have ha_cl : a.1 ∈ closure ((A_sub.subtype) '' (Submodule.span ℝ (Set.range bAFun) : Set A_sub)) :=
      hcl_sub.symm ▸ a.2
    have hpre := Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image
      (Submodule.span ℝ (Set.range bAFun) : Set A_sub)
    change a ∈ closure (Submodule.span ℝ (Set.range bAFun) : Set A_sub)
    rw [hpre]; exact ha_cl
  have hbB_span : ⊤ ≤ (Submodule.span ℝ (Set.range bBFun)).topologicalClosure := by
    intro b _
    have hcl_sub : closure ((B_sub.subtype) '' (Submodule.span ℝ (Set.range bBFun) : Set B_sub)) =
        (B_sub : Set H) := by
      have himg : (B_sub.subtype) '' (Submodule.span ℝ (Set.range bBFun) : Set B_sub) =
          (Submodule.span ℝ (Set.range vOdd) : Set H) := by
        rw [← Submodule.map_coe, Submodule.map_span]
        congr 2; ext w; simp [bBFun]
      rw [himg]; rfl
    have hb_cl : b.1 ∈ closure ((B_sub.subtype) '' (Submodule.span ℝ (Set.range bBFun) : Set B_sub)) :=
      hcl_sub.symm ▸ b.2
    have hpre := Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image
      (Submodule.span ℝ (Set.range bBFun) : Set B_sub)
    change b ∈ closure (Submodule.span ℝ (Set.range bBFun) : Set B_sub)
    rw [hpre]; exact hb_cl
  let bA : HilbertBasis ℕ ℝ A_sub := HilbertBasis.mk hbA_ortho hbA_span
  let bB : HilbertBasis ℕ ℝ B_sub := HilbertBasis.mk hbB_ortho hbB_span
  let J : A_sub ≃ₗᵢ[ℝ] B_sub := bA.repr.trans bB.repr.symm
  have hA_inf : ¬ FiniteDimensional ℝ A_sub := by
    intro hfd
    have hli : LinearIndependent ℝ bAFun := hbA_ortho.linearIndependent
    have h1 : (Cardinal.aleph0 : Cardinal) ≤ Module.rank ℝ A_sub := by
      simpa using hli.cardinal_lift_le_rank
    rw [← Module.finrank_eq_rank ℝ A_sub] at h1
    exact not_lt_of_ge h1 (Cardinal.nat_lt_aleph0 _)
  have hAp_inf : ¬ FiniteDimensional ℝ A_subᗮ := by
    intro hfd
    have hB_le : B_sub ≤ A_subᗮ := fun b hb a ha => hAB_orth a ha b hb
    let incl : B_sub →ₗ[ℝ] A_subᗮ := Submodule.inclusion hB_le
    have hinj : Function.Injective incl := Submodule.inclusion_injective hB_le
    haveI : FiniteDimensional ℝ B_sub := FiniteDimensional.of_injective incl hinj
    have hli : LinearIndependent ℝ bBFun := hbB_ortho.linearIndependent
    have h1 : (Cardinal.aleph0 : Cardinal) ≤ Module.rank ℝ B_sub := by
      simpa using hli.cardinal_lift_le_rank
    rw [← Module.finrank_eq_rank ℝ B_sub] at h1
    exact not_lt_of_ge h1 (Cardinal.nat_lt_aleph0 _)
  exact hf_hom_g.trans
    (nullhomotopic_of_orth_subspaces g A_sub B_sub hA_closed hB_closed hA_inf hAp_inf hAB_orth hgAB_orth J)

/-! ### Step 5.3: Full Kuiper's theorem (`ContractibleSpace (BoundedGL H)`) -/

private lemma continuous_finset_sup' {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hcont_a : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have hcont_t : Continuous (fun x => t.sup' ht (fun i => f i x)) :=
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i => f i x)) =
        fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
      ext x; exact Finset.sup'_cons (H := ht) (f := fun i => f i x)
    rw [heq]
    exact hcont_a.max hcont_t

/-- The standard closed simplex on a finite set `smp`. -/
private abbrev FinSimplex {α : Type*} (smp : Finset α) : Type _ :=
  { t : smp → ℝ // (∀ y, 0 ≤ t y) ∧ ∑ y, t y = 1 }

private lemma compactSpace_finSimplex {α : Type*} (smp : Finset α) :
    CompactSpace (FinSimplex smp) := by
  change CompactSpace ↥{ t : smp → ℝ | (∀ y, 0 ≤ t y) ∧ ∑ y, t y = 1 }
  rw [← isCompact_iff_compactSpace]
  have hbox : IsCompact (Set.univ.pi (fun _ : smp => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed { t : smp → ℝ | (∀ y, 0 ≤ t y) ∧ ∑ y, t y = 1 } := by
    have h1 : IsClosed { t : smp → ℝ | ∀ y, 0 ≤ t y } := by
      have : { t : smp → ℝ | ∀ y, 0 ≤ t y } = ⋂ y : smp, { t : smp → ℝ | 0 ≤ t y } := by ext t; simp
      rw [this]
      exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)
    have h2 : IsClosed { t : smp → ℝ | ∑ y : smp, t y = 1 } :=
      isClosed_eq (continuous_finset_sum _ fun y _ => continuous_apply y) continuous_const
    exact h1.inter h2
  have hsub : { t : smp → ℝ | (∀ y, 0 ≤ t y) ∧ ∑ y, t y = 1 } ⊆
      Set.univ.pi (fun _ : smp => Set.Icc (0 : ℝ) 1) := by
    intro t ⟨hnn, hsum⟩ y _
    refine ⟨hnn y, ?_⟩
    calc t y ≤ ∑ z : smp, t z := Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ y)
      _ = 1 := hsum
  exact hbox.of_isClosed_subset hclosed hsub

/-- Radial extension from the boundary of `I × Δ^smp` to `I × Δ^smp` via `compact_kuiper`. -/
private lemma extend_simplex_homotopy {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H)
    (smp : Finset (BoundedGL H)) (hcard : 2 ≤ smp.card)
    (fBd : { p : I × FinSimplex smp // p.1 = 0 ∨ p.1 = 1 ∨ ∃ y : smp, p.2.1 y = 0 } → BoundedGL H)
    (hfBd_cont : Continuous fBd) :
    ∃ F : C(I × FinSimplex smp, BoundedGL H),
      ∀ (p : I × FinSimplex smp) (hp : p.1 = 0 ∨ p.1 = 1 ∨ ∃ y : smp, p.2.1 y = 0),
        F p = fBd ⟨p, hp⟩ := by
  letI : CompactSpace (FinSimplex smp) := compactSpace_finSimplex smp
  let BdSet : Set (I × FinSimplex smp) := { p | p.1 = 0 ∨ p.1 = 1 ∨ ∃ y : smp, p.2.1 y = 0 }
  have hBd_closed : IsClosed BdSet := by
    have h0 : IsClosed { p : I × FinSimplex smp | p.1 = 0 } :=
      isClosed_eq continuous_fst continuous_const
    have h1 : IsClosed { p : I × FinSimplex smp | p.1 = 1 } :=
      isClosed_eq continuous_fst continuous_const
    have h2 : IsClosed { p : I × FinSimplex smp | ∃ y : smp, p.2.1 y = 0 } := by
      have : { p : I × FinSimplex smp | ∃ y : smp, p.2.1 y = 0 } =
          ⋃ y : smp, { p : I × FinSimplex smp | p.2.1 y = 0 } := by ext p; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun y =>
        isClosed_eq ((continuous_apply y).comp (continuous_subtype_val.comp continuous_snd))
          continuous_const
    exact h0.union (h1.union h2)
  haveI : CompactSpace ↥BdSet := isCompact_iff_compactSpace.mp hBd_closed.isCompact
  -- Apply `compact_kuiper` to `fBd` on the compact metric space `BdSet`
  obtain ⟨Ψ⟩ := compact_kuiper hinf (⟨fBd, hfBd_cont⟩ : C(↥BdSet, BoundedGL H))
  -- Radial gauge `r : I × FinSimplex smp → ℝ` from barycenter `(1/2, 1/k)` to `BdSet`
  have hne : (Finset.univ : Finset smp).Nonempty := by
    have hpos : 0 < smp.card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨y, hy⟩, Finset.mem_univ _⟩
  let k : ℝ := (smp.card : ℝ)
  have hk_pos : 0 < k := by positivity
  have hk_card : (Fintype.card smp : ℝ) = k := by simp [k]
  let r : I × FinSimplex smp → ℝ := fun p =>
    max |2 * (p.1 : ℝ) - 1|
      (Finset.univ.sup' hne fun y : smp => 1 - k * p.2.1 y)
  have hr_cont : Continuous r := by
    have h1 : Continuous (fun p : I × FinSimplex smp => |2 * (p.1 : ℝ) - 1|) :=
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).abs
    have h2 : Continuous (fun p : I × FinSimplex smp =>
        Finset.univ.sup' hne fun y : smp => 1 - k * p.2.1 y) :=
      continuous_finset_sup' Finset.univ hne (fun (y : smp) (p : I × FinSimplex smp) => 1 - k * p.2.1 y) fun y _ =>
        continuous_const.sub (continuous_const.mul
          ((continuous_apply y).comp (continuous_subtype_val.comp continuous_snd)))
    exact h1.max h2
  have hr_nonneg : ∀ p, 0 ≤ r p := fun p => le_trans (abs_nonneg _) (le_max_left _ _)
  have hr_le_one : ∀ p, r p ≤ 1 := fun p => by
    refine max_le ?_ ?_
    · rw [abs_le]; constructor <;> linarith [p.1.2.1, p.1.2.2]
    · rw [Finset.sup'_le_iff]
      intro y _
      have hnn : 0 ≤ k * p.2.1 y := mul_nonneg hk_pos.le (p.2.2.1 y)
      linarith
  have hr_eq_one_of_mem : ∀ p, p ∈ BdSet → r p = 1 := by
    intro p hp
    apply le_antisymm (hr_le_one p)
    rcases hp with h0 | h1 | ⟨y, hy⟩
    · refine le_trans ?_ (le_max_left _ _)
      rw [h0]; norm_num
    · refine le_trans ?_ (le_max_left _ _)
      rw [h1]; norm_num
    · refine le_trans ?_ (le_max_right _ _)
      have hle : 1 - k * p.2.1 y ≤ Finset.univ.sup' hne fun z : smp => 1 - k * p.2.1 z :=
        Finset.le_sup' (f := fun z : smp => 1 - k * p.2.1 z) (Finset.mem_univ y)
      rw [hy, mul_zero, sub_zero] at hle
      exact hle
  -- Radial projection `π p hr : ↥BdSet` for `r p ≠ 0`
  let proj (p : I × FinSimplex smp) (hr : r p ≠ 0) : ↥BdSet :=
    have hr_pos : 0 < r p := lt_of_le_of_ne (hr_nonneg p) (Ne.symm hr)
    let s' : ℝ := (1 / 2 : ℝ) + ((p.1 : ℝ) - 1 / 2) / r p
    have hs'_mem : s' ∈ Set.Icc (0 : ℝ) 1 := by
      have habs : |2 * (p.1 : ℝ) - 1| ≤ r p := le_max_left _ _
      rw [abs_le] at habs
      have h1 : -(r p) / 2 ≤ (p.1 : ℝ) - 1 / 2 := by linarith
      have h2 : (p.1 : ℝ) - 1 / 2 ≤ r p / 2 := by linarith
      have hdiv1 : -(1 / 2 : ℝ) ≤ ((p.1 : ℝ) - 1 / 2) / r p := by
        rw [le_div_iff₀ hr_pos]; linarith
      have hdiv2 : ((p.1 : ℝ) - 1 / 2) / r p ≤ 1 / 2 := by
        rw [div_le_iff₀ hr_pos]; linarith
      simp only [s']
      exact ⟨by linarith, by linarith⟩
    let t' : smp → ℝ := fun y => k⁻¹ + (p.2.1 y - k⁻¹) / r p
    have ht'_nn : ∀ y : smp, 0 ≤ t' y := fun y => by
      have hle : 1 - k * p.2.1 y ≤ r p :=
        le_trans (Finset.le_sup' (f := fun z : smp => 1 - k * p.2.1 z) (Finset.mem_univ y))
          (le_max_right _ _)
      have hmul : k * t' y = 1 - (1 - k * p.2.1 y) / r p := by
        simp only [t']; field_simp [hk_pos.ne', hr_pos.ne']; ring
      have hdiv : (1 - k * p.2.1 y) / r p ≤ 1 := (div_le_one hr_pos).mpr hle
      have hkt : 0 ≤ k * t' y := by linarith
      exact nonneg_of_mul_nonneg_right hkt hk_pos
    have ht'_sum : ∑ y : smp, t' y = 1 := by
      simp only [t', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_div, Finset.sum_sub_distrib, p.2.2.2, hk_card]
      field_simp [hk_pos.ne', hr_pos.ne']; ring
    have hbd : ((⟨s', hs'_mem⟩ : I), (⟨t', ht'_nn, ht'_sum⟩ : FinSimplex smp)) ∈ BdSet := by
      rcases max_choice |2 * (p.1 : ℝ) - 1|
          (Finset.univ.sup' hne fun y : smp => 1 - k * p.2.1 y) with hmax | hmax
      · have heq : r p = |2 * (p.1 : ℝ) - 1| := hmax
        rcases le_or_gt 0 (2 * (p.1 : ℝ) - 1) with hge | hlt
        · rw [abs_of_nonneg hge] at heq
          right; left
          apply Subtype.ext
          change (1 / 2 : ℝ) + ((p.1 : ℝ) - 1 / 2) / r p = 1
          rw [heq]; field_simp [show (2 * (p.1 : ℝ) - 1) ≠ 0 by linarith]; ring
        · rw [abs_of_neg hlt] at heq
          left
          apply Subtype.ext
          change (1 / 2 : ℝ) + ((p.1 : ℝ) - 1 / 2) / r p = 0
          rw [heq]; field_simp [show (2 * (p.1 : ℝ) - 1) ≠ 0 by linarith]; ring
      · obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' hne (fun y : smp => 1 - k * p.2.1 y)
        have heq : r p = 1 - k * p.2.1 y₀ := hmax.trans hy₀
        right; right
        refine ⟨y₀, ?_⟩
        change k⁻¹ + (p.2.1 y₀ - k⁻¹) / r p = 0
        rw [heq]
        have hne0 : 1 - k * p.2.1 y₀ ≠ 0 := by rw [← heq]; exact hr
        field_simp [hk_pos.ne', hne0]; ring
    ⟨(⟨s', hs'_mem⟩, ⟨t', ht'_nn, ht'_sum⟩), hbd⟩
  have hproj_eq_self : ∀ (p : I × FinSimplex smp) (hp : p ∈ BdSet) (hr : r p ≠ 0),
      proj p hr = ⟨p, hp⟩ := by
    intro p hp hr
    have hr1 : r p = 1 := hr_eq_one_of_mem p hp
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (1 / 2 : ℝ) + ((p.1 : ℝ) - 1 / 2) / r p = (p.1 : ℝ)
      rw [hr1, div_one]; ring
    · apply Subtype.ext; ext y
      change k⁻¹ + (p.2.1 y - k⁻¹) / r p = p.2.1 y
      rw [hr1, div_one]; ring
  let Ffun : I × FinSimplex smp → BoundedGL H := fun p =>
    if hr : r p = 0 then 1
    else Ψ (⟨1 - r p, sub_nonneg.mpr (hr_le_one p), by linarith [hr_nonneg p]⟩, proj p hr)
  have hF_cont : Continuous Ffun := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hr0 : r p = 0
    · -- Continuity at `r p = 0` via the generalized tube lemma on `{1} × BdSet`
      rw [ContinuousAt, tendsto_nhds]
      intro U hU_open hFp_mem
      have h1_mem : (1 : BoundedGL H) ∈ U := by simpa [Ffun, hr0] using hFp_mem
      have htube_sub : ({(1 : I)} : Set I) ×ˢ (Set.univ : Set ↥BdSet) ⊆ Ψ ⁻¹' U := by
        rintro ⟨s, b⟩ ⟨hs, _⟩
        dsimp only at hs
        rw [Set.mem_singleton_iff] at hs
        change Ψ (s, b) ∈ U
        rw [hs, Ψ.apply_one]
        exact h1_mem
      obtain ⟨W₁, W₂, hW₁_open, _, h1W₁, hW₂_univ, hprod⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ
          (Ψ.continuous.isOpen_preimage U hU_open) htube_sub
      have h1_in_W₁ : (1 : I) ∈ W₁ := h1W₁ (Set.mem_singleton (1 : I))
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hW₁_open (1 : I) h1_in_W₁
      have hopen : IsOpen { q : I × FinSimplex smp | r q < δ } :=
        isOpen_lt hr_cont continuous_const
      have hp_in : p ∈ { q : I × FinSimplex smp | r q < δ } := by
        change r p < δ; rw [hr0]; exact hδ_pos
      refine Filter.mem_of_superset (hopen.mem_nhds hp_in) ?_
      intro q hq
      change Ffun q ∈ U
      by_cases hqr : r q = 0
      · simp [Ffun, hqr, h1_mem]
      · simp only [Ffun, hqr, ↓reduceDIte]
        have hu_mem : (⟨1 - r q, sub_nonneg.mpr (hr_le_one q), by linarith [hr_nonneg q]⟩ : I) ∈ W₁ := by
          apply hball
          rw [Metric.mem_ball]
          change |1 - r q - 1| < δ
          rw [show (1 - r q - 1 : ℝ) = -(r q) by ring, abs_neg, abs_of_nonneg (hr_nonneg q)]
          exact hq
        exact hprod ⟨hu_mem, hW₂_univ (Set.mem_univ _)⟩
    · -- Continuity on the open set `{ q | r q ≠ 0 }`
      let OpenNZ : Set (I × FinSimplex smp) := { q | r q ≠ 0 }
      have hOpenNZ : IsOpen OpenNZ := isOpen_ne_fun hr_cont continuous_const
      let gLoc : OpenNZ → BoundedGL H := fun q =>
        Ψ (⟨1 - r q.1, sub_nonneg.mpr (hr_le_one q.1), by linarith [hr_nonneg q.1]⟩, proj q.1 q.2)
      have hgLoc_cont : Continuous gLoc := by
        refine Ψ.continuous.comp (Continuous.prodMk ?_ ?_)
        · exact (continuous_const.sub (hr_cont.comp continuous_subtype_val)).subtype_mk _
        · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · refine Continuous.subtype_mk ?_ _
            exact continuous_const.add
              (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
                continuous_const).div (hr_cont.comp continuous_subtype_val) (fun q => q.2))
          · refine Continuous.subtype_mk (continuous_pi fun y => ?_) _
            exact continuous_const.add
              ((((continuous_apply y).comp
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).sub
                continuous_const).div (hr_cont.comp continuous_subtype_val) (fun q => q.2))
      have hev : Ffun =ᶠ[nhds p] fun q => if hq : q ∈ OpenNZ then gLoc ⟨q, hq⟩ else 1 := by
        refine Filter.Eventually.of_forall fun q => ?_
        by_cases hq : r q = 0
        · simp [Ffun, OpenNZ, hq]
        · simp [Ffun, OpenNZ, gLoc, hq]
      rw [continuousAt_congr hev]
      have hca := hgLoc_cont.continuousAt (x := ⟨p, hr0⟩)
      rw [ContinuousAt, tendsto_nhds] at hca ⊢
      intro U hU hpU
      have hpU' : gLoc ⟨p, hr0⟩ ∈ U := by simpa [OpenNZ, hr0] using hpU
      have hmem := hca U hU hpU'
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hmem
      rcases hmem with ⟨V, hV, hVU⟩
      refine Filter.mem_of_superset (Filter.inter_mem hV (hOpenNZ.mem_nhds hr0)) ?_
      rintro q ⟨hqV, hqO⟩
      change (if hq : q ∈ OpenNZ then gLoc ⟨q, hq⟩ else 1) ∈ U
      rw [dif_pos hqO]
      exact hVU hqV
  refine ⟨⟨Ffun, hF_cont⟩, fun p hp => ?_⟩
  have hr1 : r p = 1 := hr_eq_one_of_mem p hp
  have hr_ne : r p ≠ 0 := by rw [hr1]; norm_num
  change Ffun p = fBd ⟨p, hp⟩
  simp only [Ffun, hr_ne, ↓reduceDIte]
  rw [hproj_eq_self p hp hr_ne]
  have hz : (⟨1 - r p, sub_nonneg.mpr (hr_le_one p), by linarith [hr_nonneg p]⟩ : I) = 0 := by
    apply Subtype.ext; change 1 - r p = 0; rw [hr1, sub_self]
  rw [hz, Ψ.apply_zero]
  rfl

/-- A nonempty finite set `smp ⊆ GL(H)` is a simplex of the convex nerve iff its convex hull lies in `GL(H)`. -/
private def IsNerveSimplex {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (smp : Finset (BoundedGL H)) : Prop :=
  smp.Nonempty ∧ ∀ t : FinSimplex smp, IsUnit (∑ y : smp, t.1 y • y.1.1)

private abbrev NerveSimplex (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  { smp : Finset (BoundedGL H) // IsNerveSimplex smp }

private lemma isNerveSimplex_subset {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {τ smp : Finset (BoundedGL H)} (hτsmp : τ ⊆ smp) (hne : τ.Nonempty) (hsmp : IsNerveSimplex smp) :
    IsNerveSimplex τ := by
  classical
  refine ⟨hne, fun t => ?_⟩
  let t' : FinSimplex smp :=
    ⟨fun y => if h : y.1 ∈ τ then t.1 ⟨y.1, h⟩ else 0,
      fun y => by dsimp only; split_ifs; exact t.2.1 _; exact le_rfl, by
        have hsum1 : (∑ y : τ, t.1 y) = ∑ y : smp, (if h : y.1 ∈ τ then t.1 ⟨y.1, h⟩ else 0) := by
          refine Finset.sum_bij_ne_zero (fun (y : τ) _ _ => (⟨y.1, hτsmp y.2⟩ : smp))
            (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro a _ _ b _ _ h; exact Subtype.ext (congrArg (fun z : smp => z.1) h)
          · intro y _ hy
            have hyτ : y.1 ∈ τ := by by_contra hnot; apply hy; simp [hnot]
            exact ⟨⟨y.1, hyτ⟩, Finset.mem_univ _, by simpa [hyτ] using hy, Subtype.ext rfl⟩
          · intro y _ _; simp [y.2]
        rw [← hsum1, t.2.2]⟩
  have hsum : (∑ y : τ, t.1 y • y.1.1) = ∑ y : smp, t'.1 y • y.1.1 := by
    refine Finset.sum_bij_ne_zero (fun (y : τ) _ _ => (⟨y.1, hτsmp y.2⟩ : smp))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ _ b _ _ h; exact Subtype.ext (congrArg (fun z : smp => z.1) h)
    · intro y _ hy
      have hyτ : y.1 ∈ τ := by
        by_contra hnot; apply hy; simp [t', hnot]
      exact ⟨⟨y.1, hyτ⟩, Finset.mem_univ _, by simpa [t', hyτ] using hy, Subtype.ext rfl⟩
    · intro y _ _; simp [t', y.2]
  rw [hsum]
  exact hsmp.2 t'

/-- Geometric realization of the convex nerve of `BoundedGL H`, as a dedicated structure
so its CW topology has no instance diamond with `Subtype`. -/
private structure NerveRealiz (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  toFun : BoundedGL H → ℝ
  prop : ∃ smp : NerveSimplex H,
    (∀ y, 0 ≤ toFun y) ∧ (∀ y, y ∉ smp.1 → toFun y = 0) ∧ ∑ y ∈ smp.1, toFun y = 1

private lemma NerveRealiz.ext {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x y : NerveRealiz H} (h : x.toFun = y.toFun) : x = y := by
  cases x; cases y; congr

open scoped Classical in
private noncomputable def nerveIota {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (smp : NerveSimplex H) (t : FinSimplex smp.1) : NerveRealiz H :=
  ⟨fun y => if h : y ∈ smp.1 then t.1 ⟨y, h⟩ else 0,
   ⟨smp, fun y => by split_ifs; exact t.2.1 _; exact le_rfl,
       fun y hy => by simp [hy],
       by
          have : ∑ y ∈ smp.1, (if h : y ∈ smp.1 then t.1 ⟨y, h⟩ else 0) = ∑ y : smp.1, t.1 y := by
            rw [← Finset.sum_attach smp.1]; refine Finset.sum_congr rfl fun y _ => by simp [y.2]
          rw [this, t.2.2]⟩⟩

private noncomputable instance instTopNerveRealiz {H : Type u} [NormedAddCommGroup H]
    [NormedSpace ℝ H] : TopologicalSpace (NerveRealiz H) :=
  ⨆ smp : NerveSimplex H, TopologicalSpace.coinduced (nerveIota smp) inferInstance

private lemma continuous_nerveIota {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (smp : NerveSimplex H) : Continuous (nerveIota smp) := by
  rw [continuous_def]
  intro U hU
  exact (isOpen_iSup_iff.mp hU) smp

private lemma continuous_of_nerveIota {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Y : Type*} [TopologicalSpace Y] (F : NerveRealiz H → Y)
    (hF : ∀ smp : NerveSimplex H, Continuous (F ∘ nerveIota smp)) : Continuous F := by
  rw [continuous_def]
  intro U hU
  exact isOpen_iSup_iff.mpr fun smp => (hF smp).isOpen_preimage U hU

private lemma continuous_prod_nerve {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Y : Type*} [TopologicalSpace Y] (F : I × NerveRealiz H → Y)
    (hF : ∀ smp : NerveSimplex H, Continuous (fun p : I × FinSimplex smp.1 => F (p.1, nerveIota smp p.2))) :
    Continuous F := by
  have hslice : ∀ z : NerveRealiz H, Continuous (fun s : I => F (s, z)) := by
    intro z
    rcases z.prop with ⟨smp, hnn, hzero, hsum⟩
    let t : FinSimplex smp.1 :=
      ⟨fun y => z.toFun y.1, fun y => hnn y.1, by
        change ∑ y ∈ smp.1.attach, z.toFun y.1 = 1
        rw [Finset.sum_attach smp.1 (fun y => z.toFun y), hsum]⟩
    have hzt : nerveIota smp t = z := by
      classical
      apply NerveRealiz.ext; ext y
      change (if h : y ∈ smp.1 then t.1 ⟨y, h⟩ else 0) = z.toFun y
      split_ifs with hy
      · rfl
      · exact (hzero y hy).symm
    rw [← hzt]
    exact (hF smp).comp (continuous_id.prodMk continuous_const)
  let Fc : NerveRealiz H → C(I, Y) := fun z => ⟨fun s => F (s, z), hslice z⟩
  have hFc_cont : Continuous Fc := by
    apply continuous_of_nerveIota
    intro smp
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hF smp).comp continuous_swap
  have huncurry := ContinuousMap.continuous_uncurry_of_continuous ⟨Fc, hFc_cont⟩
  exact huncurry.comp continuous_swap

/-- Minimal supporting simplex of a point in `NerveRealiz H`. -/
private noncomputable def nerveSupp {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (z : NerveRealiz H) : Finset (BoundedGL H) := by
  classical
  exact (Classical.choose z.prop).1.filter (fun y => z.toFun y ≠ 0)

private lemma mem_nerveSupp_iff {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (z : NerveRealiz H) (y : BoundedGL H) :
    y ∈ nerveSupp z ↔ z.toFun y ≠ 0 := by
  classical
  have hspec := Classical.choose_spec z.prop
  simp only [nerveSupp, Finset.mem_filter, and_iff_right_iff_imp]
  intro hne
  by_contra hnot
  exact hne (hspec.2.1 y hnot)

private lemma nerveSupp_isSimplex {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (z : NerveRealiz H) : IsNerveSimplex (nerveSupp z) := by
  classical
  have hspec := Classical.choose_spec z.prop
  have hsub : nerveSupp z ⊆ (Classical.choose z.prop).1 := Finset.filter_subset _ _
  have hne : (nerveSupp z).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ y ∈ (Classical.choose z.prop).1, z.toFun y = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      by_contra hne0
      have hmem : y ∈ nerveSupp z := (mem_nerveSupp_iff z y).mpr hne0
      rw [hemp] at hmem; exact Finset.notMem_empty y hmem
    linarith [hspec.2.2]
  exact isNerveSimplex_subset hsub hne (Classical.choose z.prop).2

private lemma nerveSupp_nerveIota_subset {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (smp : NerveSimplex H) (t : FinSimplex smp.1) :
    nerveSupp (nerveIota smp t) ⊆ smp.1 := by
  classical
  intro y hy
  rw [mem_nerveSupp_iff] at hy
  by_contra hnot
  exact hy (by simp [nerveIota, hnot])

private lemma nerveSupp_nerveIota_eq_iff {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (smp : NerveSimplex H) (t : FinSimplex smp.1) :
    nerveSupp (nerveIota smp t) = smp.1 ↔ ∀ y : smp.1, t.1 y ≠ 0 := by
  classical
  constructor
  · intro heq y
    have hy : y.1 ∈ nerveSupp (nerveIota smp t) := heq.symm ▸ y.2
    rw [mem_nerveSupp_iff] at hy
    simpa [nerveIota, y.2] using hy
  · intro hall
    apply Finset.Subset.antisymm (nerveSupp_nerveIota_subset smp t)
    intro y hy
    rw [mem_nerveSupp_iff]
    simpa [nerveIota, hy] using hall ⟨y, hy⟩

/-- Full Kuiper's theorem: `BoundedGL H` is contractible for any infinite-dimensional separable
real Hilbert space `H`. -/
theorem kuiper_contractible {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    ContractibleSpace (BoundedGL H) := by
  classical
  haveI : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  -- Step 1: Open cover `W y` of `BoundedGL H` and locally finite partition of unity `ρ`
  let W : BoundedGL H → Set (BoundedGL H) :=
    fun y => { x : BoundedGL H | ‖x.1 - y.1‖ < (1 / 3 : ℝ) * ‖y⁻¹.1‖⁻¹ }
  have hW_open : ∀ y : BoundedGL H, IsOpen (W y) := fun y =>
    isOpen_lt ((Units.isOpenEmbedding_val.continuous.sub continuous_const).norm) continuous_const
  have hW_mem : ∀ y : BoundedGL H, y ∈ W y := fun y => by
    change ‖y.1 - y.1‖ < (1 / 3 : ℝ) * ‖y⁻¹.1‖⁻¹
    rw [sub_self, norm_zero]
    have hpos : 0 < ‖y⁻¹.1‖ := by
      rw [norm_pos_iff]; intro h0
      have h1 : (1 : H →L[ℝ] H) = 0 := by
        calc (1 : H →L[ℝ] H) = y⁻¹.1 * y.1 := y.inv_mul.symm
          _ = 0 * y.1 := by rw [h0]
          _ = 0 := zero_mul _
      exact one_ne_zero h1
    positivity
  -- Transfer partition of unity from the metric subspace `{ T : H →L[ℝ] H // IsUnit T }`
  let UnitSub := { T : H →L[ℝ] H // IsUnit T }
  let eG : BoundedGL H ≃ₜ UnitSub :=
    { toFun := fun x => ⟨x.1, x.isUnit⟩
      invFun := fun u => u.2.unit
      left_inv := fun x => Units.ext (x.isUnit.unit_spec)
      right_inv := fun u => Subtype.ext u.2.unit_spec
      continuous_toFun := Units.isOpenEmbedding_val.continuous.subtype_mk _
      continuous_invFun := by
        rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
        change Continuous (fun u : UnitSub => u.2.unit.1)
        have heq : (fun u : UnitSub => u.2.unit.1) = fun u => u.1 := funext fun u => u.2.unit_spec
        rw [heq]; exact continuous_subtype_val }
  let W' : BoundedGL H → Set UnitSub := fun y => eG.symm ⁻¹' (W y)
  have hW'_open : ∀ y, IsOpen (W' y) := fun y => (hW_open y).preimage eG.symm.continuous
  have hW'_cover : (Set.univ : Set UnitSub) ⊆ ⋃ y, W' y := by
    intro u _
    exact Set.mem_iUnion.mpr ⟨eG.symm u, hW_mem (eG.symm u)⟩
  obtain ⟨ρ', hρ'_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W' hW'_open hW'_cover
  let eGC : C(BoundedGL H, UnitSub) := ⟨eG, eG.continuous⟩
  let ρ : BoundedGL H → C(BoundedGL H, ℝ) := fun y => (ρ' y).comp eGC
  have hρ_nn : ∀ y x, 0 ≤ ρ y x := fun y x => ρ'.nonneg y (eG x)
  have hρ_sum : ∀ x, ∑ᶠ y, ρ y x = 1 := fun x => ρ'.sum_eq_one (Set.mem_univ (eG x))
  have hρ_locfin : LocallyFinite (fun y => Function.support (ρ y)) := by
    intro x
    obtain ⟨U, hUx, hUfin⟩ := ρ'.locallyFinite (eG x)
    refine ⟨eG ⁻¹' U, eG.continuous.continuousAt.preimage_mem_nhds hUx, ?_⟩
    refine hUfin.subset ?_
    intro y ⟨z, hzU, hzS⟩
    exact ⟨eG z, hzU, hzS⟩
  have hρ_sub : ∀ y, tsupport (ρ y) ⊆ W y := by
    intro y x hx
    have h1 : tsupport (ρ y) = eG ⁻¹' tsupport (ρ' y) := by
      unfold tsupport
      have hsup : Function.support (ρ y) = eG ⁻¹' Function.support (ρ' y) := rfl
      rw [hsup, eG.preimage_closure]
    rw [h1] at hx
    have h2 : eG x ∈ W' y := hρ'_sub y hx
    change eG.symm (eG x) ∈ W y at h2
    rwa [eG.symm_apply_apply] at h2
  -- Step 2: Evaluation map `q : C(NerveRealiz H, BoundedGL H)`
  have hq_unit : ∀ z : NerveRealiz H, IsUnit (∑ᶠ y : BoundedGL H, z.toFun y • y.1) := by
    intro z
    rcases z.prop with ⟨smp, hnn, hzero, hsum⟩
    let t : FinSimplex smp.1 :=
      ⟨fun y => z.toFun y.1, fun y => hnn y.1, by
        change ∑ y ∈ smp.1.attach, z.toFun y.1 = 1
        rw [Finset.sum_attach smp.1 (fun y => z.toFun y), hsum]⟩
    have hfeq : (∑ᶠ y : BoundedGL H, z.toFun y • y.1) = ∑ y : smp.1, t.1 y • y.1.1 := by
      rw [finsum_eq_sum_of_support_subset _ (s := smp.1) (by
        intro y hy; by_contra hnot; exact hy (by simp [hzero y hnot]))]
      rw [← Finset.sum_attach smp.1]; rfl
    rw [hfeq]
    exact smp.2.2 t
  let qFun : NerveRealiz H → BoundedGL H := fun z => (hq_unit z).unit
  have hq_val : ∀ z : NerveRealiz H, (qFun z).1 = ∑ᶠ y : BoundedGL H, z.toFun y • y.1 :=
    fun z => (hq_unit z).unit_spec
  have hq_iota_val : ∀ (smp : NerveSimplex H) (t : FinSimplex smp.1),
      (qFun (nerveIota smp t)).1 = ∑ y : smp.1, t.1 y • y.1.1 := by
    intro smp t
    rw [hq_val]
    rw [finsum_eq_sum_of_support_subset _ (s := smp.1) (by
      intro y hy
      by_contra hnot
      have h0 : (nerveIota smp t).toFun y = 0 := dif_neg hnot
      exact hy (by simp [h0]))]
    rw [← Finset.sum_attach smp.1]
    refine Finset.sum_congr rfl fun y _ => by
      have h1 : (nerveIota smp t).toFun y.1 = t.1 y := dif_pos y.2
      rw [h1]
  have hq_cont : Continuous qFun := by
    apply continuous_of_nerveIota
    intro smp
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    have heq : (Units.val ∘ (qFun ∘ nerveIota smp)) = fun t : FinSimplex smp.1 => ∑ y : smp.1, t.1 y • y.1.1 :=
      funext (hq_iota_val smp)
    rw [heq]
    exact continuous_finset_sum _ fun y _ =>
      ((continuous_apply y).comp continuous_subtype_val).smul continuous_const
  let q : C(NerveRealiz H, BoundedGL H) := ⟨qFun, hq_cont⟩
  -- Step 3: Nerve map `p : C(BoundedGL H, NerveRealiz H)` and homotopy `id ≃ q ∘ p`
  have hp_local : ∀ x : BoundedGL H, ∃ (V : Set (BoundedGL H)) (smp : NerveSimplex H),
      IsOpen V ∧ x ∈ V ∧
      (∀ y ∈ smp.1, x ∈ W y) ∧
      (∀ x' ∈ V, ∀ y, y ∉ smp.1 → ρ y x' = 0) := by
    intro x
    obtain ⟨U, hUx, hUfin⟩ := hρ_locfin x
    obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hUx
    let S : Finset (BoundedGL H) := hUfin.toFinset
    let S_out : Finset (BoundedGL H) := S.filter (fun y => x ∉ tsupport (ρ y))
    let smp_set : Finset (BoundedGL H) := S.filter (fun y => x ∈ tsupport (ρ y))
    let V : Set (BoundedGL H) := U₀ ∩ ⋂ y ∈ S_out, (tsupport (ρ y))ᶜ
    have hV_open : IsOpen V :=
      hU₀_open.inter (isOpen_biInter_finset fun y _ => (isClosed_tsupport (ρ y)).isOpen_compl)
    have hxV : x ∈ V := by
      refine ⟨hxU₀, Set.mem_iInter₂.mpr fun y hy => ?_⟩
      exact (Finset.mem_filter.mp hy).2
    have hsmp_W : ∀ y ∈ smp_set, x ∈ W y := fun y hy => hρ_sub y (Finset.mem_filter.mp hy).2
    have hV_zero : ∀ x' ∈ V, ∀ y, y ∉ smp_set → ρ y x' = 0 := by
      intro x' hx' y hnot
      by_contra hne
      have hyS : y ∈ S := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨x', hne, hU₀_sub hx'.1⟩
      have hxts : x ∈ tsupport (ρ y) := by
        by_contra hnot_ts
        have hyOut : y ∈ S_out := Finset.mem_filter.mpr ⟨hyS, hnot_ts⟩
        have hcomp : x' ∈ (tsupport (ρ y))ᶜ := Set.mem_iInter₂.mp hx'.2 y hyOut
        exact hcomp (subset_closure hne)
      exact hnot (Finset.mem_filter.mpr ⟨hyS, hxts⟩)
    have hsmp_ne : smp_set.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ᶠ y, ρ y x = 0 := by
        rw [finsum_eq_zero_of_forall_eq_zero]
        intro y; exact hV_zero x hxV y (by simp [hemp])
      linarith [hρ_sum x]
    have hsmp_simplex : IsNerveSimplex smp_set := by
      refine ⟨hsmp_ne, fun t => ?_⟩
      apply isUnit_of_norm_inv_mul_sub_lt_one x
      have hsub : (∑ y : smp_set, t.1 y • y.1.1) - x.1 = ∑ y : smp_set, t.1 y • (y.1.1 - x.1) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, t.2.2, one_smul]
      rw [hsub, Finset.mul_sum]
      have hle : ‖∑ y : smp_set, x⁻¹.1 * (t.1 y • (y.1.1 - x.1))‖ ≤ (1 / 2 : ℝ) := by
        calc ‖∑ y : smp_set, x⁻¹.1 * (t.1 y • (y.1.1 - x.1))‖
            ≤ ∑ y : smp_set, ‖x⁻¹.1 * (t.1 y • (y.1.1 - x.1))‖ := norm_sum_le _ _
          _ ≤ ∑ y : smp_set, t.1 y * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [mul_smul_comm, norm_smul, Real.norm_of_nonneg (t.2.1 y)]
              exact mul_le_mul_of_nonneg_left (norm_inv_mul_sub_le_half x y.1 (hsmp_W y.1 y.2))
                (t.2.1 y)
          _ = 1 / 2 := by rw [← Finset.sum_mul, t.2.2, one_mul]
      linarith
    exact ⟨V, ⟨smp_set, hsmp_simplex⟩, hV_open, hxV, hsmp_W, hV_zero⟩
  let pFun : BoundedGL H → NerveRealiz H := fun x =>
    ⟨fun y => ρ y x, by
      obtain ⟨V, smp, _, hxV, _, hV_zero⟩ := hp_local x
      refine ⟨smp, fun y => hρ_nn y x, fun y hy => hV_zero x hxV y hy, ?_⟩
      have h1 := hρ_sum x
      rwa [finsum_eq_sum_of_support_subset _ (s := smp.1) (fun y hy => by
        by_contra hnot; exact hy (hV_zero x hxV y hnot))] at h1⟩
  have hp_cont : Continuous pFun := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨V, smp, hV_open, hxV, _, hV_zero⟩ := hp_local x
    let pLoc : V → FinSimplex smp.1 := fun x' =>
      ⟨fun y => ρ y.1 x'.1, fun y => hρ_nn y.1 x'.1, by
        have h1 := hρ_sum x'.1
        rw [finsum_eq_sum_of_support_subset _ (s := smp.1) (fun y hy => by
          by_contra hnot; exact hy (hV_zero x'.1 x'.2 y hnot))] at h1
        change ∑ y ∈ smp.1.attach, ρ y.1 x'.1 = 1
        rwa [Finset.sum_attach smp.1 (fun y => ρ y x'.1)]⟩
    have hpLoc_cont : Continuous pLoc :=
      Continuous.subtype_mk (continuous_pi fun (y : smp.1) => (ρ y.1).continuous.comp continuous_subtype_val) _
    have hcomp_cont : Continuous (nerveIota smp ∘ pLoc) := (continuous_nerveIota smp).comp hpLoc_cont
    have heq_on : ∀ x' : V, pFun x'.1 = nerveIota smp (pLoc x') := by
      intro x'
      apply NerveRealiz.ext; ext y
      change ρ y x'.1 = if h : y ∈ smp.1 then ρ y x'.1 else 0
      split_ifs with hy
      · rfl
      · exact hV_zero x'.1 x'.2 y hy
    have hca := hcomp_cont.continuousAt (x := ⟨x, hxV⟩)
    rw [ContinuousAt, tendsto_nhds] at hca ⊢
    intro U hU hpxU
    have hpxU' : (nerveIota smp ∘ pLoc) ⟨x, hxV⟩ ∈ U := by
      change nerveIota smp (pLoc ⟨x, hxV⟩) ∈ U
      rwa [← heq_on ⟨x, hxV⟩]
    have hmem := hca U hU hpxU'
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hmem
    rcases hmem with ⟨W₀, hW₀, hWU⟩
    refine Filter.mem_of_superset (Filter.inter_mem hW₀ (hV_open.mem_nhds hxV)) ?_
    rintro x' ⟨hx'W, hx'V⟩
    change pFun x' ∈ U
    rw [heq_on ⟨x', hx'V⟩]
    exact hWU hx'W
  let p : C(BoundedGL H, NerveRealiz H) := ⟨pFun, hp_cont⟩
  -- Straight-line homotopy `ContinuousMap.id (BoundedGL H) ≃ q.comp p`
  have hid_hom_qp : (ContinuousMap.id (BoundedGL H)).Homotopic (q.comp p) := by
    have hseg : ∀ (s : I) (x : BoundedGL H),
        IsUnit ((1 - (s : ℝ)) • x.1 + (s : ℝ) • (q (p x)).1) := by
      intro s x
      obtain ⟨V, smp, _, hxV, hsmp_W, hV_zero⟩ := hp_local x
      apply isUnit_of_norm_inv_mul_sub_lt_one x
      have hqpx : (q (p x)).1 = ∑ y ∈ smp.1, ρ y x • y.1 := by
        change (qFun (p x)).1 = _
        rw [hq_val (p x)]
        exact finsum_eq_sum_of_support_subset _ (s := smp.1) (fun y hy => by
          by_contra hnot; exact hy (by simp [p, pFun, hV_zero x hxV y hnot]))
      have hsum1 : ∑ y ∈ smp.1, ρ y x = 1 := by
        have h1 := hρ_sum x
        rwa [finsum_eq_sum_of_support_subset _ (s := smp.1) (fun y hy => by
          by_contra hnot; exact hy (hV_zero x hxV y hnot))] at h1
      have hsub : (1 - (s : ℝ)) • x.1 + (s : ℝ) • (q (p x)).1 - x.1 =
          (s : ℝ) • ∑ y ∈ smp.1, ρ y x • (y.1 - x.1) := by
        rw [hqpx]
        have h1 : (∑ y ∈ smp.1, ρ y x • y.1) - x.1 = ∑ y ∈ smp.1, ρ y x • (y.1 - x.1) := by
          simp only [smul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_smul, hsum1, one_smul]
        rw [← h1, sub_smul, one_smul]; module
      rw [hsub, mul_smul_comm, norm_smul, Real.norm_of_nonneg s.2.1, Finset.mul_sum]
      have hle : ‖∑ y ∈ smp.1, x⁻¹.1 * (ρ y x • (y.1 - x.1))‖ ≤ (1 / 2 : ℝ) := by
        calc ‖∑ y ∈ smp.1, x⁻¹.1 * (ρ y x • (y.1 - x.1))‖
            ≤ ∑ y ∈ smp.1, ‖x⁻¹.1 * (ρ y x • (y.1 - x.1))‖ := norm_sum_le _ _
          _ ≤ ∑ y ∈ smp.1, ρ y x * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun y hy => ?_
              rw [mul_smul_comm, norm_smul, Real.norm_of_nonneg (hρ_nn y x)]
              exact mul_le_mul_of_nonneg_left (norm_inv_mul_sub_le_half x y (hsmp_W y hy)) (hρ_nn y x)
          _ = 1 / 2 := by rw [← Finset.sum_mul, hsum1, one_mul]
      calc (s : ℝ) * ‖∑ y ∈ smp.1, x⁻¹.1 * (ρ y x • (y.1 - x.1))‖
          ≤ 1 * (1 / 2 : ℝ) := mul_le_mul s.2.2 hle (norm_nonneg _) zero_le_one
        _ < 1 := by norm_num
    refine ⟨{
      toFun := fun a => (hseg a.1 a.2).unit
      continuous_toFun := by
        rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
        change Continuous (fun a : I × BoundedGL H => (hseg a.1 a.2).unit.1)
        have heq : (fun a : I × BoundedGL H => (hseg a.1 a.2).unit.1) =
            fun a => (1 - (a.1 : ℝ)) • a.2.1 + (a.1 : ℝ) • (q (p a.2)).1 :=
          funext fun a => (hseg a.1 a.2).unit_spec
        rw [heq]
        have hs : Continuous (fun a : I × BoundedGL H => (a.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hx : Continuous (fun a : I × BoundedGL H => a.2.1) :=
          Units.isOpenEmbedding_val.continuous.comp continuous_snd
        have hqp : Continuous (fun a : I × BoundedGL H => (q (p a.2)).1) :=
          Units.isOpenEmbedding_val.continuous.comp ((q.continuous.comp p.continuous).comp continuous_snd)
        exact ((continuous_const.sub hs).smul hx).add (hs.smul hqp)
      map_zero_left := fun x => by
        apply Units.ext; change (hseg 0 x).unit.1 = x.1; rw [IsUnit.unit_spec]; simp
      map_one_left := fun x => by
        apply Units.ext; change (hseg 1 x).unit.1 = (q (p x)).1; rw [IsUnit.unit_spec]; simp }⟩
  -- Step 4: Skeleton induction (`Nat.rec`) to prove `q.Homotopic (ContinuousMap.const _ 1)`
  let Level (n : ℕ) :=
    { F : I × NerveRealiz H → BoundedGL H //
      (∀ z, (nerveSupp z).card ≤ n + 1 → F (0, z) = q z) ∧
      (∀ z, (nerveSupp z).card ≤ n + 1 → F (1, z) = 1) ∧
      (∀ smp : NerveSimplex H, smp.1.card ≤ n + 1 →
        Continuous (fun a : I × FinSimplex smp.1 => F (a.1, nerveIota smp a.2))) }
  -- Base case `n = 0`: contract each vertex `y : BoundedGL H` to `1` via `compact_kuiper` on `Unit`
  have hvertex_path : ∀ y : BoundedGL H, ∃ γ : C(I, BoundedGL H), γ 0 = y ∧ γ 1 = 1 := by
    intro y
    obtain ⟨Ψ⟩ := compact_kuiper hinf (ContinuousMap.const Unit y)
    exact ⟨⟨fun s => Ψ (s, ()), Ψ.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      Ψ.apply_zero (), Ψ.apply_one ()⟩
  choose γ hγ0 hγ1 using hvertex_path
  let baseLevel : Level 0 :=
    ⟨fun a => if h : ∃ y : BoundedGL H, a.2.toFun y = 1 then γ (Classical.choose h) a.1 else 1,
     by
      have hcard1 : ∀ z : NerveRealiz H, (nerveSupp z).card ≤ 1 →
          ∃ y : BoundedGL H, nerveSupp z = {y} ∧ z.toFun y = 1 ∧ q z = y := by
        intro z hle
        have hne : (nerveSupp z).Nonempty := (nerveSupp_isSimplex z).1
        have hcard_eq : (nerveSupp z).card = 1 := le_antisymm hle (Finset.card_pos.mpr hne)
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard_eq
        have hsum1 : z.toFun y = 1 := by
          rcases z.prop with ⟨smp, _, hzero, hsum⟩
          have hsub : nerveSupp z ⊆ smp.1 := fun w hw => by
            by_contra hnot; exact ((mem_nerveSupp_iff z w).mp hw) (hzero w hnot)
          have hsum_eq : ∑ w ∈ nerveSupp z, z.toFun w = ∑ w ∈ smp.1, z.toFun w := by
            refine Finset.sum_subset hsub fun w _ hnot => ?_
            by_contra hne0; exact hnot ((mem_nerveSupp_iff z w).mpr hne0)
          rw [hy, Finset.sum_singleton] at hsum_eq
          exact hsum_eq.trans hsum
        have hqz : q z = y := by
          apply Units.ext
          change (qFun z).1 = y.1
          rw [hq_val z]
          rw [finsum_eq_sum_of_support_subset _ (s := {y}) (fun w hw => by
            have hw' : w ∈ nerveSupp z := (mem_nerveSupp_iff z w).mpr (fun h0 => hw (by simp [h0]))
            rwa [hy] at hw')]
          simp [hsum1]
        exact ⟨y, hy, hsum1, hqz⟩
      have hex_unique : ∀ (z : NerveRealiz H) (y : BoundedGL H),
          nerveSupp z = {y} → z.toFun y = 1 →
          ∀ (h : ∃ w, z.toFun w = 1), Classical.choose h = y := by
        intro z y hy _ h
        have hmem : Classical.choose h ∈ nerveSupp z :=
          (mem_nerveSupp_iff z _).mpr (by rw [Classical.choose_spec h]; norm_num)
        rw [hy, Finset.mem_singleton] at hmem
        exact hmem
      refine ⟨?_, ?_, ?_⟩
      · intro z hle
        obtain ⟨y, hy, h1, hqz⟩ := hcard1 z hle
        have hex : ∃ w, z.toFun w = 1 := ⟨y, h1⟩
        simp only [hex, ↓reduceDIte]
        rw [hex_unique z y hy h1 hex, hγ0, hqz]
      · intro z hle
        obtain ⟨y, hy, h1, _⟩ := hcard1 z hle
        have hex : ∃ w, z.toFun w = 1 := ⟨y, h1⟩
        simp only [hex, ↓reduceDIte]
        rw [hex_unique z y hy h1 hex, hγ1]
      · intro smp hle
        have hcard_eq : smp.1.card = 1 := le_antisymm hle (Finset.card_pos.mpr smp.2.1)
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard_eq
        have heq : (fun a : I × FinSimplex smp.1 =>
            if h : ∃ w : BoundedGL H, (nerveIota smp a.2).toFun w = 1
            then γ (Classical.choose h) a.1 else 1) = fun a => γ y a.1 := by
          funext a
          have hsupp : nerveSupp (nerveIota smp a.2) = {y} := by
            have hsub : nerveSupp (nerveIota smp a.2) ⊆ {y} := fun w hw =>
              hy ▸ nerveSupp_nerveIota_subset smp a.2 hw
            have hne := (nerveSupp_isSimplex (nerveIota smp a.2)).1
            obtain ⟨w, hw⟩ := hne
            have hwy : w = y := Finset.mem_singleton.mp (hsub hw)
            exact Finset.Subset.antisymm hsub (by simp [← hwy, hw])
          have h1 : (nerveIota smp a.2).toFun y = 1 := by
            obtain ⟨w, hw, hw1, _⟩ := hcard1 (nerveIota smp a.2) (by rw [hsupp]; simp)
            have : w = y := by
              have : w ∈ ({y} : Finset (BoundedGL H)) := hsupp ▸ (hw ▸ Finset.mem_singleton_self w)
              exact Finset.mem_singleton.mp this
            rwa [← this]
          have hex : ∃ w, (nerveIota smp a.2).toFun w = 1 := ⟨y, h1⟩
          simp only [hex, ↓reduceDIte]
          rw [hex_unique (nerveIota smp a.2) y hsupp h1 hex]
        rw [heq]
        exact (γ y).continuous.comp continuous_fst⟩
  -- Inductive step `n → n + 1`: extend `H_n` from boundary of every `(n+1)`-simplex via `extend_simplex_homotopy`
  let stepLevel : ∀ (n : ℕ) (L : Level n),
      { L' : Level (n + 1) // ∀ s z, (nerveSupp z).card ≤ n + 1 → L'.1 (s, z) = L.1 (s, z) } := by
    intro n L
    -- For every `(n+1)`-simplex `smp` (`smp.1.card = n + 2`), build its extension `Fsmp : C(I × FinSimplex smp.1, BoundedGL H)`
    have hex_ext : ∀ (smp : NerveSimplex H), smp.1.card = n + 2 →
        ∃ F : C(I × FinSimplex smp.1, BoundedGL H),
          (∀ t, F (0, t) = q (nerveIota smp t)) ∧
          (∀ t, F (1, t) = 1) ∧
          (∀ (s : I) (t : FinSimplex smp.1), (∃ y : smp.1, t.1 y = 0) →
            F (s, t) = L.1 (s, nerveIota smp t)) := by
      intro smp hcard
      let BdSet : Set (I × FinSimplex smp.1) := { a | a.1 = 0 ∨ a.1 = 1 ∨ ∃ y : smp.1, a.2.1 y = 0 }
      let fBdFun : I × FinSimplex smp.1 → BoundedGL H := fun a =>
        if a.1 = 0 then q (nerveIota smp a.2)
        else if a.1 = 1 then 1
        else L.1 (a.1, nerveIota smp a.2)
      have hface_card : ∀ (t : FinSimplex smp.1) (y : smp.1), t.1 y = 0 →
          (nerveSupp (nerveIota smp t)).card ≤ n + 1 := by
        intro t y hy
        have hsub : nerveSupp (nerveIota smp t) ⊆ smp.1.erase y.1 := by
          intro w hw
          refine Finset.mem_erase.mpr ⟨?_, nerveSupp_nerveIota_subset smp t hw⟩
          intro hwy
          have hne := (mem_nerveSupp_iff (nerveIota smp t) w).mp hw
          rw [hwy] at hne
          exact hne (by simp [nerveIota, y.2, hy])
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem y.2, hcard] at hle
        exact hle
      have hfBd_eq_L : ∀ (a : I × FinSimplex smp.1) (y : smp.1), a.2.1 y = 0 →
          fBdFun a = L.1 (a.1, nerveIota smp a.2) := by
        intro a y hy
        have hle := hface_card a.2 y hy
        simp only [fBdFun]
        split_ifs with h0 h1
        · rw [h0, L.2.1 _ hle]
        · rw [h1, L.2.2.1 _ hle]
        · rfl
      have hfBd_cont : Continuous (fun b : ↥BdSet => fBdFun b.1) := by
        change Continuous (Set.domRestrict BdSet fBdFun)
        rw [← continuousOn_iff_continuous_domRestrict]
        have hBd_eq : BdSet =
            ({ a : I × FinSimplex smp.1 | a.1 = 0 } ∪ { a : I × FinSimplex smp.1 | a.1 = 1 }) ∪
              ⋃ y : smp.1, { a : I × FinSimplex smp.1 | a.2.1 y = 0 } := by
          ext a; simp [BdSet, or_assoc]
        rw [hBd_eq]
        have hC0 : IsClosed { a : I × FinSimplex smp.1 | a.1 = 0 } :=
          isClosed_eq continuous_fst continuous_const
        have hC1 : IsClosed { a : I × FinSimplex smp.1 | a.1 = 1 } :=
          isClosed_eq continuous_fst continuous_const
        have hCy : ∀ y : smp.1, IsClosed { a : I × FinSimplex smp.1 | a.2.1 y = 0 } := fun y =>
          isClosed_eq ((continuous_apply y).comp (continuous_subtype_val.comp continuous_snd))
            continuous_const
        refine ContinuousOn.union_of_isClosed ?_ ?_ (hC0.union hC1) (isClosed_iUnion_of_finite hCy)
        · refine ContinuousOn.union_of_isClosed ?_ ?_ hC0 hC1
          · refine ((q.continuous.comp ((continuous_nerveIota smp).comp continuous_snd)).continuousOn).congr ?_
            intro a ha; simp [fBdFun, show a.1 = 0 from ha]
          · refine (continuous_const (y := (1 : BoundedGL H))).continuousOn.congr ?_
            intro a ha
            have h1 : a.1 = 1 := ha
            have h0 : a.1 ≠ 0 := by rw [h1]; exact one_ne_zero
            simp [fBdFun, h1, h0]
        · refine (locallyFinite_of_finite _).continuousOn_iUnion hCy fun y => ?_
          let τset : Finset (BoundedGL H) := smp.1.erase y.1
          have hτ_card : τset.card = n + 1 := by rw [Finset.card_erase_of_mem y.2, hcard]; omega
          have hτ_ne : τset.Nonempty := Finset.card_pos.mp (by omega)
          let τ : NerveSimplex H := ⟨τset, isNerveSimplex_subset (Finset.erase_subset _ _) hτ_ne smp.2⟩
          have hLτ : Continuous (fun a : I × FinSimplex τ.1 => L.1 (a.1, nerveIota τ a.2)) :=
            L.2.2.2 τ (le_of_eq hτ_card)
          let restrictFace : { a : I × FinSimplex smp.1 // a.2.1 y = 0 } → I × FinSimplex τ.1 :=
            fun a => (a.1.1, ⟨fun w => a.1.2.1 ⟨w.1, Finset.mem_of_mem_erase w.2⟩,
              fun w => a.1.2.2.1 _, by
                have hsum := a.1.2.2.2
                have h1 : ∑ w : smp.1, a.1.2.1 w =
                    a.1.2.1 y + ∑ w ∈ Finset.univ.erase y, a.1.2.1 w :=
                  (Finset.add_sum_erase Finset.univ a.1.2.1 (Finset.mem_univ y)).symm
                rw [a.2, zero_add] at h1
                have h2 : ∑ w : τ.1, a.1.2.1 ⟨w.1, Finset.mem_of_mem_erase w.2⟩ =
                    ∑ w ∈ Finset.univ.erase y, a.1.2.1 w := by
                  refine Finset.sum_bij (fun (w : τ.1) _ => (⟨w.1, Finset.mem_of_mem_erase w.2⟩ : smp.1))
                    (fun w _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp w.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
                    (fun a _ b _ h => Subtype.ext (congrArg (fun z : smp.1 => z.1) h))
                    (fun w hw => ⟨⟨w.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h), w.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
                    (fun _ _ => rfl)
                linarith⟩)
          have hrf_cont : Continuous restrictFace := by
            have ha_cont : Continuous (fun a : { a : I × FinSimplex smp.1 // a.2.1 y = 0 } => a.1) :=
              continuous_subtype_val
            refine (continuous_fst.comp ha_cont).prodMk ?_
            refine Continuous.subtype_mk (continuous_pi fun (w : τ.1) => ?_) _
            exact (continuous_apply (⟨w.1, Finset.mem_of_mem_erase w.2⟩ : smp.1)).comp
              (continuous_subtype_val.comp (continuous_snd.comp ha_cont))
          rw [continuousOn_iff_continuous_domRestrict]
          have heq_face : Set.domRestrict { a : I × FinSimplex smp.1 | a.2.1 y = 0 } fBdFun =
              (fun a : I × FinSimplex τ.1 => L.1 (a.1, nerveIota τ a.2)) ∘ restrictFace := by
            funext a
            change fBdFun a.1 = L.1 (a.1.1, nerveIota τ (restrictFace a).2)
            rw [hfBd_eq_L a.1 y a.2]
            apply congrArg (fun z => L.1 (a.1.1, z))
            apply NerveRealiz.ext; ext w
            change (if h : w ∈ smp.1 then a.1.2.1 ⟨w, h⟩ else 0) =
              if h : w ∈ τ.1 then a.1.2.1 ⟨w, Finset.mem_of_mem_erase h⟩ else 0
            by_cases hw : w = y.1
            · rw [hw]
              have hnot : y.1 ∉ τ.1 := Finset.notMem_erase y.1 smp.1
              rw [dif_pos y.2, dif_neg hnot]
              exact a.2
            · by_cases hwsmp : w ∈ smp.1
              · have hwτ : w ∈ τ.1 := Finset.mem_erase.mpr ⟨hw, hwsmp⟩
                simp [hwsmp, hwτ]
              · have hwτ : w ∉ τ.1 := fun h => hwsmp (Finset.mem_of_mem_erase h)
                simp [hwsmp, hwτ]
          rw [heq_face]
          exact hLτ.comp hrf_cont
      obtain ⟨F, hF⟩ := extend_simplex_homotopy hinf smp.1 (by omega)
        (fun b => fBdFun b.1) hfBd_cont
      refine ⟨F, fun t => ?_, fun t => ?_, fun s t ⟨y, hy⟩ => ?_⟩
      · rw [hF (0, t) (Or.inl rfl)]; simp [fBdFun]
      · rw [hF (1, t) (Or.inr (Or.inl rfl))]; simp [fBdFun]
      · rw [hF (s, t) (Or.inr (Or.inr ⟨y, hy⟩))]; exact hfBd_eq_L (s, t) y hy
    let Fext (smp : NerveSimplex H) (hcard : smp.1.card = n + 2) : C(I × FinSimplex smp.1, BoundedGL H) :=
      Classical.choose (hex_ext smp hcard)
    have hFext_spec (smp : NerveSimplex H) (hcard : smp.1.card = n + 2) :=
      Classical.choose_spec (hex_ext smp hcard)
    let toSimp (z : NerveRealiz H) : FinSimplex (nerveSupp z) :=
      ⟨fun y => z.toFun y.1, fun y => (Classical.choose_spec z.prop).1 y.1, by
        rcases z.prop with ⟨smp, _, hzero, hsum⟩
        have hsub : nerveSupp z ⊆ smp.1 := fun w hw => by
          by_contra hnot; exact ((mem_nerveSupp_iff z w).mp hw) (hzero w hnot)
        have h1 : ∑ w ∈ nerveSupp z, z.toFun w = ∑ w ∈ smp.1, z.toFun w :=
          Finset.sum_subset hsub fun w _ hnot => by
            by_contra hne0; exact hnot ((mem_nerveSupp_iff z w).mpr hne0)
        change ∑ w ∈ (nerveSupp z).attach, z.toFun w.1 = 1
        rw [Finset.sum_attach (nerveSupp z) (fun w => z.toFun w), h1, hsum]⟩
    have hiota_toSimp : ∀ z : NerveRealiz H,
        nerveIota ⟨nerveSupp z, nerveSupp_isSimplex z⟩ (toSimp z) = z := by
      intro z
      apply NerveRealiz.ext; ext y
      change (if h : y ∈ nerveSupp z then z.toFun y else 0) = z.toFun y
      split_ifs with hy
      · rfl
      · by_contra hne; exact hy ((mem_nerveSupp_iff z y).mpr (Ne.symm hne))
    let H' : I × NerveRealiz H → BoundedGL H := fun a =>
      if _ : (nerveSupp a.2).card ≤ n + 1 then L.1 a
      else if h2 : (nerveSupp a.2).card = n + 2 then
        Fext ⟨nerveSupp a.2, nerveSupp_isSimplex a.2⟩ h2 (a.1, toSimp a.2)
      else 1
    have hH'_agree_n : ∀ s z, (nerveSupp z).card ≤ n + 1 → H' (s, z) = L.1 (s, z) := by
      intro s z hle; simp [H', hle]
    have hH'_eq_Fext : ∀ (smp : NerveSimplex H) (hcard : smp.1.card = n + 2)
        (a : I × FinSimplex smp.1), H' (a.1, nerveIota smp a.2) = Fext smp hcard a := by
      intro smp hcard a
      by_cases hbd : ∃ y : smp.1, a.2.1 y = 0
      · rcases hbd with ⟨y, hy⟩
        have hle : (nerveSupp (nerveIota smp a.2)).card ≤ n + 1 := by
          have hsub : nerveSupp (nerveIota smp a.2) ⊆ smp.1.erase y.1 := fun w hw => by
            refine Finset.mem_erase.mpr ⟨?_, nerveSupp_nerveIota_subset smp a.2 hw⟩
            intro hwy
            have hne := (mem_nerveSupp_iff (nerveIota smp a.2) w).mp hw
            rw [hwy] at hne
            exact hne (by simp [nerveIota, y.2, hy])
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem y.2, hcard] at h1
          exact h1
        rw [hH'_agree_n _ _ hle, (hFext_spec smp hcard).2.2 a.1 a.2 ⟨y, hy⟩]
      · push Not at hbd
        have hsupp : nerveSupp (nerveIota smp a.2) = smp.1 :=
          (nerveSupp_nerveIota_eq_iff smp a.2).mpr hbd
        have hnot_le : ¬ (nerveSupp (nerveIota smp a.2)).card ≤ n + 1 := by
          rw [hsupp, hcard]; omega
        have h2 : (nerveSupp (nerveIota smp a.2)).card = n + 2 := by rw [hsupp, hcard]
        change (if _ : (nerveSupp (nerveIota smp a.2)).card ≤ n + 1 then L.1 (a.1, nerveIota smp a.2)
          else if h2' : (nerveSupp (nerveIota smp a.2)).card = n + 2 then
            Fext ⟨nerveSupp (nerveIota smp a.2), nerveSupp_isSimplex (nerveIota smp a.2)⟩ h2'
              (a.1, toSimp (nerveIota smp a.2)) else 1) = Fext smp hcard a
        rw [dif_neg hnot_le, dif_pos h2]
        have hsmp_eq : (⟨nerveSupp (nerveIota smp a.2), nerveSupp_isSimplex (nerveIota smp a.2)⟩ : NerveSimplex H) = smp :=
          Subtype.ext hsupp
        have hcast : ∀ (τ : NerveSimplex H) (heq : τ = smp) (hτ : τ.1.card = n + 2)
            (t' : FinSimplex τ.1), (∀ y (h1 : y ∈ τ.1) (h2 : y ∈ smp.1), t'.1 ⟨y, h1⟩ = a.2.1 ⟨y, h2⟩) →
            Fext τ hτ (a.1, t') = Fext smp hcard a := by
          rintro τ rfl hτ t' ht'
          congr 1
          exact Prod.ext rfl (Subtype.ext (funext fun y => ht' y.1 y.2 y.2))
        exact hcast _ hsmp_eq h2 (toSimp (nerveIota smp a.2)) fun y h1 h2 => by
          change (nerveIota smp a.2).toFun y = a.2.1 ⟨y, h2⟩
          simp [nerveIota, h2]
    refine ⟨⟨H', ?_, ?_, ?_⟩, hH'_agree_n⟩
    · intro z hle
      by_cases h1 : (nerveSupp z).card ≤ n + 1
      · rw [hH'_agree_n 0 z h1, L.2.1 z h1]
      · have h2 : (nerveSupp z).card = n + 2 := by omega
        change (if _ : (nerveSupp z).card ≤ n + 1 then L.1 (0, z)
          else if h2' : (nerveSupp z).card = n + 2 then
            Fext ⟨nerveSupp z, nerveSupp_isSimplex z⟩ h2' (0, toSimp z) else 1) = q z
        rw [dif_neg h1, dif_pos h2]
        rw [(hFext_spec ⟨nerveSupp z, nerveSupp_isSimplex z⟩ h2).1 (toSimp z), hiota_toSimp z]
    · intro z hle
      by_cases h1 : (nerveSupp z).card ≤ n + 1
      · rw [hH'_agree_n 1 z h1, L.2.2.1 z h1]
      · have h2 : (nerveSupp z).card = n + 2 := by omega
        change (if _ : (nerveSupp z).card ≤ n + 1 then L.1 (1, z)
          else if h2' : (nerveSupp z).card = n + 2 then
            Fext ⟨nerveSupp z, nerveSupp_isSimplex z⟩ h2' (1, toSimp z) else 1) = 1
        rw [dif_neg h1, dif_pos h2]
        exact (hFext_spec ⟨nerveSupp z, nerveSupp_isSimplex z⟩ h2).2.1 (toSimp z)
    · intro smp hle
      by_cases h1 : smp.1.card ≤ n + 1
      · have heq : (fun a : I × FinSimplex smp.1 => H' (a.1, nerveIota smp a.2)) =
            fun a => L.1 (a.1, nerveIota smp a.2) := by
          funext a
          exact hH'_agree_n a.1 (nerveIota smp a.2)
            (le_trans (Finset.card_le_card (nerveSupp_nerveIota_subset smp a.2)) h1)
        rw [heq]
        exact L.2.2.2 smp h1
      · have h2 : smp.1.card = n + 2 := by omega
        have heq : (fun a : I × FinSimplex smp.1 => H' (a.1, nerveIota smp a.2)) = Fext smp h2 :=
          funext (hH'_eq_Fext smp h2)
        rw [heq]
        exact (Fext smp h2).continuous
  let levels : (n : ℕ) → Level n := Nat.rec baseLevel (fun n prev => (stepLevel n prev).1)
  have hlevels_step : ∀ n s z, (nerveSupp z).card ≤ n + 1 →
      (levels (n + 1)).1 (s, z) = (levels n).1 (s, z) :=
    fun n => (stepLevel n (levels n)).2
  have hlevels_cohere : ∀ {n m : ℕ}, n ≤ m → ∀ s z, (nerveSupp z).card ≤ n + 1 →
      (levels m).1 (s, z) = (levels n).1 (s, z) := by
    intro n m hnm
    induction hnm with
    | refl => intro _ _ _; rfl
    | @step k hnk ih =>
      intro s z hle
      rw [hlevels_step k s z (le_trans hle (Nat.add_le_add_right hnk 1)), ih s z hle]
  let Hglob : I × NerveRealiz H → BoundedGL H :=
    fun a => (levels ((nerveSupp a.2).card - 1)).1 a
  have hHglob_cont : Continuous Hglob := by
    apply continuous_prod_nerve
    intro smp
    let k := smp.1.card - 1
    have hcard_le : smp.1.card ≤ k + 1 := by
      have hpos := Finset.card_pos.mpr smp.2.1; omega
    have heq : (fun a : I × FinSimplex smp.1 => Hglob (a.1, nerveIota smp a.2)) =
        fun a => (levels k).1 (a.1, nerveIota smp a.2) := by
      funext a
      have hsub := Finset.card_le_card (nerveSupp_nerveIota_subset smp a.2)
      have hpos := Finset.card_pos.mpr (nerveSupp_isSimplex (nerveIota smp a.2)).1
      exact (hlevels_cohere (n := (nerveSupp (nerveIota smp a.2)).card - 1) (m := k)
        (by omega) a.1 (nerveIota smp a.2) (by omega)).symm
    rw [heq]
    exact (levels k).2.2.2 smp hcard_le
  have hq_null : q.Homotopic (ContinuousMap.const (NerveRealiz H) 1) := by
    refine ⟨{
      toFun := Hglob
      continuous_toFun := hHglob_cont
      map_zero_left := fun z => by
        have hpos := Finset.card_pos.mpr (nerveSupp_isSimplex z).1
        exact (levels ((nerveSupp z).card - 1)).2.1 z (by omega)
      map_one_left := fun z => by
        have hpos := Finset.card_pos.mpr (nerveSupp_isSimplex z).1
        exact (levels ((nerveSupp z).card - 1)).2.2.1 z (by omega) }⟩
  have hid_null : (ContinuousMap.id (BoundedGL H)).Homotopic (ContinuousMap.const (BoundedGL H) 1) :=
    hid_hom_qp.trans (ContinuousMap.Homotopic.comp hq_null (ContinuousMap.Homotopic.refl p))
  exact ⟨⟨{
    toFun := ContinuousMap.const (BoundedGL H) ()
    invFun := ContinuousMap.const Unit 1
    left_inv := hid_null.symm
    right_inv := ContinuousMap.Homotopic.refl _ }⟩⟩

end Section5

/-! ## Section 6: Classifying-space homotopy shift `π_{n+1}(Φ₀(H), I) ≃ π_n(GL_c(H), I)` -/

section Section6

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointed Bartle–Graves equivalence induces `π_n(Φ₀(H), I) ≃ π_n(Q(H)ˣ₀, 1)` for all `n`. -/
lemma pi_fredholmZero_equiv_calkinUnitsZero (n : ℕ) :
    Nonempty (π_ n (FredholmZero H) (idFredholmZero H) ≃ π_ n (CalkinUnitsZero H) 1) := by
  obtain ⟨f, g, hf1, hg1, hfg, Hrel, _⟩ := exists_pointed_hequiv_fredholmZero_calkinUnitsZero (E := H)
  refine ⟨{
    toFun := mapPi n f hf1
    invFun := mapPi n g hg1
    left_inv := fun x => Quotient.inductionOn x fun α => by
      apply Quotient.sound
      refine ⟨{
        toFun := fun p => Hrel (p.1, α.1 p.2)
        continuous_toFun := Hrel.continuous.comp (continuous_fst.prodMk (α.1.continuous.comp continuous_snd))
        map_zero_left := fun u => Hrel.apply_zero (α.1 u)
        map_one_left := fun u => Hrel.apply_one (α.1 u)
        prop' := fun s u hu => by
          change Hrel (s, α.1 u) = g (f (α.1 u))
          rw [α.2 u hu]
          exact Hrel.eq_fst s (Set.mem_singleton (idFredholmZero H)) }⟩
    right_inv := fun x => Quotient.inductionOn x fun α => by
      apply congrArg (Quotient.mk _)
      ext1 u
      change (f.comp g) (α.1 u) = α.1 u
      rw [hfg]; rfl }⟩

/-- Explicit slab-lifting lemma for the locally trivial group homomorphism `calkinProjGL H`
over a compact base `K`. Whenever `f(x, ·) ≡ 1` and `g(x) = 1`, the lift stays identically `1`. -/
private lemma exists_lift_calkinProjGL {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K × I, CalkinUnitsZero H)) (g : C(K, BoundedGL H))
    (hfg : ∀ x : K, calkinProjGL H (g x) = f (x, 0)) :
    ∃ F : C(K × I, BoundedGL H),
      (∀ x t, calkinProjGL H (F (x, t)) = f (x, t)) ∧
      (∀ x, F (x, 0) = g x) ∧
      (∀ x, (∀ t, f (x, t) = 1) → g x = 1 → ∀ t, F (x, t) = 1) := by
  classical
  obtain ⟨U₀, hU₀, h1, sec₀, hsec, hsec1⟩ := exists_local_section_calkinProjGL (E := H)
  -- Step 1: Uniform mesh size `1 / N` so `|s - t| ≤ 1 / N → (f (x, s))⁻¹ * f (x, t) ∈ U₀`
  have hexN : ∃ N : ℕ, 0 < N ∧ ∀ (x : K) (s t : I),
      |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) → (f (x, s))⁻¹ * f (x, t) ∈ U₀ := by
    by_cases hKne : Nonempty K
    swap
    · exact ⟨1, by norm_num, fun x => (hKne ⟨x⟩).elim⟩
    let Φ : (K × I) × I → CalkinUnitsZero H := fun p => (f p.1)⁻¹ * f (p.1.1, p.2)
    have hΦ_cont : Continuous Φ :=
      (continuous_inv.comp (f.continuous.comp continuous_fst)).mul
        (f.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    have hloc : ∀ p : K × I, ∃ (V : Set K) (r : ℝ), IsOpen V ∧ p.1 ∈ V ∧ 0 < r ∧
        ∀ x' ∈ V, ∀ s' ∈ Metric.ball p.2 r, ∀ t' ∈ Metric.ball p.2 r,
          (f (x', s'))⁻¹ * f (x', t') ∈ U₀ := by
      intro p
      have hmem : Φ (p, p.2) ∈ U₀ := by
        change (f (p.1, p.2))⁻¹ * f (p.1, p.2) ∈ U₀
        rw [inv_mul_cancel]; exact h1
      have hnhds : Φ ⁻¹' U₀ ∈ nhds (p, p.2) :=
        hΦ_cont.continuousAt.preimage_mem_nhds (hU₀.mem_nhds hmem)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      rcases hnhds with ⟨A, hA, B, hB, hAB⟩
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hA
      rcases hA with ⟨V₀, hV₀, B₁, hB₁, hVB₁⟩
      obtain ⟨V, hV_sub, hV_open, hpV⟩ := mem_nhds_iff.mp hV₀
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hB₁
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hB
      refine ⟨V, min r₁ r₂, hV_open, hpV, lt_min hr₁ hr₂, fun x' hx' s' hs' t' ht' => ?_⟩
      have hs₁ : s' ∈ B₁ := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hs')
      have ht₂ : t' ∈ B := hball₂ (Metric.ball_subset_ball (min_le_right _ _) ht')
      exact hAB (Set.mk_mem_prod (hVB₁ (Set.mk_mem_prod (hV_sub hx') hs₁)) ht₂)
    choose V r hV_open hpV hr_pos hloc_spec using hloc
    let W : K × I → Set (K × I) := fun p => V p ×ˢ Metric.ball p.2 (r p / 2)
    have hW_open : ∀ p, IsOpen (W p) := fun p => (hV_open p).prod Metric.isOpen_ball
    have hW_cover : (Set.univ : Set (K × I)) ⊆ ⋃ p, W p := fun p _ =>
      Set.mem_iUnion.mpr ⟨p, hpV p, Metric.mem_ball_self (half_pos (hr_pos p))⟩
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover W hW_open hW_cover
    have hSne : S.Nonempty := by
      rcases hKne with ⟨x₀⟩
      have hmem := hS (Set.mem_univ (x₀, (0 : I)))
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨p, hpS, _⟩
      exact ⟨p, hpS⟩
    let δ : ℝ := S.inf' hSne (fun p => r p / 2)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]; intro p _; exact half_pos (hr_pos p)
    obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨N + 1, Nat.succ_pos N, fun x s t hst => ?_⟩
    have hxs := hS (Set.mem_univ (x, s))
    simp only [Set.mem_iUnion] at hxs
    rcases hxs with ⟨p, hpS, hxp, hsp⟩
    have hδ_le : δ ≤ r p / 2 := Finset.inf'_le (f := fun q => r q / 2) hpS
    have hsp' : s ∈ Metric.ball p.2 (r p) :=
      Metric.ball_subset_ball (by linarith [hr_pos p]) hsp
    have htp' : t ∈ Metric.ball p.2 (r p) := by
      rw [Metric.mem_ball] at hsp ⊢
      have hdist_st : dist t s ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
        change |(t : ℝ) - (s : ℝ)| ≤ _
        rw [abs_sub_comm]; exact hst
      have hN_lt' : 1 / ((N + 1 : ℕ) : ℝ) < δ := by simpa using hN_lt
      calc dist t p.2 ≤ dist t s + dist s p.2 := dist_triangle t s p.2
        _ < r p / 2 + r p / 2 := by linarith
        _ = r p := by ring
    exact hloc_spec p x hxp s hsp' t htp'
  rcases hexN with ⟨N, hN_pos, hN_spec⟩
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Step 2: Grid points `t_j = min 1 (j / N)` and recursive lifts `L j : C(K, BoundedGL H)`
  let gridPt (j : ℕ) : I :=
    ⟨min 1 ((j : ℝ) / (N : ℝ)), le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hgrid_step : ∀ j : ℕ, |(gridPt j : ℝ) - (gridPt (j + 1) : ℝ)| ≤ 1 / (N : ℝ) := fun j => by
    change |min 1 ((j : ℝ) / (N : ℝ)) - min 1 (((j + 1 : ℕ) : ℝ) / (N : ℝ))| ≤ 1 / (N : ℝ)
    have hle : (j : ℝ) / (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN_pos_r.le; push_cast; linarith
    have hdiff : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast; field_simp [hN_pos_r.ne']; ring
    have hmono : min 1 ((j : ℝ) / (N : ℝ)) ≤ min 1 (((j + 1 : ℕ) : ℝ) / (N : ℝ)) :=
      min_le_min_left 1 hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
    rcases le_total 1 ((j : ℝ) / (N : ℝ)) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (le_trans h1 hle), sub_self]; positivity
    · rw [min_eq_right h1]
      have : min 1 (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) := min_le_right _ _
      linarith
  let liftAt : ℕ → C(K, BoundedGL H) :=
    Nat.rec g (fun j prev =>
      ⟨fun x => prev x * sec₀ ⟨(f (x, gridPt j))⁻¹ * f (x, gridPt (j + 1)),
          hN_spec x (gridPt j) (gridPt (j + 1)) (hgrid_step j)⟩,
       prev.continuous.mul (sec₀.continuous.comp (Continuous.subtype_mk
         ((continuous_inv.comp (f.continuous.comp (continuous_id.prodMk continuous_const))).mul
           (f.continuous.comp (continuous_id.prodMk continuous_const))) _))⟩)
  have hliftAt_proj : ∀ (j : ℕ) (x : K), calkinProjGL H (liftAt j x) = f (x, gridPt j) := by
    intro j
    induction j with
    | zero =>
      intro x
      have h0 : gridPt 0 = 0 := by apply Subtype.ext; change min 1 (((0 : ℕ) : ℝ) / (N : ℝ)) = 0; simp
      rw [h0]; exact hfg x
    | succ j ih =>
      intro x
      change calkinProjGL H (liftAt j x * sec₀ ⟨(f (x, gridPt j))⁻¹ * f (x, gridPt (j + 1)), _⟩) = _
      rw [map_mul, ih x, hsec, mul_inv_cancel_left]
  have hliftAt_one : ∀ (j : ℕ) (x : K), (∀ t, f (x, t) = 1) → g x = 1 → liftAt j x = 1 := by
    intro j
    induction j with
    | zero => intro x _ hgx; exact hgx
    | succ j ih =>
      intro x hf1 hgx
      change liftAt j x * sec₀ ⟨(f (x, gridPt j))⁻¹ * f (x, gridPt (j + 1)), _⟩ = 1
      rw [ih x hf1 hgx, one_mul]
      have harg : (⟨(f (x, gridPt j))⁻¹ * f (x, gridPt (j + 1)),
          hN_spec x (gridPt j) (gridPt (j + 1)) (hgrid_step j)⟩ : U₀) = ⟨1, h1⟩ := by
        apply Subtype.ext; simp [hf1]
      rw [harg, hsec1]
  -- Step 3: Piece together on closed slabs `S_j = { (x, t) | j / N ≤ t ≤ (j + 1) / N }`
  let slabIdx (t : I) : Fin N := ⟨min (N - 1) ⌊(t : ℝ) * (N : ℝ)⌋₊, by omega⟩
  have hslab_bounds : ∀ t : I,
      ((slabIdx t).1 : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ (((slabIdx t).1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
    intro t
    have hnn : 0 ≤ (t : ℝ) * (N : ℝ) := mul_nonneg t.2.1 hN_pos_r.le
    constructor
    · rw [div_le_iff₀ hN_pos_r]
      have hle : (slabIdx t).1 ≤ ⌊(t : ℝ) * (N : ℝ)⌋₊ := min_le_right _ _
      exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le hnn)
    · rw [le_div_iff₀ hN_pos_r]
      by_cases hlt : ⌊(t : ℝ) * (N : ℝ)⌋₊ < N - 1
      · have heq : (slabIdx t).1 = ⌊(t : ℝ) * (N : ℝ)⌋₊ := min_eq_right (le_of_lt hlt)
        rw [heq]; push_cast; exact (Nat.lt_floor_add_one _).le
      · have heq : (slabIdx t).1 = N - 1 := min_eq_left (by omega)
        rw [heq, show N - 1 + 1 = N by omega]
        exact mul_le_of_le_one_left hN_pos_r.le t.2.2
  have hslab_dist : ∀ (j : ℕ) (t : I),
      (j : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) →
      |(gridPt j : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) := by
    intro j t hlo hhi
    have hj_le1 : (j : ℝ) / (N : ℝ) ≤ 1 := le_trans hlo t.2.2
    have hgj : (gridPt j : ℝ) = (j : ℝ) / (N : ℝ) := min_eq_right hj_le1
    rw [hgj, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
    have hdiff : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast; field_simp [hN_pos_r.ne']; ring
    linarith
  let Ffun (p : K × I) : BoundedGL H :=
    liftAt (slabIdx p.2).1 p.1 *
      sec₀ ⟨(f (p.1, gridPt (slabIdx p.2).1))⁻¹ * f p,
        hN_spec p.1 (gridPt (slabIdx p.2).1) p.2
          (hslab_dist (slabIdx p.2).1 p.2 (hslab_bounds p.2).1 (hslab_bounds p.2).2)⟩
  -- Check agreement with slab formula `F_j` on every closed slab `Slab j`
  let Slab (j : Fin N) : Set (K × I) :=
    { p | (j.1 : ℝ) / (N : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) }
  have hF_eq_slab : ∀ (j : Fin N) (p : K × I) (hp : p ∈ Slab j),
      Ffun p = liftAt j.1 p.1 *
        sec₀ ⟨(f (p.1, gridPt j.1))⁻¹ * f p,
          hN_spec p.1 (gridPt j.1) p.2 (hslab_dist j.1 p.2 hp.1 hp.2)⟩ := by
    intro j p hp
    set k := (slabIdx p.2).1 with hk_def
    have hk : (k : ℝ) / (N : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
      hslab_bounds p.2
    have hkj : k ≤ j.1 + 1 := by
      have : (k : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by
        have h1 : (k : ℝ) / (N : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) := le_trans hk.1 hp.2
        exact (div_le_div_iff_of_pos_right hN_pos_r).mp h1
      exact Nat.cast_le.mp this
    have hjk : j.1 ≤ k + 1 := by
      have : (j.1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have h1 : (j.1 : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := le_trans hp.1 hk.2
        exact (div_le_div_iff_of_pos_right hN_pos_r).mp h1
      exact Nat.cast_le.mp this
    have hcase : k = j.1 ∨ k = j.1 + 1 ∨ j.1 = k + 1 := by omega
    rcases hcase with hEq | hEq | hEq
    · change liftAt k p.1 * sec₀ ⟨(f (p.1, gridPt k))⁻¹ * f p, _⟩ = _
      simp only [hEq]
    · have hp_eq : p.2 = gridPt (j.1 + 1) := by
        apply Subtype.ext
        have hval : (p.2 : ℝ) = ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
          have h1 : ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (p.2 : ℝ) := by
            have := hk.1; rwa [hEq] at this
          linarith [hp.2]
        have hle1 : ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := hval ▸ p.2.2.2
        change (p.2 : ℝ) = min 1 (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ))
        rw [min_eq_right hle1, hval]
      change liftAt k p.1 * sec₀ ⟨(f (p.1, gridPt k))⁻¹ * f p, _⟩ = _
      have harg1 : (⟨(f (p.1, gridPt k))⁻¹ * f p,
          hN_spec p.1 (gridPt k) p.2 (hslab_dist k p.2 hk.1 hk.2)⟩ : U₀) = ⟨1, h1⟩ := by
        apply Subtype.ext
        change (f (p.1, gridPt k))⁻¹ * f (p.1, p.2) = 1
        rw [hEq, hp_eq, inv_mul_cancel]
      rw [harg1, hsec1, mul_one, hEq]
      change liftAt j.1 p.1 * sec₀ ⟨(f (p.1, gridPt j.1))⁻¹ * f (p.1, gridPt (j.1 + 1)), _⟩ = _
      congr 1; congr 1; apply Subtype.ext
      change (f (p.1, gridPt j.1))⁻¹ * f (p.1, gridPt (j.1 + 1)) = (f (p.1, gridPt j.1))⁻¹ * f (p.1, p.2)
      rw [hp_eq]
    · have hp_eq : p.2 = gridPt (k + 1) := by
        apply Subtype.ext
        have hval : (p.2 : ℝ) = ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
          have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (p.2 : ℝ) := by
            have := hp.1; rwa [hEq] at this
          linarith [hk.2]
        have hle1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := hval ▸ p.2.2.2
        change (p.2 : ℝ) = min 1 (((k + 1 : ℕ) : ℝ) / (N : ℝ))
        rw [min_eq_right hle1, hval]
      change liftAt k p.1 * sec₀ ⟨(f (p.1, gridPt k))⁻¹ * f p, _⟩ = _
      have harg2 : (⟨(f (p.1, gridPt j.1))⁻¹ * f p,
          hN_spec p.1 (gridPt j.1) p.2 (hslab_dist j.1 p.2 hp.1 hp.2)⟩ : U₀) = ⟨1, h1⟩ := by
        apply Subtype.ext
        change (f (p.1, gridPt j.1))⁻¹ * f (p.1, p.2) = 1
        rw [hEq, hp_eq, inv_mul_cancel]
      rw [harg2, hsec1, mul_one, hEq]
      change _ = liftAt k p.1 * sec₀ ⟨(f (p.1, gridPt k))⁻¹ * f (p.1, gridPt (k + 1)), _⟩
      congr 1; congr 1; apply Subtype.ext
      change (f (p.1, gridPt k))⁻¹ * f (p.1, p.2) = (f (p.1, gridPt k))⁻¹ * f (p.1, gridPt (k + 1))
      rw [hp_eq]
  have hF_cont : Continuous Ffun := by
    rw [← continuousOn_univ]
    have hunion : (Set.univ : Set (K × I)) = ⋃ j : Fin N, Slab j := by
      ext p; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      exact ⟨slabIdx p.2, hslab_bounds p.2⟩
    rw [hunion]
    have hclosed : ∀ j : Fin N, IsClosed (Slab j) := fun j =>
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    refine (locallyFinite_of_finite _).continuousOn_iUnion hclosed fun j => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    let Gj : ↥(Slab j) → BoundedGL H := fun p =>
      liftAt j.1 p.1.1 *
        sec₀ ⟨(f (p.1.1, gridPt j.1))⁻¹ * f p.1,
          hN_spec p.1.1 (gridPt j.1) p.1.2 (hslab_dist j.1 p.1.2 p.2.1 p.2.2)⟩
    have hGj_cont : Continuous Gj :=
      ((liftAt j.1).continuous.comp (continuous_fst.comp continuous_subtype_val)).mul
        (sec₀.continuous.comp (Continuous.subtype_mk
          ((continuous_inv.comp (f.continuous.comp
              ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const))).mul
            (f.continuous.comp continuous_subtype_val)) _))
    have heq : Set.domRestrict (Slab j) Ffun = Gj := funext fun p => hF_eq_slab j p.1 p.2
    rw [heq]; exact hGj_cont
  refine ⟨⟨Ffun, hF_cont⟩, fun x t => ?_, fun x => ?_, fun x hf1 hgx t => ?_⟩
  · change calkinProjGL H (liftAt (slabIdx t).1 x *
      sec₀ ⟨(f (x, gridPt (slabIdx t).1))⁻¹ * f (x, t), _⟩) = f (x, t)
    rw [map_mul, hliftAt_proj, hsec, mul_inv_cancel_left]
  · have h0mem : (x, (0 : I)) ∈ Slab ⟨0, hN_pos⟩ := by
      refine ⟨?_, ?_⟩
      · change ((0 : ℕ) : ℝ) / (N : ℝ) ≤ (0 : ℝ); simp
      · change (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) / (N : ℝ); positivity
    change Ffun (x, 0) = g x
    rw [hF_eq_slab ⟨0, hN_pos⟩ (x, 0) h0mem]
    have hgp0 : gridPt 0 = 0 := by apply Subtype.ext; change min 1 (((0 : ℕ) : ℝ) / (N : ℝ)) = 0; simp
    have harg : (⟨(f (x, gridPt 0))⁻¹ * f (x, 0),
        hN_spec x (gridPt 0) 0 (hslab_dist 0 0 h0mem.1 h0mem.2)⟩ : U₀) = ⟨1, h1⟩ := by
      apply Subtype.ext; simp [hgp0]
    rw [harg, hsec1, mul_one]; rfl
  · change liftAt (slabIdx t).1 x * sec₀ ⟨(f (x, gridPt (slabIdx t).1))⁻¹ * f (x, t), _⟩ = 1
    rw [hliftAt_one _ x hf1 hgx, one_mul]
    have harg : (⟨(f (x, gridPt (slabIdx t).1))⁻¹ * f (x, t),
        hN_spec x (gridPt (slabIdx t).1) t
          (hslab_dist (slabIdx t).1 t (hslab_bounds t).1 (hslab_bounds t).2)⟩ : U₀) = ⟨1, h1⟩ := by
      apply Subtype.ext; simp [hf1]
    rw [harg, hsec1]

/-- Classifying-space homotopy shift: `π_{n+1}(Φ₀(H), I) ≃ π_n(GL_c(H), I)` for all `n : ℕ`. -/
theorem pi_succ_fredholmZero_equiv [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) (n : ℕ) :
    Nonempty (π_ (n + 1) (FredholmZero H) (idFredholmZero H) ≃ π_ n (GLc H) 1) := by
  obtain ⟨eBG⟩ := pi_fredholmZero_equiv_calkinUnitsZero (H := H) (n + 1)
  haveI : ContractibleSpace (BoundedGL H) := kuiper_contractible hinf
  -- Basepoint-preserving contraction `C' : C(I × GL(H), GL(H))` with `C'(0, x) = x, C'(1, x) = 1, C'(s, 1) = 1`
  obtain ⟨eUnit⟩ := ContractibleSpace.hequiv (BoundedGL H) Unit
  obtain ⟨Hcontr⟩ := eUnit.left_inv
  -- `Hcontr` goes from `eUnit.invFun ∘ eUnit.toFun` (constant `x₀`) at `0` to `id` at `1`.
  -- So `s ↦ Hcontr (1 - s, x) * (Hcontr (1 - s, 1))⁻¹` goes from `x * 1⁻¹ = x` at `0` to `x₀ * x₀⁻¹ = 1` at `1`!
  let C' : C(I × BoundedGL H, BoundedGL H) :=
    ⟨fun p => Hcontr (unitInterval.symm p.1, p.2) * (Hcontr (unitInterval.symm p.1, 1))⁻¹,
     (Hcontr.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).mul
       (continuous_inv.comp (Hcontr.continuous.comp
         ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_const)))⟩
  have hC0 : ∀ x : BoundedGL H, C' (0, x) = x := fun x => by
    change Hcontr (unitInterval.symm 0, x) * (Hcontr (unitInterval.symm 0, 1))⁻¹ = x
    rw [unitInterval.symm_zero, Hcontr.apply_one x, Hcontr.apply_one 1]; simp
  have hC1 : ∀ x : BoundedGL H, C' (1, x) = 1 := fun x => by
    change Hcontr (unitInterval.symm 1, x) * (Hcontr (unitInterval.symm 1, 1))⁻¹ = 1
    rw [unitInterval.symm_one, Hcontr.apply_zero x, Hcontr.apply_zero 1]
    have hconst : (eUnit.invFun.comp eUnit.toFun) x = (eUnit.invFun.comp eUnit.toFun) 1 := by
      change eUnit.invFun (eUnit.toFun x) = eUnit.invFun (eUnit.toFun 1)
      congr 1
    rw [hconst, mul_inv_cancel]
  have hCbase : ∀ s : I, C' (s, 1) = 1 := fun s => by
    change Hcontr (unitInterval.symm s, 1) * (Hcontr (unitInterval.symm s, 1))⁻¹ = 1
    exact mul_inv_cancel _
  have hproj_cont : Continuous (calkinProjGL H) :=
    (isPrincipalGroupBundle_calkinProjGL (E := H)).1
  -- Helper: `calkinProjGL H` sends `GLc H` to `1` and `x ∈ GLc H ↔ calkinProjGL H x = 1`
  have hmem_GLc : ∀ x : BoundedGL H, x ∈ GLc H ↔ calkinProjGL H x = 1 := fun x => by
    constructor
    · intro hx; apply Subtype.ext; exact hx
    · intro hx; exact congrArg Subtype.val hx
  -- Build `invMap : π_ n (GLc H) 1 → π_ (n + 1) (CalkinUnitsZero H) 1`
  have hsnoc_cont : Continuous (fun p : (I^(Fin n)) × I => Fin.snoc (α := fun _ => I) p.1 p.2) := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact continuous_snd
    · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
  have hinit_cont : Continuous (fun v : I^(Fin (n + 1)) => Fin.init v) :=
    continuous_pi fun j => continuous_apply j.castSucc
  have hinv_bd : ∀ (β : GenLoop (Fin n) (GLc H) 1) (v : I^(Fin (n + 1))),
      v ∈ Cube.boundary (Fin (n + 1)) →
      calkinProjGL H (C' (unitInterval.symm (v (Fin.last n)), (β.1 (Fin.init v)).1)) = 1 := by
    intro β v hv
    rcases hv with ⟨i, hi⟩
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · rintro (h0 | h1)
      · rw [h0, unitInterval.symm_zero, hC1, map_one]
      · rw [h1, unitInterval.symm_one, hC0]
        exact (hmem_GLc _).mp (β.1 (Fin.init v)).2
    · intro hj
      have hinit_bd : Fin.init v ∈ Cube.boundary (Fin n) := ⟨j, hj⟩
      rw [β.2 (Fin.init v) hinit_bd]
      change calkinProjGL H (C' (unitInterval.symm (v (Fin.last n)), 1)) = 1
      rw [hCbase, map_one]
  let invLoop (β : GenLoop (Fin n) (GLc H) 1) : GenLoop (Fin (n + 1)) (CalkinUnitsZero H) 1 :=
    ⟨⟨fun v => calkinProjGL H (C' (unitInterval.symm (v (Fin.last n)), (β.1 (Fin.init v)).1)),
      hproj_cont.comp (C'.continuous.comp
        ((unitInterval.continuous_symm.comp (continuous_apply (Fin.last n))).prodMk
          (continuous_subtype_val.comp (β.1.continuous.comp hinit_cont))))⟩,
     hinv_bd β⟩
  let invMap : π_ n (GLc H) 1 → π_ (n + 1) (CalkinUnitsZero H) 1 :=
    Quotient.map invLoop (by
      intro β₀ β₁ ⟨Hβ⟩
      refine ⟨{
        toFun := fun p => calkinProjGL H (C' (unitInterval.symm (p.2 (Fin.last n)),
          (Hβ (p.1, Fin.init p.2)).1))
        continuous_toFun := hproj_cont.comp (C'.continuous.comp
          ((unitInterval.continuous_symm.comp ((continuous_apply (Fin.last n)).comp continuous_snd)).prodMk
            (continuous_subtype_val.comp (Hβ.continuous.comp
              (continuous_fst.prodMk (hinit_cont.comp continuous_snd))))))
        map_zero_left := fun v => by
          change calkinProjGL H (C' (_, (Hβ (0, Fin.init v)).1)) = _
          rw [Hβ.apply_zero]; rfl
        map_one_left := fun v => by
          change calkinProjGL H (C' (_, (Hβ (1, Fin.init v)).1)) = _
          rw [Hβ.apply_one]; rfl
        prop' := fun s v hv => by
          change calkinProjGL H (C' (unitInterval.symm (v (Fin.last n)), (Hβ (s, Fin.init v)).1)) =
            calkinProjGL H (C' (unitInterval.symm (v (Fin.last n)), (β₀.1 (Fin.init v)).1))
          rw [hinv_bd β₀ v hv]
          rcases hv with ⟨i, hi⟩
          refine Fin.lastCases ?_ (fun j => ?_) i hi
          · rintro (h0 | h1)
            · rw [h0, unitInterval.symm_zero, hC1, map_one]
            · rw [h1, unitInterval.symm_one, hC0]
              exact (hmem_GLc _).mp (Hβ (s, Fin.init v)).2
          · intro hj
            have hinit_bd : Fin.init v ∈ Cube.boundary (Fin n) := ⟨j, hj⟩
            have h1 : Hβ (s, Fin.init v) = 1 := (Hβ.eq_fst s hinit_bd).trans (β₀.2 _ hinit_bd)
            rw [h1]
            change calkinProjGL H (C' (unitInterval.symm (v (Fin.last n)), 1)) = 1
            rw [hCbase, map_one] }⟩)
  -- Surjectivity of `invMap`
  have hinv_surj : Function.Surjective invMap := by
    intro y
    refine Quotient.inductionOn y fun α => ?_
    let f : C((I^(Fin n)) × I, CalkinUnitsZero H) :=
      ⟨fun p => α.1 (Fin.snoc (α := fun _ => I) p.1 p.2), α.1.continuous.comp hsnoc_cont⟩
    have hfg : ∀ u : I^(Fin n), calkinProjGL H (1 : BoundedGL H) = f (u, 0) := fun u => by
      rw [map_one]
      exact (α.2 (Fin.snoc (α := fun _ => I) u 0) ⟨Fin.last n, Or.inl (Fin.snoc_last _ _)⟩).symm
    obtain ⟨F, hF_proj, hF0, hF1⟩ := exists_lift_calkinProjGL f (ContinuousMap.const _ 1) hfg
    have hF_top_GLc : ∀ u : I^(Fin n), F (u, 1) ∈ GLc H := fun u => by
      rw [hmem_GLc, hF_proj u 1]
      exact α.2 (Fin.snoc (α := fun _ => I) u 1) ⟨Fin.last n, Or.inr (Fin.snoc_last _ _)⟩
    have hF_bd : ∀ u ∈ Cube.boundary (Fin n), ∀ t : I, F (u, t) = 1 := fun u hu t => by
      refine hF1 u (fun s => ?_) rfl t
      rcases hu with ⟨j, hj⟩
      exact α.2 (Fin.snoc (α := fun _ => I) u s) ⟨j.castSucc, by simpa [Fin.snoc_castSucc] using hj⟩
    let β : GenLoop (Fin n) (GLc H) 1 :=
      ⟨⟨fun u => ⟨F (u, 1), hF_top_GLc u⟩,
        Continuous.subtype_mk (F.continuous.comp (continuous_id.prodMk continuous_const)) _⟩,
       fun u hu => Subtype.ext (hF_bd u hu 1)⟩
    refine ⟨Quotient.mk _ β, Quotient.sound ⟨{
      toFun := fun p =>
        let u := Fin.init p.2
        let t := p.2 (Fin.last n)
        calkinProjGL H (F (u, t) * C' (p.1, (F (u, t))⁻¹ * C' (unitInterval.symm t, F (u, 1))))
      continuous_toFun := by
        have hu : Continuous (fun p : I × I^(Fin (n + 1)) => Fin.init p.2) :=
          hinit_cont.comp continuous_snd
        have ht : Continuous (fun p : I × I^(Fin (n + 1)) => p.2 (Fin.last n)) :=
          (continuous_apply (Fin.last n)).comp continuous_snd
        have hF0c : Continuous (fun p : I × I^(Fin (n + 1)) => F (Fin.init p.2, p.2 (Fin.last n))) :=
          F.continuous.comp (hu.prodMk ht)
        have hF1c : Continuous (fun p : I × I^(Fin (n + 1)) =>
            C' (unitInterval.symm (p.2 (Fin.last n)), F (Fin.init p.2, 1))) :=
          C'.continuous.comp ((unitInterval.continuous_symm.comp ht).prodMk
            (F.continuous.comp (hu.prodMk continuous_const)))
        exact hproj_cont.comp (hF0c.mul (C'.continuous.comp
          (continuous_fst.prodMk ((continuous_inv.comp hF0c).mul hF1c))))
      map_zero_left := fun v => by
        dsimp only
        rw [hC0, mul_inv_cancel_left]; rfl
      map_one_left := fun v => by
        dsimp only
        rw [hC1, mul_one, hF_proj]
        change α.1 (Fin.snoc (α := fun _ => I) (Fin.init v) (v (Fin.last n))) = α.1 v
        rw [Fin.snoc_init_self]
      prop' := fun s v hv => by
        dsimp only
        have hD1 : (F (Fin.init v, v (Fin.last n)))⁻¹ *
            C' (unitInterval.symm (v (Fin.last n)), F (Fin.init v, 1)) = 1 := by
          rcases hv with ⟨i, hi⟩
          refine Fin.lastCases ?_ (fun j => ?_) i hi
          · rintro (h0 | h1)
            · rw [h0, hF0, unitInterval.symm_zero, hC1]; simp
            · rw [h1, unitInterval.symm_one, hC0, inv_mul_cancel]
          · intro hj
            have hbd : Fin.init v ∈ Cube.boundary (Fin n) := ⟨j, hj⟩
            rw [hF_bd _ hbd (v (Fin.last n)), hF_bd _ hbd 1, hCbase]; simp
        change calkinProjGL H (F (Fin.init v, v (Fin.last n)) *
          C' (s, (F (Fin.init v, v (Fin.last n)))⁻¹ * C' (unitInterval.symm (v (Fin.last n)), F (Fin.init v, 1)))) =
          invLoop β v
        rw [hD1, hCbase, mul_one, hF_proj]
        change α.1 (Fin.snoc (α := fun _ => I) (Fin.init v) (v (Fin.last n))) = invLoop β v
        rw [Fin.snoc_init_self, α.2 v hv]
        exact (hinv_bd β v hv).symm }⟩⟩
  -- Injectivity of `invMap`
  have hinv_inj : Function.Injective invMap := by
    intro x₀ x₁ heq
    refine Quotient.inductionOn₂ x₀ x₁ (fun β₀ β₁ heq => ?_) heq
    obtain ⟨Hα⟩ := Quotient.exact heq
    let f : C((I × I^(Fin n)) × I, CalkinUnitsZero H) :=
      ⟨fun p => Hα (p.1.1, Fin.snoc (α := fun _ => I) p.1.2 p.2),
       Hα.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
         (hsnoc_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
    have hfg : ∀ p : I × I^(Fin n), calkinProjGL H (1 : BoundedGL H) = f (p, 0) := fun p => by
      rw [map_one]
      have hbd : Fin.snoc (α := fun _ => I) p.2 0 ∈ Cube.boundary (Fin (n + 1)) :=
        ⟨Fin.last n, Or.inl (Fin.snoc_last _ _)⟩
      have h1 : Hα (p.1, Fin.snoc (α := fun _ => I) p.2 0) = 1 :=
        (Hα.eq_fst p.1 hbd).trans (hinv_bd β₀ _ hbd)
      exact h1.symm
    obtain ⟨G, hG_proj, hG0, hG1⟩ := exists_lift_calkinProjGL f (ContinuousMap.const _ 1) hfg
    have hG_top_GLc : ∀ (s : I) (u : I^(Fin n)), G ((s, u), 1) ∈ GLc H := fun s u => by
      rw [hmem_GLc, hG_proj (s, u) 1]
      have hbd : Fin.snoc (α := fun _ => I) u 1 ∈ Cube.boundary (Fin (n + 1)) :=
        ⟨Fin.last n, Or.inr (Fin.snoc_last _ _)⟩
      exact (Hα.eq_fst s hbd).trans (hinv_bd β₀ _ hbd)
    have hG_bd : ∀ (s : I) (u : I^(Fin n)), u ∈ Cube.boundary (Fin n) → ∀ t : I, G ((s, u), t) = 1 :=
      fun s u hu t => by
        refine hG1 (s, u) (fun r => ?_) rfl t
        rcases hu with ⟨j, hj⟩
        have hbd : Fin.snoc (α := fun _ => I) u r ∈ Cube.boundary (Fin (n + 1)) :=
          ⟨j.castSucc, by simpa [Fin.snoc_castSucc] using hj⟩
        exact (Hα.eq_fst s hbd).trans (hinv_bd β₀ _ hbd)
    -- Helper: given `s ∈ {0, 1}` where `Hα (s, v) = invLoop β v`, connect `u ↦ G((s, u), 1)` to `β` in `GLc H`
    let gEnd (s : I) : GenLoop (Fin n) (GLc H) 1 :=
      ⟨⟨fun u => ⟨G ((s, u), 1), hG_top_GLc s u⟩,
        Continuous.subtype_mk (G.continuous.comp
          ((continuous_const.prodMk continuous_id).prodMk continuous_const)) _⟩,
       fun u hu => Subtype.ext (hG_bd s u hu 1)⟩
    have hconnect_end : ∀ (s : I) (β : GenLoop (Fin n) (GLc H) 1),
        (∀ v, Hα (s, v) = invLoop β v) → GenLoop.Homotopic (gEnd s) β := by
      intro s β hsβ
      have hR_mem : ∀ (t : I) (u : I^(Fin n)),
          (G ((s, u), t))⁻¹ * C' (unitInterval.symm t, (β.1 u).1) ∈ GLc H := fun t u => by
        rw [hmem_GLc, map_mul, map_inv, hG_proj (s, u) t]
        change (Hα (s, Fin.snoc (α := fun _ => I) u t))⁻¹ *
          calkinProjGL H (C' (unitInterval.symm t, (β.1 u).1)) = 1
        rw [hsβ]
        have hinit : Fin.init (Fin.snoc (α := fun _ => I) u t) = u := by
          ext j; simp [Fin.init, Fin.snoc_castSucc]
        have hlast : (Fin.snoc (α := fun _ => I) u t) (Fin.last n) = t := by
          simp [Fin.snoc_last]
        change (calkinProjGL H (C' (unitInterval.symm _, (β.1 _).1)))⁻¹ * _ = 1
        rw [hinit, hlast, inv_mul_cancel]
      refine ⟨{
        toFun := fun p =>
          ⟨G ((s, p.2), 1) * ((G ((s, p.2), p.1))⁻¹ * C' (unitInterval.symm p.1, (β.1 p.2).1)),
           (GLc H).mul_mem (hG_top_GLc s p.2) (hR_mem p.1 p.2)⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hGtop : Continuous (fun p : I × I^(Fin n) => G ((s, p.2), 1)) :=
            G.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_const)
          have hGcur : Continuous (fun p : I × I^(Fin n) => G ((s, p.2), p.1)) :=
            G.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
          have hCcur : Continuous (fun p : I × I^(Fin n) => C' (unitInterval.symm p.1, (β.1 p.2).1)) :=
            C'.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
              (continuous_subtype_val.comp (β.1.continuous.comp continuous_snd)))
          exact hGtop.mul ((continuous_inv.comp hGcur).mul hCcur)
        map_zero_left := fun u => by
          apply Subtype.ext
          change G ((s, u), 1) * ((G ((s, u), 0))⁻¹ * C' (unitInterval.symm 0, (β.1 u).1)) = G ((s, u), 1)
          rw [unitInterval.symm_zero, hG0, hC1]; simp
        map_one_left := fun u => by
          apply Subtype.ext
          change G ((s, u), 1) * ((G ((s, u), 1))⁻¹ * C' (unitInterval.symm 1, (β.1 u).1)) = (β.1 u).1
          rw [unitInterval.symm_one, hC0, mul_inv_cancel_left]
        prop' := fun t u hu => by
          apply Subtype.ext
          change G ((s, u), 1) * ((G ((s, u), t))⁻¹ * C' (unitInterval.symm t, (β.1 u).1)) = G ((s, u), 1)
          rw [hG_bd s u hu 1, hG_bd s u hu t, β.2 u hu]
          change 1 * (1⁻¹ * C' (unitInterval.symm t, 1)) = 1
          rw [hCbase]; simp }⟩
    have h0 : GenLoop.Homotopic (gEnd 0) β₀ := hconnect_end 0 β₀ Hα.apply_zero
    have h1 : GenLoop.Homotopic (gEnd 1) β₁ := hconnect_end 1 β₁ Hα.apply_one
    have h01 : GenLoop.Homotopic (gEnd 0) (gEnd 1) :=
      ⟨{ toFun := fun p => ⟨G ((p.1, p.2), 1), hG_top_GLc p.1 p.2⟩
         continuous_toFun := Continuous.subtype_mk
           (G.continuous.comp (continuous_id.prodMk continuous_const)) _
         map_zero_left := fun _ => rfl
         map_one_left := fun _ => rfl
         prop' := fun s u hu => by
           apply Subtype.ext
           change G ((s, u), 1) = G ((0, u), 1)
           rw [hG_bd s u hu 1, hG_bd 0 u hu 1] }⟩
    exact Quotient.sound (h0.symm.trans (h01.trans h1))
  exact ⟨eBG.trans (Equiv.ofBijective invMap ⟨hinv_inj, hinv_surj⟩).symm⟩

end Section6

/-! ## Section 7: Palais stabilization `π_n(GL_c(H), I) ≃ lim_{k → ∞} π_n(GL(ℝ^k), I)` -/

section Section7

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Orthogonal projection `P_k = inclFin b k ∘ projFin b k` onto the first `k` basis vectors. -/
private noncomputable def projFinOp (b : HilbertBasis ℕ ℝ H) (k : ℕ) : H →L[ℝ] H :=
  (inclFin b k).comp (projFin b k)

private lemma projFin_inclFin (b : HilbertBasis ℕ ℝ H) (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    projFin b k (inclFin b k v) = v := by
  ext i
  simp [projFin, inclFin, map_sum, orthonormal_iff_ite.mp b.orthonormal, Fin.val_inj]

private lemma projFinOp_apply (b : HilbertBasis ℕ ℝ H) (k : ℕ) (x : H) :
    projFinOp b k x = ∑ i : Fin k, ⟪b i, x⟫ • b i := by
  simp [projFinOp, inclFin, projFin, ContinuousLinearMap.sum_apply]

private lemma repr_projFinOp (b : HilbertBasis ℕ ℝ H) (k : ℕ) (x : H) (n : ℕ) :
    (b.repr (projFinOp b k x)) n = if n < k then (b.repr x) n else 0 := by
  rw [projFinOp_apply, map_sum]
  change (∑ i : Fin k, b.repr (⟪b i, x⟫ • b i)) n = _
  rw [lp.coeFn_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin k, (b.repr (⟪b i, x⟫ • b i)) n = if i.1 = n then (b.repr x) n else 0 := by
    intro i
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
    by_cases h : i.1 = n
    · subst h; simp [b.repr_apply_apply]
    · rw [if_neg h]; simp [Ne.symm h]
  simp_rw [hterm]
  by_cases hn : n < k
  · rw [if_pos hn, Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro i _ hi; rw [if_neg (fun h => hi (Fin.ext h))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hn]
    refine Finset.sum_eq_zero fun i _ => if_neg (by omega)

private lemma projFinOp_norm_le (b : HilbertBasis ℕ ℝ H) (k : ℕ) :
    ‖projFinOp b k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖projFinOp b k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← b.repr.norm_map (projFinOp b k x), ← b.repr.norm_map x,
      lp_norm_sq_eq', lp_norm_sq_eq']
    have hx_sum : Summable (fun n : ℕ => ‖(b.repr x) n‖ ^ 2) :=
      (memℓp_two_iff (fun n => (b.repr x) n)).mp (lp.memℓp (b.repr x))
    have hp_sum : Summable (fun n : ℕ => ‖(b.repr (projFinOp b k x)) n‖ ^ 2) :=
      (memℓp_two_iff (fun n => (b.repr (projFinOp b k x)) n)).mp (lp.memℓp (b.repr (projFinOp b k x)))
    refine hp_sum.tsum_le_tsum (fun n => ?_) hx_sum
    rw [repr_projFinOp]
    split_ifs <;> simp [sq_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma one_sub_projFinOp_norm_le (b : HilbertBasis ℕ ℝ H) (k : ℕ) :
    ‖(1 : H →L[ℝ] H) - projFinOp b k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖((1 : H →L[ℝ] H) - projFinOp b k) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← b.repr.norm_map (((1 : H →L[ℝ] H) - projFinOp b k) x), ← b.repr.norm_map x,
      lp_norm_sq_eq', lp_norm_sq_eq']
    have hx_sum : Summable (fun n : ℕ => ‖(b.repr x) n‖ ^ 2) :=
      (memℓp_two_iff (fun n => (b.repr x) n)).mp (lp.memℓp (b.repr x))
    have hp_sum : Summable (fun n : ℕ => ‖(b.repr (((1 : H →L[ℝ] H) - projFinOp b k) x)) n‖ ^ 2) :=
      (memℓp_two_iff _).mp (lp.memℓp _)
    refine hp_sum.tsum_le_tsum (fun n => ?_) hx_sum
    change ‖(b.repr (x - projFinOp b k x)) n‖ ^ 2 ≤ _
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_projFinOp]
    split_ifs <;> simp [sq_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma tendsto_one_sub_projFinOp_apply (b : HilbertBasis ℕ ℝ H) (x : H) :
    Filter.Tendsto (fun k : ℕ => ‖((1 : H →L[ℝ] H) - projFinOp b k) x‖) Filter.atTop (nhds 0) := by
  have hx_sum : Summable (fun n : ℕ => ‖(b.repr x) n‖ ^ 2) :=
    (memℓp_two_iff (fun n => (b.repr x) n)).mp (lp.memℓp (b.repr x))
  have hsq_eq : ∀ k : ℕ, ‖((1 : H →L[ℝ] H) - projFinOp b k) x‖ ^ 2 =
      (∑' n : ℕ, ‖(b.repr x) n‖ ^ 2) - ∑ n ∈ Finset.range k, ‖(b.repr x) n‖ ^ 2 := by
    intro k
    rw [← b.repr.norm_map (((1 : H →L[ℝ] H) - projFinOp b k) x), lp_norm_sq_eq']
    have hsplit : (∑' n : ℕ, ‖(b.repr (((1 : H →L[ℝ] H) - projFinOp b k) x)) n‖ ^ 2) +
        ∑ n ∈ Finset.range k, ‖(b.repr x) n‖ ^ 2 = ∑' n : ℕ, ‖(b.repr x) n‖ ^ 2 := by
      have hterm : ∀ n : ℕ,
          ‖(b.repr (((1 : H →L[ℝ] H) - projFinOp b k) x)) n‖ ^ 2 =
            if n < k then 0 else ‖(b.repr x) n‖ ^ 2 := fun n => by
        change ‖(b.repr (x - projFinOp b k x)) n‖ ^ 2 = _
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_projFinOp]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [← hx_sum.sum_add_tsum_nat_add k]
      have hshift : (∑' n : ℕ, if n < k then (0 : ℝ) else ‖(b.repr x) n‖ ^ 2) =
          ∑' n : ℕ, ‖(b.repr x) (n + k)‖ ^ 2 := by
        have hsum_ite : Summable (fun n : ℕ => if n < k then (0 : ℝ) else ‖(b.repr x) n‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
            (fun n => by split_ifs <;> simp [sq_nonneg]) hx_sum
        rw [← hsum_ite.sum_add_tsum_nat_add k]
        have h0 : ∑ n ∈ Finset.range k, (if n < k then (0 : ℝ) else ‖(b.repr x) n‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun n hn => if_pos (Finset.mem_range.mp hn)
        rw [h0, zero_add]
        congr 1; ext n; exact if_neg (by omega)
      rw [hshift, add_comm]
    linarith
  have htend_sq : Filter.Tendsto (fun k : ℕ => ‖((1 : H →L[ℝ] H) - projFinOp b k) x‖ ^ 2)
      Filter.atTop (nhds 0) := by
    simp_rw [hsq_eq]
    have h1 := hx_sum.hasSum.tendsto_sum_nat
    have h2 := (tendsto_const_nhds (x := ∑' n : ℕ, ‖(b.repr x) n‖ ^ 2)).sub h1
    simpa using h2
  have hsqrt : Filter.Tendsto (fun k : ℕ => Real.sqrt (‖((1 : H →L[ℝ] H) - projFinOp b k) x‖ ^ 2))
      Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp htend_sq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma projFinOp_adjoint (b : HilbertBasis ℕ ℝ H) (k : ℕ) :
    ContinuousLinearMap.adjoint (projFinOp b k) = projFinOp b k := by
  ext x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, projFinOp_apply, projFinOp_apply,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (b i) y, mul_comm]

/-- Left finite-rank approximation of a compact operator: `‖P_k K - K‖ → 0`. -/
private lemma exists_norm_projFinOp_comp_sub_lt (b : HilbertBasis ℕ ℝ H)
    (K : H →L[ℝ] H) (hK : IsCompactOperator (K : H → H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ‖(projFinOp b k).comp K - K‖ < ε := by
  classical
  have hC_comp : IsCompact (closure (K '' Metric.closedBall (0 : H) 1)) :=
    hK.isCompact_closure_image_of_isVonNBounded
      (NormedSpace.isVonNBounded_closedBall ℝ H 1)
  have hcover : closure (K '' Metric.closedBall (0 : H) 1) ⊆
      ⋃ y ∈ closure (K '' Metric.closedBall (0 : H) 1), Metric.ball y (ε / 4) :=
    fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self (by positivity))
  obtain ⟨F, _, hF_fin, hF_cover⟩ := hC_comp.elim_finite_subcover_image
    (fun y _ => Metric.isOpen_ball) hcover
  let Ffin : Finset H := hF_fin.toFinset
  have hF_nat : ∀ y ∈ Ffin, ∃ Ny : ℕ, ∀ k ≥ Ny, ‖((1 : H →L[ℝ] H) - projFinOp b k) y‖ < ε / 4 := by
    intro y _
    have ht := tendsto_one_sub_projFinOp_apply b y
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨Ny, hNy⟩ := ht (ε / 4) (by positivity)
    exact ⟨Ny, fun k hk => by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hNy k hk⟩
  choose Ny hNy using hF_nat
  let N : ℕ := Ffin.attach.sup fun y => Ny y.1 y.2
  refine ⟨N, fun k hk => ?_⟩
  have hle : ‖(projFinOp b k).comp K - K‖ ≤ ε / 2 := by
    have heq : (projFinOp b k).comp K - K = -(((1 : H →L[ℝ] H) - projFinOp b k).comp K) := by
      ext v; simp [sub_eq_add_neg]
    rw [heq, norm_neg]
    have hball : ∀ v ∈ Metric.closedBall (0 : H) 1,
        ‖((1 : H →L[ℝ] H) - projFinOp b k) (K v)‖ ≤ ε / 2 := by
      intro v hv
      have hKv : K v ∈ closure (K '' Metric.closedBall (0 : H) 1) :=
        subset_closure ⟨v, hv, rfl⟩
      have hmem := hF_cover hKv
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨y, hyF, hdist⟩
      have hyFfin : y ∈ Ffin := hF_fin.mem_toFinset.mpr hyF
      rw [Metric.mem_ball, dist_eq_norm] at hdist
      have hk_ge : Ny y hyFfin ≤ k :=
        le_trans (Finset.le_sup (f := fun z : Ffin => Ny z.1 z.2) (Finset.mem_attach Ffin ⟨y, hyFfin⟩)) hk
      have hy_lt : ‖((1 : H →L[ℝ] H) - projFinOp b k) y‖ < ε / 4 := hNy y hyFfin k hk_ge
      have hsplit : ((1 : H →L[ℝ] H) - projFinOp b k) (K v) =
          ((1 : H →L[ℝ] H) - projFinOp b k) (K v - y) + ((1 : H →L[ℝ] H) - projFinOp b k) y := by
        rw [map_sub, sub_add_cancel]
      rw [hsplit]
      have h1 : ‖((1 : H →L[ℝ] H) - projFinOp b k) (K v - y)‖ ≤ ε / 4 :=
        calc ‖((1 : H →L[ℝ] H) - projFinOp b k) (K v - y)‖
            ≤ ‖(1 : H →L[ℝ] H) - projFinOp b k‖ * ‖K v - y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (ε / 4) := mul_le_mul (one_sub_projFinOp_norm_le b k) hdist.le (norm_nonneg _) zero_le_one
          _ = ε / 4 := one_mul _
      calc ‖((1 : H →L[ℝ] H) - projFinOp b k) (K v - y) + ((1 : H →L[ℝ] H) - projFinOp b k) y‖
          ≤ ‖((1 : H →L[ℝ] H) - projFinOp b k) (K v - y)‖ + ‖((1 : H →L[ℝ] H) - projFinOp b k) y‖ :=
            norm_add_le _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add h1 hy_lt.le
        _ = ε / 2 := by ring
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hw_mem : ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have hw := hball (‖v‖⁻¹ • v) hw_mem
    have hsm : ((1 : H →L[ℝ] H) - projFinOp b k) (K (‖v‖⁻¹ • v)) =
        ‖v‖⁻¹ • (((1 : H →L[ℝ] H) - projFinOp b k) (K v)) := by rw [map_smul, map_smul]
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_le_iff₀ hv_pos] at hw
    change ‖((1 : H →L[ℝ] H) - projFinOp b k) (K v)‖ ≤ ε / 2 * ‖v‖
    linarith
  linarith

/-- Two-sided finite-rank approximation of a compact operator: `‖P_k K P_k - K‖ → 0`. -/
private lemma exists_norm_projFinOp_comp_projFinOp_sub_lt (b : HilbertBasis ℕ ℝ H)
    (K : H →L[ℝ] H) (hK : IsCompactOperator (K : H → H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ‖(projFinOp b k).comp (K.comp (projFinOp b k)) - K‖ < ε := by
  obtain ⟨N₁, hN₁⟩ := exists_norm_projFinOp_comp_sub_lt b K hK (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_norm_projFinOp_comp_sub_lt b (ContinuousLinearMap.adjoint K)
    (isCompactOperator_adjoint hK) (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  have hleft : ‖(projFinOp b k).comp K - K‖ < ε / 2 := hN₁ k (le_trans (le_max_left _ _) hk)
  have hright : ‖K.comp (projFinOp b k) - K‖ < ε / 2 := by
    have hadj : ContinuousLinearMap.adjoint (K.comp (projFinOp b k) - K) =
        (projFinOp b k).comp (ContinuousLinearMap.adjoint K) - ContinuousLinearMap.adjoint K := by
      rw [map_sub, ContinuousLinearMap.adjoint_comp, projFinOp_adjoint]
    rw [← (ContinuousLinearMap.adjoint (E := H) (F := H)).norm_map, hadj]
    exact hN₂ k (le_trans (le_max_right _ _) hk)
  have hdecomp : (projFinOp b k).comp (K.comp (projFinOp b k)) - K =
      (projFinOp b k).comp (K.comp (projFinOp b k) - K) + ((projFinOp b k).comp K - K) := by
    ext v; simp [sub_eq_add_neg]
  rw [hdecomp]
  have h1 : ‖(projFinOp b k).comp (K.comp (projFinOp b k) - K)‖ ≤ ‖K.comp (projFinOp b k) - K‖ := by
    calc ‖(projFinOp b k).comp (K.comp (projFinOp b k) - K)‖
        ≤ ‖projFinOp b k‖ * ‖K.comp (projFinOp b k) - K‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖K.comp (projFinOp b k) - K‖ :=
          mul_le_mul_of_nonneg_right (projFinOp_norm_le b k) (norm_nonneg _)
      _ = ‖K.comp (projFinOp b k) - K‖ := one_mul _
  calc ‖(projFinOp b k).comp (K.comp (projFinOp b k) - K) + ((projFinOp b k).comp K - K)‖
      ≤ ‖(projFinOp b k).comp (K.comp (projFinOp b k) - K)‖ + ‖(projFinOp b k).comp K - K‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Key compatibility: `embedGL b k` is compatible with `stabGL h` for `k ≤ m`. -/
lemma embedGL_comp_stabGL (b : HilbertBasis ℕ ℝ H) {k m : ℕ} (h : k ≤ m)
    (A : BoundedGL (EuclideanSpace ℝ (Fin k))) :
    embedGL b m (stabGL h A) = embedGL b k A := by
  apply Subtype.ext; apply Units.ext; ext1 x
  change embedOp b m (stabOp h A.1) x = embedOp b k A.1 x
  have hproj_comp : (projFinLe h).comp (projFin b m) = projFin b k := by
    ext1 v; ext i; simp [projFinLe, projFin]
  have hincl_comp : (inclFin b m).comp (inclFinLe h) = inclFin b k := by
    ext1 v
    simp only [inclFin, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    change ∑ j : Fin m, (EuclideanSpace.equiv (Fin m) ℝ (inclFinLe h v)) j • b j =
      ∑ i : Fin k, (EuclideanSpace.equiv (Fin k) ℝ v) i • b i
    have hterm : ∀ j : Fin m, (EuclideanSpace.equiv (Fin m) ℝ (inclFinLe h v)) j • b j =
        if hj : j.1 < k then (EuclideanSpace.equiv (Fin k) ℝ v) ⟨j.1, hj⟩ • b j else 0 := by
      intro j
      have hcoord : (EuclideanSpace.equiv (Fin m) ℝ (inclFinLe h v)) j =
          if hj : j.1 < k then (EuclideanSpace.equiv (Fin k) ℝ v) ⟨j.1, hj⟩ else 0 := by
        by_cases hj : j.1 < k <;> simp [inclFinLe, hj]
      rw [hcoord]
      split_ifs
      · rfl
      · simp
    simp_rw [hterm]
    refine (Finset.sum_bij_ne_zero (fun (i : Fin k) _ _ => Fin.castLE h i)
      (fun _ _ _ => Finset.mem_univ _)
      (fun i₁ _ _ i₂ _ _ heq => Fin.ext (congrArg (fun x : Fin m => x.1) heq))
      (fun j _ hj => by
        have hlt : j.1 < k := by by_contra hnot; exact hj (dif_neg hnot)
        exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, by simpa [hlt] using hj, Fin.ext rfl⟩)
      (fun i _ _ => by simp [i.2])).symm
  have hsub : stabOp h A.1 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) =
      (inclFinLe h).comp ((A.1 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).comp (projFinLe h)) := by
    unfold stabOp
    exact add_sub_cancel_left _ _
  have hval : embedOp b m (stabOp h A.1) = embedOp b k A.1 := by
    unfold embedOp
    rw [hsub]
    congr 1
    ext1 v
    let Dk : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      A.1 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
    change (inclFin b m) ((inclFinLe h) (Dk ((projFinLe h) (projFin b m v)))) =
      (inclFin b k) (Dk (projFin b k v))
    have h1 : (inclFin b m) ((inclFinLe h) (Dk ((projFinLe h) (projFin b m v)))) =
        ((inclFin b m).comp (inclFinLe h)) (Dk (((projFinLe h).comp (projFin b m)) v)) := rfl
    rw [h1, hincl_comp, hproj_comp]
  exact congrArg (fun g : H →L[ℝ] H => g x) hval

/-- Uniform finite-rank approximation of a compact family `f : C(X, GLc H)`:
for all `k ≥ N`, there is a straight-line homotopy in `GLc H` from `f` to `embedGL b k ∘ A`,
preserving `1` and coinciding with `stabGL` on already-stabilized points. -/
private lemma uniform_fin_approx_GLc (b : HilbertBasis ℕ ℝ H)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : C(X, GLc H)) :
    ∃ N : ℕ, ∀ k ≥ N,
      ∃ (A : C(X, BoundedGL (EuclideanSpace ℝ (Fin k)))) (T : C(I × X, GLc H)),
        (∀ x, T (0, x) = f x) ∧
        (∀ x, T (1, x) = embedGL b k (A x)) ∧
        (∀ x, f x = 1 → (∀ s, T (s, x) = 1) ∧ A x = 1) ∧
        (∀ {k₀ : ℕ} (hk : k₀ ≤ k) (x : X) (B : BoundedGL (EuclideanSpace ℝ (Fin k₀))),
          f x = embedGL b k₀ B → A x = stabGL hk B) := by
  classical
  let K : X → H →L[ℝ] H := fun x => (f x).1.1 - 1
  have hK_comp : ∀ x : X, IsCompactOperator ((K x : H →L[ℝ] H) : H → H) := fun x => by
    have hx : calkinMk H (f x).1.1 = 1 := congrArg Units.val (f x).2
    exact (calkinMk_eq_iff _ _).mp hx
  have hK_cont : Continuous K :=
    (Units.isOpenEmbedding_val.continuous.comp (continuous_subtype_val.comp f.continuous)).sub
      continuous_const
  -- Uniform norm bound `M ≥ 1` on `‖(f x).1⁻¹.1‖` over compact `X`
  have hexM : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : X, ‖(f x).1⁻¹.1‖ ≤ M := by
    by_cases hX : Nonempty X
    · haveI : Nonempty X := hX
      have hcont : Continuous (fun x : X => ‖(f x).1⁻¹.1‖) :=
        (Units.isOpenEmbedding_val.continuous.comp
          (continuous_inv.comp (continuous_subtype_val.comp f.continuous))).norm
      obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
      exact ⟨max 1 ‖(f x₀).1⁻¹.1‖, le_max_left _ _, fun x => le_trans (hx₀ (Set.mem_univ x)) (le_max_right _ _)⟩
    · exact ⟨1, le_rfl, fun x => (hX ⟨x⟩).elim⟩
  rcases hexM with ⟨M, hM_ge, hM_bd⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  let δ : ℝ := (2 * M)⁻¹
  have hδ_pos : 0 < δ := by positivity
  -- Finite cover of compact `X` by `{ x | ‖K x - K y‖ < δ / 4 }`
  let U (y : X) : Set X := { x : X | ‖K x - K y‖ < δ / 4 }
  have hU_open : ∀ y, IsOpen (U y) := fun y =>
    isOpen_lt ((hK_cont.sub continuous_const).norm) continuous_const
  have hU_cover : (Set.univ : Set X) ⊆ ⋃ y, U y := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, by change ‖K y - K y‖ < δ / 4; rw [sub_self, norm_zero]; positivity⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  have hS_nat : ∀ y ∈ S, ∃ Ny : ℕ, ∀ k ≥ Ny,
      ‖(projFinOp b k).comp ((K y).comp (projFinOp b k)) - K y‖ < δ / 4 :=
    fun y _ => exists_norm_projFinOp_comp_projFinOp_sub_lt b (K y) (hK_comp y) (by positivity)
  choose Ny hNy using hS_nat
  let N : ℕ := S.attach.sup fun y => Ny y.1 y.2
  refine ⟨N, fun k hk => ?_⟩
  have hunif : ∀ x : X, ‖(projFinOp b k).comp ((K x).comp (projFinOp b k)) - K x‖ < δ := by
    intro x
    have hx := hS (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨y, hyS, hxy⟩
    have hxy' : ‖K x - K y‖ < δ / 4 := hxy
    have hk_ge : Ny y hyS ≤ k :=
      le_trans (Finset.le_sup (f := fun z : S => Ny z.1 z.2) (Finset.mem_attach S ⟨y, hyS⟩)) hk
    have hy_lt : ‖(projFinOp b k).comp ((K y).comp (projFinOp b k)) - K y‖ < δ / 4 :=
      hNy y hyS k hk_ge
    let P := projFinOp b k
    have hdecomp : P.comp ((K x).comp P) - K x =
        P.comp ((K x - K y).comp P) + (P.comp ((K y).comp P) - K y) + (K y - K x) := by
      ext v; simp [sub_eq_add_neg]
    have h1 : ‖P.comp ((K x - K y).comp P)‖ ≤ ‖K x - K y‖ := by
      calc ‖P.comp ((K x - K y).comp P)‖
          ≤ ‖P‖ * ‖(K x - K y).comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖K x - K y‖ * ‖P‖) :=
            mul_le_mul (projFinOp_norm_le b k) (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖K x - K y‖ * 1) := by gcongr; exact projFinOp_norm_le b k
        _ = ‖K x - K y‖ := by ring
    have h3 : ‖K y - K x‖ = ‖K x - K y‖ := norm_sub_rev _ _
    rw [hdecomp]
    calc ‖P.comp ((K x - K y).comp P) + (P.comp ((K y).comp P) - K y) + (K y - K x)‖
        ≤ ‖P.comp ((K x - K y).comp P) + (P.comp ((K y).comp P) - K y)‖ + ‖K y - K x‖ :=
          norm_add_le _ _
      _ ≤ ‖P.comp ((K x - K y).comp P)‖ + ‖P.comp ((K y).comp P) - K y‖ + ‖K y - K x‖ := by
          gcongr; exact norm_add_le _ _
      _ < δ / 4 + δ / 4 + δ / 4 := by linarith
      _ < δ := by linarith
  -- Straight-line homotopy `Top s x = (f x).1.1 + s • (P_k (K x) P_k - K x)`
  let Top (s : I) (x : X) : H →L[ℝ] H :=
    (f x).1.1 + (s : ℝ) • ((projFinOp b k).comp ((K x).comp (projFinOp b k)) - K x)
  have hTop_unit : ∀ (s : I) (x : X), IsUnit (Top s x) := fun s x => by
    apply isUnit_of_norm_inv_mul_sub_lt_one (f x).1
    have hsub : Top s x - (f x).1.1 =
        (s : ℝ) • ((projFinOp b k).comp ((K x).comp (projFinOp b k)) - K x) :=
      add_sub_cancel_left _ _
    rw [hsub, mul_smul_comm, norm_smul, Real.norm_of_nonneg s.2.1]
    calc (s : ℝ) * ‖(f x).1⁻¹.1 * ((projFinOp b k).comp ((K x).comp (projFinOp b k)) - K x)‖
        ≤ 1 * (‖(f x).1⁻¹.1‖ * ‖(projFinOp b k).comp ((K x).comp (projFinOp b k)) - K x‖) :=
          mul_le_mul s.2.2 (norm_mul_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (M * δ) := by
          rw [one_mul, one_mul]
          exact mul_le_mul (hM_bd x) (hunif x).le (norm_nonneg _) hM_pos.le
      _ = 1 / 2 := by simp only [δ]; field_simp [hM_pos.ne']
      _ < 1 := by norm_num
  have hTop_GLc : ∀ (s : I) (x : X), (hTop_unit s x).unit ∈ GLc H := fun s x => by
    show Units.map (calkinMk H).toMonoidHom (hTop_unit s x).unit = 1
    apply Units.ext
    change calkinMk H (hTop_unit s x).unit.1 = 1
    rw [(hTop_unit s x).unit_spec]
    have hK_pkp : IsCompactOperator
        (((projFinOp b k).comp ((K x).comp (projFinOp b k)) : H →L[ℝ] H) : H → H) :=
      ((hK_comp x).comp_clm (projFinOp b k)).clm_comp (projFinOp b k)
    have hdiff_comp : IsCompactOperator
        (((s : ℝ) • ((projFinOp b k).comp ((K x).comp (projFinOp b k)) - K x) : H →L[ℝ] H) : H → H) :=
      (hK_pkp.sub (hK_comp x)).smul (s : ℝ)
    change calkinMk H ((f x).1.1 + (s : ℝ) • ((projFinOp b k).comp ((K x).comp (projFinOp b k)) - K x)) = 1
    rw [calkinMk_add_compact _ _ hdiff_comp]
    exact congrArg Units.val (f x).2
  have hTop_cont : Continuous (fun p : I × X => Top p.1 p.2) := by
    have hf1 : Continuous (fun p : I × X => (f p.2).1.1) :=
      Units.isOpenEmbedding_val.continuous.comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    have hKc : Continuous (fun p : I × X => K p.2) := hK_cont.comp continuous_snd
    have hPKP : Continuous (fun p : I × X => (projFinOp b k).comp ((K p.2).comp (projFinOp b k))) :=
      (ContinuousLinearMap.compL ℝ H H H (projFinOp b k)).continuous.comp
        (((ContinuousLinearMap.compL ℝ H H H).flip (projFinOp b k)).continuous.comp hKc)
    exact hf1.add ((continuous_subtype_val.comp continuous_fst).smul (hPKP.sub hKc))
  let T : C(I × X, GLc H) :=
    ⟨fun p => ⟨(hTop_unit p.1 p.2).unit, hTop_GLc p.1 p.2⟩,
     Continuous.subtype_mk (Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr (by
       change Continuous (fun p : I × X => (hTop_unit p.1 p.2).unit.1)
       have heq : (fun p : I × X => (hTop_unit p.1 p.2).unit.1) = fun p => Top p.1 p.2 :=
         funext fun p => (hTop_unit p.1 p.2).unit_spec
       rw [heq]; exact hTop_cont)) _⟩
  -- Finite-dimensional operator `Aop x = 1 + projFin b k ∘ K x ∘ inclFin b k`
  let Aop (x : X) : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ContinuousLinearMap.id ℝ _ + (projFin b k).comp ((K x).comp (inclFin b k))
  have hembed_Aop : ∀ x : X, embedOp b k (Aop x) = Top 1 x := fun x => by
    unfold embedOp Aop Top projFinOp
    have h1 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) +
        (projFin b k).comp ((K x).comp (inclFin b k))) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) =
        (projFin b k).comp ((K x).comp (inclFin b k)) := add_sub_cancel_left _ _
    rw [h1]
    ext1 v
    simp only [K, Set.Icc.coe_one, one_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply]
    abel
  have hAop_unit : ∀ x : X, IsUnit (Aop x) := fun x => by
    have hinj : Function.Injective (Aop x).toLinearMap := by
      intro v₁ v₂ hv
      have hemb_eq : embedOp b k (Aop x) (inclFin b k v₁) = embedOp b k (Aop x) (inclFin b k v₂) := by
        have happly : ∀ v, embedOp b k (Aop x) (inclFin b k v) = inclFin b k (Aop x v) := fun v => by
          simp [embedOp, projFin_inclFin]
        rw [happly v₁, happly v₂, show Aop x v₁ = Aop x v₂ from hv]
      rw [hembed_Aop x] at hemb_eq
      have hunit := hTop_unit 1 x
      have hu_eq : hunit.unit.1 (inclFin b k v₁) = hunit.unit.1 (inclFin b k v₂) := by
        rwa [hunit.unit_spec]
      have hincl_eq : inclFin b k v₁ = inclFin b k v₂ := by
        have h1 := congrArg (hunit.unit⁻¹.1) hu_eq
        have hl : ∀ w, hunit.unit⁻¹.1 (hunit.unit.1 w) = w := fun w =>
          congrArg (fun g : H →L[ℝ] H => g w) hunit.unit.inv_mul
        rwa [hl, hl] at h1
      have h2 := congrArg (projFin b k) hincl_eq
      rwa [projFin_inclFin, projFin_inclFin] at h2
    have hbij : Function.Bijective (Aop x).toLinearMap :=
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    let eA : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ContinuousLinearEquiv.ofBijective (Aop x) (LinearMap.ker_eq_bot.mpr hbij.1)
        (LinearMap.range_eq_top.mpr hbij.2)
    exact ⟨⟨eA.toContinuousLinearMap, eA.symm.toContinuousLinearMap,
      by ext1 v; exact eA.apply_symm_apply v, by ext1 v; exact eA.symm_apply_apply v⟩, rfl⟩
  have hAop_cont : Continuous Aop :=
    continuous_const.add
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin k)) H (EuclideanSpace ℝ (Fin k))
        (projFin b k)).continuous.comp
        (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin k)) H H).flip
          (inclFin b k)).continuous.comp hK_cont))
  let A : C(X, BoundedGL (EuclideanSpace ℝ (Fin k))) :=
    ⟨fun x => (hAop_unit x).unit,
     Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr (by
       change Continuous (fun x => (hAop_unit x).unit.1)
       have heq : (fun x => (hAop_unit x).unit.1) = Aop := funext fun x => (hAop_unit x).unit_spec
       rw [heq]; exact hAop_cont)⟩
  refine ⟨A, T, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext; apply Units.ext
    change (hTop_unit 0 x).unit.1 = (f x).1.1
    rw [(hTop_unit 0 x).unit_spec]; simp [Top]
  · intro x
    apply Subtype.ext; apply Units.ext
    change (hTop_unit 1 x).unit.1 = embedOp b k (A x).1
    rw [(hTop_unit 1 x).unit_spec, show (A x).1 = Aop x from (hAop_unit x).unit_spec, hembed_Aop x]
  · intro x hfx
    have hKx : K x = 0 := by
      change (f x).1.1 - 1 = 0; rw [hfx]; simp
    constructor
    · intro s
      apply Subtype.ext; apply Units.ext
      change (hTop_unit s x).unit.1 = 1
      rw [(hTop_unit s x).unit_spec]
      simp [Top, hKx, hfx]
    · apply Units.ext
      change (hAop_unit x).unit.1 = 1
      rw [(hAop_unit x).unit_spec]
      simp [Aop, hKx]; rfl
  · intro k₀ hk₀ x B hfx
    apply Units.ext
    change (hAop_unit x).unit.1 = stabOp hk₀ B.1
    rw [(hAop_unit x).unit_spec]
    have hKx : K x = (inclFin b k).comp (((stabOp hk₀ B.1) - ContinuousLinearMap.id ℝ _).comp (projFin b k)) := by
      have hemb : f x = embedGL b k (stabGL hk₀ B) := hfx.trans (embedGL_comp_stabGL b hk₀ B).symm
      have hval : (f x).1.1 = embedOp b k (stabOp hk₀ B.1) := congrArg (fun g : GLc H => g.1.1) hemb
      change (f x).1.1 - 1 = _
      rw [hval]
      unfold embedOp
      change (1 + (inclFin b k).comp ((stabOp hk₀ B.1 - ContinuousLinearMap.id ℝ _).comp (projFin b k))) - 1 = _
      exact add_sub_cancel_left _ _
    ext1 v
    change v + projFin b k (K x (inclFin b k v)) = stabOp hk₀ B.1 v
    rw [hKx]
    simp only [ContinuousLinearMap.comp_apply, projFin_inclFin, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply]
    abel

/-- Palais stabilization for all `b : HilbertBasis ℕ ℝ H` and all `n : ℕ`. -/
theorem palais_stabilization (b : HilbertBasis ℕ ℝ H) (n : ℕ) :
    (∀ x : π_ n (GLc H) 1,
      ∃ (k : ℕ) (y : π_ n (BoundedGL (EuclideanSpace ℝ (Fin k))) 1),
        mapPi n (embedGLCont b k) (map_one (embedGL b k)) y = x) ∧
    (∀ (k : ℕ) (y₁ y₂ : π_ n (BoundedGL (EuclideanSpace ℝ (Fin k))) 1),
      mapPi n (embedGLCont b k) (map_one (embedGL b k)) y₁ =
        mapPi n (embedGLCont b k) (map_one (embedGL b k)) y₂ →
      ∃ (m : ℕ) (h : k ≤ m),
        mapPi n (stabGLCont h) (map_one (stabGL h)) y₁ =
          mapPi n (stabGLCont h) (map_one (stabGL h)) y₂) := by
  constructor
  · intro x
    refine Quotient.inductionOn x fun α => ?_
    obtain ⟨N, hN⟩ := uniform_fin_approx_GLc b α.1
    obtain ⟨A, T, hT0, hT1, hTbase, _⟩ := hN N le_rfl
    let β : GenLoop (Fin n) (BoundedGL (EuclideanSpace ℝ (Fin N))) 1 :=
      ⟨A, fun u hu => (hTbase u (α.2 u hu)).2⟩
    refine ⟨N, Quotient.mk _ β, Quotient.sound ⟨{
      toFun := fun p => T (unitInterval.symm p.1, p.2)
      continuous_toFun := T.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun u => by
        change T (unitInterval.symm 0, u) = embedGL b N (A u)
        rw [unitInterval.symm_zero]; exact hT1 u
      map_one_left := fun u => by
        change T (unitInterval.symm 1, u) = α.1 u
        rw [unitInterval.symm_one]; exact hT0 u
      prop' := fun s u hu => by
        change T (unitInterval.symm s, u) = embedGL b N (A u)
        rw [(hTbase u (α.2 u hu)).1 _, (hTbase u (α.2 u hu)).2, map_one] }⟩⟩
  · intro k y₁ y₂ heq
    refine Quotient.inductionOn₂ y₁ y₂ (fun α₁ α₂ heq => ?_) heq
    obtain ⟨Hhom⟩ := Quotient.exact heq
    obtain ⟨N, hN⟩ := uniform_fin_approx_GLc b Hhom.toContinuousMap
    let m : ℕ := max k N
    have hkm : k ≤ m := le_max_left k N
    obtain ⟨A, _, _, _, hAbase, hAstab⟩ := hN m (le_max_right k N)
    refine ⟨m, hkm, Quotient.sound ⟨{
      toFun := A
      continuous_toFun := A.continuous
      map_zero_left := fun u => hAstab hkm (0, u) (α₁.1 u) (Hhom.apply_zero u)
      map_one_left := fun u => hAstab hkm (1, u) (α₂.1 u) (Hhom.apply_one u)
      prop' := fun s u hu => by
        have h1 : Hhom (s, u) = 1 :=
          (Hhom.eq_fst s hu).trans (by change embedGL b k (α₁.1 u) = 1; rw [α₁.2 u hu, map_one])
        have hA1 : A (s, u) = 1 := (hAbase (s, u) h1).2
        change A (s, u) = stabGL hkm (α₁.1 u)
        rw [hA1, α₁.2 u hu, map_one] }⟩⟩

end Section7

/-! ## Section 8: `π₀(GL_c(H)) ≃ ℤ/2ℤ`, `π₁(Φ₀(H), I) ≃ ℤ/2ℤ`, non-contractibility, and final assembly -/

section Section8

/-- Matrix representation of a bounded operator on `EuclideanSpace ℝ (Fin k)` in `basisFun`. -/
private noncomputable def matOfOp (k : ℕ)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis T.toLinearMap

/-- Bounded operator on `EuclideanSpace ℝ (Fin k)` corresponding to a `k × k` real matrix. -/
private noncomputable def opOfMat (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis).symm M)

private lemma matOfOp_opOfMat (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) :
    matOfOp k (opOfMat k M) = M := by
  unfold matOfOp opOfMat
  change (LinearMap.toMatrix _ _) ((LinearMap.toMatrix _ _).symm M) = M
  exact LinearEquiv.apply_symm_apply _ M

private lemma opOfMat_matOfOp (k : ℕ)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    opOfMat k (matOfOp k T) = T := by
  ext1 v
  unfold opOfMat matOfOp
  change ((LinearMap.toMatrix _ _).symm ((LinearMap.toMatrix _ _) T.toLinearMap)) v = T v
  rw [LinearEquiv.symm_apply_apply]; rfl

private lemma matOfOp_mul (k : ℕ)
    (S T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    matOfOp k (S * T) = matOfOp k S * matOfOp k T :=
  LinearMap.toMatrix_comp _ _ _ S.toLinearMap T.toLinearMap

private lemma matOfOp_one (k : ℕ) : matOfOp k 1 = 1 := by
  unfold matOfOp
  change (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis) LinearMap.id = 1
  exact LinearMap.toMatrix_id _

private lemma opOfMat_mul (k : ℕ) (M N : Matrix (Fin k) (Fin k) ℝ) :
    opOfMat k (M * N) = opOfMat k M * opOfMat k N := by
  rw [← opOfMat_matOfOp k (opOfMat k M * opOfMat k N), matOfOp_mul, matOfOp_opOfMat, matOfOp_opOfMat]

private lemma opOfMat_one (k : ℕ) : opOfMat k 1 = 1 := by
  rw [← matOfOp_one k, opOfMat_matOfOp]

private lemma matOfOp_entry (k : ℕ)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) (i j : Fin k) :
    matOfOp k T i j = ⟪EuclideanSpace.basisFun (Fin k) ℝ i, T (EuclideanSpace.basisFun (Fin k) ℝ j)⟫ := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  change LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap i j = ⟪b i, T (b j)⟫
  rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

private lemma matOfOp_continuous (k : ℕ) : Continuous (matOfOp k) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have heq : (fun T => matOfOp k T i j) =
      fun T => ⟪EuclideanSpace.basisFun (Fin k) ℝ i, T (EuclideanSpace.basisFun (Fin k) ℝ j)⟫ :=
    funext fun T => matOfOp_entry k T i j
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.basisFun (Fin k) ℝ i)).continuous.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace.basisFun (Fin k) ℝ j)).continuous)

private lemma opOfMat_continuous (k : ℕ) : Continuous (opOfMat k) := by
  let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    { toFun := opOfMat k
      map_add' := fun M N => by
        ext1 v; unfold opOfMat; simp [map_add]
      map_smul' := fun c M => by
        ext1 v; unfold opOfMat; simp [map_smul] }
  exact L.continuous_of_finiteDimensional

private noncomputable def detOp (k : ℕ)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) : ℝ :=
  (matOfOp k T).det

private lemma detOp_continuous (k : ℕ) : Continuous (detOp k) :=
  Continuous.matrix_det (matOfOp_continuous k)

private lemma detOp_mul (k : ℕ) (S T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    detOp k (S * T) = detOp k S * detOp k T := by
  unfold detOp; rw [matOfOp_mul, Matrix.det_mul]

private lemma detOp_one (k : ℕ) : detOp k 1 = 1 := by
  unfold detOp; rw [matOfOp_one, Matrix.det_one]

private lemma detOp_ne_zero (k : ℕ) (A : BoundedGL (EuclideanSpace ℝ (Fin k))) :
    detOp k A.1 ≠ 0 := by
  intro h0
  have h1 : detOp k (A.1 * A⁻¹.1) = 1 := by rw [A.mul_inv, detOp_one]
  rw [detOp_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma stabOp_mul {k m : ℕ} (h : k ≤ m)
    (S T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    stabOp h (S * T) = stabOp h S * stabOp h T := by
  have hpi : ∀ v : EuclideanSpace ℝ (Fin k), projFinLe h (inclFinLe h v) = v := by
    intro v; ext i; simp [projFinLe, inclFinLe]
  ext1 x
  change stabOp h (S * T) x = stabOp h S (stabOp h T x)
  simp only [stabOp, ContinuousLinearMap.coe_id', ContinuousLinearMap.comp_apply,
    add_apply, sub_apply, id_eq, map_add, map_sub, hpi]
  have hmul : (S * T) (projFinLe h x) = S (T (projFinLe h x)) := rfl
  rw [hmul]; abel

private lemma matOfOp_stabOp_entry {k m : ℕ} (h : k ≤ m)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) (i j : Fin m) :
    matOfOp m (stabOp h A) i j =
      if hi : i.1 < k then
        if hj : j.1 < k then matOfOp k A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0 := by
  rw [matOfOp_entry]
  have hbasis_coord : ∀ (n : ℕ) (a : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      ⟪EuclideanSpace.basisFun (Fin n) ℝ a, x⟫ = x.ofLp a := fun n a x => by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).repr_apply_apply]
    simp [EuclideanSpace.basisFun_repr]
  rw [hbasis_coord]
  have hproj_b : projFinLe h (EuclideanSpace.basisFun (Fin m) ℝ j) =
      if hj : j.1 < k then EuclideanSpace.basisFun (Fin k) ℝ ⟨j.1, hj⟩ else 0 := by
    ext r
    simp only [projFinLe, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply]
    change (EuclideanSpace.basisFun (Fin m) ℝ j).ofLp (Fin.castLE h r) = _
    by_cases hj : j.1 < k
    · rw [dif_pos hj]
      simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff, Fin.val_castLE]
    · rw [dif_neg hj]
      simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, PiLp.zero_apply,
        Fin.ext_iff, Fin.val_castLE]
      have hne : r.1 ≠ j.1 := by omega
      simp [hne]
  let Dk : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    A - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
  change (EuclideanSpace.basisFun (Fin m) ℝ j +
    inclFinLe h (Dk (projFinLe h (EuclideanSpace.basisFun (Fin m) ℝ j)))).ofLp i = _
  rw [PiLp.add_apply, hproj_b]
  have hbi : (EuclideanSpace.basisFun (Fin m) ℝ j).ofLp i = if i = j then 1 else 0 := by
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hincl_i : ∀ w : EuclideanSpace ℝ (Fin k),
      (inclFinLe h w).ofLp i = if hi : i.1 < k then w.ofLp ⟨i.1, hi⟩ else 0 := fun w => by
    by_cases hi : i.1 < k <;> simp [inclFinLe, hi]
  rw [hbi, hincl_i]
  by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
  · simp only [hi, hj, ↓reduceDIte]
    rw [matOfOp_entry, hbasis_coord]
    have hDk : (Dk (EuclideanSpace.basisFun (Fin k) ℝ ⟨j.1, hj⟩)).ofLp ⟨i.1, hi⟩ =
        (A (EuclideanSpace.basisFun (Fin k) ℝ ⟨j.1, hj⟩)).ofLp ⟨i.1, hi⟩ -
        (if i = j then (1 : ℝ) else 0) := by
      simp only [Dk, sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
        EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff]
    rw [hDk]; ring
  · simp only [hi, hj, ↓reduceDIte, map_zero, PiLp.zero_apply, add_zero]
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    simp [hne]
  · simp only [hi, hj, ↓reduceDIte, add_zero]
  · simp only [hi, hj, ↓reduceDIte, add_zero]

/-- Stabilization preserves determinant: `det (stabOp h A) = det A` for all invertible `A`. -/
private lemma detOp_stabOp {k m : ℕ} (h : k ≤ m)
    (A : BoundedGL (EuclideanSpace ℝ (Fin k))) :
    detOp m (stabOp h A.1) = detOp k A.1 := by
  let M : Matrix (Fin k) (Fin k) ℝ := matOfOp k A.1
  have hM_det : M.det ≠ 0 := detOp_ne_zero k A
  have hprop : ∀ N : Matrix (Fin k) (Fin k) ℝ, N.det ≠ 0 →
      (matOfOp m (stabOp h (opOfMat k N))).det = N.det := by
    intro N hN
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun X => (matOfOp m (stabOp h (opOfMat k X))).det = X.det) N hN ?_ ?_ ?_
    · intro D _
      have hmat : matOfOp m (stabOp h (opOfMat k (Matrix.diagonal D))) =
          Matrix.diagonal (fun j : Fin m => if hj : j.1 < k then D ⟨j.1, hj⟩ else 1) := by
        ext i j
        rw [matOfOp_stabOp_entry, matOfOp_opOfMat]
        simp only [Matrix.diagonal_apply]
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;> by_cases hij : i = j
        · subst hij; simp [hi]
        · have hne : (⟨i.1, hi⟩ : Fin k) ≠ ⟨j.1, hj⟩ :=
            fun heq => hij (Fin.ext (congrArg (fun x : Fin k => x.1) heq))
          simp [hi, hj, hij, hne]
        · subst hij; exact (hj hi).elim
        · simp [hi, hj, hij]
        · subst hij; exact (hi hj).elim
        · simp [hi, hj, hij]
        · subst hij; simp [hi]
        · simp [hi, hj, hij]
      rw [hmat, Matrix.det_diagonal, Matrix.det_diagonal]
      refine (Finset.prod_bij_ne_one (fun (i : Fin k) _ _ => Fin.castLE h i)
        (fun _ _ _ => Finset.mem_univ _)
        (fun a _ _ b _ _ heq => Fin.ext (congrArg (fun x : Fin m => x.1) heq))
        (fun j _ hj => by
          have hlt : j.1 < k := by by_contra hnot; exact hj (dif_neg hnot)
          exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, by simpa [hlt] using hj, Fin.ext rfl⟩)
        (fun i _ _ => by simp [i.2])).symm
    · intro t
      have hne : Fin.castLE h t.i ≠ Fin.castLE h t.j := fun heq =>
        t.hij (Fin.ext (congrArg (fun x : Fin m => x.1) heq))
      have hmat : matOfOp m (stabOp h (opOfMat k t.toMatrix)) =
          Matrix.transvection (Fin.castLE h t.i) (Fin.castLE h t.j) t.c := by
        ext a b
        rw [matOfOp_stabOp_entry, matOfOp_opOfMat]
        simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply,
          Matrix.one_apply, Matrix.single_apply, Fin.ext_iff, Fin.val_castLE]
        by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
        · simp only [ha, hb, ↓reduceDIte]
        · simp only [ha, hb, ↓reduceDIte]
          have hne1 : a.1 ≠ b.1 := by omega
          have hne2 : t.j.1 ≠ b.1 := by omega
          simp [hne1, hne2, Ne.symm hne2]
        · simp only [ha, hb, ↓reduceDIte]
          have hne1 : a.1 ≠ b.1 := by omega
          have hne2 : t.i.1 ≠ a.1 := by omega
          simp [hne1, hne2, Ne.symm hne2]
        · simp only [ha, hb, ↓reduceDIte]
          have hne2 : t.i.1 ≠ a.1 := by omega
          simp [hne2, Ne.symm hne2]
      rw [hmat, Matrix.det_transvection_of_ne _ _ hne, t.det]
    · intro X Y _ _ hX hY
      rw [opOfMat_mul, stabOp_mul, matOfOp_mul, Matrix.det_mul, hX, hY, Matrix.det_mul]
  have h1 := hprop M hM_det
  simpa [detOp, M, opOfMat_matOfOp] using h1

/-- Standard reflection `diag(-1, 1, ..., 1)` in `GL(ℝ^k)` for `k > 0`. -/
private noncomputable def reflGL (k : ℕ) (hk : 0 < k) : BoundedGL (EuclideanSpace ℝ (Fin k)) :=
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i : Fin k => if i = ⟨0, hk⟩ then -1 else 1)
  have hsq : M * M = 1 := by
    simp only [M, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; ext i; split_ifs <;> norm_num
  ⟨opOfMat k M, opOfMat k M,
   by rw [← opOfMat_mul, hsq, opOfMat_one],
   by rw [← opOfMat_mul, hsq, opOfMat_one]⟩

private lemma reflGL_mul_self (k : ℕ) (hk : 0 < k) : reflGL k hk * reflGL k hk = 1 := by
  apply Units.ext
  exact (reflGL k hk).mul_inv

private lemma detOp_reflGL (k : ℕ) (hk : 0 < k) : detOp k (reflGL k hk).1 = -1 := by
  unfold detOp reflGL
  change (matOfOp k (opOfMat k _)).det = -1
  rw [matOfOp_opOfMat, Matrix.det_diagonal]
  rw [Finset.prod_eq_single ⟨0, hk⟩]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma stabGL_reflGL_one {m : ℕ} (hm : 1 ≤ m) :
    stabGL hm (reflGL 1 zero_lt_one) = reflGL m hm := by
  apply Units.ext
  rw [← opOfMat_matOfOp m (stabGL hm (reflGL 1 zero_lt_one)).1,
      ← opOfMat_matOfOp m (reflGL m hm).1]
  congr 1
  ext i j
  change matOfOp m (stabOp hm (reflGL 1 zero_lt_one).1) i j = matOfOp m (reflGL m hm).1 i j
  rw [matOfOp_stabOp_entry]
  have h1 : matOfOp 1 (reflGL 1 zero_lt_one).1 =
      Matrix.diagonal (fun a : Fin 1 => if a = ⟨0, zero_lt_one⟩ then (-1 : ℝ) else 1) :=
    matOfOp_opOfMat 1 _
  have hm_mat : matOfOp m (reflGL m hm).1 =
      Matrix.diagonal (fun a : Fin m => if a = ⟨0, hm⟩ then (-1 : ℝ) else 1) :=
    matOfOp_opOfMat m _
  rw [h1, hm_mat]
  simp only [Matrix.diagonal_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

private lemma joined_mul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {a₁ b₁ a₂ b₂ : G} (h₁ : Joined a₁ b₁) (h₂ : Joined a₂ b₂) :
    Joined (a₁ * a₂) (b₁ * b₂) := by
  rcases h₁ with ⟨γ₁⟩
  rcases h₂ with ⟨γ₂⟩
  exact ⟨{
    toFun := fun t => γ₁ t * γ₂ t
    continuous_toFun := γ₁.continuous.mul γ₂.continuous
    source' := by simp
    target' := by simp }⟩

/-- Every invertible operator on `ℝ^k` (`k > 0`) is path-connected to `1` (if `det > 0`)
or to `reflGL k hk` (if `det < 0`). -/
private lemma glFin_joined_one_or_refl {k : ℕ} (hk : 0 < k)
    (A : BoundedGL (EuclideanSpace ℝ (Fin k))) :
    if 0 < detOp k A.1 then Joined A 1 else Joined A (reflGL k hk) := by
  -- Helper: construct unit from invertible matrix `M`
  let unitOfMat (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.det ≠ 0) :
      BoundedGL (EuclideanSpace ℝ (Fin k)) :=
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    ⟨opOfMat k M, opOfMat k M⁻¹,
     by rw [← opOfMat_mul, Matrix.mul_nonsing_inv M hu, opOfMat_one],
     by rw [← opOfMat_mul, Matrix.nonsing_inv_mul M hu, opOfMat_one]⟩
  have hunit_mul : ∀ (M N : Matrix (Fin k) (Fin k) ℝ) (hM : M.det ≠ 0) (hN : N.det ≠ 0),
      unitOfMat (M * N) (by rw [Matrix.det_mul]; exact mul_ne_zero hM hN) =
        unitOfMat M hM * unitOfMat N hN := by
    intro M N hM hN; apply Units.ext; exact opOfMat_mul k M N
  -- Helper: single diagonal entry `diagSingle i c`
  let diagSingle (i : Fin k) (c : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal (fun j : Fin k => if j = i then c else 1)
  have hdet_diagSingle : ∀ (i : Fin k) (c : ℝ), (diagSingle i c).det = c := by
    intro i c
    rw [Matrix.det_diagonal, Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdiagSingle_mul : ∀ (i : Fin k) (c d : ℝ),
      diagSingle i c * diagSingle i d = diagSingle i (c * d) := by
    intro i c d
    simp only [diagSingle, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; split_ifs <;> simp
  have hdiagSingle_one : ∀ (i : Fin k), diagSingle i 1 = 1 := by
    intro i; unfold diagSingle; rw [← Matrix.diagonal_one]; congr 1; ext j; simp
  -- Core statement on matrices, proved by `Matrix.diagonal_transvection_induction_of_det_ne_zero`
  let P (M : Matrix (Fin k) (Fin k) ℝ) : Prop :=
    ∀ hM : M.det ≠ 0,
      if 0 < M.det then Joined (unitOfMat M hM) 1 else Joined (unitOfMat M hM) (reflGL k hk)
  have hP_mul : ∀ M N, M.det ≠ 0 → N.det ≠ 0 → P M → P N → P (M * N) := by
    intro M N hM hN hPM hPN hMN
    rw [hunit_mul M N hM hN]
    have h1 := hPM hM
    have h2 := hPN hN
    rcases lt_or_gt_of_ne hM with hMneg | hMpos <;> rcases lt_or_gt_of_ne hN with hNneg | hNpos
    · have hpos : 0 < (M * N).det := by rw [Matrix.det_mul]; exact mul_pos_of_neg_of_neg hMneg hNneg
      rw [if_pos hpos]
      rw [if_neg (not_lt_of_gt hMneg)] at h1
      rw [if_neg (not_lt_of_gt hNneg)] at h2
      simpa [reflGL_mul_self] using joined_mul h1 h2
    · have hneg : (M * N).det < 0 := by rw [Matrix.det_mul]; exact mul_neg_of_neg_of_pos hMneg hNpos
      rw [if_neg (not_lt_of_gt hneg)]
      rw [if_neg (not_lt_of_gt hMneg)] at h1
      rw [if_pos hNpos] at h2
      simpa using joined_mul h1 h2
    · have hneg : (M * N).det < 0 := by rw [Matrix.det_mul]; exact mul_neg_of_pos_of_neg hMpos hNneg
      rw [if_neg (not_lt_of_gt hneg)]
      rw [if_pos hMpos] at h1
      rw [if_neg (not_lt_of_gt hNneg)] at h2
      simpa using joined_mul h1 h2
    · have hpos : 0 < (M * N).det := by rw [Matrix.det_mul]; exact mul_pos hMpos hNpos
      rw [if_pos hpos]
      rw [if_pos hMpos] at h1
      rw [if_pos hNpos] at h2
      simpa using joined_mul h1 h2
  have hP_diagSingle : ∀ (i : Fin k) (c : ℝ), c ≠ 0 → P (diagSingle i c) := by
    intro i c hc hdet
    rw [hdet_diagSingle]
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · -- Negative entry `c < 0`: connect to `diagSingle i (-1)`, then conjugate `reflGL` by 2D rotation
      rw [if_neg (not_lt_of_gt hcneg)]
      have hneg_seg : ∀ s : I, (1 - (s : ℝ)) * c + (s : ℝ) * (-1) < 0 := fun s => by
        rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
        · rw [← hs0]; linarith
        · nlinarith [s.2.2]
      have hjoin_neg1 : Joined (unitOfMat (diagSingle i c) hdet)
          (unitOfMat (diagSingle i (-1)) (by rw [hdet_diagSingle]; norm_num)) := by
        refine ⟨{
          toFun := fun s =>
            let val : ℝ := (1 - (s : ℝ)) * c + (s : ℝ) * (-1)
            ⟨opOfMat k (diagSingle i val), opOfMat k (diagSingle i val⁻¹),
             by rw [← opOfMat_mul, hdiagSingle_mul, mul_inv_cancel₀ (hneg_seg s).ne, hdiagSingle_one, opOfMat_one],
             by rw [← opOfMat_mul, hdiagSingle_mul, inv_mul_cancel₀ (hneg_seg s).ne, hdiagSingle_one, opOfMat_one]⟩
          continuous_toFun := by
            rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
            change Continuous (fun s : I => opOfMat k (diagSingle i ((1 - (s : ℝ)) * c + (s : ℝ) * (-1))))
            refine (opOfMat_continuous k).comp (continuous_pi fun a => continuous_pi fun b => ?_)
            change Continuous (fun s : I => if a = b then (if a = i then (1 - (s : ℝ)) * c + (s : ℝ) * (-1) else 1) else 0)
            split_ifs
            · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                (continuous_subtype_val.mul continuous_const)
            · exact continuous_const
            · exact continuous_const
          source' := by apply Units.ext; simp [unitOfMat]
          target' := by apply Units.ext; simp [unitOfMat] }⟩
      refine hjoin_neg1.trans ?_
      by_cases hi0 : i = ⟨0, hk⟩
      · subst hi0
        have heq : unitOfMat (diagSingle ⟨0, hk⟩ (-1)) (by rw [hdet_diagSingle]; norm_num) = reflGL k hk := by
          apply Units.ext; rfl
        rw [heq]
      · -- Rotate the `(⟨0, hk⟩, i)` plane by `θ ∈ [0, π/2]` to conjugate `reflGL` to `diagSingle i (-1)`
        let idx0 : Fin k := ⟨0, hk⟩
        let rotMat (θ : ℝ) : Matrix (Fin k) (Fin k) ℝ := fun a b =>
          if a = idx0 ∧ b = idx0 then Real.cos θ
          else if a = i ∧ b = i then Real.cos θ
          else if a = idx0 ∧ b = i then -Real.sin θ
          else if a = i ∧ b = idx0 then Real.sin θ
          else if a = b then 1
          else 0
        have hsum2 : ∀ f : Fin k → ℝ, (∀ x, x ≠ idx0 → x ≠ i → f x = 0) →
            ∑ x : Fin k, f x = f idx0 + f i := by
          intro f hf
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
          have hi_mem : i ∈ Finset.univ.erase idx0 := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
          rw [← Finset.add_sum_erase _ _ hi_mem]
          have hrest : ∑ x ∈ (Finset.univ.erase idx0).erase i, f x = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hx
            exact hf x hx.2.1 hx.1
          rw [hrest, add_zero]
        have hi0' : i ≠ idx0 := hi0
        have hrot00 : ∀ θ, rotMat θ idx0 idx0 = Real.cos θ := fun θ => by simp [rotMat]
        have hrot0i : ∀ θ, rotMat θ idx0 i = -Real.sin θ := fun θ => by simp [rotMat, hi0', Ne.symm hi0']
        have hroti0 : ∀ θ, rotMat θ i idx0 = Real.sin θ := fun θ => by simp [rotMat, hi0', Ne.symm hi0']
        have hrotii : ∀ θ, rotMat θ i i = Real.cos θ := fun θ => by simp [rotMat, hi0', Ne.symm hi0']
        have hrot_off0 : ∀ θ x, x ≠ idx0 → x ≠ i → rotMat θ idx0 x = 0 := fun θ x hx0 hxi => by
          simp [rotMat, hx0, hxi, Ne.symm hx0]
        have hrot_offi : ∀ θ x, x ≠ idx0 → x ≠ i → rotMat θ i x = 0 := fun θ x hx0 hxi => by
          simp [rotMat, hx0, hxi, Ne.symm hxi]
        have hrot_mul : ∀ θ : ℝ, rotMat θ * rotMat (-θ) = 1 := by
          intro θ
          ext a b
          rw [Matrix.mul_apply, Matrix.one_apply]
          have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
            rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
          by_cases ha0 : a = idx0
          · rw [ha0, hsum2 _ (fun x hx0 hxi => by rw [hrot_off0 θ x hx0 hxi, zero_mul])]
            by_cases hb0 : b = idx0
            · rw [hb0, if_pos rfl]
              simp only [hrot00, hrot0i, hroti0, Real.cos_neg, Real.sin_neg]; linarith [hcs]
            · by_cases hbi : b = i
              · rw [hbi, if_neg (Ne.symm hi0')]
                simp only [hrot00, hrot0i, hrotii, Real.cos_neg, Real.sin_neg]; ring
              · rw [hrot_off0 (-θ) b hb0 hbi, hrot_offi (-θ) b hb0 hbi, if_neg (Ne.symm hb0)]
                ring
          · by_cases hai : a = i
            · rw [hai, hsum2 _ (fun x hx0 hxi => by rw [hrot_offi θ x hx0 hxi, zero_mul])]
              by_cases hb0 : b = idx0
              · rw [hb0, if_neg hi0']
                simp only [hroti0, hrotii, hrot00, Real.cos_neg, Real.sin_neg]; ring
              · by_cases hbi : b = i
                · rw [hbi, if_pos rfl]
                  simp only [hroti0, hrotii, hrot0i, Real.cos_neg, Real.sin_neg]; linarith [hcs]
                · rw [hrot_off0 (-θ) b hb0 hbi, hrot_offi (-θ) b hb0 hbi, if_neg (Ne.symm hbi)]
                  ring
            · rw [Finset.sum_eq_single a]
              · by_cases hab : a = b
                · rw [hab]; simp [rotMat, ha0, hai, hab ▸ ha0, hab ▸ hai]
                · simp [rotMat, ha0, hai, hab]
              · intro x _ hxa
                have : rotMat θ a x = 0 := by simp [rotMat, ha0, hai, Ne.symm hxa]
                rw [this, zero_mul]
              · intro h; exact (h (Finset.mem_univ _)).elim
        have hrot0 : rotMat 0 = 1 := by
          ext a b
          simp only [rotMat, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
          by_cases ha0 : a = idx0 <;> by_cases hb0 : b = idx0 <;>
            by_cases hai : a = i <;> by_cases hbi : b = i <;>
            simp [ha0, hb0, hai, hbi, hi0', Ne.symm hi0']
        have hrot_conj : rotMat (Real.pi / 2) * diagSingle idx0 (-1) * rotMat (-(Real.pi / 2)) =
            diagSingle i (-1) := by
          ext a b
          rw [Matrix.mul_apply]
          have h1 : ∀ x : Fin k, (rotMat (Real.pi / 2) * diagSingle idx0 (-1)) a x =
              rotMat (Real.pi / 2) a x * (if x = idx0 then -1 else 1) := fun x => by
            rw [Matrix.mul_apply, Finset.sum_eq_single x]
            · simp [diagSingle]
            · intro y _ hy; simp [diagSingle, hy]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp_rw [h1]
          simp only [diagSingle, Matrix.diagonal_apply]
          by_cases ha0 : a = idx0
          · rw [ha0, Finset.sum_eq_single i]
            · rw [if_neg hi0, hrot0i, Real.sin_pi_div_two]
              by_cases hb0 : b = idx0
              · rw [hb0, hroti0, Real.sin_neg, Real.sin_pi_div_two, if_pos rfl, if_neg (Ne.symm hi0)]
                norm_num
              · by_cases hbi : b = i
                · rw [hbi, hrotii, Real.cos_neg, Real.cos_pi_div_two, if_neg (Ne.symm hi0)]
                  norm_num
                · rw [hrot_offi (-(Real.pi / 2)) b hb0 hbi, if_neg (Ne.symm hb0)]
                  ring
            · intro x _ hxi
              have : rotMat (Real.pi / 2) idx0 x = 0 := by
                by_cases hx0 : x = idx0
                · rw [hx0, hrot00, Real.cos_pi_div_two]
                · exact hrot_off0 _ x hx0 hxi
              rw [this, zero_mul, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · by_cases hai : a = i
            · rw [hai, Finset.sum_eq_single idx0]
              · rw [if_pos rfl, hroti0, Real.sin_pi_div_two]
                by_cases hbi : b = i
                · rw [hbi, hrot0i, Real.sin_neg, Real.sin_pi_div_two, if_pos rfl, if_pos rfl]
                  norm_num
                · by_cases hb0 : b = idx0
                  · rw [hb0, hrot00, Real.cos_neg, Real.cos_pi_div_two, if_neg hi0]
                    norm_num
                  · rw [hrot_off0 (-(Real.pi / 2)) b hb0 hbi, if_neg (Ne.symm hbi)]
                    ring
              · intro x _ hx0
                have : rotMat (Real.pi / 2) i x = 0 := by
                  by_cases hxi : x = i
                  · rw [hxi, hrotii, Real.cos_pi_div_two]
                  · exact hrot_offi _ x hx0 hxi
                rw [this, zero_mul, zero_mul]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [Finset.sum_eq_single a]
              · by_cases hab : a = b
                · rw [hab]; simp [rotMat, ha0, hai, hab ▸ ha0, hab ▸ hai]
                · simp [rotMat, ha0, hai, hab]
              · intro x _ hxa
                have : rotMat (Real.pi / 2) a x = 0 := by
                  simp [rotMat, ha0, hai, Ne.symm hxa]
                rw [this, zero_mul, zero_mul]
              · intro h; exact (h (Finset.mem_univ _)).elim
        let rotU (θ : ℝ) : BoundedGL (EuclideanSpace ℝ (Fin k)) :=
          ⟨opOfMat k (rotMat θ), opOfMat k (rotMat (-θ)),
           by rw [← opOfMat_mul, hrot_mul θ, opOfMat_one],
           by
             have h := hrot_mul (-θ)
             rw [neg_neg] at h
             rw [← opOfMat_mul, h, opOfMat_one]⟩
        have hrotU_cont : Continuous rotU := by
          rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
          change Continuous (fun θ : ℝ => opOfMat k (rotMat θ))
          refine (opOfMat_continuous k).comp (continuous_pi fun a => continuous_pi fun b => ?_)
          change Continuous (fun θ : ℝ => rotMat θ a b)
          dsimp only [rotMat]
          split_ifs
          · exact Real.continuous_cos
          · exact Real.continuous_cos
          · exact Real.continuous_sin.neg
          · exact Real.continuous_sin
          · exact continuous_const
          · exact continuous_const
        refine Joined.symm ⟨{
          toFun := fun s => rotU ((s : ℝ) * (Real.pi / 2)) * reflGL k hk * rotU (-((s : ℝ) * (Real.pi / 2)))
          continuous_toFun :=
            ((hrotU_cont.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const).mul
              (hrotU_cont.comp ((continuous_subtype_val.mul continuous_const).neg))
          source' := by
            apply Units.ext
            change opOfMat k (rotMat ((0 : ℝ) * (Real.pi / 2))) * (reflGL k hk).1 *
              opOfMat k (rotMat (-((0 : ℝ) * (Real.pi / 2)))) = (reflGL k hk).1
            simp [hrot0, opOfMat_one]
          target' := by
            apply Units.ext
            change opOfMat k (rotMat ((1 : ℝ) * (Real.pi / 2))) * opOfMat k (diagSingle idx0 (-1)) *
              opOfMat k (rotMat (-((1 : ℝ) * (Real.pi / 2)))) = opOfMat k (diagSingle i (-1))
            rw [one_mul, ← opOfMat_mul, ← opOfMat_mul, hrot_conj] }⟩
    · -- Positive entry `c > 0`: straight line to `1`
      rw [if_pos hcpos]
      have hpos_seg : ∀ s : I, 0 < (1 - (s : ℝ)) * c + (s : ℝ) * 1 := fun s => by
        rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
        · rw [← hs0]; linarith
        · nlinarith [s.2.2]
      exact ⟨{
        toFun := fun s =>
          let val : ℝ := (1 - (s : ℝ)) * c + (s : ℝ) * 1
          ⟨opOfMat k (diagSingle i val), opOfMat k (diagSingle i val⁻¹),
           by rw [← opOfMat_mul, hdiagSingle_mul, mul_inv_cancel₀ (hpos_seg s).ne', hdiagSingle_one, opOfMat_one],
           by rw [← opOfMat_mul, hdiagSingle_mul, inv_mul_cancel₀ (hpos_seg s).ne', hdiagSingle_one, opOfMat_one]⟩
        continuous_toFun := by
          rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
          change Continuous (fun s : I => opOfMat k (diagSingle i ((1 - (s : ℝ)) * c + (s : ℝ) * 1)))
          refine (opOfMat_continuous k).comp (continuous_pi fun a => continuous_pi fun b => ?_)
          change Continuous (fun s : I => if a = b then (if a = i then (1 - (s : ℝ)) * c + (s : ℝ) * 1 else 1) else 0)
          split_ifs
          · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)
          · exact continuous_const
          · exact continuous_const
        source' := by apply Units.ext; simp [unitOfMat]
        target' := by apply Units.ext; simp [hdiagSingle_one, opOfMat_one] }⟩
  have hP_all : P (matOfOp k A.1) := by
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero P (matOfOp k A.1) (detOp_ne_zero k A)
      ?_ ?_ hP_mul
    · intro D hD
      have hDi : ∀ i : Fin k, D i ≠ 0 := by
        rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
        exact fun i => hD i (Finset.mem_univ i)
      -- Induction on prefix length `n ≤ k` for `Matrix.diagonal (fun j => if j.1 < n then D j else 1)`
      have hP_pref : ∀ n : ℕ, n ≤ k → P (Matrix.diagonal (fun j : Fin k => if j.1 < n then D j else 1)) := by
        intro n
        induction n with
        | zero =>
          intro _ h1
          have hmat1 : Matrix.diagonal (fun j : Fin k => if j.1 < 0 then D j else 1) = 1 := by
            rw [← Matrix.diagonal_one]; congr 1
          have hu1 : unitOfMat (Matrix.diagonal (fun j : Fin k => if j.1 < 0 then D j else 1)) h1 = 1 := by
            apply Units.ext; change opOfMat k _ = 1; rw [hmat1, opOfMat_one]
          rw [hu1, hmat1, Matrix.det_one, if_pos zero_lt_one]
        | succ n ih =>
          intro hnk
          have hlt : n < k := by omega
          let Mprev : Matrix (Fin k) (Fin k) ℝ :=
            Matrix.diagonal (fun j : Fin k => if j.1 < n then D j else 1)
          have hfactor : Matrix.diagonal (fun j : Fin k => if j.1 < n + 1 then D j else 1) =
              diagSingle ⟨n, hlt⟩ (D ⟨n, hlt⟩) * Mprev := by
            simp only [diagSingle, Mprev, Matrix.diagonal_mul_diagonal]
            congr 1; ext j
            by_cases hjn : j.1 < n
            · have hne : j ≠ ⟨n, hlt⟩ := fun heq => by rw [heq] at hjn; exact lt_irrefl n hjn
              have hlt1 : j.1 < n + 1 := by omega
              simp [hjn, hne, hlt1]
            · by_cases hjeq : j = ⟨n, hlt⟩
              · subst hjeq; simp
              · have hnot1 : ¬ j.1 < n + 1 := by
                  intro h1
                  have hjn_eq : j.1 = n := by omega
                  exact hjeq (Fin.ext hjn_eq)
                simp [hjn, hjeq, hnot1]
          have hdet_prev : Mprev.det ≠ 0 := by
            rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
            intro j _; split_ifs; exact hDi j; exact one_ne_zero
          rw [hfactor]
          exact hP_mul _ _ (by rw [hdet_diagSingle]; exact hDi ⟨n, hlt⟩) hdet_prev
            (hP_diagSingle ⟨n, hlt⟩ (D ⟨n, hlt⟩) (hDi ⟨n, hlt⟩)) (ih (by omega))
      have hDeq : Matrix.diagonal D = Matrix.diagonal (fun j : Fin k => if j.1 < k then D j else 1) := by
        congr 1; ext j; simp [j.2]
      rw [hDeq]; exact hP_pref k le_rfl
    · intro t hdet
      rw [t.det, if_pos zero_lt_one]
      exact ⟨{
        toFun := fun s =>
          ⟨opOfMat k (Matrix.transvection t.i t.j ((1 - (s : ℝ)) * t.c)),
           opOfMat k (Matrix.transvection t.i t.j (-((1 - (s : ℝ)) * t.c))),
           by rw [← opOfMat_mul, Matrix.transvection_mul_transvection_same t.i t.j t.hij, add_neg_cancel,
                  Matrix.transvection_zero, opOfMat_one],
           by rw [← opOfMat_mul, Matrix.transvection_mul_transvection_same t.i t.j t.hij, neg_add_cancel,
                  Matrix.transvection_zero, opOfMat_one]⟩
        continuous_toFun := by
          rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
          change Continuous (fun s : I => opOfMat k (Matrix.transvection t.i t.j ((1 - (s : ℝ)) * t.c)))
          refine (opOfMat_continuous k).comp (continuous_pi fun a => continuous_pi fun b => ?_)
          change Continuous (fun s : I => (1 : Matrix (Fin k) (Fin k) ℝ) a b +
            Matrix.single t.i t.j ((1 - (s : ℝ)) * t.c) a b)
          refine continuous_const.add ?_
          simp only [Matrix.single_apply]
          split_ifs
          · exact (continuous_const.sub continuous_subtype_val).mul continuous_const
          · exact continuous_const
        source' := by apply Units.ext; simp [unitOfMat, Matrix.TransvectionStruct.toMatrix]
        target' := by apply Units.ext; simp [Matrix.transvection_zero, opOfMat_one] }⟩
  have hres := hP_all (detOp_ne_zero k A)
  have hAeq : unitOfMat (matOfOp k A.1) (detOp_ne_zero k A) = A := by
    apply Units.ext; exact opOfMat_matOfOp k A.1
  rw [hAeq] at hres
  exact hres

private lemma pi0_mapPi {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (x : X) :
    HomotopyGroup.pi0EquivZerothHomotopy
      (mapPi 0 f hf (HomotopyGroup.pi0EquivZerothHomotopy.symm (Quotient.mk _ x))) =
    Quotient.mk _ (f x) := rfl

/-- `π₀(GL_c(H)) ≃ ℤ/2ℤ` for any infinite-dimensional separable real Hilbert space `H`. -/
theorem zerothHomotopy_GLc_equiv_zmod2 {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) :
    Nonempty (ZerothHomotopy (GLc H) ≃ ZMod 2) := by
  obtain ⟨b⟩ := exists_nat_hilbertBasis hinf
  obtain ⟨hsurj, hinj⟩ := palais_stabilization b 0
  let R1 : GLc H := embedGL b 1 (reflGL 1 zero_lt_one)
  let Φ : ZMod 2 → ZerothHomotopy (GLc H) := fun x =>
    if x = 0 then Quotient.mk _ 1 else Quotient.mk _ R1
  have hΦ_surj : Function.Surjective Φ := by
    intro z
    obtain ⟨k, y, hy⟩ := hsurj (HomotopyGroup.pi0EquivZerothHomotopy.symm z)
    let m : ℕ := max k 1
    have hkm : k ≤ m := le_max_left k 1
    have h1m : 1 ≤ m := le_max_right k 1
    have hzm : z = HomotopyGroup.pi0EquivZerothHomotopy
        (mapPi 0 (embedGLCont b k) (map_one (embedGL b k)) y) := by
      rw [hy, Equiv.apply_symm_apply]
    obtain ⟨A, hA⟩ := Quotient.exists_rep (HomotopyGroup.pi0EquivZerothHomotopy y)
    have hy_eq : y = HomotopyGroup.pi0EquivZerothHomotopy.symm (Quotient.mk _ A) := by
      rw [hA, Equiv.symm_apply_apply]
    have hz_emb : z = Quotient.mk _ (embedGL b m (stabGL hkm A)) := by
      rw [hzm, hy_eq]
      have hm1 : HomotopyGroup.pi0EquivZerothHomotopy
          (mapPi 0 (embedGLCont b k) (map_one (embedGL b k))
            (HomotopyGroup.pi0EquivZerothHomotopy.symm (Quotient.mk _ A))) =
          Quotient.mk _ (embedGL b k A) :=
        pi0_mapPi (embedGLCont b k) (map_one (embedGL b k)) A
      rw [hm1, ← embedGL_comp_stabGL b hkm A]
    have hjoin := glFin_joined_one_or_refl h1m (stabGL hkm A)
    split_ifs at hjoin with hpos
    · refine ⟨0, ?_⟩
      simp only [Φ, ↓reduceIte]
      rw [hz_emb]
      have hq : (Quotient.mk _ (embedGL b m (stabGL hkm A)) : ZerothHomotopy (GLc H)) =
          Quotient.mk _ (embedGL b m 1) :=
        Quotient.sound (by
          rcases hjoin with ⟨γ⟩
          exact ⟨γ.map (embedGLCont b m).continuous⟩)
      rw [hq, map_one]
    · refine ⟨1, ?_⟩
      simp only [Φ, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
      rw [hz_emb]
      have hR_eq : embedGL b m (reflGL m h1m) = R1 := by
        rw [← stabGL_reflGL_one h1m, embedGL_comp_stabGL]
      have hq : (Quotient.mk _ (embedGL b m (stabGL hkm A)) : ZerothHomotopy (GLc H)) =
          Quotient.mk _ (embedGL b m (reflGL m h1m)) :=
        Quotient.sound (by
          rcases hjoin with ⟨γ⟩
          exact ⟨γ.map (embedGLCont b m).continuous⟩)
      rw [hq, hR_eq]
  have hΦ_inj : Function.Injective Φ := by
    have hne : (Quotient.mk _ (1 : GLc H) : ZerothHomotopy (GLc H)) ≠ Quotient.mk _ R1 := by
      intro heq
      have hpi_eq : mapPi 0 (embedGLCont b 1) (map_one (embedGL b 1))
          (HomotopyGroup.pi0EquivZerothHomotopy.symm (Quotient.mk _ (1 : BoundedGL (EuclideanSpace ℝ (Fin 1))))) =
        mapPi 0 (embedGLCont b 1) (map_one (embedGL b 1))
          (HomotopyGroup.pi0EquivZerothHomotopy.symm (Quotient.mk _ (reflGL 1 zero_lt_one))) := by
        apply HomotopyGroup.pi0EquivZerothHomotopy.injective
        have hl := pi0_mapPi (embedGLCont b 1) (map_one (embedGL b 1))
          (1 : BoundedGL (EuclideanSpace ℝ (Fin 1)))
        have hr := pi0_mapPi (embedGLCont b 1) (map_one (embedGL b 1)) (reflGL 1 zero_lt_one)
        rw [hl, hr]
        change (Quotient.mk _ (embedGL b 1 1) : ZerothHomotopy (GLc H)) = Quotient.mk _ R1
        rwa [map_one]
      obtain ⟨m, h1m, hstab_eq⟩ := hinj 1 _ _ hpi_eq
      have hq_eq : (Quotient.mk _ (stabGL h1m (1 : BoundedGL (EuclideanSpace ℝ (Fin 1)))) :
          ZerothHomotopy (BoundedGL (EuclideanSpace ℝ (Fin m)))) =
          Quotient.mk _ (stabGL h1m (reflGL 1 zero_lt_one)) := by
        have h := congrArg HomotopyGroup.pi0EquivZerothHomotopy hstab_eq
        have hl := pi0_mapPi (stabGLCont h1m) (map_one (stabGL h1m))
          (1 : BoundedGL (EuclideanSpace ℝ (Fin 1)))
        have hr := pi0_mapPi (stabGLCont h1m) (map_one (stabGL h1m)) (reflGL 1 zero_lt_one)
        rw [hl, hr] at h
        exact h
      obtain ⟨γ⟩ := Quotient.exact hq_eq
      let fdet : I → ℝ := fun t => detOp m (γ t).1
      have hfdet_cont : Continuous fdet :=
        (detOp_continuous m).comp (Units.isOpenEmbedding_val.continuous.comp γ.continuous)
      have hf0 : fdet 0 = 1 := by
        change detOp m (γ 0).1 = 1
        rw [γ.source, map_one, Units.val_one, detOp_one]
      have hf1 : fdet 1 = -1 := by
        change detOp m (γ 1).1 = -1
        rw [γ.target, stabGL_reflGL_one h1m, detOp_reflGL]
      have h0mem : (0 : ℝ) ∈ Set.Icc (fdet 1) (fdet 0) := by rw [hf0, hf1]; norm_num
      have hconn : IsConnected (fdet '' Set.univ) := isConnected_univ.image fdet hfdet_cont.continuousOn
      have h0img : (0 : ℝ) ∈ fdet '' Set.univ :=
        hconn.Icc_subset ⟨1, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩ h0mem
      rcases h0img with ⟨t, _, ht⟩
      exact detOp_ne_zero m (γ t) ht
    have hΦ0 : Φ 0 = (Quotient.mk _ (1 : GLc H) : ZerothHomotopy (GLc H)) := by
      simp only [Φ, ↓reduceIte]; rfl
    have hΦ1 : Φ 1 = (Quotient.mk _ R1 : ZerothHomotopy (GLc H)) := by
      simp only [Φ, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]; rfl
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exfalso
      change Φ 0 = Φ 1 at hxy
      rw [hΦ0, hΦ1] at hxy
      exact hne hxy
    · exfalso
      change Φ 1 = Φ 0 at hxy
      rw [hΦ0, hΦ1] at hxy
      exact hne hxy.symm
    · rfl
  exact ⟨(Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm⟩

/-- `π₁(Φ₀(H), I) ≃ ℤ/2ℤ` for any infinite-dimensional separable real Hilbert space `H`. -/
theorem fundamentalGroup_fredholmZero_equiv_zmod2 {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) :
    Nonempty (FundamentalGroup (FredholmZero H) (idFredholmZero H) ≃ ZMod 2) := by
  obtain ⟨e0⟩ := pi_succ_fredholmZero_equiv hinf 0
  obtain ⟨ePi0⟩ := zerothHomotopy_GLc_equiv_zmod2 hinf
  exact ⟨HomotopyGroup.pi1EquivFundamentalGroup.symm.trans
    (e0.trans (HomotopyGroup.pi0EquivZerothHomotopy.trans ePi0))⟩

/-- `Φ₀(H)` is not contractible (its fundamental group is `ℤ/2ℤ`). -/
theorem not_contractible_fredholmZero {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) :
    ¬ ContractibleSpace (FredholmZero H) := by
  intro hc
  obtain ⟨e⟩ := fundamentalGroup_fredholmZero_equiv_zmod2 hinf
  have hsub : Subsingleton (FundamentalGroup (FredholmZero H) (idFredholmZero H)) := inferInstance
  have h01 : (0 : ZMod 2) = 1 := e.symm.injective (hsub.elim (e.symm 0) (e.symm 1))
  exact zero_ne_one h01

/-- `Φ(H)` is not contractible (the Fredholm index is continuous and surjective onto `ℤ`). -/
theorem not_contractible_fredholm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) :
    ¬ ContractibleSpace (Fredholm H) := by
  intro hc
  have hpc : PreconnectedSpace (Fredholm H) := inferInstance
  obtain ⟨b⟩ := exists_nat_hilbertBasis hinf
  obtain ⟨T0, hT0⟩ := fredholmIndex_surjective b 0
  obtain ⟨T1, hT1⟩ := fredholmIndex_surjective b 1
  have hsub := IsPreconnected.subsingleton
    (isPreconnected_univ.image (fredholmIndex (E := H)) fredholmIndex_continuous.continuousOn)
    ⟨T0, Set.mem_univ _, hT0⟩ ⟨T1, Set.mem_univ _, hT1⟩
  exact zero_ne_one hsub

end Section8

end OMA.P_mo_338468

theorem OMA.solution : type_of% @OMA.S_mo_338468.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _
    exact ⟨OMA.P_mo_338468.atkinson_iff,
      OMA.P_mo_338468.mem_calkinUnitsZero_iff,
      OMA.P_mo_338468.fredholm_hequiv_calkinUnits,
      OMA.P_mo_338468.fredholmZero_hequiv_calkinUnitsZero,
      OMA.P_mo_338468.isPrincipalGroupBundle_calkinProjGL⟩
  · intro V _ _ _ _ hpos
    exact OMA.P_mo_338468.finite_dim_regime V hpos
  · intro H _ _ _ _ hinf
    obtain ⟨b⟩ := OMA.P_mo_338468.exists_nat_hilbertBasis hinf
    exact ⟨OMA.P_mo_338468.kuiper_contractible hinf,
      OMA.P_mo_338468.fredholmIndex_continuous,
      OMA.P_mo_338468.fredholmIndex_surjective b,
      fun S T => ⟨OMA.P_mo_338468.isFredholm_comp S.2 T.2,
        fun _ => OMA.P_mo_338468.fredholmIndex_comp S T⟩,
      OMA.P_mo_338468.fredholm_hequiv_int_prod_fredholmZero b,
      OMA.P_mo_338468.pi_succ_fredholmZero_equiv hinf,
      OMA.P_mo_338468.palais_stabilization,
      OMA.P_mo_338468.zerothHomotopy_GLc_equiv_zmod2 hinf,
      OMA.P_mo_338468.fundamentalGroup_fredholmZero_equiv_zmod2 hinf,
      OMA.P_mo_338468.not_contractible_fredholmZero hinf,
      OMA.P_mo_338468.not_contractible_fredholm hinf⟩
