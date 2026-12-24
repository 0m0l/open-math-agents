import OMAStatements.S_arxiv_2505_16109
import Mathlib

open OMA.S_arxiv_2505_16109 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_16109.main := by
  intro X _ _ _ Ω _ m p hpFact T h hh_nonneg hh_mem hdom
  have hp : 1 ≤ p := by
    have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := by
      simpa [ENNReal.ofReal_one] using hpFact.out
    by_contra hlt
    push Not at hlt
    rcases le_or_gt p 0 with hp0 | hp0
    · rw [ENNReal.ofReal_of_nonpos hp0] at h1
      exact not_le_of_gt (ENNReal.ofReal_pos.mpr zero_lt_one) h1
    · exact not_le_of_gt hlt ((ENNReal.ofReal_le_ofReal_iff hp0.le).mp h1)
  have hp_pos : 0 < p := by linarith
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  intro n x
  -- First upgrade order-boundedness from the open unit ball to all of X.
  have hdom_all : ∀ y : X, ∀ᵐ ω ∂m, ‖(T y : Ω → ℂ) ω‖ ≤ ‖y‖ * h ω := by
    intro y
    by_cases hy : y = 0
    · subst hy
      have h0 : ((T 0 : Lp ℂ (ENNReal.ofReal p) m) : Ω → ℂ) =ᵐ[m] (0 : Ω → ℂ) := by
        rw [map_zero]
        exact Lp.coeFn_zero ℂ (ENNReal.ofReal p) m
      filter_upwards [h0] with ω hω
      rw [hω]
      simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hseq : ∀ k : ℕ, ∀ᵐ ω ∂m,
          ((k + 1 : ℝ) / (k + 2 : ℝ)) * ‖(T y : Ω → ℂ) ω‖ ≤ ‖y‖ * h ω := by
        intro k
        let s : ℝ := ((k + 1 : ℝ) / (k + 2 : ℝ)) / ‖y‖
        have hs_pos : 0 < s := by positivity
        have hsy_lt : ‖(s : ℂ) • y‖ < 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          have : s * ‖y‖ = (k + 1 : ℝ) / (k + 2 : ℝ) := div_mul_cancel₀ _ hy_pos.ne'
          rw [this, div_lt_one (by positivity)]
          linarith
        have hsmul : (T ((s : ℂ) • y) : Ω → ℂ) =ᵐ[m] fun ω => (s : ℂ) * (T y : Ω → ℂ) ω := by
          rw [map_smul]
          exact Lp.coeFn_smul (s : ℂ) (T y)
        filter_upwards [hdom ((s : ℂ) • y) hsy_lt, hsmul] with ω hω hsm
        rw [hsm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at hω
        have hmul := mul_le_mul_of_nonneg_left hω hy_pos.le
        have hs_cancel : ‖y‖ * (s * ‖(T y : Ω → ℂ) ω‖) =
            ((k + 1 : ℝ) / (k + 2 : ℝ)) * ‖(T y : Ω → ℂ) ω‖ := by
          dsimp [s]
          field_simp [hy_pos.ne']
        linarith
      filter_upwards [ae_all_iff.mpr hseq] with ω hω
      have htend : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℝ) / (k + 2 : ℝ)) * ‖(T y : Ω → ℂ) ω‖)
          Filter.atTop (nhds (1 * ‖(T y : Ω → ℂ) ω‖)) := by
        apply Filter.Tendsto.mul_const
        have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (k + 2 : ℝ))
            Filter.atTop (nhds (1 - 0)) := by
          apply tendsto_const_nhds.sub
          have hadd : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 2) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          exact tendsto_const_nhds.div_atTop hadd
        have heq : (fun k : ℕ => ((k + 1 : ℝ) / (k + 2 : ℝ))) =
            fun k : ℕ => (1 : ℝ) - 1 / (k + 2 : ℝ) := by
          ext k
          have hk : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hk]
          ring
        rw [heq]
        simpa using h1
      simpa using le_of_tendsto htend (Filter.Eventually.of_forall hω)
  -- Helper: coeFn of a finite sum in Lp.
  have hLp_sum : ∀ (s : Finset (Fin n)) (f : Fin n → Lp ℂ (ENNReal.ofReal p) m),
      ((∑ i ∈ s, f i : Lp ℂ (ENNReal.ofReal p) m) : Ω → ℂ) =ᵐ[m]
        fun ω => ∑ i ∈ s, (f i : Ω → ℂ) ω := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) m] with ω hω
      simpa using hω
    | cons a t hat ih =>
      have hadd := Lp.coeFn_add (f a) (∑ i ∈ t, f i)
      filter_upwards [hadd, ih] with ω hω hi
      rw [Finset.sum_cons]
      exact hω.trans (by rw [Pi.add_apply, hi, Finset.sum_cons])
  -- Rational complex coefficients form a countable dense subset of Fin n → ℂ.
  let toC : ℚ × ℚ → ℂ := fun q => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
  have hdense_toC : DenseRange toC := by
    rw [Metric.denseRange_iff]
    intro z ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨q1, hq1_lt, hq1_gt⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
    obtain ⟨q2, hq2_lt, hq2_gt⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
    refine ⟨(q1, q2), ?_⟩
    rw [dist_eq_norm]
    have hdiff : z - toC (q1, q2) = ((z.re - q1 : ℝ) : ℂ) + ((z.im - q2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [toC]
    rw [hdiff]
    calc
      ‖((z.re - q1 : ℝ) : ℂ) + ((z.im - q2 : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((z.re - q1 : ℝ) : ℂ)‖ + ‖((z.im - q2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re - q1| + |z.im - q2| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε / 2 + ε / 2 := by
          apply add_lt_add
          · exact abs_lt.mpr ⟨by linarith, by linarith⟩
          · exact abs_lt.mpr ⟨by linarith, by linarith⟩
      _ = ε := by ring
  let qVec : (Fin n → ℚ × ℚ) → (Fin n → ℂ) := fun q i => toC (q i)
  have hdense_q : DenseRange qVec := by
    have : qVec = Pi.map (fun _ : Fin n => toC) := rfl
    rw [this]
    exact DenseRange.piMap (fun _ => hdense_toC)
  have hrat_ae : ∀ q : Fin n → ℚ × ℚ, ∀ᵐ ω ∂m,
      ‖∑ i : Fin n, qVec q i * (T (x i) : Ω → ℂ) ω‖ ≤
        ‖∑ i : Fin n, qVec q i • x i‖ * h ω := by
    intro q
    have hlin : (T (∑ i : Fin n, qVec q i • x i) : Ω → ℂ) =ᵐ[m]
        fun ω => ∑ i : Fin n, qVec q i * (T (x i) : Ω → ℂ) ω := by
      rw [map_sum]
      have hsum := hLp_sum Finset.univ (fun i => T (qVec q i • x i))
      have hsmul : ∀ i : Fin n,
          (T (qVec q i • x i) : Ω → ℂ) =ᵐ[m] fun ω => qVec q i * (T (x i) : Ω → ℂ) ω := by
        intro i
        rw [map_smul]
        exact Lp.coeFn_smul (qVec q i) (T (x i))
      filter_upwards [hsum, ae_all_iff.mpr hsmul] with ω hω hsi
      rw [hω]
      exact Finset.sum_congr rfl fun i _ => hsi i
    filter_upwards [hdom_all (∑ i : Fin n, qVec q i • x i), hlin] with ω hω hl
    rwa [← hl]
  -- Extend from countable dense set to all a : Fin n → ℂ, simultaneously for a.e. ω.
  have hall_ae : ∀ᵐ ω ∂m,
      0 ≤ h ω ∧ ∀ a : Fin n → ℂ,
        ‖∑ i : Fin n, a i * (T (x i) : Ω → ℂ) ω‖ ≤ ‖∑ i : Fin n, a i • x i‖ * h ω := by
    filter_upwards [hh_nonneg, ae_all_iff.mpr hrat_ae] with ω hω_nn hqω
    refine ⟨hω_nn, ?_⟩
    have hcontL : Continuous (fun a : Fin n → ℂ => ‖∑ i : Fin n, a i * (T (x i) : Ω → ℂ) ω‖) :=
      Continuous.norm (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
    have hcontR : Continuous (fun a : Fin n → ℂ => ‖∑ i : Fin n, a i • x i‖ * h ω) :=
      (Continuous.norm (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)).mul
        continuous_const
    have hcl : IsClosed {a : Fin n → ℂ |
        ‖∑ i : Fin n, a i * (T (x i) : Ω → ℂ) ω‖ ≤ ‖∑ i : Fin n, a i • x i‖ * h ω} :=
      isClosed_le hcontL hcontR
    have hsub : Set.range qVec ⊆ {a : Fin n → ℂ |
        ‖∑ i : Fin n, a i * (T (x i) : Ω → ℂ) ω‖ ≤ ‖∑ i : Fin n, a i • x i‖ * h ω} :=
      Set.range_subset_iff.mpr hqω
    intro a
    exact hcl.closure_subset_iff.mpr hsub (by rw [hdense_q.closure_eq]; trivial)
  -- Boundedness of the weakLpNorm set.
  have hbdd : BddAbove {r : ℝ | ∃ φ : StrongDual ℂ X, ‖φ‖ < 1 ∧
      r = (∑ i : Fin n, ‖φ (x i)‖ ^ p) ^ (1 / p)} := by
    refine ⟨(∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p), ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) _ (by positivity)
    refine Finset.sum_le_sum fun i _ => ?_
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp_pos.le
    calc
      ‖φ (x i)‖ ≤ ‖φ‖ * ‖x i‖ := φ.le_opNorm (x i)
      _ ≤ 1 * ‖x i‖ := mul_le_mul_of_nonneg_right hφ.le (norm_nonneg _)
      _ = ‖x i‖ := one_mul _
  have hw_nonneg : 0 ≤ weakLpNorm p x := by
    unfold weakLpNorm
    refine le_csSup_of_le hbdd (b := 0) ⟨0, by simp, ?_⟩ ?_
    · rw [Finset.sum_eq_zero (fun i _ => by simp [Real.zero_rpow hp_pos.ne']),
        Real.zero_rpow (by positivity)]
    · exact le_rfl
  -- Pointwise Hahn-Banach estimate for a.e. ω.
  have hpt_ae : ∀ᵐ ω ∂m,
      ∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p ≤ h ω ^ p * weakLpNorm p x ^ p := by
    filter_upwards [hall_ae] with ω ⟨hω_nn, hlin⟩
    let L : (Fin n → ℂ) →ₗ[ℂ] X := Fintype.linearCombination ℂ x
    let M : (Fin n → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ (fun i => (T (x i) : Ω → ℂ) ω)
    have hker : LinearMap.ker L ≤ LinearMap.ker M := by
      intro a ha
      rw [LinearMap.mem_ker] at ha ⊢
      have ha' : ∑ i : Fin n, a i • x i = 0 := by simpa [L, Fintype.linearCombination_apply] using ha
      have hle := hlin a
      rw [ha', norm_zero, zero_mul] at hle
      have hzero : ∑ i : Fin n, a i * (T (x i) : Ω → ℂ) ω = 0 := norm_le_zero_iff.mp hle
      simpa [M, Fintype.linearCombination_apply] using hzero
    let fLin : LinearMap.range L →ₗ[ℂ] ℂ :=
      (Submodule.liftQ (LinearMap.ker L) M hker).comp L.quotKerEquivRange.symm.toLinearMap
    have hfBound : ∀ v : LinearMap.range L, ‖fLin v‖ ≤ h ω * ‖v‖ := by
      intro v
      obtain ⟨a, ha⟩ := v.2
      have hv : L.quotKerEquivRange.symm v = Submodule.Quotient.mk a := by
        apply L.quotKerEquivRange.injective
        rw [LinearEquiv.apply_symm_apply]
        exact Subtype.ext (by simpa [LinearMap.quotKerEquivRange_apply_mk] using ha.symm)
      change ‖(Submodule.liftQ (LinearMap.ker L) M hker) (L.quotKerEquivRange.symm v)‖ ≤ h ω * ‖v.1‖
      rw [hv, Submodule.liftQ_apply, ← ha]
      simpa [M, L, Fintype.linearCombination_apply, mul_comm] using hlin a
    let fCLM : StrongDual ℂ (LinearMap.range L) := fLin.mkContinuous (h ω) hfBound
    have hfNorm : ‖fCLM‖ ≤ h ω := LinearMap.mkContinuous_norm_le fLin hω_nn hfBound
    obtain ⟨ψ, hψ_ext, hψ_norm⟩ := exists_extension_norm_eq (LinearMap.range L) fCLM
    have hψ_le : ‖ψ‖ ≤ h ω := hψ_norm.trans_le hfNorm
    have hψ_eval : ∀ i : Fin n, ψ (x i) = (T (x i) : Ω → ℂ) ω := by
      intro i
      have hmem : x i ∈ LinearMap.range L := ⟨Pi.single i 1, by simp [L, Fintype.linearCombination_apply]⟩
      have h1 : ψ (x i) = fCLM ⟨x i, hmem⟩ := hψ_ext ⟨x i, hmem⟩
      rw [h1]
      have hq : L.quotKerEquivRange.symm ⟨x i, hmem⟩ = Submodule.Quotient.mk (Pi.single i 1) := by
        apply L.quotKerEquivRange.injective
        rw [LinearEquiv.apply_symm_apply]
        exact Subtype.ext (by simp [L, LinearMap.quotKerEquivRange_apply_mk])
      change (Submodule.liftQ (LinearMap.ker L) M hker) (L.quotKerEquivRange.symm ⟨x i, hmem⟩) = _
      rw [hq, Submodule.liftQ_apply]
      simp [M, Fintype.linearCombination_apply, Pi.single_apply]
    have hrpow_le : (∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p) ^ (1 / p) ≤ h ω * weakLpNorm p x := by
      by_cases h0 : h ω = 0
      · have hψ0 : ψ = 0 := norm_le_zero_iff.mp (h0 ▸ hψ_le)
        have hzero : ∀ i : Fin n, (T (x i) : Ω → ℂ) ω = 0 := fun i => by
          rw [← hψ_eval i, hψ0]; simp
        simp [h0, hzero, Real.zero_rpow hp_pos.ne', Real.zero_rpow (inv_ne_zero hp_pos.ne')]
      · have hpos : 0 < h ω := lt_of_le_of_ne hω_nn (Ne.symm h0)
        have ht : ∀ k : ℕ,
            ((k + 1 : ℝ) / (k + 2 : ℝ)) * (∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p) ^ (1 / p) ≤
              h ω * weakLpNorm p x := by
          intro k
          let c : ℝ := ((k + 1 : ℝ) / (k + 2 : ℝ)) / h ω
          have hc_pos : 0 < c := by positivity
          let φ : StrongDual ℂ X := (c : ℂ) • ψ
          have hφ_lt : ‖φ‖ < 1 := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
            calc
              c * ‖ψ‖ ≤ c * h ω := mul_le_mul_of_nonneg_left hψ_le hc_pos.le
              _ = (k + 1 : ℝ) / (k + 2 : ℝ) := div_mul_cancel₀ _ hpos.ne'
              _ < 1 := by rw [div_lt_one (by positivity)]; linarith
          have hmem : (∑ i : Fin n, ‖φ (x i)‖ ^ p) ^ (1 / p) ≤ weakLpNorm p x :=
            le_csSup hbdd ⟨φ, hφ_lt, rfl⟩
          have hscale : (∑ i : Fin n, ‖φ (x i)‖ ^ p) ^ (1 / p) =
              c * (∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p) ^ (1 / p) := by
            have hsum_eq : ∑ i : Fin n, ‖φ (x i)‖ ^ p =
                c ^ p * ∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hval : ‖φ (x i)‖ = c * ‖(T (x i) : Ω → ℂ) ω‖ := by
                change ‖(c : ℂ) * ψ (x i)‖ = _
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hψ_eval i]
              rw [hval, Real.mul_rpow hc_pos.le (norm_nonneg _)]
            rw [hsum_eq, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ => by positivity),
              ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          rw [hscale] at hmem
          have hmul := mul_le_mul_of_nonneg_left hmem hpos.le
          have hcancel : h ω * (c * (∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p) ^ (1 / p)) =
              ((k + 1 : ℝ) / (k + 2 : ℝ)) * (∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p) ^ (1 / p) := by
            dsimp [c]
            field_simp [hpos.ne']
          linarith
        have htend : Filter.Tendsto
            (fun k : ℕ => ((k + 1 : ℝ) / (k + 2 : ℝ)) *
              (∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p) ^ (1 / p))
            Filter.atTop
            (nhds (1 * (∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p) ^ (1 / p))) := by
          apply Filter.Tendsto.mul_const
          have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (k + 2 : ℝ))
              Filter.atTop (nhds (1 - 0)) := by
            apply tendsto_const_nhds.sub
            have hadd : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 2) Filter.atTop Filter.atTop :=
              Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
            exact tendsto_const_nhds.div_atTop hadd
          have heq : (fun k : ℕ => ((k + 1 : ℝ) / (k + 2 : ℝ))) =
              fun k : ℕ => (1 : ℝ) - 1 / (k + 2 : ℝ) := by
            ext k
            have hk : (k : ℝ) + 2 ≠ 0 := by positivity
            field_simp [hk]
            ring
          rw [heq]
          simpa using h1
        simpa using le_of_tendsto htend (Filter.Eventually.of_forall ht)
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => by positivity) _) hrpow_le hp_pos.le
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => by positivity),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.mul_rpow hω_nn hw_nonneg] at hpow
    exact hpow
  -- Integrate the pointwise estimate over Ω.
  have hterm_norm : ∀ i : Fin n,
      ‖T (x i)‖ ^ p = (∫⁻ ω, ‖(T (x i) : Ω → ℂ) ω‖ₑ ^ p ∂m).toReal := by
    intro i
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, hp_toReal,
      ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hterm_lt_top : ∀ i : Fin n, (∫⁻ ω, ‖(T (x i) : Ω → ℂ) ω‖ₑ ^ p ∂m) ≠ ⊤ := by
    intro i
    have hlt := Lp.eLpNorm_lt_top (T (x i))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, hp_toReal] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ⊤ hlt
  have hh_lt_top : (∫⁻ ω, ‖h ω‖ₑ ^ p ∂m) ≠ ⊤ := by
    have hlt := hh_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, hp_toReal] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ⊤ hlt
  have hsum_int :
      ∑ i : Fin n, ‖T (x i)‖ ^ p ≤
        (∫⁻ ω, ‖h ω‖ₑ ^ p ∂m).toReal * weakLpNorm p x ^ p := by
    calc
      ∑ i : Fin n, ‖T (x i)‖ ^ p
        = ∑ i : Fin n, (∫⁻ ω, ‖(T (x i) : Ω → ℂ) ω‖ₑ ^ p ∂m).toReal :=
            Finset.sum_congr rfl fun i _ => hterm_norm i
      _ = (∑ i : Fin n, ∫⁻ ω, ‖(T (x i) : Ω → ℂ) ω‖ₑ ^ p ∂m).toReal :=
            (ENNReal.toReal_sum fun i _ => hterm_lt_top i).symm
      _ = (∫⁻ ω, ∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ₑ ^ p ∂m).toReal := by
            congr 1
            symm
            exact lintegral_finsetSum' _ fun i _ =>
              ((Lp.aestronglyMeasurable (T (x i))).enorm.pow_const p)
      _ ≤ (∫⁻ ω, ‖h ω‖ₑ ^ p * ENNReal.ofReal (weakLpNorm p x ^ p) ∂m).toReal := by
            apply ENNReal.toReal_mono
            · rw [lintegral_mul_const'' _ (hh_mem.aestronglyMeasurable.enorm.pow_const p)]
              exact ENNReal.mul_ne_top hh_lt_top ENNReal.ofReal_ne_top
            · apply lintegral_mono_ae
              filter_upwards [hh_nonneg, hpt_ae] with ω hω_nn hpt
              have hL : ∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ₑ ^ p =
                  ENNReal.ofReal (∑ i : Fin n, ‖(T (x i) : Ω → ℂ) ω‖ ^ p) := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
              have hR : ‖h ω‖ₑ ^ p * ENNReal.ofReal (weakLpNorm p x ^ p) =
                  ENNReal.ofReal (h ω ^ p * weakLpNorm p x ^ p) := by
                rw [← ofReal_norm, Real.norm_of_nonneg hω_nn,
                  ENNReal.ofReal_rpow_of_nonneg hω_nn hp_pos.le,
                  ENNReal.ofReal_mul (by positivity)]
              rw [hL, hR]
              exact ENNReal.ofReal_le_ofReal hpt
      _ = (∫⁻ ω, ‖h ω‖ₑ ^ p ∂m).toReal * weakLpNorm p x ^ p := by
            rw [lintegral_mul_const'' _ (hh_mem.aestronglyMeasurable.enorm.pow_const p),
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hfinal := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) hsum_int
    (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow ENNReal.toReal_nonneg (by positivity),
    ← Real.rpow_mul hw_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hfinal
  have hh_norm : (eLpNorm h (ENNReal.ofReal p) m).toReal =
      (∫⁻ ω, ‖h ω‖ₑ ^ p ∂m).toReal ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, hp_toReal, ENNReal.toReal_rpow]
  rwa [hh_norm]
