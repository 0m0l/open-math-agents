import OMAStatements.S_mo_181460

/-!
The argument uses Sobolev embedding and Hölder's inequality to control the scalar
first-order remainder. See https://mathoverflow.net/a/244472 for the related
Sobolev estimate for the differentiability of the Nemytskii operator.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev μΩ {n : ℕ} (Ω : Set (E n)) := (volume : Measure (E n)).restrict Ω
private abbrev Pair {n : ℕ} (Ω : Set (E n)) := Lp ℝ 2 (μΩ Ω) × Lp (E n) 2 (μΩ Ω)

private theorem testPairs_submodule {n : ℕ} (Ω : Set (E n)) :
    ∀ z ∈ Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω), z ∈ OMA.S_mo_181460.testPairs Ω := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z h => exact h
  | zero =>
    refine ⟨(fun _ => 0), contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
    · exact Lp.coeFn_zero ℝ 2 (μΩ Ω)
    · filter_upwards [Lp.coeFn_zero (E n) 2 (μΩ Ω)] with x hx
      simpa [gradient] using hx
  | add z w _ _ hz hw =>
    obtain ⟨f, hf, hfc, hfs, hf1, hf2⟩ := hz
    obtain ⟨g, hg, hgc, hgs, hg1, hg2⟩ := hw
    refine ⟨f + g, hf.add hg, hfc.add hgc, (tsupport_add f g).trans (union_subset hfs hgs), ?_, ?_⟩
    · exact (Lp.coeFn_add z.1 w.1).trans (hf1.add hg1)
    · filter_upwards [Lp.coeFn_add z.2 w.2, hf2, hg2] with x hx h1 h2
      change ((z.2 + w.2 : Lp (E n) 2 (μΩ Ω)) : E n → E n) x = gradient (f + g) x
      simp only [hx, Pi.add_apply, h1, h2, gradient]
      rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), map_add]
  | smul a z _ hz =>
    obtain ⟨f, hf, hfc, hfs, hf1, hf2⟩ := hz
    refine ⟨a • f, hf.const_smul a, hfc.smul_left, (tsupport_smul_subset_right (fun _ => a) f).trans hfs, ?_, ?_⟩
    · exact (Lp.coeFn_smul a z.1).trans (hf1.const_smul a)
    · filter_upwards [Lp.coeFn_smul a z.2, hf2] with x hx h1
      change ((a • z.2 : Lp (E n) 2 (μΩ Ω)) : E n → E n) x = gradient (a • f) x
      simp only [hx, Pi.smul_apply, h1, gradient]
      rw [fderiv_const_smul (hf.differentiable (by simp) x) a, map_smul]

private abbrev lineEquiv : ℝ ≃L[ℝ] E 1 :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm

private theorem one_dimensional_bound (u : E 1 → ℝ) (hu : ContDiff ℝ 1 u)
    (hcu : HasCompactSupport u) :
    ∀ x, ‖u x‖ₑ ≤ (‖lineEquiv.toContinuousLinearMap‖₊ : ℝ≥0∞) *
      eLpNorm (fderiv ℝ u) 1 volume := by
  let e := lineEquiv
  have he : MeasurePreserving e volume volume := by
    have H := (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ))
    have heq : (e : ℝ → E 1) =
        WithLp.toLp 2 ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
      funext t
      simp [e, lineEquiv, PiLp.equivOfUnique_symm_apply, Function.comp_apply]
    rw [heq]
    exact H
  let f : ℝ → ℝ := u ∘ e
  have hf : ContDiff ℝ 1 f := hu.comp e.toContinuousLinearMap.contDiff
  have hfc : HasCompactSupport f := hcu.comp_homeomorph e.toHomeomorph
  let B : ℝ≥0 := ‖e.toContinuousLinearMap‖₊
  intro x
  have hderiv (t : ℝ) : ‖deriv f t‖ₑ ≤ (B : ℝ≥0∞) * ‖fderiv ℝ u (e t)‖ₑ := by
    change ‖deriv (u ∘ (e : ℝ → E 1)) t‖ₑ ≤ _
    rw [fderiv_comp_deriv _ (hu.differentiable one_ne_zero (e t))
      e.toContinuousLinearMap.differentiableAt]
    calc
      _ ≤ ‖fderiv ℝ u (e t)‖ₑ * ‖deriv (e : ℝ → E 1) t‖ₑ :=
        ContinuousLinearMap.le_opENorm _ _
      _ ≤ (B : ℝ≥0∞) * ‖fderiv ℝ u (e t)‖ₑ := by
        rw [mul_comm (B : ℝ≥0∞)]
        gcongr
        change ‖deriv (e.toContinuousLinearMap : ℝ → E 1) t‖ₑ ≤ _
        rw [e.toContinuousLinearMap.hasFDerivAt.hasDerivAt.deriv]
        simpa [B, enorm_eq_nnnorm] using e.toContinuousLinearMap.le_opENorm (1 : ℝ)
  have hfm : AEStronglyMeasurable (fderiv ℝ u) volume :=
    (hu.continuous_fderiv (by simp)).aestronglyMeasurable
  calc
    ‖u x‖ₑ = ‖f (e.symm x)‖ₑ := by simp [f]
    _ ≤ ∫⁻ y in Iic (e.symm x), ‖deriv f y‖ₑ := hfc.enorm_le_lintegral_Ici_deriv hf _
    _ ≤ ∫⁻ y, ‖deriv f y‖ₑ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ∫⁻ y, (B : ℝ≥0∞) * ‖fderiv ℝ u (e y)‖ₑ := lintegral_mono hderiv
    _ = (B : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 1 volume := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← eLpNorm_one_eq_lintegral_enorm]
      congr 1
      exact eLpNorm_comp_measurePreserving hfm he

private theorem fderiv_restrict_norm {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ)
    (r : ℝ≥0∞) (hs : tsupport u ⊆ Ω) :
    eLpNorm (fderiv ℝ u) r (μΩ Ω) = eLpNorm (fderiv ℝ u) r volume :=
  eLpNorm_restrict_eq_of_support_subset (μ := (volume : Measure (E n)))
    (f := fderiv ℝ u) (p := r) (s := Ω)
    ((subset_tsupport (fderiv ℝ u)).trans ((tsupport_fderiv_subset ℝ).trans hs))

set_option maxHeartbeats 1200000 in
private theorem smooth_embedding {n : ℕ} (Ω : Set (E n)) (hΩ : Bornology.IsBounded Ω) :
    ∃ p q : ℝ≥0∞, 1 ≤ p ∧ 1 ≤ q ∧ p ≠ ∞ ∧ ENNReal.HolderTriple p q 2 ∧
      ∃ C : ℝ≥0, ∀ u : E n → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ Ω →
        eLpNorm u q (μΩ Ω) ≤ (C : ℝ≥0∞) *
          max (eLpNorm u 2 (μΩ Ω)) (eLpNorm (fderiv ℝ u) 2 (μΩ Ω)) := by
  cases n with
  | zero =>
    refine ⟨2, ∞, by norm_num, le_top, by simp, inferInstance, 1, fun u hu hcu hs => ?_⟩
    rw [ENNReal.coe_one, one_mul]
    have hvol : (volume : Measure (E 0)) = Measure.dirac 0 := volume_euclideanSpace_eq_dirac (Fin 0)
    by_cases h : (0 : E 0) ∈ Ω
    · have hset : Ω = univ := eq_univ_of_forall fun x => (Subsingleton.elim x 0) ▸ h
      rw [show μΩ Ω = Measure.dirac 0 by simp [μΩ, hset, hvol]]
      refine le_trans (eLpNormEssSup_le_of_ae_enorm_bound (C := ‖u 0‖ₑ) ?_) ?_
      · exact Eventually.of_forall fun x => by rw [Subsingleton.elim x 0]
      · apply le_max_of_le_left
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), lintegral_dirac]
        rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
        norm_num
    · have hset : Ω = ∅ := eq_empty_iff_forall_notMem.mpr fun x => (Subsingleton.elim x 0) ▸ h
      simp [μΩ, hset]
  | succ n =>
    cases n with
    | zero =>
      let m := (μΩ Ω) univ
      have hm : m ≠ ∞ := by simpa [m, μΩ] using hΩ.measure_lt_top.ne
      let F : ℝ≥0 := (m ^ (1 / 2 : ℝ)).toNNReal
      have hF : (F : ℝ≥0∞) = m ^ (1 / 2 : ℝ) :=
        ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm).ne
      let e := lineEquiv
      let B : ℝ≥0 := ‖e.toContinuousLinearMap‖₊
      refine ⟨2, ∞, by norm_num, le_top, by simp, inferInstance, B * F, fun u hu hcu hs => ?_⟩
      have hdmeas : AEStronglyMeasurable (fderiv ℝ u) (μΩ Ω) :=
        (hu.continuous_fderiv (by simp)).aestronglyMeasurable
      have h1 : eLpNorm (fderiv ℝ u) 1 (μΩ Ω) ≤ (F : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 (μΩ Ω) := by
        rw [hF, mul_comm]
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hdmeas
        rw [show 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num] at h
        exact h
      have hb : ∀ x, ‖u x‖ₑ ≤ B * eLpNorm (fderiv ℝ u) 1 volume :=
        one_dimensional_bound u hu hcu
      calc
        _ ≤ (B : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 1 volume :=
          eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall hb)
        _ = (B : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 1 (μΩ Ω) := by
          rw [fderiv_restrict_norm Ω u 1 hs]
        _ ≤ (B : ℝ≥0∞) * ((F : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 (μΩ Ω)) := mul_le_mul_right h1 _
        _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.coe_mul]
          exact mul_le_mul_right (le_max_right _ _) _
    | succ k =>
      -- Apply Sobolev with derivative exponent 2d/(d+1), then use finite volume.
      let d : ℝ≥0 := (k + 2 : ℕ)
      let r : ℝ≥0 := 2 * d / (d + 1)
      let q : ℝ≥0 := 2 * d / (d - 1)
      let p : ℝ≥0 := 2 * d
      have hd : (2 : ℝ) ≤ d := by dsimp [d]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hd' : (1 : ℝ≥0) ≤ d := by exact_mod_cast (show (1 : ℝ) ≤ d by linarith)
      have hd0 : (0 : ℝ) < d := by linarith
      have hd1 : (1 : ℝ) < d := by linarith
      have hr : 1 ≤ r := by
        change (1 : ℝ≥0) ≤ 2 * d / (d + 1)
        exact (le_div_iff₀ (by positivity)).2 (by linarith)
      have hr2 : r ≤ 2 := by
        change 2 * d / (d + 1) ≤ (2 : ℝ≥0)
        exact (div_le_iff₀ (by positivity)).2 (by linarith)
      have hrn : r < d := by
        change 2 * d / (d + 1) < d
        apply (div_lt_iff₀ (by positivity)).2
        nlinarith
      have hq : 1 ≤ q := by
        have hsub : (0 : ℝ≥0) < d - 1 := tsub_pos_of_lt (by exact_mod_cast hd1)
        apply (le_div_iff₀ hsub).2
        simp only [one_mul]
        exact (tsub_le_self).trans (by linarith)
      have hp : 1 ≤ p := by dsimp [p]; linarith
      have hrq : (r : ℝ)⁻¹ - (d : ℝ)⁻¹ = (q : ℝ)⁻¹ := by
        simp only [r, q, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add,
          NNReal.coe_one, NNReal.coe_sub hd']
        field_simp
        ring
      have hpq : (p : ℝ)⁻¹ + (q : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
        simp only [p, q, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
          NNReal.coe_one, NNReal.coe_sub hd']
        field_simp
        ring
      have htri : ENNReal.HolderTriple (p : ℝ≥0∞) (q : ℝ≥0∞) 2 := by
        constructor
        have H : p⁻¹ + q⁻¹ = (2 : ℝ≥0)⁻¹ := by
          apply NNReal.coe_injective
          simpa using hpq
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
        have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
        rw [← ENNReal.coe_inv hp0, ← ENNReal.coe_inv hq0, ← ENNReal.coe_add, H,
          ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
      let m := (μΩ Ω) univ
      let t := (↑r : ℝ)⁻¹ - (2 : ℝ)⁻¹
      have ht : 0 ≤ t := sub_nonneg.mpr (by gcongr; exact_mod_cast hr2)
      have hm : m ≠ ∞ := by simpa [m, μΩ] using hΩ.measure_lt_top.ne
      let F : ℝ≥0 := (m ^ t).toNNReal
      have hF : (F : ℝ≥0∞) = m ^ t :=
        ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg ht hm).ne
      let C := eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure (E (k + 2))) Ω r q
      refine ⟨p, q, by exact_mod_cast hp, by exact_mod_cast hq, ENNReal.coe_ne_top, htri,
        C * F, fun u hu hcu hs => ?_⟩
      have hus : Function.support u ⊆ Ω := (subset_tsupport u).trans hs
      have hdim : Module.finrank ℝ (E (k + 2)) = k + 2 := by simp [E]
      have h1 : eLpNorm u (q : ℝ≥0∞) volume ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ u) (r : ℝ≥0∞) volume := by
        apply eLpNorm_le_eLpNorm_fderiv_of_le _ hu hus hr _ _ hΩ
        · simpa [hdim, d] using hrn
        · simpa [hdim, d] using hrq.le
      have hdmeas : AEStronglyMeasurable (fderiv ℝ u) (μΩ Ω) :=
        (hu.continuous_fderiv (by simp)).aestronglyMeasurable
      have h2 : eLpNorm (fderiv ℝ u) (r : ℝ≥0∞) (μΩ Ω) ≤ (F : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 (μΩ Ω) := by
        rw [hF, mul_comm]
        simpa [m, t, one_div] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by exact_mod_cast hr2 : (r : ℝ≥0∞) ≤ 2) hdmeas
      calc
        _ = eLpNorm u (q : ℝ≥0∞) volume := eLpNorm_restrict_eq_of_support_subset hus
        _ ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ u) (r : ℝ≥0∞) volume := h1
        _ = (C : ℝ≥0∞) * eLpNorm (fderiv ℝ u) (r : ℝ≥0∞) (μΩ Ω) := by
          rw [fderiv_restrict_norm Ω u (r : ℝ≥0∞) hs]
        _ ≤ (C : ℝ≥0∞) * ((F : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 (μΩ Ω)) := mul_le_mul_right h2 _
        _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.coe_mul]
          exact mul_le_mul_right (le_max_right _ _) _

set_option maxHeartbeats 1200000 in
private theorem sobolev_embedding {n : ℕ} (Ω : Set (E n)) (hΩ : Bornology.IsBounded Ω) :
    ∃ (p q : ℝ≥0∞) (hq : 1 ≤ q), 1 ≤ p ∧ p ≠ ∞ ∧ ENNReal.HolderTriple p q 2 ∧
      let _ : Fact (1 ≤ q) := ⟨hq⟩
      ∃ I : (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure →L[ℝ]
          Lp ℝ q (μΩ Ω), ∀ z, I z =ᵐ[μΩ Ω] z.1.1 := by
  let V := (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure
  obtain ⟨p, q, hp, hq, hp', htri, C, hC⟩ := smooth_embedding Ω hΩ
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  let _ : IsFiniteMeasure (μΩ Ω) := ⟨by simpa [μΩ] using hΩ.measure_lt_top⟩
  have hdense (z : Pair Ω) (hz : z ∈ Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)) :
      eLpNorm z.1 q (μΩ Ω) ≤ (C : ℝ≥0∞) * ‖z‖ₑ := by
    obtain ⟨u, hu, hcu, hsu, h1, h2⟩ := testPairs_submodule Ω z hz
    have hu1 : eLpNorm u 2 (μΩ Ω) = ‖z.1‖ₑ :=
      (eLpNorm_congr_ae h1.symm).trans (Lp.enorm_def _).symm
    have hu2 : eLpNorm (fderiv ℝ u) 2 (μΩ Ω) = ‖z.2‖ₑ := by
      rw [Lp.enorm_def]
      apply eLpNorm_congr_enorm_ae
      filter_upwards [h2] with x hx
      simp [hx, gradient]
    rw [eLpNorm_congr_ae h1]
    specialize hC u (hu.of_le (by simp)) hcu hsu
    rwa [hu1, hu2, show max ‖z.1‖ₑ ‖z.2‖ₑ = ‖z‖ₑ by simp [enorm_eq_nnnorm, Prod.nnnorm_def]] at hC
  -- Convergence in L² implies convergence in measure, so the estimate passes to the limit.
  have hbound (z : V) : eLpNorm z.1.1 q (μΩ Ω) ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) * ‖z‖ₑ := by
    by_cases hz : z = 0
    · subst z
      exact (eLpNorm_eq_zero_of_ae_zero (Lp.coeFn_zero ℝ 2 (μΩ Ω))).le.trans zero_le
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hcl : z.1 ∈ closure (↑(Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)) : Set (Pair Ω)) := z.2
      obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
      have hfirst : Tendsto (fun n => (s n).1) atTop (𝓝 z.1.1) :=
        continuous_fst.continuousAt.tendsto.comp hlim
      have hnorm : Tendsto (fun n => ‖s n‖) atTop (𝓝 ‖z‖) := hlim.norm
      refine eLpNorm_le_of_tendstoInMeasure ?_ (tendstoInMeasure_of_tendsto_Lp hfirst)
        (fun n => Lp.aestronglyMeasurable (s n).1)
      filter_upwards [(tendsto_order.1 hnorm).2 (2 * ‖z‖) (by linarith)] with n hn
      have hle : ‖s n‖ₑ ≤ 2 * ‖z‖ₑ := by
        simpa [← ofReal_norm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using
          ENNReal.ofReal_le_ofReal hn.le
      calc
        _ ≤ (C : ℝ≥0∞) * ‖s n‖ₑ := hdense _ (hs n)
        _ ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) * ‖z‖ₑ := by
          simp only [ENNReal.coe_mul, ENNReal.coe_ofNat]
          rw [mul_comm (2 : ℝ≥0∞), mul_assoc]
          gcongr
  let mem (z : V) : MemLp (z.1.1 : E n → ℝ) q (μΩ Ω) :=
    ⟨Lp.aestronglyMeasurable _, (hbound z).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp [enorm_eq_nnnorm]))⟩
  let I₀ (z : V) : Lp ℝ q (μΩ Ω) := (mem z).toLp _
  have hI₀ (z : V) : I₀ z =ᵐ[μΩ Ω] z.1.1 := MemLp.coeFn_toLp (mem z)
  let L : V →ₗ[ℝ] Lp ℝ q (μΩ Ω) :=
    { toFun := I₀
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [hI₀ (u + v), hI₀ u, hI₀ v, Lp.coeFn_add (I₀ u) (I₀ v),
          Lp.coeFn_add u.1.1 v.1.1] with x h₀ hu hv h₁ h₂
        change ((I₀ (u + v) : Lp ℝ q (μΩ Ω)) : E n → ℝ) x = _
        rw [h₀, h₁]
        change (((u.1.1 + v.1.1 : Lp ℝ 2 (μΩ Ω)) : E n → ℝ) x) =
          I₀ u x + I₀ v x
        rw [h₂]
        simp [hu, hv]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [hI₀ (a • u), hI₀ u, Lp.coeFn_smul a (I₀ u),
          Lp.coeFn_smul a u.1.1] with x h₀ hu h₁ h₂
        change ((I₀ (a • u) : Lp ℝ q (μΩ Ω)) : E n → ℝ) x =
          ((a • I₀ u : Lp ℝ q (μΩ Ω)) : E n → ℝ) x
        rw [h₀, h₁]
        change (((a • u.1.1 : Lp ℝ 2 (μΩ Ω)) : E n → ℝ) x) = a • I₀ u x
        rw [h₂]
        simp [hu] }
  have hL (z : V) : ‖L z‖ ≤ (↑(2 * C : ℝ≥0) : ℝ) * ‖z‖ := by
    have h : ‖L z‖ₑ ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) * ‖z‖ₑ := by
      rw [Lp.enorm_def]
      exact (eLpNorm_congr_ae (hI₀ z)).le.trans (hbound z)
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp [enorm_eq_nnnorm])) h
  exact ⟨p, q, hq, hp, hp', htri, L.mkContinuous _ hL, hI₀⟩

private theorem bounded_composition_continuous {X D : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : D →L[ℝ] Lp ℝ 2 μ) (b : ℝ → ℝ) (hb : Continuous b)
    (M : ℝ) (hM : ∀ t, ‖b t‖ ≤ M) :
    ∃ B : D → Lp ℝ p μ, Continuous B ∧ ∀ u, B u =ᵐ[μ] fun x => b (A u x) := by
  let m (u : D) : MemLp (fun x => b (A u x)) p μ :=
    MemLp.of_bound (hb.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (A u))) M
      (Filter.Eventually.of_forall fun x => hM _)
  let B (u : D) : Lp ℝ p μ := (m u).toLp _
  have Bae (u : D) : B u =ᵐ[μ] fun x => b (A u x) := MemLp.coeFn_toLp (m u)
  refine ⟨B, continuous_iff_continuousAt.mpr fun u => ?_, Bae⟩
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro s hs
  -- An L²-convergent sequence has an almost-everywhere convergent subsequence.
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have ha : Tendsto (fun n => A (s (ns n))) atTop (𝓝 (A u)) :=
    (A.continuous.tendsto u).comp (hs.comp hns)
  have hm := tendstoInMeasure_of_tendsto_Lp ha
  obtain ⟨ms, _, hms⟩ := hm.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let F (i : ℕ) (x : X) := b (A (s (ns (ms i))) x)
  have Fm (i : ℕ) : MemLp (F i) p μ := m _
  have hUI : UnifIntegrable F p μ := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := unifIntegrable_const (ι := ℕ) (Fact.out : 1 ≤ p) hp
      (memLp_const (μ := μ) (p := p) M) hε
    refine ⟨δ, hδ, fun i S hS hμS => ?_⟩
    refine le_trans (eLpNorm_mono_ae (g := S.indicator (fun _ => M)) ?_) (h 0 S hS hμS)
    filter_upwards with x
    by_cases hx : x ∈ S
    · simpa [F, hx, Real.norm_eq_abs, abs_of_nonneg (le_trans (norm_nonneg _) (hM 0))] using hM (A (s (ns (ms i))) x)
    · simp [hx]
  have hlim := tendsto_Lp_finite_of_tendsto_ae (Fact.out : 1 ≤ p) hp
    (fun i => (Fm i).1) (m u) hUI
    (hms.mono fun x hx => (hb.tendsto _).comp hx)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F Fm (fun x => b (A u x)) (m u)).mpr hlim

private theorem scalar_remainder {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {M : ℝ} (hM : ∀ t, ‖deriv g t‖ ≤ M)
    {K : ℝ≥0} (hK : LipschitzWith K (deriv g)) (a b : ℝ) :
    ‖g (a + b) - g a - deriv g a * b‖ ≤ min ((K : ℝ) * ‖b‖) (2 * M) * ‖b‖ := by
  let f (t : ℝ) := g (a + t * b)
  have hd (t : ℝ) : HasDerivAt f (deriv g (a + t * b) * b) t := by
    have hh : HasDerivAt (fun t : ℝ => a + t * b) b t := by
      simpa using ((hasDerivAt_id t).mul_const b).const_add a
    exact (hg (a + t * b)).hasDerivAt.comp t hh
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have he' : g (a + b) - g a = deriv g (a + t * b) * b := by
    simpa [f, (hd t).deriv] using he.symm
  have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ht.1.le]; exact ht.2.le
  rw [he', ← sub_mul, norm_mul]
  gcongr
  refine le_min ?_ ?_
  · calc
      ‖deriv g (a + t * b) - deriv g a‖ ≤ (K : ℝ) * ‖(a + t * b) - a‖ :=
        hK.norm_sub_le _ _
      _ ≤ (K : ℝ) * ‖b‖ := by
        rw [add_sub_cancel_left, norm_mul]
        gcongr
        simpa using mul_le_mul_of_nonneg_right ht' (norm_nonneg b)
  · linarith [norm_sub_le (deriv g (a + t * b)) (deriv g a), hM (a + t * b), hM a]

private theorem nemytskii {X D : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 2]
    (hp : p ≠ ∞)
    (A : D →L[ℝ] Lp ℝ 2 μ) (I : D →L[ℝ] Lp ℝ q μ)
    (hI : ∀ u, I u =ᵐ[μ] A u)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ}
    (hM : ∀ t, ‖deriv g t‖ ≤ M) {K : ℝ≥0} (hK : LipschitzWith K (deriv g))
    (N : D → Lp ℝ 2 μ) (hN : ∀ u, N u =ᵐ[μ] fun x => g (A u x)) :
    ContDiff ℝ 1 N := by
  obtain ⟨B, hB, Bae⟩ := bounded_composition_continuous hp A (deriv g) hK.continuous M hM
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- The scalar remainder is dominated by a bounded coefficient times the increment.
  let c (t : ℝ) : ℝ := min ((K : ℝ) * ‖t‖) (2 * M)
  have hc : Continuous c := by unfold c; fun_prop
  have hc0 (t : ℝ) : 0 ≤ c t := le_min (by positivity) (by positivity)
  have hcb (t : ℝ) : ‖c t‖ ≤ 2 * M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hc0 t)]
    exact min_le_right _ _
  obtain ⟨R, hR, Rae⟩ := bounded_composition_continuous hp A c hc (2 * M) hcb
  have hR0 : R 0 = 0 := by
    apply Lp.ext
    filter_upwards [Rae 0, Lp.coeFn_zero ℝ p μ, Lp.coeFn_zero ℝ 2 μ] with x hx hzero hA
    have hh : A 0 x = 0 := by simpa only [map_zero, Pi.zero_apply] using hA
    rw [hx, hzero, hh]
    simp [c, M0]
  let mul := ContinuousLinearMap.mul ℝ ℝ
  let P := mul.holderL μ p q 2
  let T (u : D) : D →L[ℝ] Lp ℝ 2 μ := (P (B u)).comp I
  have Tae (u v : D) : T u v =ᵐ[μ] fun x => deriv g (A u x) * A v x := by
    change P (B u) (I v) =ᵐ[μ] _
    simp only [P, ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [mul.coeFn_holder (r := 2) (B u) (I v), Bae u, hI v] with x hx hB' hI'
    simpa [mul, hB', hI'] using hx
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨T, ?_, fun u => ?_⟩
  · have hh : Continuous (fun u => P (B u)) := P.continuous.comp hB
    exact (ContinuousLinearMap.compL ℝ D (Lp ℝ q μ) (Lp ℝ 2 μ)).continuous₂.comp
      (hh.prodMk continuous_const)
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let C : ℝ := ‖mul‖ * ‖I‖
    have ht : Tendsto (fun h => ‖R h‖ * C) (𝓝 0) (𝓝 0) := by
      have hh := ((continuous_norm.comp hR).tendsto (0 : D)).mul tendsto_const_nhds (b := C)
      simpa [hR0] using hh
    filter_upwards [(tendsto_order.1 ht).2 ε hε] with h hh
    have cmp : ‖N (u + h) - N u - T u h‖ ≤ ‖mul.holder (2 : ℝ≥0∞) (R h) (I h)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (N (u + h) - N u) (T u h), Lp.coeFn_sub (N (u + h)) (N u),
        hN (u + h), hN u, Tae u h, mul.coeFn_holder (r := 2) (R h) (I h), Rae h, hI h,
        Lp.coeFn_add (A u) (A h)] with x he₁ he₂ he₃ he₄ he₅ he₆ he₇ he₈ he₉
      simp only [Pi.sub_apply] at he₁ he₂
      simp only [map_add] at he₃
      rw [he₁, he₂, he₃, he₄, he₅, he₆, he₇, he₈, he₉]
      change ‖g (A u x + A h x) - g (A u x) - deriv g (A u x) * A h x‖ ≤ ‖c (A h x) * A h x‖
      rw [norm_mul, Real.norm_eq_abs (c (A h x)), abs_of_nonneg (hc0 (A h x))]
      exact
        scalar_remainder (hg.differentiable one_ne_zero) hM hK (A u x) (A h x)
    calc
      _ ≤ ‖mul.holder (2 : ℝ≥0∞) (R h) (I h)‖ := cmp
      _ ≤ ‖mul‖ * ‖R h‖ * ‖I h‖ := mul.norm_holder_apply_apply_le (R h) (I h)
      _ ≤ ‖mul‖ * ‖R h‖ * (‖I‖ * ‖h‖) := by
        gcongr
        exact I.le_opNorm h
      _ = (‖R h‖ * C) * ‖h‖ := by dsimp [C]; ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_181460.main := by
  intro n Ω _ hΩ g _ hg V hV N hN
  subst V
  obtain ⟨p, q, hq, hp, hp', htri, I, hI⟩ := sobolev_embedding Ω hΩ
  let V := (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  let _ : ENNReal.HolderTriple p q 2 := htri
  let _ : IsFiniteMeasure (μΩ Ω) := ⟨by simpa [μΩ] using hΩ.measure_lt_top⟩
  let A : V →L[ℝ] Lp ℝ 2 (μΩ Ω) :=
    (ContinuousLinearMap.fst ℝ (Lp ℝ 2 (μΩ Ω)) (Lp (E n) 2 (μΩ Ω))).comp V.subtypeL
  obtain ⟨hg', _, ⟨M, hM⟩, ⟨K, hK⟩⟩ := hg
  exact nemytskii (p := p) (q := q) hp' A I hI hg' (fun t => by simpa [Real.norm_eq_abs] using hM t) hK N hN
