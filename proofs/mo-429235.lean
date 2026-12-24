import OMAStatements.S_mo_429235

open OMA.S_mo_429235
open scoped SchwartzMap Topology NNReal Convolution ContDiff BoundedContinuousFunction
open Filter Set MeasureTheory ContinuousLinearMap

namespace OMA.P_mo_429235

noncomputable section

variable {d : ℕ}

private abbrev E := Space d
private abbrev D (i : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin i => E (d := d)) ℂ

private def tr (a : Space d) (φ : Test d) : Test d :=
  SchwartzMap.compSubConstCLM ℂ a φ

private theorem tr_apply (a y : Space d) (φ : Test d) : tr a φ y = φ (y - a) := rfl

private theorem tr_support (φ : Test d) (hφ : HasCompactSupport φ) (a : Space d) :
    HasCompactSupport (tr a φ) := by
  change HasCompactSupport (fun x => φ (x - a))
  exact hφ.comp_homeomorph (Homeomorph.subRight a)

set_option maxHeartbeats 700000 in
private theorem tr_continuous (φ : Test d) (hφ : HasCompactSupport φ) :
    Continuous (fun a => tr a φ) := by
  rw [continuous_iff_continuousAt]
  intro a
  change Tendsto (fun b => tr b φ) (𝓝 a) (𝓝 (tr a φ))
  rw [(schwartz_withSeminorms ℝ (Space d) ℂ).tendsto_nhds]
  rintro ⟨k, i⟩ ε hε
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : Space d)
  let L := SchwartzMap.seminorm ℝ 0 (i + 1) φ
  let C := (max R 0 + ‖a‖ + 1) ^ k * L
  have hLip : ∀ u v : Space d,
      ‖iteratedFDeriv ℝ i (⇑φ) u - iteratedFDeriv ℝ i (⇑φ) v‖ ≤ L * ‖u - v‖ := by
    intro u v
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun _ _ => (ContDiff.differentiable_iteratedFDeriv (m := i)
        (show (i : ℕ∞ω) < ∞ by exact_mod_cast ENat.natCast_lt_top i) φ.smooth').differentiableAt) 
      (fun x _ => ?_) (convex_univ : Convex ℝ (Set.univ : Set (Space d))) (mem_univ v) (mem_univ u)
    rw [norm_fderiv_iteratedFDeriv]
    exact φ.norm_iteratedFDeriv_le_seminorm ℝ _ _
  have hcε : ∀ᶠ b : Space d in 𝓝 a, C * ‖b - a‖ < ε := by
    apply (IsOpen.preimage (show Continuous (fun b : Space d => C * ‖b - a‖) by fun_prop)
      isOpen_Iio).mem_nhds
    simpa using hε
  filter_upwards [Metric.ball_mem_nhds a zero_lt_one, hcε] with b hb hbε
  change SchwartzMap.seminorm ℝ k i (tr b φ - tr a φ) < ε
  have hb' : ‖b - a‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hb
  have H : SchwartzMap.seminorm ℝ k i (tr b φ - tr a φ) ≤ C * ‖b - a‖ := by
    apply SchwartzMap.seminorm_le_bound ℝ k i _ (by positivity)
    intro x
    have hder : iteratedFDeriv ℝ i (⇑(tr b φ - tr a φ)) x =
        iteratedFDeriv ℝ i (⇑φ) (x - b) - iteratedFDeriv ℝ i (⇑φ) (x - a) := by
      change iteratedFDeriv ℝ i (⇑(tr b φ) - ⇑(tr a φ)) x = _
      rw [iteratedFDeriv_sub_apply ((tr b φ).contDiffAt _) ((tr a φ).contDiffAt _)]
      change iteratedFDeriv ℝ i (fun x => φ (x - b)) x -
        iteratedFDeriv ℝ i (fun x => φ (x - a)) x = _
      rw [
        iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
    rw [hder]
    by_cases hx : x - b ∈ tsupport (⇑φ) ∨ x - a ∈ tsupport (⇑φ)
    · have hx' : ‖x‖ ≤ max R 0 + ‖a‖ + 1 := by
        rcases hx with hx | hx
        · have h := hR hx
          rw [Metric.mem_closedBall, dist_zero_right] at h
          have h1 := norm_add_le (x - b) b
          have h2 := norm_add_le (b - a) a
          rw [sub_add_cancel] at h1 h2
          linarith [le_max_left R 0]
        · have h := hR hx
          rw [Metric.mem_closedBall, dist_zero_right] at h
          have h1 := norm_add_le (x - a) a
          rw [sub_add_cancel] at h1
          linarith [le_max_left R 0]
      have hn : ‖(x - b) - (x - a)‖ = ‖b - a‖ := by
        rw [show (x - b) - (x - a) = -(b - a) by abel, norm_neg]
      rw [show C * ‖b - a‖ = (max R 0 + ‖a‖ + 1)^k * (L * ‖b - a‖) by
        dsimp [C]; ring]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx' _) (hn ▸ hLip (x - b) (x - a))
        (norm_nonneg _) (by positivity)
    · push Not at hx
      rw [Function.notMem_support.mp (fun h => hx.1 (support_iteratedFDeriv_subset i h)),
        Function.notMem_support.mp (fun h => hx.2 (support_iteratedFDeriv_subset i h)),
        sub_self, norm_zero, mul_zero]
      positivity
  exact H.trans_lt hbε

private def avg (w : Test d) (φ : Test d) (hφ : HasCompactSupport φ) (hw : HasCompactSupport w) :
    Test d :=
  (hw.convolution (L := lsmul ℝ ℂ) (μ := volume) hφ).toSchwartzMap
    (hφ.contDiff_convolution_right (lsmul ℝ ℂ) w.integrable.locallyIntegrable (φ.smooth ⊤))

private theorem avg_apply (w φ : Test d) (hφ : HasCompactSupport φ) (hw : HasCompactSupport w)
    (x : Space d) :
    avg w φ hφ hw x = ∫ a, w a • φ (x - a) := rfl

set_option maxHeartbeats 700000 in
private theorem avg_jet (w φ : Test d) (hφ : HasCompactSupport φ) (hw : HasCompactSupport w)
    (i : ℕ) (x : Space d) :
    iteratedFDeriv ℝ i (⇑(avg w φ hφ hw)) x =
      ∫ a, w a • iteratedFDeriv ℝ i (⇑φ) (x - a) := by
  induction i generalizing x with
  | zero =>
    ext1 v
    rw [iteratedFDeriv_zero_apply, avg_apply]
    let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space d) ℂ v
    have hi : Integrable (fun a => w a • iteratedFDeriv ℝ 0 (⇑φ) (x - a)) := by
      exact (w.continuous.smul ((ContDiff.continuous_iteratedFDeriv' (φ.smooth 0)).comp
        (show Continuous (fun a : Space d => x - a) by fun_prop))).integrable_of_hasCompactSupport
        (hw.smul_right)
    rw [show (∫ a, w a • iteratedFDeriv ℝ 0 (⇑φ) (x - a)) v =
      ∫ a, A (w a • iteratedFDeriv ℝ 0 (⇑φ) (x - a)) from (A.integral_comp_comm hi).symm]
    simp [A, iteratedFDeriv_zero_apply]
  | succ i ih =>
    have hfun : iteratedFDeriv ℝ i (⇑(avg w φ hφ hw)) =
        (⇑w ⋆[lsmul ℝ ℂ] iteratedFDeriv ℝ i (⇑φ)) := funext ih
    have hwi : Integrable (⇑w) (volume : Measure (Space d)) := w.integrable
    have hc := (hφ.iteratedFDeriv i).hasFDerivAt_convolution_right (μ := volume)
      (lsmul ℝ ℂ) hwi.locallyIntegrable
      (ContDiff.iteratedFDeriv_right (m := 1) (i := i) φ.smooth' (by
        exact_mod_cast (show (1 + (i : ℕ∞)) ≤ ⊤ from le_top))) x
    have hD := hc.fderiv
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfun, hD]
    rw [convolution_def]
    let A := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => Space d) ℂ).symm
    have hA := A.toLinearIsometry.integral_comp_comm (μ := (volume : Measure (Space d)))
      (fun a => (lsmul ℝ ℂ).precompR (Space d) (w a)
        (fderiv ℝ (iteratedFDeriv ℝ i (⇑φ)) (x - a)))
    change A (∫ a, (lsmul ℝ ℂ).precompR (Space d) (w a)
        (fderiv ℝ (iteratedFDeriv ℝ i (⇑φ)) (x - a))) = _
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hA
    rw [← hA]
    congr 1

private instance jetTargetNormed (d i : ℕ) : NormedAddCommGroup (D (d := d) i) :=
  ContinuousMultilinearMap.normedAddCommGroup' (𝕜 := ℝ) (ι := Fin i) (G := ℂ) (G' := Space d)

private instance jetSpaceNormed (d i : ℕ) : NormedAddCommGroup (Space d →ᵇ D (d := d) i) :=
  @BoundedContinuousFunction.instNormedAddCommGroup (Space d) (D (d := d) i)
    inferInstance (jetTargetNormed d i)

private def jet (k i : ℕ) (φ : Test d) : Space d →ᵇ D (d := d) i :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => ‖x‖^k • iteratedFDeriv ℝ i (⇑φ) x, by
      exact (show Continuous (fun x : Space d => ‖x‖ ^ k) by fun_prop).smul
        (ContDiff.continuous_iteratedFDeriv' (φ.smooth i))⟩
    (2 * SchwartzMap.seminorm ℝ k i φ)
    (fun x y => BoundedContinuousFunction.dist_le_two_norm'
      (fun z => by simpa [norm_smul, abs_of_nonneg (pow_nonneg (norm_nonneg z) _)] using
        φ.le_seminorm ℝ k i z) x y)

private theorem jet_apply (k i : ℕ) (φ : Test d) (x : Space d) :
    jet k i φ x = ‖x‖^k • iteratedFDeriv ℝ i (⇑φ) x := rfl

private theorem jet_norm (k i : ℕ) (φ : Test d) :
    ‖jet k i φ‖ = SchwartzMap.seminorm ℂ k i φ := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
    intro x
    rw [jet_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact φ.le_seminorm ℂ k i x
  · apply SchwartzMap.seminorm_le_bound ℂ k i φ (norm_nonneg (jet k i φ))
    intro x
    simpa [jet_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _)] using
      (jet k i φ).norm_coe_le_norm x

private abbrev Jets (d : ℕ) (s : Finset (ℕ × ℕ)) :=
  ∀ i : ↥s, Space d →ᵇ D (d := d) i.1.2

private def jetOne (k i : ℕ) : Test d →L[ℂ] (Space d →ᵇ D (d := d) i) := by
  refine SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ) (jet k i) ?_ ?_ ?_
  · intro φ ψ
    ext1 x
    change jet k i (φ + ψ) x = jet k i φ x + jet k i ψ x
    rw [jet_apply, jet_apply, jet_apply]
    change ‖x‖ ^ k • iteratedFDeriv ℝ i (⇑φ + ⇑ψ) x = _
    rw [iteratedFDeriv_add_apply (φ.contDiffAt _) (ψ.contDiffAt _), smul_add]
  · intro c φ
    ext1 x
    change jet k i (c • φ) x = c • jet k i φ x
    rw [jet_apply, jet_apply]
    change ‖x‖ ^ k • iteratedFDeriv ℝ i (c • ⇑φ) x = _
    rw [iteratedFDeriv_const_smul_apply (φ.contDiffAt _), smul_comm]
  · refine ⟨{(k, i)}, 1, zero_le_one, fun φ => ?_⟩
    rw [Finset.sup_singleton, one_mul, jet_norm]
    exact le_rfl

private def jetCLM (s : Finset (ℕ × ℕ)) : Test d →L[ℂ] Jets d s :=
  ContinuousLinearMap.pi (fun i : ↥s => jetOne i.1.1 i.1.2)

private theorem jetCLM_apply (s : Finset (ℕ × ℕ)) (φ : Test d) (i : s) :
    jetCLM s φ i = jet i.1.1 i.1.2 φ := rfl

-- Finite collections of weighted derivatives control each distribution pairing.
set_option maxHeartbeats 700000 in
private theorem factor_dist (T : Dist d) :
    ∃ (s : Finset (ℕ × ℕ)) (L : Jets d s →L[ℂ] ℂ), ∀ φ, L (jetCLM s φ) = T φ := by
  classical
  let P := schwartzSeminormFamily ℂ (Space d) ℂ
  obtain ⟨s, C, hC, hle⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Space d) ℂ)
    ((normSeminorm ℂ ℂ).comp T.toLinearMap) T.continuous.norm
  let s' := insert (0, 0) s
  letI : NormedAddCommGroup (Jets d s') := inferInstanceAs (NormedAddCommGroup
    (∀ i : ↥s', Space d →ᵇ D (d := d) i.1.2))
  let J := jetCLM (d := d) s'
  have hJ : Function.Injective J := by
    intro φ ψ h
    ext1 x
    let z : s' := ⟨(0, 0), Finset.mem_insert_self _ _⟩
    have hh := congrArg (fun a : Jets d s' => a z x (fun _ => 0)) h
    simpa [J, jetCLM_apply, jet_apply, z, iteratedFDeriv_zero_apply] using hh
  have hb : ∀ φ, ‖T φ‖ ≤ C * ‖J φ‖ := by
    intro φ
    refine (hle φ).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    have hs : s.sup P ≤ s'.sup P := Finset.sup_mono (Finset.subset_insert _ _)
    refine (hs φ).trans ?_
    apply Seminorm.finset_sup_apply_le (norm_nonneg _)
    intro i hi
    simpa [P, J, jetCLM_apply, jet_norm, schwartzSeminormFamily] using
      (norm_le_pi_norm (J φ) (⟨i, hi⟩ : s'))
  let I := LinearEquiv.ofInjective J.toLinearMap hJ
  let A₀ : ↥(LinearMap.range J.toLinearMap) →ₗ[ℂ] ℂ :=
    T.toLinearMap.comp I.symm.toLinearMap
  let p : Seminorm ℂ (Jets d s') := C • normSeminorm ℂ (Jets d s')
  have hp (z : LinearMap.range J.toLinearMap) : ‖A₀ z‖ ≤ p z := by
    rcases I.surjective z with ⟨φ, rfl⟩
    change ‖T (I.symm (I φ))‖ ≤ C * ‖J φ‖
    rw [I.symm_apply_apply]
    exact hb φ
  obtain ⟨L₀, hL₀, hbound⟩ := Module.Dual.exists_extension_of_le_seminorm
    (LinearMap.range J.toLinearMap) A₀ hp
  let Lc (i : ↥s') : (Space d →ᵇ D (d := d) i.1.2) →L[ℂ] ℂ := by
    let Li : (Space d →ᵇ D (d := d) i.1.2) →ₗ[ℂ] ℂ :=
      L₀.comp (LinearMap.single ℂ (fun i : ↥s' => Space d →ᵇ D (d := d) i.1.2) i)
    refine LinearMap.mkContinuous (σ := RingHom.id ℂ) Li C (fun z => ?_)
    change ‖L₀ (Pi.single i z)‖ ≤ (C : ℝ) * ‖z‖
    refine (hbound _).trans_eq ?_
    change (C : ℝ) * ‖(Pi.single i z : Jets d s')‖ = _
    rw [Pi.norm_single]
  let L : Jets d s' →L[ℂ] ℂ := ∑ i : ↥s', (Lc i).comp (ContinuousLinearMap.proj i)
  have hL (v : Jets d s') : L v = L₀ v := by
    change (∑ i : ↥s', (Lc i).comp (ContinuousLinearMap.proj i)) v = L₀ v
    rw [ContinuousLinearMap.sum_apply]
    change (∑ i : ↥s', L₀ (Pi.single i (v i))) = L₀ v
    rw [← map_sum, LinearMap.sum_single_apply (fun i : ↥s' => Space d →ᵇ D (d := d) i.1.2) v]
  refine ⟨s', L, fun φ => ?_⟩
  rw [hL]
  calc
    L₀ (jetCLM s' φ) = A₀ (I φ) := hL₀ (I φ)
    _ = T φ := by
      change T (I.symm (I φ)) = T φ
      rw [I.symm_apply_apply]


set_option maxHeartbeats 700000 in
private theorem avg_pairing (T : Dist d) (w φ : Test d) (hφ : HasCompactSupport φ)
    (hw : HasCompactSupport w) :
    T (avg w φ hφ hw) = ∫ a, w a * T (tr a φ) := by
  classical
  obtain ⟨s, L, hL⟩ := factor_dist T
  let J := jetCLM (d := d) s
  let Lc (i : ↥s) : (Space d →ᵇ D (d := d) i.1.2) →L[ℂ] ℂ :=
    L.comp (ContinuousLinearMap.single ℂ (fun i : ↥s => Space d →ᵇ D (d := d) i.1.2) i)
  let B (i : ↥s) (a : Space d) := w a • jetOne i.1.1 i.1.2 (tr a φ)
  have hB (i : ↥s) : Integrable (B i) := by
    have hc : Continuous (B i) :=
      w.continuous.smul ((jetOne i.1.1 i.1.2).continuous.comp (tr_continuous φ hφ))
    have hBs : HasCompactSupport (B i) := by
      apply HasCompactSupport.of_support_subset_isCompact hw.isCompact
      intro a ha
      by_contra h
      have hz : w a = 0 := Function.notMem_support.mp (fun hm => h (subset_closure hm))
      apply (Function.mem_support.mp ha)
      ext1 x
      change w a • (jetOne i.1.1 i.1.2 (tr a φ)) x = (0 : D (d := d) i.1.2)
      rw [hz, zero_smul]
    exact hc.integrable_of_hasCompactSupport hBs
  have hJB (i : ↥s) : J (avg w φ hφ hw) i = ∫ a, B i a := by
    ext1 x
    let A : (Space d →ᵇ D (d := d) i.1.2) →L[ℂ] D (d := d) i.1.2 :=
      BoundedContinuousFunction.evalCLM ℂ x
    have hE := (A.integral_comp_comm (hB i)).symm
    change (∫ a, B i a) x = ∫ a, (B i a) x at hE
    rw [hE]
    change jet i.1.1 i.1.2 (avg w φ hφ hw) x = _
    rw [jet_apply, avg_jet, ← integral_smul]
    congr 1
    funext a
    change ‖x‖ ^ i.1.1 • (w a • iteratedFDeriv ℝ i.1.2 (⇑φ) (x - a)) =
      w a • jet i.1.1 i.1.2 (tr a φ) x
    rw [jet_apply, smul_comm, show iteratedFDeriv ℝ i.1.2 (⇑(tr a φ)) x =
      iteratedFDeriv ℝ i.1.2 (⇑φ) (x - a) from iteratedFDeriv_comp_sub _ _ _]
  rw [← hL]
  calc
    L (J (avg w φ hφ hw)) = ∑ i : ↥s, Lc i (J (avg w φ hφ hw) i) :=
      (sum_comp_single ℂ (fun i : ↥s => Space d →ᵇ D (d := d) i.1.2) L _).symm
    _ = ∑ i : ↥s, ∫ a, Lc i (B i a) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hJB]
      exact ((Lc i).integral_comp_comm (hB i)).symm
    _ = ∫ a, ∑ i : ↥s, Lc i (B i a) :=
      (integral_finsetSum _ (fun i _ => (Lc i).integrable_comp (hB i))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with a
      calc
        (∑ i : ↥s, Lc i (B i a)) = w a • (∑ i : ↥s, Lc i (J (tr a φ) i)) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          change Lc i (w a • J (tr a φ) i) = _
          exact (Lc i).map_smul _ _
        _ = w a * T (tr a φ) := by
          rw [show (∑ i : ↥s, Lc i (J (tr a φ) i)) = L (J (tr a φ)) from
            sum_comp_single ℂ (fun i : ↥s => Space d →ᵇ D (d := d) i.1.2) L _,
            hL]
          rfl


private def bump (d n : ℕ) : ContDiffBump (0 : Space d) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith [show 0 ≤ (n : ℝ) by positivity]

private def kernel (d n : ℕ) : Test d :=
  ((bump d n).hasCompactSupport_normed (μ := volume)).comp_left
    (g := fun x : ℝ => (x : ℂ)) (by simp) |>.toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (bump d n).contDiff_normed)

private theorem kernel_apply (n : ℕ) (x : Space d) :
    kernel d n x = ((bump d n).normed volume x : ℂ) := rfl

private theorem kernel_compact (n : ℕ) : HasCompactSupport (kernel d n : Space d → ℂ) := by
  change HasCompactSupport (fun x : Space d => ((bump d n).normed volume x : ℂ))
  exact ((bump d n).hasCompactSupport_normed (μ := volume)).comp_left
    (g := fun x : ℝ => (x : ℂ)) (by simp)

private theorem kernel_neg (n : ℕ) (x : Space d) :
    kernel d n (-x) = kernel d n x := by
  simp only [kernel_apply, (bump d n).normed_neg]

private theorem kernel_integral (n : ℕ) : ∫ x, kernel d n x = 1 := by
  simp_rw [kernel_apply]
  rw [integral_complex_ofReal, (bump d n).integral_normed]
  norm_num

private theorem radius_zero (d : ℕ) :
    Tendsto (fun n => (bump d n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem avg_symm (w φ : Test d) (hφ : HasCompactSupport φ) (hw : HasCompactSupport w) :
    avg w φ hφ hw = avg φ w hw hφ := by
  ext1 x
  simp only [avg_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun a => w a * φ (x - a)) volume x]
  simp [sub_sub_cancel, sub_sub_self, mul_comm]

private def smoothValue (f : Dist d) (n : ℕ) (x : Space d) : ℂ := f (tr x (kernel d n))

private theorem smoothValue_cont (f : Dist d) (n : ℕ) : Continuous (smoothValue f n) :=
  f.continuous.comp (tr_continuous _ (kernel_compact n))

private theorem smoothValue_weak (f : Dist d) (φ : Test d) (hφ : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, smoothValue f n x * φ x) atTop (𝓝 (f φ)) := by
  have he (n : ℕ) : (∫ x, smoothValue f n x * φ x) =
      ∫ a, (bump d n).normed volume a • f (tr a φ) := by
    simp_rw [smoothValue, mul_comm (_ : ℂ) (φ _)]
    rw [← avg_pairing f φ (kernel d n) (kernel_compact n) hφ,
      avg_symm, avg_pairing]
    simp [kernel_apply, Complex.real_smul]
  simp_rw [he]
  let g : Space d → ℂ := fun a => f (tr (-a) φ)
  have hgc : Continuous g := (f.continuous.comp (tr_continuous φ hφ)).comp continuous_neg
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (Space d))) (radius_zero d) hgc (0 : Space d)
  simpa [convolution_def, g, tr, sub_eq_add_neg] using h

private theorem smoothValue_diff (f : Dist d) (a : Space d) (g : Space d → ℂ)
    (hg : represents (OMA.S_mo_429235.translate a f - f) g) (n : ℕ) (x : Space d) :
    smoothValue f n (x + a) - smoothValue f n x =
      ((bump d n).normed volume ⋆[lsmul ℝ ℝ] g) x := by
  have hx : (OMA.S_mo_429235.translate a f - f) (tr x (kernel d n)) =
      smoothValue f n (x + a) - smoothValue f n x := by
    simp [OMA.S_mo_429235.translate, smoothValue, tr, SchwartzMap.compSubConstCLM_comp]
  rw [← hx, hg _ (tr_support _ (kernel_compact n) x), convolution_def]
  simp_rw [tr_apply]
  rw [← integral_sub_left_eq_self (fun y => g y * kernel d n (y - x)) volume x]
  congr 1
  funext y
  rw [show x - y - x = -y by abel, kernel_neg, kernel_apply, lsmul_apply, Complex.real_smul, mul_comm]

set_option maxHeartbeats 700000 in
private theorem smoothValue_diff_uniform (f : Dist d) (a : Space d) (g : Space d → ℂ)
    (hgc : Continuous g) (hg : represents (OMA.S_mo_429235.translate a f - f) g) (R : ℝ) :
    TendstoUniformlyOn (fun n x => smoothValue f n (x + a) - smoothValue f n x)
      g atTop (Metric.closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu := (isCompact_closedBall (0 : Space d) (R + 1)).uniformContinuousOn_of_continuous
    hgc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hδg⟩ := hu (ε / 2) (by positivity)
  have hh := (radius_zero d) (Iio_mem_nhds (lt_min hδ zero_lt_one))
  filter_upwards [hh] with n hn x hx
  change (bump d n).rOut < min δ 1 at hn
  rw [dist_comm, smoothValue_diff f a g hg]
  refine ((bump d n).dist_normed_convolution_le (μ := volume)
    hgc.aestronglyMeasurable (ε := ε / 2) ?_).trans_lt (by linarith)
  intro y hy
  have hyx := Metric.mem_ball.mp hy
  have hxR := Metric.mem_closedBall.mp hx
  have hyR : y ∈ Metric.closedBall (0 : Space d) (R + 1) := by
    apply Metric.mem_closedBall.mpr
    have ht := dist_triangle y x 0
    have ht' := hyx.trans (hn.trans_le (min_le_right δ 1))
    linarith
  exact (hδg y hyR x (Metric.closedBall_subset_closedBall (by linarith) hx)
    (hyx.trans (hn.trans_le (min_le_left _ _)))).le

set_option maxHeartbeats 700000 in
private theorem locallyUniform_of_diff (u : ℕ → Space d → ℂ) (g : Space d → Space d → ℂ)
    (hu : ∀ n, Continuous (u n))
    (hg : ∀ a R, TendstoUniformlyOn (fun n x => u n (x + a) - u n x)
      (g a) atTop (Metric.closedBall 0 R)) :
    TendstoLocallyUniformly (fun n x => u n x - u n 0) (fun a => g a 0) atTop := by
  have hp (x : Space d) : Tendsto (fun n => u n x - u n 0) atTop (𝓝 (g x 0)) := by
    simpa using (hg x 1).tendsto_at (x := (0 : Space d)) (by simp)
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  rw [Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  let K := Metric.closedBall (0 : Space d) (‖x‖ + 1)
  let Q (n m : ℕ) (y : Space d) := u n y - u m y
  let S (N : ℕ) : Set (Space d) :=
    {a | ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ K, ‖Q n m (y + a) - Q n m y‖ ≤ ε / 8}
  have hclosed (N : ℕ) : IsClosed (S N) := by
    change IsClosed {a | ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ K, ‖Q n m (y + a) - Q n m y‖ ≤ ε / 8}
    simp only [setOf_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact isClosed_le (show Continuous (fun a => ‖Q n m (y + a) - Q n m y‖) by
      dsimp only [Q]
      fun_prop) continuous_const
  have hcover : ⋃ N, S N = univ := by
    apply eq_univ_of_forall
    intro a
    have hh := Metric.tendstoUniformlyOn_iff.mp (hg a (‖x‖ + 1)) (ε / 16) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hh
    refine mem_iUnion.mpr ⟨N, fun n hn m hm y hy => ?_⟩
    have h1 := hN n hn y hy
    have h2 := hN m hm y hy
    rw [dist_comm, dist_eq_norm] at h1 h2
    have he : Q n m (y + a) - Q n m y =
        (u n (y + a) - u n y - g a y) - (u m (y + a) - u m y - g a y) := by
      dsimp [Q]; abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
  -- Baire gives one bound for every sufficiently late pair of terms.
  obtain ⟨N, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  have haS : a ∈ S N := interior_subset ha
  have htail : ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ Metric.ball x (min δ 1),
      ‖Q n m y - Q n m x‖ ≤ ε / 4 := by
    intro n hn m hm y hy
    have hyx := Metric.mem_ball.mp hy
    have hxK : x ∈ K := by simp [K, dist_zero_right]
    have hyK : y ∈ K := by
      apply Metric.mem_closedBall.mpr
      rw [dist_zero_right]
      have ht := dist_triangle y x 0
      rw [dist_zero_right, dist_zero_right] at ht
      exact ht.trans (by linarith [hyx.trans_le (min_le_right δ 1)])
    have hay : a + (y - x) ∈ S N := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_comm, add_sub_cancel_right, ← dist_eq_norm]
      exact hyx.trans_le (min_le_left δ 1)
    have h₁ := hay n hn m hm x hxK
    have h₂ := haS n hn m hm y hyK
    have he : x + (a + (y - x)) = y + a := by abel
    rw [he] at h₁
    have he' : Q n m y - Q n m x =
        (Q n m (y + a) - Q n m x) - (Q n m (y + a) - Q n m y) := by abel
    rw [he']
    exact (norm_sub_le _ _).trans (by linarith)
  have herr := (hp x).eventually (Metric.ball_mem_nhds (g x 0) (show 0 < ε / 4 by positivity))
  obtain ⟨M, hM⟩ := eventually_atTop.mp herr
  have hbig : {p : ℕ × Space d | max N M ≤ p.1 ∧ p.2 ∈ Metric.ball x (min δ 1)} ∈
      atTop ×ˢ 𝓝 x := prod_mem_prod (eventually_ge_atTop _) (Metric.ball_mem_nhds _ (lt_min hδ zero_lt_one))
  filter_upwards [hbig] with ⟨n, y⟩ ⟨hn, hy⟩
  change dist (g y 0) (u n y - u n 0) < ε
  have hh : ‖((u n y - u n 0) - g y 0) - ((u n x - u n 0) - g x 0)‖ ≤ ε / 4 := by
    apply le_of_tendsto ((tendsto_const_nhds.sub (hp y)).sub (tendsto_const_nhds.sub (hp x))).norm
    filter_upwards [eventually_ge_atTop N] with m hm
    have he : ((u n y - u n 0) - (u m y - u m 0)) -
        ((u n x - u n 0) - (u m x - u m 0)) = Q n m y - Q n m x := by
      dsimp only [Q]
      abel
    rw [he]
    exact htail n ((le_max_left N M).trans hn) m hm y hy
  have hxerr := hM n ((le_max_right N M).trans hn)
  rw [dist_eq_norm] at hxerr
  rw [dist_comm, dist_eq_norm]
  have ht := norm_add_le (((u n y - u n 0) - g y 0) - ((u n x - u n 0) - g x 0))
    ((u n x - u n 0) - g x 0)
  rw [sub_add_cancel] at ht
  exact ht.trans_lt (by linarith)

private theorem integral_uniform (v : ℕ → Space d → ℂ) (g : Space d → ℂ)
    (hv : ∀ n, Continuous (v n)) (hg : Continuous g)
    (hU : TendstoLocallyUniformly v g atTop)
    (φ : Test d) (hφ : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, v n x * φ x) atTop (𝓝 (∫ x, g x * φ x)) := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hφ.isCompact).mp
    ((tendstoLocallyUniformlyOn_univ.mpr hU).mono (subset_univ _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := ∫ x, ‖φ x‖
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hp : 0 < ε / (C + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hp] with n hn
  have hnint : Integrable (fun x => v n x * φ x) :=
    ((hv n).mul φ.continuous).integrable_of_hasCompactSupport (hφ.mul_left)
  have hgint : Integrable (fun x => g x * φ x) :=
    (hg.mul φ.continuous).integrable_of_hasCompactSupport (hφ.mul_left)
  rw [dist_eq_norm, ← integral_sub hnint hgint]
  have hbound : ‖∫ x, v n x * φ x - g x * φ x‖ ≤ ∫ x, (ε / (C + 1)) * ‖φ x‖ := by
    apply norm_integral_le_of_norm_le (φ.integrable.norm.const_mul _)
    filter_upwards with x
    by_cases hx : x ∈ tsupport (⇑φ)
    · rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt (by simpa [dist_comm, dist_eq_norm] using hn x hx))
        (norm_nonneg _)
    · have hz : φ x = 0 := Function.notMem_support.mp (fun h => hx (subset_closure h))
      simp [hz]
  rw [integral_const_mul] at hbound
  exact hbound.trans_lt (by
    change ε / (C + 1) * C < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith)

set_option maxHeartbeats 700000 in
private theorem regular_of_diff (f : Dist d) (h : ∀ a, regular (OMA.S_mo_429235.translate a f - f)) :
    regular f := by
  choose g hgc hgr using h
  let u := smoothValue f
  let v := fun n x => u n x - u n 0
  let G := fun x => g x 0
  have hu (n : ℕ) : Continuous (u n) := smoothValue_cont f n
  have hv (n : ℕ) : Continuous (v n) := (hu n).sub continuous_const
  have hU : TendstoLocallyUniformly v G atTop :=
    locallyUniform_of_diff u g hu (fun a R => smoothValue_diff_uniform f a (g a) (hgc a) (hgr a) R)
  have hG : Continuous G := hU.continuous (Eventually.of_forall hv).frequently
  let ψ := kernel d 0
  have hψ : HasCompactSupport ψ := kernel_compact 0
  have hψint : ∫ x, ψ x = 1 := kernel_integral 0
  have hrel (φ : Test d) (hφ : HasCompactSupport φ) (n : ℕ) :
      (∫ x, u n x * φ x) = (∫ x, v n x * φ x) + u n 0 * (∫ x, φ x) := by
    have hnint : Integrable (fun x => v n x * φ x) :=
      ((hv n).mul φ.continuous).integrable_of_hasCompactSupport hφ.mul_left
    rw [← integral_const_mul, ← integral_add hnint (φ.integrable.const_mul _)]
    congr 1
    funext x
    dsimp [v]
    ring
  let c := f ψ - ∫ x, G x * ψ x
  have hc : Tendsto (fun n => u n 0) atTop (𝓝 c) := by
    have ht := (smoothValue_weak f ψ hψ).sub (integral_uniform v G hv hG hU ψ hψ)
    convert ht using 1
    funext n
    change u n 0 = (∫ x, u n x * ψ x) - ∫ x, v n x * ψ x
    rw [hrel ψ hψ, hψint, mul_one, add_sub_cancel_left]
  refine ⟨fun x => G x + c, hG.add continuous_const, fun φ hφ => ?_⟩
  rw [show (∫ x, (G x + c) * φ x) = (∫ x, G x * φ x) + c * (∫ x, φ x) by
    simp_rw [add_mul]
    have hGint : Integrable (fun x => G x * φ x) :=
      (hG.mul φ.continuous).integrable_of_hasCompactSupport hφ.mul_left
    rw [integral_add hGint (φ.integrable.const_mul _), integral_const_mul]]
  apply tendsto_nhds_unique (smoothValue_weak f φ hφ)
  change Tendsto (fun n => ∫ x, u n x * φ x) atTop _
  simp_rw [hrel φ hφ]
  exact (integral_uniform v G hv hG hU φ hφ).add
    (hc.mul (tendsto_const_nhds (x := (∫ x, φ x))))

open MvPolynomial

private abbrev P (d : ℕ) := MvPolynomial (Fin d) ℝ

private def shiftPoly (a : Space d) : P d →+* P d :=
  eval₂Hom C (fun i => X i + C (a i))

private theorem eval_shift (a y : Space d) (p : P d) :
    eval (fun i => y i) (shiftPoly a p) = eval (fun i => (y + a) i) p := by
  have hp : (eval (fun i => y i)).comp (shiftPoly a) = eval (fun i => (y + a) i) := by
    ext i <;> simp [shiftPoly, PiLp.add_apply]
  exact DFunLike.congr_fun hp p

set_option maxHeartbeats 700000 in
private theorem shift_monomial (a : Space d) (r : ℝ) (s : Fin d →₀ ℕ) :
    (shiftPoly a (monomial s r) - monomial s r).totalDegree ≤ s.degree - 1 := by
  generalize hk : s.degree = k
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hs : s = 0
    · subst s
      simp [shiftPoly, ← C_apply]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs
    let t := s - Finsupp.single i 1
    have ht : t + Finsupp.single i 1 = s :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by
        have hh := Finsupp.mem_support_iff.mp hi
        omega))
    have hdeg : t.degree + 1 = k := by
      simpa [map_add, Finsupp.degree_single, hk] using congrArg Finsupp.degree ht
    have hh : monomial s r = monomial t r * X i := by
      rw [← ht, monomial_add_single, pow_one]
    have hx : shiftPoly a (X i) = X i + C (a i) := eval₂Hom_X' _ _ _
    have hrw : shiftPoly a (monomial s r) - monomial s r =
        (shiftPoly a (monomial t r) - monomial t r) * (X i + C (a i)) +
          monomial t r * C (a i) := by
      rw [hh, map_mul, hx]
      ring
    have hlin : (X i + C (a i)).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (by simp)
    have hm : (monomial t r : P d).totalDegree ≤ t.degree := totalDegree_monomial_le _ _
    have hright := (totalDegree_mul (monomial t r) (C (a i))).trans
      (add_le_add hm (show (C (a i) : P d).totalDegree ≤ 0 by simp))
    rw [hrw]
    apply (totalDegree_add _ _).trans
    apply max_le
    · by_cases h0 : t.degree = 0
      · have ht0 := (Finsupp.degree_eq_zero_iff t).mp h0
        simp [ht0, ← C_apply, shiftPoly]
      · have hleft := ih t.degree (by omega) t rfl
        have hmul := (totalDegree_mul (shiftPoly a (monomial t r) - monomial t r)
          (X i + C (a i))).trans (add_le_add hleft hlin)
        omega
    · omega

private theorem shift_degree (a : Space d) (p : P d) :
    (shiftPoly a p - p).totalDegree ≤ p.totalDegree - 1 := by
  have hp : shiftPoly a p - p =
      ∑ s ∈ p.support, (shiftPoly a (monomial s (p.coeff s)) - monomial s (p.coeff s)) := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← p.as_sum]
  rw [hp]
  exact totalDegree_finsetSum_le fun s hs => (shift_monomial a _ s).trans
    (Nat.sub_le_sub_right (le_totalDegree hs) _)

private theorem shift_zero_degree (a : Space d) (p : P d) (hp : p.totalDegree = 0) :
    shiftPoly a p = p := by
  have he : shiftPoly a p =
      ∑ s ∈ p.support, shiftPoly a (monomial s (p.coeff s)) := by rw [← map_sum, ← p.as_sum]
  rw [he]
  calc
    _ = ∑ s ∈ p.support, monomial s (p.coeff s) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hz : s.degree = 0 := Nat.eq_zero_of_le_zero (hp ▸ le_totalDegree hs)
      simp [(Finsupp.degree_eq_zero_iff _).mp hz, ← C_apply, shiftPoly]
    _ = p := p.as_sum.symm

private def Moment (m : ℕ) {n : ℕ} (x : Fin n → Space d) (c : Fin n → ℝ) : Prop :=
  ∀ p : P d, p.totalDegree < m → ∑ j, c j * eval (fun i => x j i) p = 0

private def weighted {n : ℕ} (x : Fin n → Space d) (c : Fin n → ℝ) (f : Dist d) : Dist d :=
  ∑ j, (c j : ℂ) • OMA.S_mo_429235.translate (x j) f

private theorem moment_step {m n : ℕ} (x : Fin n → Space d) (c : Fin n → ℝ)
    (a : Space d) (hm : Moment m x c) :
    Moment (m + 1) (Fin.addCases (fun j => x j + a) x) (Fin.addCases c (fun j => - c j)) := by
  intro p hp
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have he : (∑ j, c j * eval (fun i => (x j + a) i) p) -
      (∑ j, c j * eval (fun i => x j i) p) =
      ∑ j, c j * eval (fun i => x j i) (shiftPoly a p - p) := by
    rw [← Finset.sum_sub_distrib]
    simp [map_sub, mul_sub, eval_shift]
  rw [he]
  by_cases hm0 : m = 0
  · have hp0 : p.totalDegree = 0 := by omega
    simp [shift_zero_degree a p hp0]
  · exact hm _ (lt_of_le_of_lt (shift_degree a p) (by omega))

set_option maxHeartbeats 700000 in
private theorem weighted_step {n : ℕ} (x : Fin n → Space d) (c : Fin n → ℝ)
    (a : Space d) (f : Dist d) :
    weighted x c (OMA.S_mo_429235.translate a f - f) =
      weighted (Fin.addCases (fun j => x j + a) x) (Fin.addCases c (fun j => - c j)) f := by
  simp only [weighted, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ext1 φ
  simp only [OMA.S_mo_429235.translate, comp_apply, sub_apply, add_apply, smul_apply,
    SchwartzMap.compSubConstCLM_comp, Complex.ofReal_neg, neg_smul, smul_sub, sub_eq_add_neg]
  change (c i : ℂ) • (_ + - f _) = _
  rw [smul_add, smul_neg]

private theorem regular_from_moments (m : ℕ) (f : Dist d)
    (h : ∀ n (x : Fin n → Space d) (c : Fin n → ℝ), Moment m x c → regular (weighted x c f)) :
    regular f := by
  induction m generalizing f with
  | zero =>
    have hh := h 1 (fun _ => 0) (fun _ => 1) (by intro p hp; omega)
    simpa [weighted, OMA.S_mo_429235.translate] using hh
  | succ m ih =>
    apply regular_of_diff
    intro a
    apply ih
    intro n x c hc
    rw [weighted_step]
    exact h (n + n) _ _ (moment_step x c a hc)

end

end OMA.P_mo_429235

theorem OMA.solution : type_of% @OMA.S_mo_429235.main := by
  intro d m _ f h
  exact OMA.P_mo_429235.regular_from_moments m f h
