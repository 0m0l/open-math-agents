import OMAStatements.S_mo_350614
open OMA.S_mo_350614

open MeasureTheory ProbabilityTheory Filter Topology TimeOrder
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma csBound {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    covariance X Y P ^ 2 ≤ variance X P * variance Y P := by
  have hd : discrim (variance X P) (2 * covariance X Y P) (variance Y P) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h := variance_nonneg (t • X + Y) P
    rw [variance_add (hx.const_smul t) hy, variance_smul, covariance_smul_left] at h
    linarith only [h]
  unfold discrim at hd
  linarith only [hd]

private lemma ordered (P : Measure Ω) (X Y : Ω → ℝ) (h : ℝ) :
    bracket P X Y h = (∫ ω, (Y ω - X ω)^2 ∂P) / h := by
  unfold bracket
  rw [← integral_div]
  apply integral_congr_ae
  exact .of_forall fun ω => by ring

private lemma centeredBracket {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (h : ℝ) : bracket P (centered P X) (centered P Y) h =
      (variance Y P - 2 * covariance Y X P + variance X P) / h := by
  rw [ordered, ← variance_sub hy hx, variance_eq_integral (hy.sub hx).aemeasurable]
  simp only [Pi.sub_apply]
  rw [integral_sub (hy.integrable (by norm_num)) (hx.integrable (by norm_num))]
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  simp only [centered]
  ring

private lemma brown {W : ℝ≥0 → Ω → ℝ} (hw : IsPreBrownianReal W P) (t h : ℝ≥0)
    (hh : 0 < h) : (∫ ω, W (t+h) ω - W t ω ∂P) = 0 ∧
        bracket P (W t) (W (t+h)) h = 1 := by
  have hm : (∫ ω, W (t+h) ω - W t ω ∂P) = 0 := by
    rw [integral_sub (hw.integrable_eval _) (hw.integrable_eval _),
      hw.integral_eval, hw.integral_eval, sub_zero]
  refine ⟨hm, ?_⟩
  have hs := fun s => (hw.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hv := variance_sub (hs (t+h)) (hs t)
  rw [variance_eq_sub ((hs (t+h)).sub (hs t)), ← covariance_self (hw.aemeasurable _),
      ← covariance_self (hw.aemeasurable _), hw.covariance_eval, hw.covariance_eval,
      hw.covariance_eval, min_self, min_self, min_eq_right (le_add_of_nonneg_right hh.le)] at hv
  change (∫ ω, (W (t+h) ω - W t ω)^2 ∂P) - (∫ ω, W (t+h) ω - W t ω ∂P)^2 = _ at hv
  rw [hm, NNReal.coe_add] at hv
  rw [ordered, div_eq_iff (by exact_mod_cast hh.ne' : (h : ℝ) ≠ 0)]
  linarith

private lemma generalLaw {X : ℝ → Ω → ℝ} {t d : ℝ} {F B : Ω → ℝ}
    (D : LocalData P X t d F B) : Relation P X t F B := by
  refine ⟨d - 2 * covariance F (X t) P, 2 * covariance B (X t) P - d, ?_, ?_, ?_, ?_⟩
  · apply (D.rightVar.sub (D.rightTest.const_mul 2)).congr'
    filter_upwards with h
    rw [centeredBracket (D.sq _) (D.sq _), covariance_fun_div_left,
      covariance_fun_sub_left (D.sq _) (D.sq _) (D.sq _),
      covariance_self (D.sq t).aemeasurable]
    ring
  · apply ((D.leftTest.const_mul 2).sub D.leftVar).congr'
    filter_upwards with h
    rw [centeredBracket (D.sq _) (D.sq _), covariance_fun_div_left,
      covariance_fun_sub_left (D.sq _) (D.sq _) (D.sq _),
      covariance_self (D.sq t).aemeasurable, covariance_comm (X (t-h)) (X t)]
    ring
  · rw [covariance_sub_left D.backward D.forward (D.sq t)]
    ring
  · have hc := csBound (D.backward.sub D.forward) (D.sq t)
    rw [covariance_sub_left D.backward D.forward (D.sq t)] at hc
    have he : (fun ω => (B ω - F ω)/2) = (fun ω => (2:ℝ)⁻¹ * (B - F) ω) := by
      ext ω
      simp [div_eq_inv_mul]
    rw [he, variance_const_mul]
    linarith only [hc]

theorem OMA.solution : type_of% @OMA.S_mo_350614.main := by
  intro Ω m P hp
  refine ⟨fun X Y _ _ h _ => ordered P X Y h, ?_, fun _ _ _ _ _ D => generalLaw D, ?_⟩
  · intro W hw t
    refine ⟨brown hw t, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have H := (brown hw t h.toNNReal (Real.toNNReal_pos.mpr hh)).2
    rw [Real.coe_toNNReal _ hh.le] at H
    exact H.symm
  · intro X a t ha ht hs hk
    let V := fun ω => X t ω / t
    have hv : ∀ s, 0 ≤ s → variance (X s) P = a * s := fun s h => by
      rw [← covariance_self (hs s).aemeasurable, hk s s h le_rfl]
    have small : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < t :=
      eventually_mem_nhdsWithin.and (eventually_lt_nhds ht |>.filter_mono nhdsWithin_le_nhds)
    have D : LocalData P X t a 0 V := by
      refine ⟨hs, MemLp.zero, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [V, div_eq_inv_mul] using (hs t).const_mul t⁻¹
      · apply tendsto_const_nhds.congr'
        filter_upwards [small] with h hh
        rw [hv t ht.le, hv _ (add_nonneg ht.le hh.1.le)]
        field_simp [hh.1.ne']
        ring
      · apply tendsto_const_nhds.congr'
        filter_upwards [small] with h hh
        rw [hv t ht.le, hv _ (sub_nonneg.mpr hh.2.le)]
        field_simp [hh.1.ne']
        ring
      · apply tendsto_const_nhds.congr'
        filter_upwards [small] with h hh
        rw [covariance_zero_left, covariance_fun_div_left,
          covariance_fun_sub_left (hs _) (hs _) (hs _), covariance_comm (X (t+h)) (X t),
          hk t _ ht.le (le_add_of_nonneg_right hh.1.le), hk t t ht.le le_rfl,
          sub_self, zero_div]
      · apply tendsto_const_nhds.congr'
        filter_upwards [small] with h hh
        dsimp only [V]
        rw [covariance_fun_div_left, covariance_fun_div_left,
          covariance_fun_sub_left (hs _) (hs _) (hs _),
          hk t t ht.le le_rfl, hk (t-h) t (sub_nonneg.mpr hh.2.le) (sub_le_self _ hh.1.le)]
        field_simp [hh.1.ne']
        ring
    refine ⟨D, generalLaw D, tendsto_const_nhds.congr' ?_,
      tendsto_const_nhds.congr' ?_, by positivity, ?_⟩
    · filter_upwards [small] with h hh
      rw [centeredBracket (hs _) (hs _), hv _ (add_nonneg ht.le hh.1.le), hv t ht.le,
        covariance_comm (X (t+h)) (X t), hk t _ ht.le (le_add_of_nonneg_right hh.1.le)]
      field_simp [hh.1.ne']
      ring
    · filter_upwards [small] with h hh
      rw [centeredBracket (hs _) (hs _), hv t ht.le, hv _ (sub_nonneg.mpr hh.2.le),
        covariance_comm (X t) (X (t-h)),
        hk (t-h) t (sub_nonneg.mpr hh.2.le) (sub_le_self _ hh.1.le)]
      field_simp [hh.1.ne']
      ring
    · dsimp only
      simp only [div_eq_inv_mul, variance_const_mul, hv t ht.le]
      field_simp
