import OMAStatements.S_mo_303308

open OMA.S_mo_303308 MeasureTheory Set Filter
open scoped Topology

private noncomputable def rayWeight (x y : ℝ) : ℝ :=
  if (0 < x ↔ 0 < y) then 1 else 0

private lemma rayWeight_eventually_eq {x : ℝ} (hx : x ∈ U) (y : ℝ) :
    (fun z => rayWeight z y) =ᶠ[𝓝 x] fun _ => rayWeight x y := by
  have hx0 : x ≠ 0 := by simpa [U] using hx
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · filter_upwards [gt_mem_nhds hx] with z hz
    simp [rayWeight, not_lt_of_gt hx, not_lt_of_gt hz]
  · filter_upwards [lt_mem_nhds hx] with z hz
    simp [rayWeight, hx, hz]

private noncomputable def masked (k : Kernel) : Kernel :=
  fun t x y => rayWeight x y * k t x y

private lemma masked_derivatives {k : Kernel} (hk : Fundamental k)
    {t x y : ℝ} (ht : 0 < t) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ a b : ℝ, HasDerivAt (fun s => masked k s x y) b t ∧
      HasDerivAt (fun z => masked k t z y) a x ∧
      HasDerivAt (deriv (fun z => masked k t z y)) b x := by
  obtain ⟨a, b, htime, hspace, hspace₂⟩ := hk.2.1 t ht x hx y hy
  have hlocal : (fun z => masked k t z y) =ᶠ[𝓝 x] fun z => rayWeight x y * k t z y :=
    (rayWeight_eventually_eq hx y).mono fun z hz => by simp only [masked, hz]
  have hlocalDeriv : deriv (fun z => masked k t z y) =ᶠ[𝓝 x]
      fun z => rayWeight x y * deriv (fun w => k t w y) z :=
    hlocal.deriv.trans (Eventually.of_forall fun _ => deriv_const_mul_field _)
  exact ⟨rayWeight x y * a, rayWeight x y * b, HasDerivAt.const_mul _ htime,
    (HasDerivAt.const_mul _ hspace).congr_of_eventuallyEq hlocal,
    (HasDerivAt.const_mul _ hspace₂).congr_of_eventuallyEq hlocalDeriv⟩

private lemma masked_fundamental {k : Kernel} (hk : Fundamental k) : Fundamental (masked k) := by
  refine ⟨?_, fun t ht x hx y hy => masked_derivatives hk ht hx hy, ?_, ?_⟩
  · intro t ht x hx y hy
    have hw : 0 ≤ rayWeight x y := by unfold rayWeight; split <;> norm_num
    exact mul_nonneg hw (hk.1 t ht x hx y hy)
  · intro f hf hcompact hs y hy
    let g : ℝ → ℝ := fun x => rayWeight x y * f x
    have hsupport : Function.support g ⊆ Function.support f :=
      fun _ hz => right_ne_zero_of_mul hz
    have hg : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport f
      · exact ContinuousAt.congr_of_eventuallyEq
          ((continuousAt_const (y := rayWeight x y)).mul hf.continuousAt)
          ((rayWeight_eventually_eq (hs hx) y).mono fun z hz => by
            simp only [g, Pi.mul_apply, hz])
      · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
          ((notMem_tsupport_iff_eventuallyEq.mp hx).mono fun z hz => by
            have hz' : f z = 0 := hz
            simp [g, hz'])
    have hgy : g y = f y := by simp [g, rayWeight]
    rw [← hgy]
    refine Tendsto.congr' (Eventually.of_forall fun t => ?_)
      (hk.2.2.1 g hg (hcompact.mono hsupport) ((closure_mono hsupport).trans hs) y hy)
    apply setIntegral_congr_fun (measurableSet_singleton (0 : ℝ)).compl
    intro x _
    dsimp [g, masked]
    ring
  · intro t ht x hx y hy
    obtain ⟨_, _, htime, _, hspace₂⟩ := masked_derivatives hk ht hx hy
    exact htime.deriv.trans hspace₂.deriv.symm

-- As in the proof of MathOverflow 304819, positivity follows from the measure of the support.
private lemma free_integral_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < ∫ y in Icc (1 : ℝ) 2, free t x y := by
  have hden : 0 < Real.sqrt (4 * Real.pi * t) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht)
  have hp (y : ℝ) : 0 < free t x y := div_pos (Real.exp_pos _) hden
  have hc : Continuous (free t x) := by
    unfold free
    fun_prop
  have hsupport : Function.support (free t x) = univ :=
    eq_univ_of_forall fun y => (hp y).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y => (hp y).le)
    hc.integrableOn_Icc, hsupport, univ_inter, Real.volume_Icc, ENNReal.ofReal_pos]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_303308.main := by
  refine ⟨by simp [U], ?_⟩
  intro k hk t ht x hx
  have hxU : x ∈ U := by simpa [U] using hx.ne
  have hmasked := masked_fundamental hk.1
  have hzero : (∫ y in Icc (1 : ℝ) 2, k t x y) = 0 := by
    calc
      _ = ∫ _ in Icc (1 : ℝ) 2, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        have hypos : 0 < y := zero_lt_one.trans_le hy.1
        have hyU : y ∈ U := by simpa [U] using hypos.ne'
        have hcross : masked k t x y = 0 := by
          simp [masked, rayWeight, not_lt_of_gt hx, hypos]
        exact le_antisymm (by simpa only [hcross] using hk.2 _ hmasked t ht x hxU y hyU)
          (hk.1.1 t ht x hxU y hyU)
      _ = 0 := by simp
  rw [hzero]
  exact free_integral_pos ht x
