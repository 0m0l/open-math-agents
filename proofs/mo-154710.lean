import OMAStatements.S_mo_154710

namespace OMA.S_mo_154710.Proof

open MeasureTheory Set
open scoped ENNReal

private def cusp : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.exp (-2 * p.1)}

private noncomputable def ufun (p : ℝ × ℝ) : ℝ :=
  p.2 * Real.exp p.1

private lemma cusp_isOpen : IsOpen cusp := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.2 < Real.exp (-2 * p.1)} :=
    isOpen_lt continuous_snd (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  exact h1.inter (h2.inter h3)

private lemma cusp_isConnected : IsConnected cusp := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 * Real.exp (-2 * p.1))
  have hcont : Continuous φ :=
    continuous_fst.prodMk (continuous_snd.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))
  have himg : φ '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) = cusp := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo, φ, Prod.mk.injEq, cusp, mem_setOf_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb0, hb1⟩, rfl, rfl⟩
      refine ⟨ha, mul_pos hb0 (Real.exp_pos _), ?_⟩
      simpa using mul_lt_mul_of_pos_right hb1 (Real.exp_pos (-2 * a))
    · rintro ⟨hx, hy0, hy1⟩
      refine ⟨(x, y / Real.exp (-2 * x)), ⟨hx, div_pos hy0 (Real.exp_pos _), ?_⟩, rfl, ?_⟩
      · exact (div_lt_one (Real.exp_pos _)).mpr hy1
      · exact div_mul_cancel₀ y (ne_of_gt (Real.exp_pos _))
  rw [← himg]
  exact ((isConnected_Ioi).prod (isConnected_Ioo zero_lt_one)).image φ hcont.continuousOn

private lemma ufun_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ufun :=
  contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst)

private lemma deriv_x_ufun (x y : ℝ) :
    deriv (fun s : ℝ => ufun (s, y)) x = y * Real.exp x := by
  have hd : HasDerivAt (fun s : ℝ => y * Real.exp s) (y * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul y
  exact hd.deriv

private lemma laplacian_ufun (p : ℝ × ℝ) :
    iteratedDeriv 2 (fun t : ℝ => ufun (t, p.2)) p.1 +
    iteratedDeriv 2 (fun t : ℝ => ufun (p.1, t)) p.2 = ufun p := by
  have hxx : iteratedDeriv 2 (fun t : ℝ => ufun (t, p.2)) p.1 = p.2 * Real.exp p.1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun t : ℝ => ufun (t, p.2)) = fun t => p.2 * Real.exp t := by
      funext t; exact deriv_x_ufun t p.2
    rw [hfun]
    exact ((Real.hasDerivAt_exp p.1).const_mul p.2).deriv
  have hyy : iteratedDeriv 2 (fun t : ℝ => ufun (p.1, t)) p.2 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun t : ℝ => ufun (p.1, t)) = fun _ => Real.exp p.1 := by
      funext t
      have hd : HasDerivAt (fun s : ℝ => s * Real.exp p.1) (1 * Real.exp p.1) t :=
        (hasDerivAt_id t).mul_const (Real.exp p.1)
      simpa [ufun] using hd.deriv
    rw [hfun]
    exact deriv_const p.2 (Real.exp p.1)
  rw [hxx, hyy, add_zero]
  rfl

private lemma mixed_deriv_ufun (p : ℝ × ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => ufun (s, t)) p.1) p.2 = Real.exp p.1 := by
  have hfun : (fun t : ℝ => deriv (fun s : ℝ => ufun (s, t)) p.1) =
      fun t => t * Real.exp p.1 := by
    funext t; exact deriv_x_ufun p.1 t
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ => t * Real.exp p.1) (1 * Real.exp p.1) p.2 :=
    (hasDerivAt_id p.2).mul_const (Real.exp p.1)
  simpa using hd.deriv

private lemma ufun_memLp : MemLp ufun 2 (volume.restrict cusp) := by
  rw [memLp_two_iff_integrable_sq]
  · have hmeas_sq : Measurable (fun p : ℝ × ℝ => ufun p ^ 2) :=
      (ufun_contDiff.continuous.pow 2).measurable
    refine ⟨hmeas_sq.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => sq_nonneg _)]
    rw [← lintegral_indicator cusp_isOpen.measurableSet]
    rw [Measure.volume_eq_prod, lintegral_prod]
    swap
    · exact (ENNReal.continuous_ofReal.measurable.comp hmeas_sq).indicator cusp_isOpen.measurableSet
        |>.aemeasurable
    have hinner : ∀ x : ℝ,
        (∫⁻ y : ℝ, cusp.indicator (fun p => ENNReal.ofReal (ufun p ^ 2)) (x, y) ∂volume) ≤
          (Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-4 * x))) x := by
      intro x
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hx]
        have hx0 : 0 < x := hx
        have hpt : ∀ y : ℝ,
            cusp.indicator (fun p => ENNReal.ofReal (ufun p ^ 2)) (x, y) ≤
              (Ioo 0 (Real.exp (-2 * x))).indicator
                (fun _ => ENNReal.ofReal (Real.exp (-2 * x))) y := by
          intro y
          by_cases hy : y ∈ Ioo 0 (Real.exp (-2 * x))
          · have hmem : (x, y) ∈ cusp := ⟨hx0, hy.1, hy.2⟩
            rw [indicator_of_mem hmem, indicator_of_mem hy]
            refine ENNReal.ofReal_le_ofReal ?_
            unfold ufun
            have hy2 : y ^ 2 ≤ Real.exp (-2 * x) ^ 2 := by nlinarith [hy.1, hy.2]
            have hexp : Real.exp (-2 * x) ^ 2 * Real.exp x ^ 2 = Real.exp (-2 * x) := by
              rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; ring
            calc (y * Real.exp x) ^ 2 = y ^ 2 * Real.exp x ^ 2 := by ring
              _ ≤ Real.exp (-2 * x) ^ 2 * Real.exp x ^ 2 :=
                  mul_le_mul_of_nonneg_right hy2 (sq_nonneg _)
              _ = Real.exp (-2 * x) := hexp
          · have hnot : (x, y) ∉ cusp := fun h => hy ⟨h.2.1, h.2.2⟩
            rw [indicator_of_notMem hnot, indicator_of_notMem hy]
        calc (∫⁻ y : ℝ, cusp.indicator (fun p => ENNReal.ofReal (ufun p ^ 2)) (x, y) ∂volume)
            ≤ ∫⁻ y : ℝ, (Ioo 0 (Real.exp (-2 * x))).indicator
                (fun _ => ENNReal.ofReal (Real.exp (-2 * x))) y ∂volume :=
              lintegral_mono hpt
          _ = ENNReal.ofReal (Real.exp (-2 * x)) * volume (Ioo (0 : ℝ) (Real.exp (-2 * x))) := by
              rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
          _ = ENNReal.ofReal (Real.exp (-4 * x)) := by
              rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
                ← Real.exp_add]
              congr 2; ring
      · rw [indicator_of_notMem hx]
        have h0 : ∀ y : ℝ, cusp.indicator (fun p => ENNReal.ofReal (ufun p ^ 2)) (x, y) = 0 := by
          intro y
          exact indicator_of_notMem (fun h => hx h.1) _
        simp [h0]
    have hlt : (∫⁻ x : ℝ, (Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-4 * x))) x) < ∞ := by
      rw [lintegral_indicator measurableSet_Ioi]
      have hint : IntegrableOn (fun x : ℝ => Real.exp (-4 * x)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 0
      have hfin := hint.hasFiniteIntegral
      rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => le_of_lt (Real.exp_pos _))] at hfin
    exact lt_of_le_of_lt (lintegral_mono hinner) hlt
  · exact ufun_contDiff.continuous.aestronglyMeasurable

private lemma mixed_deriv_not_memLp :
    ¬ MemLp (fun p : ℝ × ℝ =>
        deriv (fun t : ℝ => deriv (fun s : ℝ => ufun (s, t)) p.1) p.2) 2
        (volume.restrict cusp) := by
  have hfun : (fun p : ℝ × ℝ =>
        deriv (fun t : ℝ => deriv (fun s : ℝ => ufun (s, t)) p.1) p.2) =
      fun p => Real.exp p.1 := by
    funext p; exact mixed_deriv_ufun p
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp p.1) (volume.restrict cusp) :=
    (Real.continuous_exp.comp continuous_fst).aestronglyMeasurable
  rw [hfun, memLp_two_iff_integrable_sq hmeas]
  intro hint
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => sq_nonneg _),
    ← lintegral_indicator cusp_isOpen.measurableSet, Measure.volume_eq_prod, lintegral_prod] at hfin
  swap
  · exact (ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.comp continuous_fst).pow 2).measurable).indicator cusp_isOpen.measurableSet
      |>.aemeasurable
  have hge : ∀ x : ℝ,
      (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) x ≤
        ∫⁻ y : ℝ, cusp.indicator (fun p => ENNReal.ofReal (Real.exp p.1 ^ 2)) (x, y) ∂volume := by
    intro x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
      have hx0 : 0 < x := hx
      have heq : (fun y : ℝ => cusp.indicator (fun p => ENNReal.ofReal (Real.exp p.1 ^ 2)) (x, y)) =
          (Ioo 0 (Real.exp (-2 * x))).indicator (fun _ => ENNReal.ofReal (Real.exp x ^ 2)) := by
        funext y
        by_cases hy : y ∈ Ioo 0 (Real.exp (-2 * x))
        · have hmem : (x, y) ∈ cusp := ⟨hx0, hy.1, hy.2⟩
          rw [indicator_of_mem hmem, indicator_of_mem hy]
        · have hnot : (x, y) ∉ cusp := fun h => hy ⟨h.2.1, h.2.2⟩
          rw [indicator_of_notMem hnot, indicator_of_notMem hy]
      rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      have h1 : Real.exp x ^ 2 * Real.exp (-2 * x) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        have : x + x + -2 * x = 0 := by ring
        rw [this, Real.exp_zero]
      rw [h1, ENNReal.ofReal_one]
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hinf : (∫⁻ x : ℝ, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) x) = ∞ := by
    rw [lintegral_indicator measurableSet_Ioi, setLIntegral_one, Real.volume_Ioi]
  have hle : (∫⁻ x : ℝ, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, cusp.indicator (fun p => ENNReal.ofReal (Real.exp p.1 ^ 2)) (x, y) :=
    lintegral_mono hge
  rw [hinf] at hle
  exact not_le_of_gt hfin hle

end OMA.S_mo_154710.Proof

theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  refine ⟨OMA.S_mo_154710.Proof.cusp, OMA.S_mo_154710.Proof.ufun,
    OMA.S_mo_154710.Proof.cusp_isOpen,
    OMA.S_mo_154710.Proof.cusp_isConnected,
    OMA.S_mo_154710.Proof.ufun_contDiff,
    OMA.S_mo_154710.Proof.ufun_memLp, ?_,
    OMA.S_mo_154710.Proof.mixed_deriv_not_memLp⟩
  have hlap : (fun p : ℝ × ℝ =>
        iteratedDeriv 2 (fun t : ℝ => OMA.S_mo_154710.Proof.ufun (t, p.2)) p.1 +
        iteratedDeriv 2 (fun t : ℝ => OMA.S_mo_154710.Proof.ufun (p.1, t)) p.2) =
      OMA.S_mo_154710.Proof.ufun :=
    funext OMA.S_mo_154710.Proof.laplacian_ufun
  rw [hlap]
  exact OMA.S_mo_154710.Proof.ufun_memLp
