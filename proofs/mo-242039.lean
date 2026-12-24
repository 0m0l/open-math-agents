import OMAStatements.S_mo_242039

open OMA.S_mo_242039
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.P_mo_242039

noncomputable def den (z : ℝ × ℝ) : ℝ :=
  max 0 (1 - |z.1| * (1 + z.2 ^ 2))

noncomputable def mu : Measure (ℝ × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (den z))

lemma den_cont : Continuous den := by
  unfold den
  fun_prop

lemma slice_bound (y : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (den (x,y))) ≤
      ENNReal.ofReal (2 * (1 + y ^ 2)⁻¹) := by
  let w : ℝ := (1 + y ^ 2)⁻¹
  have hp : 0 < 1 + y ^ 2 := by positivity
  have hw : 0 < w := inv_pos.mpr hp
  calc
    _ ≤ ∫⁻ x : ℝ, (Icc (-w) w).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Icc (-w) w
      · rw [indicator_of_mem hx, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        exact max_le (by norm_num) (by nlinarith [mul_nonneg (abs_nonneg x) hp.le] : 1 - |x| * (1 + y ^ 2) ≤ 1)
      · rw [indicator_of_notMem hx]
        have hh : w < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
        have hh' : 1 < |x| * (1 + y ^ 2) := by
          apply (div_lt_iff₀ hp).mp
          simpa [w, one_div] using hh
        simp [den, max_eq_left (by linarith : 1 - |x| * (1 + y ^ 2) ≤ 0)]
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Icc, one_mul, Real.volume_Icc]
      congr 1
      dsimp [w]
      ring

lemma finite_mu : mu univ < ∞ := by
  rw [mu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.volume_eq_prod, ← lintegral_prod_swap]
  calc
    _ ≤ ∫⁻ y : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal (den (x,y)) :=
      lintegral_prod_le _
    _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (2 * (1 + y ^ 2)⁻¹) :=
      lintegral_mono slice_bound
    _ < ∞ := (integrable_inv_one_add_sq.const_mul 2).lintegral_lt_top

lemma finite_set (s : Set (ℝ × ℝ)) : mu s ≠ ∞ :=
  (lt_of_le_of_lt (measure_mono (subset_univ s)) finite_mu).ne

lemma den_lower {z : ℝ × ℝ} {c A : ℝ} (hc : |z.1| ≤ c)
    (hy : z.2 ∈ Icc 0 A) (h : c * (1 + A ^ 2) ≤ 1/2) :
    1/2 ≤ den z := by
  have hA : 0 ≤ A := hy.1.trans hy.2
  have hsq : z.2 ^ 2 ≤ A ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (add_nonneg hy.1 hA)]
  have hh := mul_le_mul hc (show 1 + z.2 ^ 2 ≤ 1 + A ^ 2 by linarith)
    (by positivity : 0 ≤ 1 + z.2 ^ 2) ((abs_nonneg _).trans hc)
  exact (by linarith : (1/2 : ℝ) ≤ 1 - |z.1| * (1 + z.2 ^ 2)).trans (le_max_right _ _)

lemma rect_lower {a b A : ℝ} (hab : a ≤ b) (hA : 0 ≤ A)
    (h : ∀ z ∈ Ioc a b ×ˢ Icc 0 A, 1/2 ≤ den z) :
    (b-a)*A/2 ≤ (mu (Ioc a b ×ˢ Icc 0 A)).toReal := by
  let s := Ioc a b ×ˢ Icc 0 A
  have hs : MeasurableSet s := measurableSet_Ioc.prod measurableSet_Icc
  have hh : ENNReal.ofReal (1/2 : ℝ) * volume s ≤ mu s := by
    rw [mu, withDensity_apply _ hs, ← setLIntegral_const]
    exact setLIntegral_mono' hs (fun z hz => ENNReal.ofReal_le_ofReal (h z hz))
  have ht := ENNReal.toReal_mono (finite_set s) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] at ht
  dsimp [s] at ht
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc,
    sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal hA] at ht
  linarith

lemma closed_half : IsClosed halfPlane := isClosed_le continuous_fst continuous_const

lemma pos_half : 0 < mu halfPlane := by
  let s := Ioc (-1/4 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1
  have hs : s ⊆ halfPlane := fun _ hz => hz.1.2
  have hh : (0 - (-1/4 : ℝ))*1/2 ≤ (mu s).toReal := by
    apply rect_lower (by norm_num) (by norm_num)
    intro z hz
    apply den_lower (c := 1/4) (A := 1) ?_ hz.2 (by norm_num)
    rw [abs_le]
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hm := ENNReal.toReal_mono (finite_set halfPlane) (measure_mono hs : mu s ≤ mu halfPlane)
  exact (ENNReal.toReal_pos_iff.mp (by linarith : 0 < (mu halfPlane).toReal)).1

lemma all_left (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    {z : ℝ × ℝ | z.1 ≤ r} ⊆ enlarged (lpBall p) r := by
  intro z hz
  refine ⟨(z.1-r,z.2), ?_, (1,0), ?_, ?_⟩
  · change z.1-r ≤ 0
    exact sub_nonpos.mpr hz
  · change dist (WithLp.toLp p ((1,0) : ℝ × ℝ)) 0 ≤ 1
    simp [dist_eq_norm]
  · ext <;> simp <;> ring

lemma quotient_lower (p : ℝ≥0∞) [Fact (1 ≤ p)] {r A : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (h : r * (1 + A ^ 2) ≤ 1/2) :
    A/2 ≤ quotient mu (lpBall p) r := by
  let s := Ioc (0:ℝ) r ×ˢ Icc (0:ℝ) A
  have hs : MeasurableSet s := measurableSet_Ioc.prod measurableSet_Icc
  have hd : Disjoint halfPlane s := Set.disjoint_left.mpr fun z hz hz' =>
    (not_lt_of_ge (show z.1 ≤ 0 from hz)) hz'.1.1
  have hsub : halfPlane ∪ s ⊆ enlarged (lpBall p) r := by
    apply subset_trans _ (all_left p r)
    rintro z (hz | hz)
    · exact (show z.1 ≤ 0 from hz).trans hr.le
    · exact hz.1.2
  have hmass := ENNReal.toReal_mono (finite_set _) (measure_mono hsub : mu (halfPlane ∪ s) ≤ mu (enlarged (lpBall p) r))
  rw [measure_union hd hs, ENNReal.toReal_add (finite_set _) (finite_set _)] at hmass
  have hl : (r-0)*A/2 ≤ (mu s).toReal := by
    apply rect_lower hr.le hA
    intro z hz
    apply den_lower (c := r) (A := A) ?_ hz.2 h
    simpa [abs_of_pos hz.1.1] using hz.1.2
  unfold quotient
  apply (le_div_iff₀ hr).mpr
  linarith

end OMA.P_mo_242039

open OMA.P_mo_242039

theorem OMA.solution : type_of% @OMA.S_mo_242039.main := by
  refine ⟨closed_half, (convex_Iic (0:ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ),
    den, den_cont, fun z => le_max_left _ _, finite_mu, pos_half, ?_⟩
  intro p hp
  letI : Fact (1 ≤ p) := ⟨hp⟩
  refine ⟨Metric.isClosed_closedBall.preimage (WithLp.prod_continuous_toLp p ℝ ℝ),
    (convex_closedBall (0 : WithLp p (ℝ × ℝ)) 1).linear_preimage
      (WithLp.linearEquiv p ℝ (ℝ × ℝ)).symm.toLinearMap, ?_⟩
  rintro ⟨L,hL⟩
  let A : ℝ := 2 * (|L| + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let d : ℝ := (1/2) / (1 + A ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), quotient mu (lpBall p) r < A/2 := by
    change Tendsto (quotient mu (lpBall p)) (𝓝[>] 0) (𝓝 L) at hL
    have hlt : L < A/2 := by
      dsimp [A]
      linarith [le_abs_self L]
    exact hL.eventually (Iio_mem_nhds hlt)
  have hlow : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), A/2 ≤ quotient mu (lpBall p) r := by
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr
    apply quotient_lower p hr.1 hA
    exact (le_div_iff₀ (by positivity : 0 < 1 + A ^ 2)).mp hr.2.le
  obtain ⟨r, hr, hr'⟩ := (hev.and hlow).exists
  exact (not_lt_of_ge hr') hr
