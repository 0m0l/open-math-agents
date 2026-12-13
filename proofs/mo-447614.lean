import OMAStatements.S_mo_447614
import Mathlib

namespace OMA.P_mo_447614

open Set Filter
open scoped Topology

noncomputable section

private def denominator (t : ℝ) (a w : ℂ) : ℂ :=
  2 * (1 - w) + (t : ℂ) * (1 + w) * (1 - a)

private def perturb (t : ℝ) (a w : ℂ) : ℂ :=
  (denominator t a w - 2 * (1 - w) * (1 - a)) / denominator t a w

private theorem re_cayley_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ ((1 + z) / (1 - z)).re := by
  have h : ((1 + z) / (1 - z)).re =
      (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    have hker := congrFun
      (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := z)) 1
    simpa [poissonKernel_def, herglotzRieszKernel_fun_def,
      Function.comp_apply] using hker.symm
  rw [h]
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [norm_nonneg z]

private theorem one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have he : z = 1 := (sub_eq_zero.mp h).symm
  simp [he] at hz

private theorem perturb_at_one {t : ℝ} (ht : 0 < t) {a : ℂ} (ha : ‖a‖ < 1) :
    denominator t a 1 ≠ 0 ∧ perturb t a 1 = 1 := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd : denominator t a 1 ≠ 0 := by
    simpa [denominator] using
      mul_ne_zero (mul_ne_zero ht' (show (1 : ℂ) + 1 ≠ 0 by norm_num)) (one_sub_ne ha)
  exact ⟨hd, by simp [perturb, hd]⟩

private theorem perturb_bounds {t : ℝ} (ht : 0 < t) {a w : ℂ}
    (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    denominator t a w ≠ 0 ∧ ‖perturb t a w‖ ≤ 1 := by
  by_cases he : w = 1
  · subst w
    rcases perturb_at_one ht ha with ⟨hd, hp⟩
    exact ⟨hd, by simp [hp]⟩
  have hwa : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have haa : 1 - a ≠ 0 := one_sub_ne ha
  let c := (1 + a) / (1 - a) + (t : ℂ) * ((1 + w) / (1 - w))
  have hc : 0 ≤ c.re := by
    change 0 ≤ (((1 + a) / (1 - a)) + (t : ℂ) * ((1 + w) / (1 - w))).re
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using
      add_nonneg (re_cayley_nonneg ha.le) (mul_nonneg ht.le (re_cayley_nonneg hw))
  have hc1 : c + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hd_eq : denominator t a w = (c + 1) * (1 - w) * (1 - a) := by
    dsimp [denominator, c]
    field_simp [hwa, haa]
    <;> ring
  have hd : denominator t a w ≠ 0 := by
    rw [hd_eq]
    exact mul_ne_zero (mul_ne_zero hc1 hwa) haa
  refine ⟨hd, ?_⟩
  have hp : perturb t a w = (c - 1) / (c + 1) := by
    rw [perturb, hd_eq]
    field_simp [hc1, hwa, haa]
    <;> ring
  rw [hp, norm_div, div_le_iff₀ (norm_pos_iff.mpr hc1), one_mul]
  have hsq : ‖c - 1‖ ^ 2 ≤ ‖c + 1‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.add_re, Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im,
      sub_zero, add_zero]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem perturb_zero (a : ℂ) {w : ℂ} (hw : w ≠ 1) : perturb 0 a w = a := by
  have hd : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  simp only [perturb, denominator, Complex.ofReal_zero, zero_mul, add_zero]
  field_simp [hd]
  <;> ring

private abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin (n + 2))

private def coord {n : ℕ} : Space n →L[ℂ] ℂ := PiLp.proj 2 _ 0

private def radial {n : ℕ} (f : Space n → ℂ) (t : ℝ) (z : Space n) : ℂ :=
  ((1 - t : ℝ) : ℂ) * f (((1 - t : ℝ) : ℂ) • z)

private def family {n : ℕ} (f : Space n → ℂ) (t : ℝ) (z : Space n) : ℂ :=
  perturb t (radial f t z) (coord z)

private theorem coord_bound {n : ℕ} (z : Space n) : ‖coord z‖ ≤ ‖z‖ :=
  PiLp.norm_apply_le z 0

private theorem radial_mem {n : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {z : Space n} (hz : z ∈ Metric.closedBall 0 1) :
    ((1 - t : ℝ) : ℂ) • z ∈ Metric.ball 0 1 := by
  have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have ht₁ : 0 ≤ 1 - t := by linarith [ht.2]
  simp only [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht₁]
  calc
    (1 - t) * ‖z‖ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hz' ht₁
    _ < 1 := by linarith [ht.1]

private theorem radial_bound {n : ℕ} {f : Space n → ℂ}
    (hf : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {z : Space n} (hz : z ∈ Metric.closedBall 0 1) :
    ‖radial f t z‖ < 1 := by
  have ht₁ : 0 ≤ 1 - t := by linarith [ht.2]
  rw [radial, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₁]
  calc
    (1 - t) * ‖f (((1 - t : ℝ) : ℂ) • z)‖ ≤ (1 - t) * 1 :=
      mul_le_mul_of_nonneg_left (hf _ (radial_mem ht hz)) ht₁
    _ < 1 := by linarith [ht.1]

private theorem family_analytic {n : ℕ} {f : Space n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hb : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {z : Space n} (hz : z ∈ Metric.closedBall 0 1) :
    AnalyticAt ℂ (family f t) z := by
  have hscale : AnalyticAt ℂ (fun x : Space n => ((1 - t : ℝ) : ℂ) • x) z :=
    (analyticAt_id (𝕜 := ℂ) (z := z)).fun_const_smul
  have ha : AnalyticAt ℂ (radial f t) z :=
    analyticAt_const.mul ((hf _ (radial_mem ht hz)).fun_comp hscale)
  have hw : AnalyticAt ℂ (fun x : Space n => coord x) z := coord.analyticAt z
  have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hd : denominator t (radial f t z) (coord z) ≠ 0 :=
    (perturb_bounds ht.1 (radial_bound hb ht hz) ((coord_bound z).trans hz')).1
  have hd' : AnalyticAt ℂ (fun x : Space n => denominator t (radial f t x) (coord x)) z := by
    unfold denominator
    exact (analyticAt_const.mul (analyticAt_const.sub hw)).add
      ((analyticAt_const.mul (analyticAt_const.add hw)).mul (analyticAt_const.sub ha))
  unfold family perturb
  exact (hd'.sub ((analyticAt_const.mul (analyticAt_const.sub hw)).mul
    (analyticAt_const.sub ha))).div hd' hd

private theorem family_continuous_at_zero {n : ℕ} {f : Space n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) {z : Space n} (hz : z ∈ Metric.ball 0 1) :
    ContinuousAt (fun p : ℝ × Space n => family f p.1 p.2) (0, z) := by
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hw_ne : 1 - coord z ≠ 0 := one_sub_ne ((coord_bound z).trans_lt hz')
  have hs : Continuous (fun p : ℝ × Space n => ((1 - p.1 : ℝ) : ℂ) • p.2) := by
    fun_prop
  have hval : ((1 - (0 : ℝ) : ℝ) : ℂ) • z = z := by simp
  have hc : ContinuousAt f z := (hf z hz).continuousAt
  have hfc : ContinuousAt (fun p : ℝ × Space n => f (((1 - p.1 : ℝ) : ℂ) • p.2))
      (0, z) := by
    exact hc.comp_of_eq hs.continuousAt hval
  have hcoef : Continuous (fun p : ℝ × Space n => ((1 - p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
  have ha : ContinuousAt (fun p : ℝ × Space n => radial f p.1 p.2) (0, z) := by
    exact hcoef.continuousAt.mul hfc
  have hw : ContinuousAt (fun p : ℝ × Space n => coord p.2) (0, z) :=
    (coord.continuous.comp continuous_snd).continuousAt
  have hd : ContinuousAt (fun p : ℝ × Space n => denominator p.1 (radial f p.1 p.2) (coord p.2))
      (0, z) := by
    unfold denominator
    fun_prop
  have hn : ContinuousAt (fun p : ℝ × Space n =>
      denominator p.1 (radial f p.1 p.2) (coord p.2) -
        2 * (1 - coord p.2) * (1 - radial f p.1 p.2)) (0, z) := by
    fun_prop
  unfold family perturb
  exact hn.div hd (by simpa [denominator] using hw_ne)

private theorem family_at_zero {n : ℕ} (f : Space n → ℂ) {z : Space n}
    (hz : z ∈ Metric.ball 0 1) : family f 0 z = f z := by
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hw_ne : coord z ≠ 1 := (sub_ne_zero.mp (one_sub_ne ((coord_bound z).trans_lt hz'))).symm
  simp [family, radial, perturb_zero _ hw_ne]

private theorem compact_near_zero {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {s : Set (ℝ × X)} (hs : ∀ z ∈ K, s ∈ 𝓝 ((0 : ℝ), z)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ K, (t, z) ∈ s := by
  have hprod : s ∈ (𝓝[>] (0 : ℝ)) ×ˢ 𝓝ˢ K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro z hz
    have h := hs z hz
    rw [nhds_prod_eq] at h
    exact prod_mono nhdsWithin_le_nhds le_rfl h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hprod
  obtain ⟨t, htU, ht⟩ := Filter.nonempty_of_mem (inter_mem hU (Ioo_mem_nhdsGT zero_lt_one))
  exact ⟨t, ht, fun z hz => hUV ⟨htU, subset_of_mem_nhdsSet hV hz⟩⟩

private theorem family_uniform {n : ℕ} {f : Space n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) {K : Set (Space n)}
    (hK : IsCompact K) (hKb : K ⊆ Metric.ball 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ K, ‖family f t z - f z‖ < ε := by
  let error : ℝ × Space n → ℝ := fun p => ‖family f p.1 p.2 - f p.2‖
  apply compact_near_zero hK (s := error ⁻¹' Iio ε)
  intro z hz
  have hf' : ContinuousAt (fun p : ℝ × Space n => f p.2) (0, z) :=
    (hf z (hKb hz)).continuousAt.comp' continuous_snd.continuousAt
  have hc : ContinuousAt error (0, z) :=
    ((family_continuous_at_zero hf (hKb hz)).sub hf').norm
  have hsmall : error (0, z) < ε := by
    simpa [error, family_at_zero f (hKb hz)] using hε
  exact hc (Iio_mem_nhds hsmall)

end

end OMA.P_mo_447614

open OMA.P_mo_447614 in
theorem OMA.solution : type_of% @OMA.S_mo_447614.main := by
  intro n f hf hb K hK hKb ε hε
  obtain ⟨t, ht, happ⟩ := family_uniform hf hK hKb hε
  have hloc : LocallyLipschitzOn (Metric.closedBall 0 1) (family f t) := by
    intro z hz
    have hc : ContDiffAt ℂ 1 (family f t) z := (family_analytic hf hb ht hz).contDiffAt
    obtain ⟨L, U, hU, hL⟩ := hc.exists_lipschitzOnWith
    exact ⟨L, U, nhdsWithin_le_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  refine ⟨family f t, L, fun z hz => family_analytic hf hb ht (Metric.ball_subset_closedBall hz),
    hL, ?_, ?_, happ⟩
  · intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (perturb_bounds ht.1 (radial_bound hb ht hz) ((coord_bound z).trans hz')).2
  · let u : Space n := PiLp.single 2 0 1
    have hu : u ∈ Metric.closedBall 0 1 := by
      simp [u, Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]
    have hcu : coord u = 1 := by simp [u, coord]
    change perturb t (radial f t u) (coord u) = 1
    rw [hcu]
    exact (perturb_at_one ht.1 (radial_bound hb ht hu)).2
