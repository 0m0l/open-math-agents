import OMAStatements.S_mo_350728
import Mathlib

/-!
The two functions are the sum and the difference of reflected integrable spikes.
For a center in either spike, the radius reaching its singular endpoint gives an
average twice the magnitude at the center. Once an interval can reach the other
spike, its average stays below that earlier value. The admissible radii therefore
agree even when the sign of one spike is reversed.
-/

open Set MeasureTheory

private noncomputable def profile : ℝ → ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun t => t ^ (-(2 / 3 : ℝ)))

private noncomputable def leftSpike (x : ℝ) : ℝ := profile (-4 - x)

private noncomputable def rightSpike (x : ℝ) : ℝ := leftSpike (-x)

private noncomputable def f (x : ℝ) : ℝ := leftSpike x + rightSpike x

private noncomputable def g (x : ℝ) : ℝ := leftSpike x - rightSpike x

private theorem profile_integrable : Integrable profile := by
  rw [profile,integrable_indicator_iff measurableSet_Ioc]
  exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := -(2 / 3 : ℝ)) (by norm_num)).1

private theorem left_integrable : Integrable leftSpike :=
  (volume.measurePreserving_sub_left (-4 : ℝ)).integrable_comp_of_integrable profile_integrable

private theorem right_integrable : Integrable rightSpike :=
  (Measure.measurePreserving_neg volume).integrable_comp_of_integrable left_integrable

private theorem left_value {x : ℝ} (hx : x ∈ Ico (-5 : ℝ) (-4)) :
    leftSpike x = (-4 - x) ^ (-(2 / 3 : ℝ)) := by
  unfold leftSpike profile
  rw [indicator_of_mem]
  exact ⟨by linarith [hx.2],by linarith [hx.1]⟩

private theorem left_zero {x : ℝ} (hx : x ∉ Ico (-5 : ℝ) (-4)) : leftSpike x = 0 := by
  unfold leftSpike profile
  apply indicator_of_notMem
  intro h
  apply hx
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

private theorem left_nonneg (x : ℝ) : 0 ≤ leftSpike x := by
  by_cases hx : x ∈ Ico (-5 : ℝ) (-4)
  · rw [left_value hx]
    exact Real.rpow_nonneg (by linarith [hx.2]) _
  · rw [left_zero hx]

private theorem left_ge_one {x : ℝ} (hx : x ∈ Ico (-5 : ℝ) (-4)) :
    1 ≤ leftSpike x := by
  rw [left_value hx]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (by linarith [hx.2]) (by linarith [hx.1]) (by norm_num)

private theorem left_le_left {x y : ℝ}
    (hx : x ∈ Ico (-5 : ℝ) (-4)) (hy : y ∈ Ico (-5 : ℝ) (-4)) (hxy : x ≤ y) :
    leftSpike x ≤ leftSpike y := by
  rw [left_value hx,left_value hy]
  exact Real.rpow_le_rpow_of_nonpos (by linarith [hy.2]) (by linarith) (by norm_num)

private theorem left_interval_mass {x : ℝ} (hx : x ∈ Ico (-5 : ℝ) (-4)) :
    (∫ t in Icc x (-4), leftSpike t) = 3 * (-4 - x) * leftSpike x := by
  have ha : 0 < -4 - x := by linarith [hx.2]
  have ha' : -4 - x ≤ 1 := by linarith [hx.1]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.2.le]
  change (∫ t in x..(-4), profile (-4-t)) = _
  rw [intervalIntegral.integral_comp_sub_left,sub_self,intervalIntegral.integral_of_le ha.le]
  calc
    (∫ t in Ioc 0 (-4-x), profile t) =
        ∫ t in Ioc 0 (-4-x), t ^ (-(2 / 3 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht.1,ht.2.trans ha'⟩) _
    _ = 3 * (-4 - x) * leftSpike x := by
      rw [← intervalIntegral.integral_of_le ha.le,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 / 3))),left_value hx]
      rw [Real.zero_rpow (by norm_num : -(2 / 3 : ℝ) + 1 ≠ 0),sub_zero]
      have hpow : (-4 - x) ^ (-(2 / 3 : ℝ) + 1) =
          (-4 - x) * (-4 - x) ^ (-(2 / 3 : ℝ)) := by
        rw [add_comm,Real.rpow_add ha,Real.rpow_one]
      rw [hpow]
      ring


private theorem right_zero {x : ℝ} (hx : x ≤ 4) : rightSpike x = 0 :=
  left_zero fun h => by linarith [h.2]

private theorem left_zero_at_right {x : ℝ} (hx : -4 ≤ x) : leftSpike x = 0 :=
  left_zero fun h => h.2.not_ge hx

private theorem integral_reflect {a b : ℝ} (hab : a ≤ b) (q : ℝ → ℝ) :
    (∫ t in Icc a b, q (-t)) = ∫ t in Icc (-b) (-a), q t := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_neg,intervalIntegral.integral_of_le (neg_le_neg hab),
    integral_Icc_eq_integral_Ioc]

private theorem left_mass : (∫ t, leftSpike t) = 3 := by
  have hpt : (-5 : ℝ) ∈ Ico (-5) (-4) := ⟨le_rfl,by norm_num⟩
  have h := left_interval_mass hpt
  have hI : (∫ t in Icc (-5 : ℝ) (-4), leftSpike t) = ∫ t, leftSpike t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => left_zero (fun h => ht ⟨h.1,h.2.le⟩))
  rw [hI,left_value hpt] at h
  norm_num at h
  exact h

private theorem right_mass : (∫ t, rightSpike t) = 3 := by
  have hA : (∫ t in Icc (4 : ℝ) 5, rightSpike t) = ∫ t, rightSpike t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
      left_zero (fun h => ht ⟨by linarith [h.2],by linarith [h.1]⟩))
  have hB : (∫ t in Icc (-5 : ℝ) (-4), leftSpike t) = ∫ t, leftSpike t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
      left_zero (fun h => ht ⟨h.1,h.2.le⟩))
  rw [← hA]
  change (∫ t in Icc (4 : ℝ) 5, leftSpike (-t)) = 3
  rw [integral_reflect (by norm_num),hB,left_mass]

private theorem f_integrable : Integrable f := left_integrable.add right_integrable

private theorem g_integrable : Integrable g := left_integrable.sub right_integrable

private theorem f_nonneg (x : ℝ) : 0 ≤ f x :=
  add_nonneg (left_nonneg x) (left_nonneg (-x))

private theorem f_mass : (∫ t, f t) = 6 := by
  change (∫ t, leftSpike t + rightSpike t) = 6
  rw [integral_add left_integrable right_integrable,left_mass,right_mass]
  norm_num

private theorem abs_g (x : ℝ) : |g x| = f x := by
  by_cases hx : x ≤ 4
  · simp [g,f,right_zero hx,abs_of_nonneg (left_nonneg x)]
  · have h := left_zero_at_right (show -4 ≤ x by linarith)
    simp [g,f,h,abs_of_nonneg (left_nonneg (-x)),rightSpike]

private noncomputable def rightAverage (q : ℝ → ℝ) (x r : ℝ) : ℝ :=
  (∫ t in Icc x (x+r), |q t - q x|) / r

private theorem rightAverage_congr {q q' : ℝ → ℝ} {x r : ℝ} (hr : 0 ≤ r)
    (h : EqOn q q' (Icc x (x+r))) :
    rightAverage q x r = rightAverage q' x r := by
  unfold rightAverage
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change |q t-q x| = |q' t-q' x|
  rw [h ht,h ⟨le_rfl,by linarith⟩]

private theorem average_anchor {x : ℝ} (hx : x ∈ Ico (-5 : ℝ) (-4)) :
    rightAverage leftSpike x (-4-x) = 2 * leftSpike x := by
  have ha : 0 < -4-x := by linarith [hx.2]
  have he : (∫ t in Icc x (-4), |leftSpike t-leftSpike x|) =
      ∫ t in Icc x (-4), (leftSpike t-leftSpike x) := by
    rw [integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have h : leftSpike x ≤ leftSpike t :=
      left_le_left hx ⟨hx.1.trans ht.1.le,ht.2⟩ ht.1.le
    exact abs_of_nonneg (sub_nonneg.mpr h)
  unfold rightAverage
  rw [show x + (-4-x) = -4 by ring,he,
    integral_sub left_integrable.integrableOn
      (integrableOn_const isCompact_Icc.measure_lt_top.ne),
    left_interval_mass hx,setIntegral_const,Real.volume_real_Icc_of_le hx.2.le,smul_eq_mul]
  field_simp
  ring

private theorem overlong_average {q : ℝ → ℝ} (hq : Integrable q)
    (habs : ∀ t, |q t| ≤ f t) {x r : ℝ} (hr : 0 < r) :
    rightAverage q x r ≤ |q x| + 6/r := by
  have hconst : IntegrableOn (fun _ : ℝ => |q x|) (Icc x (x+r)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hdiff : IntegrableOn (fun t => |q t-q x|) (Icc x (x+r)) :=
    (hq.integrableOn.sub (integrableOn_const isCompact_Icc.measure_lt_top.ne)).abs
  have hmono : (∫ t in Icc x (x+r), |q t-q x|) ≤
      ∫ t in Icc x (x+r), (f t+|q x|) := by
    apply setIntegral_mono_on hdiff (f_integrable.integrableOn.add hconst) measurableSet_Icc
    intro t _
    have ha : |q t-q x| ≤ |q t|+|q x| := by
      simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le (q t) 0 (q x))
    change |q t-q x| ≤ f t+|q x|
    linarith [habs t]
  rw [integral_add f_integrable.integrableOn hconst,setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith : x ≤ x+r),smul_eq_mul,
    add_sub_cancel_left] at hmono
  have hmass : (∫ t in Icc x (x+r), f t) ≤ 6 := by
    rw [← f_mass]
    exact setIntegral_le_integral f_integrable (Filter.Eventually.of_forall f_nonneg)
  apply (div_le_iff₀ hr).2
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  linarith


open OMA.S_mo_350728

private theorem admissible_congr {A B : ℝ → ℝ} (ε : ℝ)
    (h : ∀ r, 0 ≤ r → A r = B r) : admissibleRadius A ε = admissibleRadius B ε := by
  have hs : {d : ℝ | 0 ≤ d ∧ ∀ r ∈ Icc 0 d, A r ≤ ε} =
      {d : ℝ | 0 ≤ d ∧ ∀ r ∈ Icc 0 d, B r ≤ ε} := by
    ext d
    constructor
    · rintro ⟨hd,hh⟩
      exact ⟨hd,fun r hr => h r hr.1 ▸ hh r hr⟩
    · rintro ⟨hd,hh⟩
      exact ⟨hd,fun r hr => (h r hr.1).symm ▸ hh r hr⟩
  simp only [admissibleRadius,hs]

private theorem admissible_cutoff {A B : ℝ → ℝ} (ε a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c)
    (hsame : ∀ r ∈ Icc 0 c, A r = B r)
    (hboundA : ∀ r > c, A r ≤ B a) (hboundB : ∀ r > c, B r ≤ A a) :
    admissibleRadius A ε = admissibleRadius B ε := by
  have hs : {d : ℝ | 0 ≤ d ∧ ∀ r ∈ Icc 0 d, A r ≤ ε} =
      {d : ℝ | 0 ≤ d ∧ ∀ r ∈ Icc 0 d, B r ≤ ε} := by
    ext d
    constructor
    · rintro ⟨hd,h⟩
      refine ⟨hd,fun r hr => ?_⟩
      by_cases hrc : r ≤ c
      · exact hsame r ⟨hr.1,hrc⟩ ▸ h r hr
      · exact (hboundB r (lt_of_not_ge hrc)).trans (h a ⟨ha,hac.trans ((le_of_not_ge hrc).trans hr.2)⟩)
    · rintro ⟨hd,h⟩
      refine ⟨hd,fun r hr => ?_⟩
      by_cases hrc : r ≤ c
      · exact (hsame r ⟨hr.1,hrc⟩).symm ▸ h r hr
      · exact (hboundA r (lt_of_not_ge hrc)).trans (h a ⟨ha,hac.trans ((le_of_not_ge hrc).trans hr.2)⟩)
  simp only [admissibleRadius,hs]

private theorem both_left {x : ℝ} (hx : x ∈ Ico (-5 : ℝ) (-4)) (ε : ℝ) :
    leftModulus f x ε = leftModulus g x ε ∧ rightModulus f x ε = rightModulus g x ε := by
  have hsmallf {t : ℝ} (ht : t ≤ 4) : f t = leftSpike t := by
    simp [f,right_zero ht]
  have hsmallg {t : ℝ} (ht : t ≤ 4) : g t = leftSpike t := by
    simp [g,right_zero ht]
  have hxs : x ≤ 4 := by linarith [hx.2]
  constructor
  · unfold leftModulus
    apply admissible_congr
    intro r _
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change |f t-f x| = |g t-g x|
    rw [hsmallf (ht.2.trans hxs),hsmallg (ht.2.trans hxs),hsmallf hxs,hsmallg hxs]
  · change admissibleRadius (rightAverage f x) ε = admissibleRadius (rightAverage g x) ε
    have ha : 0 < -4-x := by linarith [hx.2]
    have hf : rightAverage f x (-4-x) = 2 * leftSpike x := by
      rw [← average_anchor hx]
      apply rightAverage_congr ha.le
      intro t ht
      exact hsmallf (by linarith [ht.2])
    have hg : rightAverage g x (-4-x) = 2 * leftSpike x := by
      rw [← average_anchor hx]
      apply rightAverage_congr ha.le
      intro t ht
      exact hsmallg (by linarith [ht.2])
    have hlong {r : ℝ} (hr : 4-x < r) : 0 < r ∧ 6/r ≤ leftSpike x := by
      have hrp : 0 < r := by linarith [hx.2]
      refine ⟨hrp,(div_le_iff₀ hrp).2 ?_⟩
      calc
        6 ≤ r := by linarith [hx.2]
        _ = 1*r := (one_mul r).symm
        _ ≤ leftSpike x*r := mul_le_mul_of_nonneg_right (left_ge_one hx) hrp.le
    apply admissible_cutoff ε (-4-x) (4-x) ha.le (by linarith)
    · intro r hr
      apply rightAverage_congr hr.1
      intro t ht
      have hts : t ≤ 4 := by linarith [ht.2,hr.2]
      exact (hsmallf hts).trans (hsmallg hts).symm
    · intro r hr
      obtain ⟨hrp,hsix⟩ := hlong hr
      have h := overlong_average (x := x) f_integrable (fun t => (abs_of_nonneg (f_nonneg t)).le) hrp
      rw [abs_of_nonneg (f_nonneg x),hsmallf hxs] at h
      rw [hg]
      linarith
    · intro r hr
      obtain ⟨hrp,hsix⟩ := hlong hr
      have h := overlong_average (x := x) g_integrable (fun t => (abs_g t).le) hrp
      rw [abs_g,hsmallf hxs] at h
      rw [hf]
      linarith

private theorem reflect_modulus (q : ℝ → ℝ)
    (h : ∀ t x, |q (-t)-q (-x)| = |q t-q x|) (x ε : ℝ) :
    leftModulus q (-x) ε = rightModulus q x ε := by
  unfold leftModulus rightModulus
  apply admissible_congr
  intro r hr
  congr 1
  have he := integral_reflect (show x ≤ x+r by linarith) (fun t => |q t-q (-x)|)
  rw [show -(x+r) = -x-r by ring] at he
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  exact h t x

private theorem reflect_f (x ε : ℝ) : leftModulus f (-x) ε = rightModulus f x ε := by
  apply reflect_modulus
  intro t u
  have hf (z : ℝ) : f (-z) = f z := by simp [f,rightSpike,add_comm]
  rw [hf,hf]

private theorem reflect_g (x ε : ℝ) : leftModulus g (-x) ε = rightModulus g x ε := by
  apply reflect_modulus
  intro t u
  have hg (z : ℝ) : g (-z) = -g z := by
    simp only [g,rightSpike,neg_neg]
    ring
  rw [hg,hg,show -g t - -g u = -(g t-g u) by ring,abs_neg]

private theorem equal_moduli (x ε : ℝ) :
    leftModulus f x ε = leftModulus g x ε ∧ rightModulus f x ε = rightModulus g x ε := by
  by_cases hx : x ∈ Ico (-5 : ℝ) (-4)
  · exact both_left hx ε
  by_cases hnx : -x ∈ Ico (-5 : ℝ) (-4)
  · obtain ⟨hl,hr⟩ := both_left hnx ε
    have hf := reflect_f (-x) ε
    have hg := reflect_g (-x) ε
    rw [neg_neg] at hf hg
    exact ⟨hf.trans (hr.trans hg.symm), (reflect_f x ε).symm.trans (hl.trans (reflect_g x ε))⟩
  · have hf : f x = 0 := by simp [f,rightSpike,left_zero hx,left_zero hnx]
    have hg : g x = 0 := by simp [g,rightSpike,left_zero hx,left_zero hnx]
    have habs : ∀ t, |f t-f x| = |g t-g x| := by
      intro t
      rw [hf,hg,sub_zero,sub_zero,abs_g,abs_of_nonneg (f_nonneg t)]
    exact ⟨by simp only [leftModulus,habs],by simp only [rightModulus,habs]⟩

private theorem exists_on_interval {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume, p x)
    {a b : ℝ} (hab : a < b) : ∃ x ∈ Ioo a b, p x := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) _ (ae_restrict_of_ae hp)
  rw [Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350728.main) := by
  intro h
  obtain ⟨c,hc⟩ := h f g f_integrable.locallyIntegrable g_integrable.locallyIntegrable
    (Filter.Eventually.of_forall (fun x ε _ => equal_moduli x ε))
  rcases hc with hplus | hminus
  · obtain ⟨x,hx,hxfg⟩ := exists_on_interval hplus (show (-1 : ℝ) < 1 by norm_num)
    have hxl : leftSpike x = 0 := left_zero_at_right (by linarith [hx.1])
    have hxr : rightSpike x = 0 := right_zero (by linarith [hx.2])
    have hc0 : c = 0 := by simpa [f,g,hxl,hxr] using hxfg.symm
    obtain ⟨y,hy,hyfg⟩ := exists_on_interval hplus (show (4 : ℝ) < 5 by norm_num)
    have hyl : leftSpike y = 0 := left_zero_at_right (by linarith [hy.1])
    have hyr : 1 ≤ rightSpike y := left_ge_one ⟨by linarith [hy.2],by linarith [hy.1]⟩
    simp only [f,g,hyl,zero_add,zero_sub,hc0,add_zero] at hyfg
    linarith
  · obtain ⟨x,hx,hxfg⟩ := exists_on_interval hminus (show (-1 : ℝ) < 1 by norm_num)
    have hxl : leftSpike x = 0 := left_zero_at_right (by linarith [hx.1])
    have hxr : rightSpike x = 0 := right_zero (by linarith [hx.2])
    have hc0 : c = 0 := by simpa [f,g,hxl,hxr] using hxfg.symm
    obtain ⟨y,hy,hyfg⟩ := exists_on_interval hminus (show (-5 : ℝ) < -4 by norm_num)
    have hyr : rightSpike y = 0 := right_zero (by linarith [hy.2])
    have hyl := left_ge_one ⟨hy.1.le,hy.2⟩
    simp only [f,g,hyr,add_zero,sub_zero,hc0] at hyfg
    linarith
