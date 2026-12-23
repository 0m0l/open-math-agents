import OMAStatements.S_mo_425917

/-!
# Additive convolution factors of beta laws
For p = α - 1, q = β - 1, work on [0,K] with K large and even.
Factor the Laplace transform into entire functions of widths 1 and K-1.
Cauchy integrals match the inner and outer formulas for the factors.
Recover their densities by Cesàro inversion. The short density is controlled
by odd Fourier modes. For the long density use reflection and prove positivity
on the left half. When p = 0 a signed measure comparison works. When p > 0
use three regimes on shifted vertical lines, bulk_positive, local_nonnegative
and edge_nonnegative. The assembly is in beta_decomposition at the end.

The equal-parameter uniform case uses the construction in the MathOverflow
discussion (Jukka Kohonen, question 425917). All other cases are proved below.
-/


-- AnalyticCore
section
open Filter Finset Set Topology
noncomputable section
namespace BetaSplit

def outerA (D L Y : ℂ) := Complex.exp D * (L + Y)

def outerB (K : ℕ) (z D L Y : ℂ) :=
  Complex.exp (-D) / z * ∑ j ∈ range K, (-Y)^j * L^(K - 1 - j)

theorem product_outer {K : ℕ} (hK : Even K) (z D L Y : ℂ) :
    outerA D L Y * outerB K z D L Y = (L^K - Y^K) / z := by
  have hs : (∑ j ∈ range K, (-Y)^j * L^(K-1-j)) * (L+Y) = L^K - Y^K := by
    have h := geom_sum₂_mul (-Y) L K
    rw [hK.neg_pow] at h
    linear_combination -h
  unfold outerA outerB
  rw [← hs]
  calc
    _ = (Complex.exp D * Complex.exp (-D)) *
        ((∑ j ∈ range K, (-Y)^j * L^(K - 1 - j)) * (L + Y)) / z := by ring
    _ = _ := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

def endpointRoot (K : ℕ) (z p U : ℂ) := z ^ (-p / K) * U ^ ((K : ℂ)⁻¹)

theorem endpointRoot_pow {K : ℕ} (hk : K ≠ 0) (z p U : ℂ) :
    (endpointRoot K z p U)^K = z^(-p) * U := by
  unfold endpointRoot
  rw [mul_pow, Complex.cpow_nat_inv_pow _ hk, ← Complex.cpow_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℂ) |>.mpr hk)]

theorem factor_two_terms {K : ℕ} (hK : Even K) (hk : K ≠ 0)
    (z D p q U V w : ℂ) :
    let L := endpointRoot K z p U
    let Y := w * Complex.exp (-z) * endpointRoot K (-z) q V
    outerA D L Y * outerB K z D L Y =
      (z^(-p) * U - w^K * Complex.exp ((K : ℂ) * (-z)) * ((-z)^(-q) * V)) / z := by
  dsimp only
  rw [product_outer hK, mul_pow, mul_pow, endpointRoot_pow hk, endpointRoot_pow hk,
    Complex.exp_nat_mul]

theorem glue {H G D₁ D₂ : ℂ} (hH : H ≠ 0) (hG : G ≠ 0)
    (hjump : D₁-D₂ = Complex.log (G/H)) :
    H * Complex.exp D₁ = G * Complex.exp D₂ := by
  have he : D₁ = Complex.log (G/H) + D₂ := sub_eq_iff_eq_add.mp hjump
  rw [he, Complex.exp_add, Complex.exp_log (div_ne_zero hG hH), ← mul_assoc,
    mul_div_cancel₀ _ hH]

def OddSeries (t s : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ∑ j ∈ range n, (-1 : ℝ)^j * ((j : ℝ) + t)⁻¹) atTop (𝓝 s)

theorem odd_antitone {t : ℝ} (ht : 0 < t) :
    Antitone (fun j : ℕ => ((j : ℝ) + t)⁻¹) := by
  intro i j hij
  dsimp only
  gcongr

theorem odd_exists {t : ℝ} (ht : 0 < t) : ∃ s, OddSeries t s := by
  apply Antitone.tendsto_alternating_series_of_tendsto_zero (odd_antitone ht)
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_atTop_add_const_right atTop t tendsto_natCast_atTop_atTop

theorem odd_lower {t s : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (h : OddSeries t s) :
    1 / 2 ≤ s := by
  have hl := Antitone.alternating_series_le_tendsto h (odd_antitone ht) 1
  norm_num [Finset.sum_range_succ] at hl
  have hb : 1 / (2 : ℝ) ≤ t⁻¹ + -((1 + t)⁻¹) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht' ht.le]
  linarith

theorem first_variation {p q t u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : OddSeries t u) (hv : OddSeries (1-t) v) :
    (p+q)/2 ≤ p*u + q*v := by
  have h₁ := odd_lower ht.1 ht.2.le hu
  have h₂ := odd_lower (sub_pos.mpr ht.2) (sub_le_self 1 ht.1.le) hv
  linarith [mul_le_mul_of_nonneg_left h₁ hp, mul_le_mul_of_nonneg_left h₂ hq]

theorem profile_pos (f b : ℝ → ℝ) (hf : StrictMonoOn f (Ioi 0))
    (hfpos : ∀ x, 0 < x → 0 < f x) (hs : ∀ x, x ≤ 0 → b x = 0)
    (he : ∀ x, 0 < x → b x + b (x-1) = f x) :
    ∀ x, 0 < x → 0 < b x := by
  have aux (n : ℕ) : ∀ x : ℝ, 0 < x → x ≤ n → 0 < b x ∧ b x ≤ f x := by
    induction n with
    | zero => intro x hx hh; norm_num at hh; linarith
    | succ n ih =>
      intro x hx hn
      rw [Nat.cast_succ] at hn
      obtain h | h := le_or_gt (x-1) 0
      · have ha := he x hx
        rw [hs _ h, add_zero] at ha
        exact ⟨ha.symm ▸ hfpos x hx, ha.le⟩
      · obtain ⟨hp, hu⟩ := ih (x-1) h (by linarith)
        have hd : f (x-1) < f x := hf h hx (by linarith)
        constructor <;> linarith [he x hx]
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact (aux n x hx hn.le).1

theorem power_profile_pos {p : ℝ} (hp : 0 < p) (b : ℝ → ℝ)
    (hs : ∀ x, x ≤ 0 → b x = 0)
    (he : ∀ x, 0 < x → b x + b (x-1) = x^p) : ∀ x, 0 < x → 0 < b x := by
  refine profile_pos (fun x => x^p) b ?_ (fun _ hx => Real.rpow_pos_of_pos hx p) hs he
  intro x hx y _ hxy
  exact Real.rpow_lt_rpow (le_of_lt hx) hxy hp

end BetaSplit
end
end

-- MeasureStep
section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace BetaSplit
noncomputable section

def Decomposes (α β : ℝ) : Prop :=
  ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
    (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
    ν₁.conv ν₂ = betaMeasure α β

def Lives (μ : Measure ℝ) (d : ℝ) : Prop := μ (Icc 0 d)ᶜ = 0

theorem charges_Ioo {α β a b : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hl : 0 ≤ a) (hu : b ≤ 1) (hi : a < b) :
    0 < betaMeasure α β (Ioo a b) := by
  unfold betaMeasure
  rw [withDensity_apply _ measurableSet_Ioo, lintegral_pos_iff_support
    (show Measurable (betaPDF α β) from
      (measurable_betaPDFReal α β).ennreal_ofReal)]
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioo a b ⊆ Function.support (betaPDF α β) from ?_))
  · rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hi)
  · intro x hx
    exact (ENNReal.ofReal_pos.mpr (betaPDFReal_pos
      (hl.trans_lt hx.1) (hx.2.trans_le hu) ha hb)).ne'

theorem not_shift {α β d : ℝ} (ha : 0 < α) (hb : 0 < β) (hd : d < 1)
    {μ : Measure ℝ} (hl : Lives μ d) (x : ℝ) :
    μ.map (fun t => t+x) ≠ betaMeasure α β := by
  intro he
  have test (a b : ℝ) (h₁ : 0 ≤ a) (h₂ : b ≤ 1) (h₃ : a < b)
      (h₄ : ∀ t ∈ Icc (0:ℝ) d, t+x ∉ Ioo a b) : False := by
    have h := charges_Ioo ha hb h₁ h₂ h₃
    rw [← he, Measure.map_apply (by fun_prop) measurableSet_Ioo] at h
    exact h.ne' (measure_mono_null (fun t ht htd => h₄ t htd ht) hl)
  by_cases hx : 0 < x
  · apply test 0 (min 1 x) le_rfl (min_le_left _ _) (lt_min one_pos hx)
    intro t ht h
    exact (not_lt_of_ge (le_add_of_nonneg_left ht.1)) (h.2.trans_le (min_le_right 1 x))
  · apply test (max 0 (d+x)) 1 (le_max_left _ _) le_rfl (max_lt one_pos (by linarith))
    intro t ht h
    have := h.1
    exact (not_lt_of_ge ((add_le_add_left ht.2 x).trans (le_max_right 0 (d+x)))) this

theorem two_short_laws {α β d e : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hd : d < 1) (he : e < 1) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hl : Lives μ d) (hr : Lives ν e) (hc : μ.conv ν = betaMeasure α β) :
    Decomposes α β := by
  refine ⟨μ, ν, inferInstance, inferInstance, ?_, ?_, hc⟩
  · rintro x rfl
    rw [Measure.conv_comm, Measure.conv_dirac] at hc
    exact not_shift ha hb he hr x hc
  · rintro x rfl
    rw [Measure.conv_dirac] at hc
    exact not_shift ha hb hd hl x hc

def normLaw (μ : Measure ℝ) : Measure ℝ := (μ univ)⁻¹ • μ

lemma prob_normLaw {μ : Measure ℝ} [IsFiniteMeasure μ] (hm : μ univ ≠ 0) :
    IsProbabilityMeasure (normLaw μ) := by
  constructor
  rw [normLaw, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm (measure_ne_top _ _)]

lemma lives_normLaw {μ : Measure ℝ} {d : ℝ} (h : Lives μ d) : Lives (normLaw μ) d := by
  unfold Lives normLaw
  rw [Measure.smul_apply, show μ (Icc 0 d)ᶜ = 0 from h, smul_zero]

lemma char_normLaw (μ : Measure ℝ) (x : ℝ) :
    charFun (normLaw μ) x = (μ.real univ : ℂ)⁻¹ * charFun μ x := by
  rw [normLaw, charFun_apply, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
    Complex.real_smul, Complex.ofReal_inv, charFun_apply]

theorem from_raw_transforms {α β d e : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hd : d < 1) (he : e < 1) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ univ ≠ 0) (hn : ν univ ≠ 0) (hl : Lives μ d) (hr : Lives ν e)
    (hf : ∀ t : ℝ, charFun μ t * charFun ν t =
      (μ.real univ : ℂ) * ν.real univ * charFun (betaMeasure α β) t) :
    Decomposes α β := by
  let := prob_normLaw hm
  let := prob_normLaw hn
  let := isProbabilityMeasureBeta ha hb
  apply two_short_laws ha hb hd he (normLaw μ) (normLaw ν)
    (lives_normLaw hl) (lives_normLaw hr)
  apply Measure.ext_of_charFun
  funext t
  have hm' : (μ.real univ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hm (measure_ne_top μ univ)).ne'
  have hn' : (ν.real univ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hn (measure_ne_top ν univ)).ne'
  rw [charFun_conv, char_normLaw, char_normLaw, mul_mul_mul_comm, hf]
  field_simp

end
end BetaSplit
end

-- Uniform
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace BetaSplit

lemma beta_uniform : betaMeasure 1 1 = volume.restrict (Ioc (0:ℝ) 1) := by
  have h : beta 1 1 = 1 := by
    rw [beta, Real.Gamma_add_one (s := 1) (by norm_num)]
    simp
  have hp : betaPDF 1 1 = (Ioo (0:ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) := by
    ext x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hx, betaPDF_of_pos_lt_one hx.1 hx.2]
      simp [h]
    · rw [indicator_of_notMem hx, betaPDF_eq, if_neg (show ¬ (0 < x ∧ x < 1) from hx), ENNReal.ofReal_zero]
  rw [betaMeasure, hp, withDensity_indicator measurableSet_Ioo, withDensity_one]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

lemma shift_interval (a b d : ℝ) :
    Measure.map (fun x => x+d) (volume.restrict (Ioc a b)) =
      volume.restrict (Ioc (a+d) (b+d)) := by
  have h := Measure.restrict_map (μ := (volume : Measure ℝ))
    (show Measurable (fun x : ℝ => x + d) by fun_prop)
    (measurableSet_Ioc (a := a+d) (b := b+d))
  simpa only [preimage_add_const_Ioc, add_sub_cancel_right, map_add_right_eq_self] using h.symm

theorem uniform_decomposes : Decomposes 1 1 := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (1/2))
  let ν := Measure.dirac (0:ℝ) + Measure.dirac (1/2)
  have hu : μ univ = ENNReal.ofReal (1/2) := by
    simp [μ, Real.volume_Ioc]
  have hv : ν univ = 2 := by simp [ν, one_add_one_eq_two]
  have hμ : Lives μ (1/2) := by
    unfold μ Lives
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    have h : (Icc (0:ℝ) (1/2))ᶜ ∩ Ioc (0:ℝ) (1/2) = ∅ :=
      eq_empty_of_forall_notMem (fun _ h => h.1 ⟨h.2.1.le, h.2.2⟩)
    rw [h, measure_empty]
  have hν : Lives ν (1/2) := by
    simp [Lives, ν, Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator, mem_Icc]
  have heq : μ.conv ν = betaMeasure 1 1 := by
    unfold ν
    rw [Measure.conv_add, Measure.conv_dirac_zero, Measure.conv_dirac, beta_uniform]
    unfold μ
    rw [shift_interval, zero_add, show (1:ℝ)/2+1/2=1 by norm_num,
        ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
  refine from_raw_transforms one_pos one_pos (by norm_num : (1:ℝ)/2<1)
    (by norm_num : (1:ℝ)/2<1) μ ν ?_ ?_ hμ hν ?_
  · rw [hu]; exact (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/2)).ne'
  · rw [hv]; norm_num
  · intro t
    rw [← charFun_conv, heq, measureReal_def, measureReal_def, hu, hv,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num

end BetaSplit
end
end

-- Positive
section
open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace BetaSplit

theorem short_of_estimates (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : 0 < p+q)
    (a : ℕ → ℝ → ℝ) (s : ℝ → ℝ)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, OddSeries t (s t))
    (edge : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Ioo (0:ℝ) 1, (0 < p → c ≤ (a n t + C) * Real.sqrt t) ∧
        (0 < q → c ≤ (a n t + C) * Real.sqrt (1-t)))
    (mid : ∀ d : ℝ, 0 < d → TendstoUniformlyOn a
      (fun t => p*s t + q*s (1-t)) atTop
      {t | t ∈ Ioo (0:ℝ) 1 ∧ (0 < p → d ≤ t) ∧ (0 < q → d ≤ 1-t)}) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioo (0:ℝ) 1, 0 < a n t := by
  obtain ⟨c,C,hc,hC,he⟩ := edge
  let d := (c/C)^2
  have hd : 0 < d := by unfold d; positivity
  have aux {w x : ℝ} (hx : 0 ≤ x) (hw : w ≤ 0)
      (hl : c ≤ (w+C)*Real.sqrt x) : d ≤ x := by
    have hh : c / C ≤ Real.sqrt x := by
      rw [div_le_iff₀ hC]
      nlinarith only [hl, mul_nonpos_of_nonpos_of_nonneg hw (Real.sqrt_nonneg x)]
    calc
      d ≤ (Real.sqrt x)^2 := by unfold d; gcongr
      _ = x := Real.sq_sqrt hx
  have hm := (Metric.tendstoUniformlyOn_iff.mp (mid d hd)) ((p+q)/2) (by positivity)
  filter_upwards [he,hm] with n hn hm'
  intro t ht
  by_contra! ht'
  have h1 : 1-t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  have hl := first_variation hp hq ht (hs _ ht) (hs _ h1)
  have h := hm' t ⟨ht, fun h => aux ht.1.le ht' ((hn t ht).1 h),
                               fun h => aux h1.1.le ht' ((hn t ht).2 h)⟩
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.2]

end BetaSplit
end
end

-- Atom
section
open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace BetaSplit

theorem atom_positive (σ : Measure ℝ) [IsFiniteMeasure σ] (f b : ℝ → ℝ) (W w : ℝ)
    (hsupp : ∀ᵐ y ∂σ, y ∈ Icc (0:ℝ) 1)
    (hW : 0 < W) (hs : σ.real univ < 1) (hw : σ.real univ * w < 1)
    (hf : ∀ x ∈ Ioc (0:ℝ) W, 0 < f x)
    (hratio : ∀ x ∈ Ioc (0:ℝ) W, ∀ y ∈ Icc (0:ℝ) 1, 0 < x-y → f (x-y) ≤ w*f x)
    (hw0 : 0 ≤ w) (hbdd : BddBelow (b '' Iic W))
    (hz : ∀ x, x ≤ 0 → b x = 0)
    (hint : ∀ x ∈ Ioc (0:ℝ) W, Integrable (fun y => b (x-y)) σ)
    (he : ∀ x ∈ Ioc (0:ℝ) W, b x + (∫ y, b (x-y) ∂σ) = f x) :
    ∀ x ∈ Ioc (0:ℝ) W, 0 < b x := by
  let s := σ.real univ
  let m := sInf (b '' Iic W)
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hm (x : ℝ) (hx : x ≤ W) : m ≤ b x := csInf_le hbdd ⟨x,hx,rfl⟩
  have hm0 : m ≤ 0 := (hm 0 hW.le).trans_eq (hz _ le_rfl)
  have upper (x : ℝ) (hx : x ∈ Ioc (0:ℝ) W) : b x ≤ f x - s*m := by
    have hl : s*m ≤ ∫ y, b (x-y) ∂σ := by
      have h := integral_mono_ae (integrable_const m) (hint x hx) (by
        filter_upwards [hsupp] with y hy
        exact hm (x-y) ((sub_le_self x hy.1).trans hx.2))
      simpa only [integral_const, smul_eq_mul] using h
    linarith only [he x hx, hl]
  have lower (x : ℝ) (hx : x ∈ Ioc (0:ℝ) W) : s^2*m < b x := by
    have hu : (∫ y, b (x-y) ∂σ) ≤ s*(w*f x-s*m) := by
      have hi := integral_mono_ae (hint x hx) (integrable_const (w*f x-s*m)) (by
        filter_upwards [hsupp] with y hy
        rcases le_or_gt (x-y) 0 with hy' | hy'
        · rw [hz _ hy']
          exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hs0 hm0).trans
            (mul_nonneg hw0 (hf x hx).le))
        · exact (upper (x-y) ⟨hy', (sub_le_self x hy.1).trans hx.2⟩).trans
            (sub_le_sub_right (hratio x hx y hy hy') _))
      simpa only [integral_const, smul_eq_mul] using hi
    have hf' := mul_pos (sub_pos.mpr (show s*w < 1 from hw)) (hf x hx)
    linarith only [he x hx, hu, hf']
  have hm' : s^2*m ≤ m := by
    refine le_csInf (Set.nonempty_Iic.image b) ?_
    rintro _ ⟨x,hx,rfl⟩
    rcases le_or_gt x 0 with hx' | hx'
    · rw [hz x hx']
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hm0
    exact (lower x ⟨hx',hx⟩).le
  have hmz : 0 ≤ m := by
    by_contra! hneg
    have hs' : s < 1 := hs
    have hs2 : s^2 < 1 := by nlinarith
    linarith only [hm', mul_neg_of_pos_of_neg (sub_pos.mpr hs2) hneg]
  exact fun x hx => (mul_nonneg (sq_nonneg s) hmz).trans_lt (lower x hx)

theorem ratio_bound {q K x y : ℝ} (hq : 0 ≤ q) (hk : 0 < K)
    (hx : x ≤ K/2) (hy : y ∈ Icc (0:ℝ) 1) :
    (1-(x-y)/K)^q ≤ Real.exp (2*q/K) * (1-x/K)^q := by
  have hd : 0 < K-x := by linarith
  have hl : 0 < 1-x/K := by rw [sub_pos, div_lt_iff₀ hk]; linarith
  have hpos : 0 < 1+y/(K-x) := by have := hy.1; positivity
  have he : 1-(x-y)/K=(1+y/(K-x))*(1-x/K) := by field_simp; ring
  rw [he, Real.mul_rpow hpos.le hl.le]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hl.le _)
  rw [Real.rpow_def_of_pos hpos]
  apply Real.exp_le_exp.mpr
  have hr : y/(K-x) ≤ 2/K := by
    rw [div_le_div_iff₀ hd hk]
    nlinarith only [mul_le_mul_of_nonneg_right hy.2 hk.le,hx]
  have hh := Real.log_le_sub_one_of_pos hpos
  have hr' : Real.log (1+y/(K-x)) ≤ 2/K := by linarith
  calc
    _ ≤ (2/K)*q := mul_le_mul_of_nonneg_right hr' hq
    _ = _ := by ring

end BetaSplit
end
end

-- Density
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace BetaSplit

def acMeasure (d : ℝ) (a : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 d)).withDensity (fun t => ENNReal.ofReal (a t))

def fullMeasure (d l r : ℝ) (a : ℝ → ℝ) : Measure ℝ :=
  acMeasure d a + (ENNReal.ofReal l) • Measure.dirac 0 + (ENNReal.ofReal r) • Measure.dirac d

def wave (u t : ℝ) := Complex.exp (↑(u*t) * Complex.I)

def rawFourier (d l r : ℝ) (a : ℝ → ℝ) (u : ℝ) : ℂ :=
  (∫ t in Ioo 0 d, (a t : ℂ) * wave u t) + l + (r : ℂ) * wave u d

lemma wave_int (u : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (wave u) μ := by
  apply Integrable.of_bound (C := 1)
  · unfold wave
    fun_prop
  · exact Eventually.of_forall (fun t => (Complex.norm_exp_ofReal_mul_I (u*t)).le)

lemma ac_finite {a : ℝ → ℝ} {d : ℝ}
    (hi : IntegrableOn a (Ioo 0 d)) (hp : ∀ t ∈ Ioo 0 d, 0 ≤ a t) :
    IsFiniteMeasure (acMeasure d a) := by
  apply isFiniteMeasure_withDensity
  rw [lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable]
  · exact hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hp _ hx

local instance dirac_ofReal_finite (r d : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac d) := by
  constructor
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

lemma full_finite {a : ℝ → ℝ} {d : ℝ} (l r : ℝ)
    (hi : IntegrableOn a (Ioo 0 d)) (hp : ∀ t ∈ Ioo 0 d, 0 ≤ a t) :
    IsFiniteMeasure (fullMeasure d l r a) := by
  let := ac_finite hi hp
  unfold fullMeasure
  infer_instance

lemma full_char {a : ℝ → ℝ} {d l r : ℝ}
    (hm : Measurable a) (hi : IntegrableOn a (Ioo 0 d)) (hp : ∀ t ∈ Ioo 0 d, 0 ≤ a t)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (u : ℝ) :
    charFun (fullMeasure d l r a) u = rawFourier d l r a u := by
  let := ac_finite hi hp
  have ha : (∫ t, wave u t ∂acMeasure d a) = ∫ t in Ioo 0 d, (a t : ℂ) * wave u t := by
    unfold acMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall (fun t => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [ENNReal.toReal_ofReal (hp t ht), Complex.real_smul]
  rw [charFun_apply_real]
  simp only [← Complex.ofReal_mul]
  change (∫ t, wave u t ∂fullMeasure d l r a) = _
  unfold fullMeasure rawFourier
  rw [integral_add_measure (wave_int u _) (wave_int u _),
      integral_add_measure (wave_int u _) (wave_int u _), ha,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hl, ENNReal.toReal_ofReal hr, Complex.real_smul, Complex.real_smul]
  simp [wave]

lemma full_lives (a : ℝ → ℝ) {d : ℝ} (hd : 0 ≤ d) (l r : ℝ) :
    Lives (fullMeasure d l r a) d := by
  have hzero : acMeasure d a (Icc 0 d)ᶜ = 0 := by
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    rw [show (Icc (0:ℝ) d)ᶜ ∩ Ioo 0 d = ∅ from
      eq_empty_of_forall_notMem (fun _ h => h.1 ⟨h.2.1.le,h.2.2.le⟩), measure_empty]
  simp [Lives, fullMeasure, Measure.add_apply, hzero,
       Measure.dirac_apply' _ measurableSet_Icc.compl, indicator, mem_Icc, hd]

lemma scale_lives {μ : Measure ℝ} {d r : ℝ} (hr : 0 ≤ r) (hs : Lives μ d) :
    Lives (μ.map (fun t => r*t)) (r*d) := by
  unfold Lives
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  refine measure_mono_null ?_ hs
  exact fun _ h ht => h ⟨mul_nonneg hr ht.1, mul_le_mul_of_nonneg_left ht.2 hr⟩

theorem density_criterion {α β K l r M : ℝ} {a b : ℝ → ℝ}
    (ha : 0 < α) (hb : 0 < β) (hK : 1 < K) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ham : Measurable a) (hbm : Measurable b)
    (hai : IntegrableOn a (Ioo 0 1)) (hbi : IntegrableOn b (Ioo 0 (K-1)))
    (hap : ∀ t ∈ Ioo 0 1, 0 ≤ a t) (hbp : ∀ t ∈ Ioo 0 (K-1), 0 ≤ b t)
    (hM : 0 < M)
    (h : ∀ u : ℝ, rawFourier 1 l r a (K⁻¹*u) * rawFourier (K-1) 0 0 b (K⁻¹*u) =
      (M : ℂ) * charFun (betaMeasure α β) u) :
    Decomposes α β := by
  let := isProbabilityMeasureBeta ha hb
  let := full_finite l r hai hap
  let := full_finite 0 0 hbi hbp
  let μ := (fullMeasure 1 l r a).map (fun x => K⁻¹*x)
  let ν := (fullMeasure (K-1) 0 0 b).map (fun x => K⁻¹*x)
  have hk : 0 < K := by linarith
  have he (u : ℝ) : charFun μ u * charFun ν u = (M : ℂ) * charFun (betaMeasure α β) u := by
    unfold μ ν
    rw [charFun_map_mul, charFun_map_mul, full_char ham hai hap hl hr,
        full_char hbm hbi hbp le_rfl le_rfl]
    exact h u
  have hm := he 0
  rw [charFun_zero, charFun_zero, charFun_zero, probReal_univ (μ := betaMeasure α β), Complex.ofReal_one, mul_one] at hm
  have hm' : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hμ : μ univ ≠ 0 := by
    intro hzero
    simp [measureReal_def,hzero] at hm
    exact hm' hm.symm
  have hν : ν univ ≠ 0 := by
    intro hzero
    simp [measureReal_def,hzero] at hm
    exact hm' hm.symm
  have hd : K⁻¹*1 < 1 := by rw [inv_mul_lt_iff₀ hk]; simpa using hK
  have hd' : K⁻¹*(K-1) < 1 := by rw [inv_mul_lt_iff₀ hk]; linarith
  refine from_raw_transforms ha hb hd hd' μ ν hμ hν
    (scale_lives (inv_nonneg.mpr hk.le) (full_lives a zero_le_one l r))
    (scale_lives (inv_nonneg.mpr hk.le) (full_lives b (sub_nonneg.mpr hK.le) 0 0)) ?_
  intro u
  rw [hm]
  exact he u

end BetaSplit
end
end

-- Target
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace BetaSplit
noncomputable section

def betaWeight (p q K x : ℝ) :=
  x^p * (1-x/K)^q / Real.Gamma (1+p)

def weightMass (p q K : ℝ) :=
  K * (K^p * beta (1+p) (1+q) / Real.Gamma (1+p))

theorem beta_char_local {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (u : ℝ) :
    charFun (betaMeasure α β) u =
      ∫ x in Ioo (0:ℝ) 1, (betaPDFReal α β x : ℂ) * wave u x := by
  have hnonneg (x : ℝ) : 0 ≤ betaPDFReal α β x := by
    by_cases h : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos h.1 h.2 ha hb).le
    · simp [betaPDFReal, h]
  rw [charFun_apply_real, betaMeasure]
  simp only [← Complex.ofReal_mul]
  change (∫ t, wave u t ∂volume.withDensity (fun x => ENNReal.ofReal (betaPDFReal α β x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_betaPDFReal α β).ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
      ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro x
  dsimp only
  rw [ENNReal.toReal_ofReal (hnonneg x), Complex.real_smul]
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    simp [betaPDFReal, show ¬ (0 < x ∧ x < 1) from hx]

theorem scale_beta_transform {p q K : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 < K)
    (u : ℝ) :
    rawFourier K 0 0 (betaWeight p q K) (K⁻¹*u) =
      (weightMass p q K : ℂ) * charFun (betaMeasure (1+p) (1+q)) u := by
  have hp' : 0 < 1+p := by linarith
  have hq' : 0 < 1+q := by linarith
  let g := fun x : ℝ => (betaWeight p q K x : ℂ) * wave (K⁻¹*u) x
  have he := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) g K
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hk.le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, Complex.real_smul] at he
  unfold rawFourier
  rw [Complex.ofReal_zero, add_zero, zero_mul, add_zero]
  change (∫ x in Ioo 0 K, g x) = _
  rw [← he, beta_char_local hp' hq', ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have ht : K⁻¹*u*(K*x) = u*x := by field_simp
  have hβ := (beta_pos hp' hq').ne'
  have hg := (Real.Gamma_pos_of_pos hp').ne'
  dsimp only [g, betaWeight, weightMass, wave]
  rw [ht, betaPDFReal, if_pos (show 0 < x ∧ x < 1 from hx),
      Real.mul_rpow hk.le hx.1.le, mul_div_cancel_left₀ _ hk.ne',
      show 1+p-1=p by ring, show 1+q-1=q by ring]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

theorem scaled_criterion {p q K l r : ℝ} {a b : ℝ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hK : 1 < K) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ham : Measurable a) (hbm : Measurable b)
    (hai : IntegrableOn a (Ioo 0 1)) (hbi : IntegrableOn b (Ioo 0 (K-1)))
    (hap : ∀ t ∈ Ioo 0 1, 0 ≤ a t) (hbp : ∀ t ∈ Ioo 0 (K-1), 0 ≤ b t)
    (h : ∀ v : ℝ, rawFourier 1 l r a v * rawFourier (K-1) 0 0 b v =
      rawFourier K 0 0 (betaWeight p q K) v) :
    Decomposes (1+p) (1+q) := by
  have hk : 0 < K := by linarith
  have hp' : 0 < 1+p := by linarith
  have hq' : 0 < 1+q := by linarith
  have hM : 0 < weightMass p q K := mul_pos hk (div_pos
    (mul_pos (Real.rpow_pos_of_pos hk p) (beta_pos hp' hq')) (Real.Gamma_pos_of_pos hp'))
  apply density_criterion hp' hq' hK hl hr ham hbm hai hbi hap hbp hM
  intro u
  rw [h, scale_beta_transform hp hq hk]

end
end BetaSplit
end

-- Continuation
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace BetaSplit

theorem char_analytic {μ : Measure ℝ} [IsFiniteMeasure μ] {d : ℝ}
    (hs : Lives μ d) : AnalyticOnNhd ℝ (charFun μ) univ := by
  have h : integrableExpSet id μ = univ := by
    apply eq_univ_of_forall
    intro r
    change Integrable (fun x : ℝ => Real.exp (r*x)) μ
    apply Integrable.of_bound (C := Real.exp (|r| * d)) (by fun_prop)
    have hs' : ∀ᵐ x ∂μ, x ∈ Icc 0 d := ae_iff.mpr hs
    filter_upwards [hs'] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_monotone (mul_le_mul (le_abs_self r) hx.2 hx.1 (abs_nonneg r))
  intro t _
  have he : AnalyticAt ℂ (complexMGF id μ) (↑t*Complex.I) :=
    analyticAt_complexMGF (by simp [h])
  have hf : AnalyticAt ℝ (fun t : ℝ => (t:ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
  have g := (he.restrictScalars (𝕜 := ℝ)).comp (f := fun t : ℝ => (t:ℂ) * Complex.I) hf
  simpa only [Function.comp_def,complexMGF_id_mul_I] using g

theorem raw_analytic {a : ℝ → ℝ} {d l r : ℝ} (hd : 0 ≤ d)
    (hm : Measurable a) (hi : IntegrableOn a (Ioo 0 d)) (hp : ∀ t ∈ Ioo 0 d, 0 ≤ a t)
    (hl : 0 ≤ l) (hr : 0 ≤ r) :
    AnalyticOnNhd ℝ (rawFourier d l r a) univ := by
  let := full_finite l r hi hp
  rw [← funext (full_char hm hi hp hl hr)]
  exact char_analytic (full_lives a hd l r)

lemma beta_lives (α β : ℝ) : Lives (betaMeasure α β) 1 := by
  rw [Lives, betaMeasure, withDensity_apply _ measurableSet_Icc.compl]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro t ht
  have hh : ¬(0 < t ∧ t < 1) := fun h => ht ⟨h.1.le,h.2.le⟩
  simp [betaPDF_eq, hh]

theorem weight_analytic {p q K : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 < K) :
    AnalyticOnNhd ℝ (rawFourier K 0 0 (betaWeight p q K)) univ := by
  let := isProbabilityMeasureBeta (by linarith : 0 < 1+p) (by linarith : 0 < 1+q)
  have he : rawFourier K 0 0 (betaWeight p q K) =
      fun u : ℝ => (weightMass p q K : ℂ) * charFun (betaMeasure (1+p) (1+q)) (K*u) := by
    funext u
    simpa only [inv_mul_cancel_left₀ hk.ne'] using scale_beta_transform hp hq hk (K*u)
  rw [he]
  intro x _
  have ht : AnalyticAt ℝ (fun u : ℝ => K*u) x := analyticAt_const.mul analyticAt_id
  have hg := char_analytic (beta_lives (1+p) (1+q)) (K*x) (mem_univ _)
  exact analyticAt_const.mul (hg.comp ht)

def OnExterior (p q : ℝ) (N : ℕ) (l r : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, 1 < v → ∃ D L Y : ℂ,
    rawFourier 1 l r a v = outerA D L Y ∧
    rawFourier (N-1 : ℝ) 0 0 b v = outerB N (-(v:ℂ)*Complex.I) D L Y ∧
    rawFourier N 0 0 (betaWeight p q N) v =
      (L^N - Y^N) / (-(v:ℂ)*Complex.I)

theorem exterior_criterion {p q l r : ℝ} {N : ℕ} {a b : ℝ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hK : 1 < (N : ℝ)) (hev : Even N)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ham : Measurable a) (hbm : Measurable b)
    (hai : IntegrableOn a (Ioo 0 1)) (hbi : IntegrableOn b (Ioo 0 (N-1 : ℝ)))
    (hap : ∀ t ∈ Ioo 0 1, 0 ≤ a t) (hbp : ∀ t ∈ Ioo 0 (N-1 : ℝ), 0 ≤ b t)
    (he : OnExterior p q N l r a b) :
    Decomposes (1+p) (1+q) := by
  apply scaled_criterion hp hq hK hl hr ham hbm hai hbi hap hbp
  have hg := (raw_analytic zero_le_one ham hai hap hl hr).mul
    (raw_analytic (sub_nonneg.mpr hK.le) hbm hbi hbp le_rfl le_rfl)
  have hf := weight_analytic hp hq (show 0 < (N:ℝ) by linarith)
  have hall := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hg hf
    isPreconnected_univ (mem_univ (2:ℝ)) (by
      filter_upwards [Ioi_mem_nhds (show (1:ℝ) < 2 by norm_num)] with v hv
      obtain ⟨D,L,Y,hA,hB,hF⟩ := he v hv
      rw [hA,hB,hF,product_outer hev])
  exact fun v => hall (mem_univ v)

end BetaSplit
end
end

-- Contour
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def integrand (p q K v : ℝ) (z : ℂ) : ℂ :=
    z^(p:ℂ) * (1-z/K)^(q:ℂ) / (Real.Gamma (1+p) : ℂ) *
       Complex.exp ((v:ℂ)*z*I)

lemma pow_cont {z : ℂ} {p : ℝ} (hz : 0 ≤ z.re) (hp : 0 ≤ p) :
    ContinuousAt (fun z : ℂ => z^(p:ℂ)) z := by
  rcases hp.eq_or_lt with h | h
  · simp only [← h, ofReal_zero, cpow_zero]; exact continuousAt_const
  exact continuousAt_cpow_const_of_re_pos (Or.inl hz) (by simpa using h)

lemma integrand_cont {p q K v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 < K)
    {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) K) : ContinuousAt (integrand p q K v) z := by
  have hc : ContinuousAt (fun w : ℂ => 1-w/K) z := by fun_prop
  have hr : 0 ≤ (1-z/(K:ℂ)).re := by
    rw [sub_re,one_re,div_ofReal_re, sub_nonneg, div_le_iff₀ hk, one_mul]
    exact hz.2
  have hd : ContinuousAt (fun w : ℂ => (1-w/K)^(q:ℂ)) z :=
    (pow_cont hr hq).comp (f := fun w : ℂ => 1-w/K) hc
  exact (((pow_cont hz.1 hp).mul hd).div_const _).mul
    (show ContinuousAt (fun w : ℂ => Complex.exp ((v:ℂ)*w*I)) z by fun_prop)

lemma integrand_diff {p q K v : ℝ} (hk : 0 < K) {z : ℂ}
    (hz : z.re ∈ Ioo (0:ℝ) K) : DifferentiableAt ℂ (integrand p q K v) z := by
  have hs : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz.1)
  have ht : 1-z/(K:ℂ) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [sub_re,one_re,div_ofReal_re, sub_pos, div_lt_iff₀ hk, one_mul]
    exact hz.2
  have hc : DifferentiableAt ℂ (fun w : ℂ => 1-w/K) z := by fun_prop
  have hf : DifferentiableAt ℂ (fun w : ℂ => w^(p:ℂ)) z :=
    (show DifferentiableAt ℂ (fun w : ℂ => w) z from differentiableAt_id).cpow_const hs
  exact ((hf.mul (hc.cpow_const (c := (q:ℂ)) ht)).div_const _).mul
    (show DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((v:ℂ)*w*I)) z by fun_prop)

lemma bottom_eq {p q K v : ℝ} (hk : 0 < K) :
    (∫ x : ℝ in (0:ℝ)..K, integrand p q K v x) =
    rawFourier K 0 0 (betaWeight p q K) v := by
  rw [intervalIntegral.integral_of_le hk.le, integral_Ioc_eq_integral_Ioo, rawFourier,
    ofReal_zero, add_zero, zero_mul, add_zero]
  refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  have hx' : 0 ≤ 1-x/K := by rw [sub_nonneg,div_le_iff₀ hk,one_mul]; exact hx.2.le
  simp only [integrand,betaWeight,wave,ofReal_div,ofReal_mul,ofReal_cpow hx.1.le p,
    ofReal_cpow hx' q,ofReal_sub,ofReal_one]

def horiz (p q K v h : ℝ) :=
  ∫ x : ℝ in (0:ℝ)..K, integrand p q K v (x + h*I)

def vertical (p q K v x h : ℝ) :=
  ∫ y : ℝ in (0:ℝ)..h, integrand p q K v (x+y*I)

theorem rectangle {p q K v h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 < K) (hh : 0 ≤ h) :
    rawFourier K 0 0 (betaWeight p q K) v - horiz p q K v h +
      I * vertical p q K v K h - I * vertical p q K v 0 h = 0 := by
  have hr := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (integrand p q K v) 0 ((K:ℂ) + h*I)
  simp only [zero_re,zero_im,add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,neg_zero,
    add_zero,zero_add,uIcc_of_le hk.le,uIcc_of_le hh,min_eq_left hk.le,min_eq_left hh,
    max_eq_right hk.le,max_eq_right hh,ofReal_zero,zero_mul,smul_eq_mul] at hr
  have hr' := hr (fun _ hz => (integrand_cont hp hq hk hz.1).continuousWithinAt)
                 (fun _ hz => (integrand_diff hk hz.1).differentiableWithinAt)
  rw [bottom_eq hk] at hr'
  unfold horiz vertical
  simp only [ofReal_zero,zero_add]
  exact hr'

def rayBound (p q : ℝ) :=
   (2:ℝ)^p * (2:ℝ)^q / Real.Gamma (1+p)

theorem integrand_bound {p q K v x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 1 ≤ K)
    (hx : x ∈ Icc 0 K) (hy : K ≤ y) :
    ‖integrand p q K v (x + y*I)‖ ≤
      rayBound p q * (y^(p+q) * Real.exp (-v*y)) := by
  have hk0 : 0 < K := by linarith
  have hy0 : 0 < y := by linarith
  have hg : 0 < Real.Gamma (1+p) := Real.Gamma_pos_of_pos (by linarith)
  have h₁ : ‖(x:ℂ) + y*I‖ ≤ 2*y := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx.1,
      Real.norm_of_nonneg hy0.le]
    linarith [hx.2]
  have h₂ : ‖1-((x:ℂ) + y*I)/K‖ ≤ 2*y := by
    rw [show 1-((x:ℂ)+y*I)/K = (↑(K-x) - y*I)/(K:ℂ) by
      rw [ofReal_sub]; field_simp [ofReal_ne_zero.mpr hk0.ne']; ring, norm_div,Complex.norm_real,Real.norm_of_nonneg hk0.le]
    apply (div_le_iff₀ hk0).2
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_I,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hx.2),
      Real.norm_of_nonneg hy0.le]
    nlinarith only [hx.1,hy,mul_le_mul_of_nonneg_left hk hy0.le]
  have he : ((v:ℂ) * (x+y*I)*I).re = -v*y := by
    simp [mul_im]
  unfold integrand rayBound
  rw [norm_mul,norm_div,norm_mul,norm_cpow_real,norm_cpow_real,Complex.norm_real,
    Real.norm_of_nonneg hg.le,Complex.norm_exp,he]
  calc
    _ ≤ ((2*y)^p * (2*y)^q / Real.Gamma (1+p)) * Real.exp (-v*y) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy0.le,
          Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy0.le, Real.rpow_add hy0]
      ring

end BetaSplit
end
end

-- Rays
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def ray (p q K v x : ℝ) :=
  ∫ y : ℝ in Ioi (0:ℝ), integrand p q K v (x+y*I)

lemma horizontal_vanishes {p q K v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 1 ≤ K) (hv : 0 < v) :
    Tendsto (horiz p q K v) atTop (𝓝 0) := by
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+q) v hv).const_mul
    (rayBound p q)).mul_const |K - 0|
  rw [mul_zero, zero_mul] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop K] with y hy
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le (show 0 ≤ K by linarith)] at hx
  exact integrand_bound hp hq hk ⟨hx.1.le,hx.2⟩ hy

theorem ray_integrable {p q K v x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 1 ≤ K)
    (hx : x ∈ Icc 0 K) (hv : 0 < v) :
    IntegrableOn (fun y : ℝ => integrand p q K v (x+y*I)) (Ioi 0) := by
  have hk0 : 0 < K := by linarith
  have hc : Continuous (fun y : ℝ => integrand p q K v (x+y*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have h : ((x:ℂ)+y*I).re ∈ Icc (0:ℝ) K := by simpa using hx
    exact (integrand_cont (v := v) hp hq hk0 h).comp
      (f := fun t : ℝ => (x:ℂ)+t*I) (by fun_prop)
  have hi : IntegrableOn (fun y : ℝ => y^(p+q)*Real.exp (-v*y)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < p+q by linarith) zero_lt_one hv
  rw [← Ioc_union_Ioi_eq_Ioi hk0.le]
  refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union ?_
  have hit := hi.mono_set (show Ioi K ⊆ Ioi (0:ℝ) from fun _ hy => hk0.trans hy)
  refine (Integrable.const_mul hit (rayBound p q)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact integrand_bound hp hq hk hx (le_of_lt hy)

lemma vertical_tendsto {p q K v x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 1 ≤ K) (hx : x ∈ Icc 0 K) (hv : 0 < v) :
    Tendsto (vertical p q K v x) atTop (𝓝 (ray p q K v x)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (ray_integrable hp hq hk hx hv) tendsto_id

theorem ray_identity {p q K v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 1 ≤ K) (hv : 0 < v) :
    rawFourier K 0 0 (betaWeight p q K) v =
      I * (ray p q K v 0 - ray p q K v K) := by
  have hk0 : 0 < K := by linarith
  have hL := vertical_tendsto hp hq hk (left_mem_Icc.mpr hk0.le) hv
  have hR := vertical_tendsto hp hq hk (right_mem_Icc.mpr hk0.le) hv
  have ht := (((horizontal_vanishes hp hq hk hv).add (hL.const_mul I)).sub (hR.const_mul I))
  rw [zero_add, ← mul_sub] at ht
  have he : (fun _ : ℝ => rawFourier K 0 0 (betaWeight p q K) v) =ᶠ[atTop]
      fun t => horiz p q K v t + I*vertical p q K v 0 t - I*vertical p q K v K t := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
    exact sub_eq_zero.mp (by
      have h := rectangle (v := v) hp hq hk0 ht'
      linear_combination h)
  exact tendsto_nhds_unique tendsto_const_nhds (ht.congr' he.symm)

def RayFactors (p q : ℝ) (N : ℕ) (l r : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, 1 < v → ∃ D L Y : ℂ,
    L^N = (v:ℂ) * ray p q N v 0 ∧ Y^N = (v:ℂ) * ray p q N v N ∧
    rawFourier 1 l r a v = outerA D L Y ∧
    rawFourier (N-1 : ℝ) 0 0 b v = outerB N (-(v:ℂ)*I) D L Y

lemma RayFactors.onExterior {p q l r : ℝ} {N : ℕ} {a b : ℝ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 1 ≤ (N : ℝ))
    (h : RayFactors p q N l r a b) : OnExterior p q N l r a b := by
  intro v hv
  have hv0 : 0 < v := by linarith
  obtain ⟨D,L,Y,hL,hY,hA,hB⟩ := h v hv
  refine ⟨D,L,Y,hA,hB,?_⟩
  have hz : -(v:ℂ)*I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hv0.ne')) I_ne_zero
  rw [hL,hY,ray_identity hp hq hn hv0,eq_div_iff hz]
  linear_combination -((v:ℂ) * (ray p q N v 0 - ray p q N v N)) * Complex.I_mul_I

end BetaSplit
end
end

-- Assembly
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def size (n : ℕ) : ℕ := 2 * (n+2)
def width (n : ℕ) : ℝ := (size n : ℝ)
lemma width_gt (n : ℕ) : (1:ℝ) < width n := by
  simp only [width, size, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
  have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith
lemma even_size (n : ℕ) : Even (size n) := by
  exact even_two_mul _

def ShortData (p q : ℝ) (a : ℕ → ℝ → ℝ) : Prop :=
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ t ∈ Ioo (0:ℝ) 1, (0 < p → c ≤ (width n * a n t + C) * Real.sqrt t) ∧
      (0 < q → c ≤ (width n * a n t + C) * Real.sqrt (1-t))) ∧
  ∃ s : ℝ → ℝ, (∀ t ∈ Ioo (0:ℝ) 1, OddSeries t (s t)) ∧
    ∀ d : ℝ, 0 < d → TendstoUniformlyOn (fun n t => width n * a n t)
      (fun t => p*s t + q*s (1-t)) atTop
      {t | t ∈ Ioo (0:ℝ) 1 ∧ (0 < p → d ≤ t) ∧ (0 < q → d ≤ 1-t)}

end BetaSplit
end
end

-- Mass
section
open Filter Topology
noncomputable section
namespace BetaSplit

lemma mass_bound {K C q d s : ℝ} (hk : 0 < K) (hc : 0 ≤ C) (hq : 0 < q)
    (hK : 2 * (C+2*q) < K) (hlog : d + 2*(C+2*q) ≤ q * Real.log K)
    (hm : s ≤ Real.exp ((d-q*Real.log K)/K) + C/K) :
    s < 1 ∧ s * Real.exp (2*q/K) < 1 := by
  let u := (C+2*q)/K
  have hu : 0 < u := by unfold u; positivity
  have hu' : 2*u < 1 := by
    unfold u
    rw [← mul_div_assoc, div_lt_iff₀ hk, one_mul]
    exact hK
  have h0 : (d-q*Real.log K)/K ≤ -(2*u) := by
    unfold u
    rw [← mul_div_assoc, ← neg_div, div_le_div_iff_of_pos_right hk]
    linarith
  have hne := Real.exp_pos (2*u)
  have h1 : Real.exp (-(2*u)) < 1-u := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ hne]
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*u))
      (show 0 ≤ 1-u by linarith)
    nlinarith [mul_pos hu (show 0 < 1-2*u by linarith)]
  have h3 : s < 1-2*q/K := by
    have h4 := (Real.exp_le_exp.mpr h0).trans_lt h1
    have hu0 : u = C/K+2*q/K := by unfold u; rw [add_div]
    linarith
  refine ⟨by linarith [show 0 < 2*q/K by positivity], ?_⟩
  have h4 : s < Real.exp (-(2*q/K)) :=
    h3.trans_le (by linarith [Real.add_one_le_exp (-(2*q/K))])
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)] at h4
  exact h4

theorem mass_eventually {K s : ℕ → ℝ} {q d C : ℝ}
    (hq : 0 < q) (hc : 0 ≤ C) (ht : Tendsto K atTop atTop)
    (hm : ∀ᶠ n in atTop, s n ≤ Real.exp ((d-q*Real.log (K n))/K n) + C/K n) :
    ∀ᶠ n in atTop, s n < 1 ∧ s n * Real.exp (2*q/K n) < 1 := by
  have hl := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (2*(C+2*q))),
    hl.eventually (eventually_ge_atTop ((d + 2*(C+2*q))/q)), hm] with n hK hK' hn h
  apply mass_bound hK hc hq hK' _ h
  rw [mul_comm q]
  exact (div_le_iff₀ hq).mp hn

end BetaSplit
end
end

-- OddModes
section
open MeasureTheory Set Filter Topology Real
open scoped BigOperators
noncomputable section
namespace BetaSplit

def oddFreq (n : ℤ) : ℝ := (2*(n:ℝ)+1)*π
def coeff (u : ℝ) (f : ℝ → ℝ) : ℂ := ∫ x : ℝ in 0..1, (f x : ℂ) * wave u x

lemma wave_add (u a b : ℝ) : wave u (a+b) = wave u a * wave u b := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma wave_one (n : ℤ) : wave (oddFreq n) 1 = -1 := by
  unfold wave oddFreq
  push_cast
  rw [show (2*(n:ℂ)+1)*π*1*Complex.I = (n:ℂ)*(2*π*Complex.I)+π*Complex.I by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]

lemma wave_nat (u : ℝ) (hu : wave u 1 = -1) (n : ℕ) : wave u n = (-1:ℂ)^n := by
  induction n with
  | zero => simp [wave]
  | succ n ih => rw [Nat.cast_succ,wave_add,hu,ih,pow_succ]

lemma wave_cont (u : ℝ) : Continuous (wave u) := by unfold wave; fun_prop

lemma coeff_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (u : ℝ) :
    IntervalIntegrable (fun x => (f x : ℂ) * wave u x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (Complex.continuous_ofReal.comp_continuousOn hf).mul (wave_cont u).continuousOn

theorem odd_unique_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ n : ℤ, coeff (oddFreq n) f = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, f x = 0 := by
  let g : ℝ → ℂ := fun x => (f x : ℂ) * wave π x
  have hc : ContinuousOn g (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hf).mul (wave_cont π).continuousOn
  have hlp : MemLp g 2 (volume.restrict (Ioc 0 1)) := by
    have ha : IntegrableOn g (Ioc 0 1) volume := (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    apply (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr
    exact (hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz (n : ℤ) : fourierCoeffOn zero_lt_one g n = 0 := by
    rw [fourierCoeffOn_eq_integral,sub_zero,div_one,one_smul,← h (-n)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [smul_eq_mul, fourier_coe_apply]
    simp only [g,wave,oddFreq,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_intCast,Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_one,Int.cast_neg,div_one]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  have he := tsum_sq_fourierCoeffOn zero_lt_one hlp
  simp only [hz, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), tsum_zero, sub_zero,
    inv_one,one_smul] at he
  intro x hx
  by_contra hn
  have hg : g x ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) (Complex.exp_ne_zero _)
  have hp := intervalIntegral.integral_pos zero_lt_one (hc.norm.pow 2)
    (fun y _ => sq_nonneg _) ⟨x,hx,pow_pos (norm_pos_iff.mpr hg) 2⟩
  exact hp.ne he

theorem odd_unique {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ n : ℤ, coeff (oddFreq n) f = coeff (oddFreq n) g) : EqOn f g (Icc 0 1) := by
  have hz (n : ℤ) : coeff (oddFreq n) (fun t => f t-g t) = 0 := by
    simp only [coeff, Complex.ofReal_sub, sub_mul]
    rw [intervalIntegral.integral_sub (coeff_integrable hf _) (coeff_integrable hg _)]
    exact sub_eq_zero.mpr (h n)
  exact fun x hx => sub_eq_zero.mp (odd_unique_zero (hf.sub hg) hz x hx)

end BetaSplit
end
end

-- Folding
section
open MeasureTheory Set Filter Topology Finset
noncomputable section
namespace BetaSplit

def S (x : ℝ) := if h : 0 < x then (odd_exists h).choose else 0
def tail (t : ℝ) := -S (1+t)
def tailN (n : ℕ) (t : ℝ) :=
  -(∑ j ∈ range (2*n), (-1:ℝ)^j * ((j:ℝ)+(1+t))⁻¹)

lemma S_spec {x : ℝ} (hx : 0 < x) : OddSeries x (S x) := by
  rw [S,dif_pos hx]
  exact (odd_exists hx).choose_spec

lemma S_split {t : ℝ} (ht : 0 < t) : S t = t⁻¹ + tail t := by
  have h := (S_spec ht).comp (tendsto_add_atTop_nat 1)
  have h1 := (S_spec (show 0 < 1+t by linarith)).neg.const_add t⁻¹
  refine tendsto_nhds_unique h (h1.congr fun n => ?_)
  simp only [Function.comp_apply, Finset.sum_range_succ', Nat.cast_succ,
    pow_succ, Nat.cast_zero, zero_add, pow_zero, one_mul, ← add_assoc]
  simp_rw [mul_neg_one,neg_mul,Finset.sum_neg_distrib]
  exact add_comm _ _

lemma tailN_cont (n : ℕ) : ContinuousOn (tailN n) (Icc 0 1) := by
  apply ContinuousOn.neg
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_const.mul
  exact (continuousOn_const.add (continuousOn_const.add continuousOn_id)).inv₀
    (fun t ht => by dsimp; have := ht.1; positivity)

lemma tailN_uniform : TendstoUniformlyOn tailN tail atTop (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  intro t ht
  have ht' : 0 < 1+t := by linarith [ht.1]
  have hl := Antitone.alternating_series_le_tendsto (S_spec ht') (odd_antitone ht') n
  have hu := Antitone.tendsto_le_alternating_series (S_spec ht') (odd_antitone ht') n
  rw [Finset.sum_range_succ, Even.neg_pow (even_two_mul n), one_pow,one_mul] at hu
  have hh : (↑(2*n) + (1+t) : ℝ)⁻¹ < ε := by
    refine lt_of_le_of_lt ?_ hn
    apply inv_anti₀ (by positivity)
    push_cast
    linarith [ht.1, Nat.cast_nonneg (α:=ℝ) n]
  rw [Real.dist_eq,tail,tailN,abs_lt]
  constructor <;> linarith

lemma tail_cont : ContinuousOn tail (Icc 0 1) :=
  tailN_uniform.continuousOn (Frequently.of_forall tailN_cont)

lemma coeff_lim {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (u : ℝ)
    (hc : ∀ n, ContinuousOn (f n) (Icc 0 1)) (h : TendstoUniformlyOn f g atTop (Icc 0 1)) :
    Tendsto (fun n => coeff u (f n)) atTop (𝓝 (coeff u g)) := by
  apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (F := fun n t => (f n t : ℂ) * wave u t)
  · rw [Set.uIcc_of_le zero_le_one]
    exact Eventually.of_forall fun n =>
      (Complex.continuous_ofReal.comp_continuousOn (hc n)).mul (wave_cont u).continuousOn
  rw [Set.uIcc_of_le zero_le_one]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn
  intro t ht
  specialize hn t ht
  rw [dist_eq_norm, ← sub_mul,norm_mul]
  simpa [wave,Complex.norm_exp,← Complex.ofReal_sub,Real.dist_eq] using hn

def cutTail (u : ℝ) (n : ℕ) :=
  ∫ t : ℝ in 1..((2*n:ℕ):ℝ)+1, ((t⁻¹:ℝ) : ℂ) * wave u t

lemma finite_fold (u : ℝ) (hu : wave u 1 = -1) (n : ℕ) :
    cutTail u n = coeff u (tailN n) := by
  let f (x : ℝ) := ((x⁻¹:ℝ) : ℂ) * wave u x
  let a (k : ℕ) : ℝ := (k:ℝ)+1
  have int (k : ℕ) (_ : k < 2*n) : IntervalIntegrable f volume (a k) (a (k+1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by dsimp [a]; push_cast; linarith)
    refine (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.inv₀ ?_)).mul (wave_cont u).continuousOn
    intro x hx
    exact (lt_of_lt_of_le (show 0 < a k by unfold a; positivity) hx.1).ne'
  have ha := intervalIntegral.sum_integral_adjacent_intervals int
  rw [show a 0 = 1 by simp [a]] at ha
  change (∫ t in (1:ℝ)..a (2*n), f t) = _
  rw [← ha]
  let g (k : ℕ) (x : ℝ) := f (a k + x)
  have gi (k : ℕ) (_ : k ∈ range (2*n)) : IntervalIntegrable (g k) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    have hc : ContinuousOn (fun t : ℝ => a k + t) (Icc 0 1) := by fun_prop
    refine (Complex.continuous_ofReal.comp_continuousOn
      (hc.inv₀ ?_)).mul ((wave_cont u).comp_continuousOn hc)
    intro t ht
    have := ht.1
    unfold a
    positivity
  have fe (k : ℕ) : (∫ t in a k..a (k+1), f t) = ∫ t in (0:ℝ)..1, g k t := by
    unfold g
    rw [intervalIntegral.integral_comp_add_left,add_zero,show a (k+1) = a k+1 by simp [a]]
  simp_rw [fe]
  rw [← intervalIntegral.integral_finsetSum gi]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [g,f,a,tailN]
  rw [Complex.ofReal_neg, Complex.ofReal_sum, neg_mul,Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [wave_add u _ t,wave_add u (j:ℝ),hu,wave_nat u hu j, ← add_assoc]
  push_cast
  ring

theorem fold_lim (u : ℝ) (hu : wave u 1 = -1) :
    Tendsto (cutTail u) atTop (𝓝 (coeff u tail)) := by
  simpa only [← finite_fold u hu] using coeff_lim u tailN_cont tailN_uniform

end BetaSplit
end
end

-- Identify
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def variation (p q t : ℝ) := p * tail t + q * tail (1-t)

lemma variation_cont (p q : ℝ) : ContinuousOn (variation p q) (Icc 0 1) := by
  apply ContinuousOn.add (continuousOn_const.mul tail_cont)
  exact continuousOn_const.mul (tail_cont.comp (continuousOn_const.sub continuousOn_id)
    (fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩))

lemma wave_neg_one {u : ℝ} (h : wave u 1 = -1) : wave (-u) 1 = -1 := by
  rw [wave,neg_mul,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  unfold wave at h
  rw [h,inv_neg,inv_one]

lemma coeff_reflect {u : ℝ} (h : wave u 1 = -1) (f : ℝ → ℝ) :
    coeff u (fun x => f (1-x)) = -coeff (-u) f := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun x : ℝ => (f x : ℂ) * wave (-u) x) 1
  rw [sub_self,sub_zero] at h1
  unfold coeff
  rw [← h1, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  have hw : wave (-u) (1-x) = -wave u x := by
    rw [← neg_one_mul (wave u x),← wave_neg_one h]
    simp only [wave]
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [hw,mul_neg,neg_neg]

lemma coeff_linear {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (u p q : ℝ) :
    coeff u (fun x => p*a x+q*b x) = (p:ℂ)*coeff u a+(q:ℂ)*coeff u b := by
  unfold coeff
  simp only [Complex.ofReal_add,Complex.ofReal_mul,add_mul,mul_assoc]
  rw [intervalIntegral.integral_add ((coeff_integrable ha u).const_mul _)
      ((coeff_integrable hb u).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

def matchTail (p q u : ℝ) (m : ℕ) : ℂ :=
  (p:ℂ)*cutTail u m - (q:ℂ)*cutTail (-u) m

theorem match_tail_limit (p q u : ℝ) (hu : wave u 1 = -1) :
    Tendsto (matchTail p q u) atTop (𝓝 (coeff u (variation p q))) := by
  have hr : ContinuousOn (fun x => tail (1-x)) (Icc 0 1) :=
    tail_cont.comp (continuousOn_const.sub continuousOn_id)
      (fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩)
  unfold variation
  rw [coeff_linear tail_cont hr,coeff_reflect hu,mul_neg,← sub_eq_add_neg]
  exact ((fold_lim u hu).const_mul (p:ℂ)).sub
    ((fold_lim (-u) (wave_neg_one hu)).const_mul (q:ℂ))

theorem identify_limit {p q : ℝ} {E : ℝ → ℝ}
    (hc : ContinuousOn E (Icc 0 1))
    (he : ∀ n : ℤ, Tendsto (matchTail p q (oddFreq n)) atTop (𝓝 (coeff (oddFreq n) E))) :
    EqOn E (variation p q) (Icc 0 1) :=
  odd_unique hc (variation_cont p q)
    (fun n => tendsto_nhds_unique (he n) (match_tail_limit p q _ (wave_one n)))

lemma norm_wave (u x : ℝ) : ‖wave u x‖ = 1 := by
  simp [wave,Complex.norm_exp]

lemma coeff_dominated {F : ℕ → ℝ → ℝ} {E : ℝ → ℝ} {C : ℝ}
    (hm : ∀ᶠ k in atTop, Measurable (F k))
    (hb : ∀ᶠ k in atTop, ∀ t ∈ Ioo (0:ℝ) 1, |F k t| ≤ C)
    (ht : ∀ t ∈ Ioo (0:ℝ) 1, Tendsto (fun k => F k t) atTop (𝓝 (E t)))
    (u : ℝ) : Tendsto (fun k => coeff u (F k)) atTop (𝓝 (coeff u E)) := by
  simp only [coeff,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [hm] with k h
    exact ((Complex.continuous_ofReal.measurable.comp h).mul (wave_cont u).measurable).aestronglyMeasurable
  · filter_upwards [hb] with k h
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs] using h x hx
  · exact integrable_const C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (ht x hx)).mul_const _

end BetaSplit
end
end

-- Endpoints
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

lemma width_tendsto : Tendsto width atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  intro n
  exact Nat.cast_le.mpr (show n ≤ 2*(n+2) by omega)

lemma wp (n : ℕ) : 0 < width n := zero_lt_one.trans (width_gt n)

lemma div_width (x : ℝ) : Tendsto (fun n => x/width n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop width_tendsto

lemma gamma_width (p : ℝ) :
    Tendsto (fun n => Real.Gamma (1 + p/width n)) atTop (𝓝 1) := by
  have ht := (div_width p).const_add (1:ℝ)
  rw [add_zero] at ht
  have hc : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma (fun m => by have := Nat.cast_nonneg (α:=ℝ) m; linarith)).continuousAt
  simpa only [Real.Gamma_one] using (show Tendsto (fun n => Real.Gamma (1 + p/width n)) atTop
    (𝓝 (Real.Gamma 1)) from hc.tendsto.comp ht)

def amp (p : ℝ) (v : ℕ → ℝ) (n : ℕ) := v n * (p / Real.Gamma (1+p/width n))
def shape (p : ℝ) (v : ℕ → ℝ) (n : ℕ) (t : ℝ) := amp p v n * t^(p/width n-1)

lemma amp_limit (p : ℝ) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1)) :
    Tendsto (amp p v) atTop (𝓝 p) := by
  have h := hv.mul (tendsto_const_nhds (x:=p) |>.div (gamma_width p) one_ne_zero)
  unfold amp
  simpa only [div_one,one_mul, Pi.div_apply] using h

lemma compact_parameter {X : Type} [MetricSpace X] [ProperSpace X] {x : X} {u : ℕ → X}
    {s : Set ℝ} (hs : IsCompact s) (hu : Tendsto u atTop (𝓝 x))
    (f : X → ℝ → ℝ) (hc : ContinuousOn (Function.uncurry f) (univ ×ˢ s)) :
    TendstoUniformlyOn (fun n => f (u n)) (f x) atTop s := by
  let B := Metric.closedBall x 1
  have hb : B ∈ 𝓝 x := Metric.closedBall_mem_nhds _ zero_lt_one
  have hu' := ((isCompact_closedBall x 1).prod hs).uniformContinuousOn_of_continuous
    (hc.mono (prod_mono (subset_univ _) Subset.rfl))
  have h := UniformContinuousOn.tendstoUniformlyOn (F:=f) hu' (mem_of_mem_nhds hb)
  rw [nhdsWithin_eq_nhds.mpr hb] at h
  apply Metric.tendstoUniformlyOn_iff.mpr
  exact fun ε hε => hu.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)

lemma shape_uniform_aux (p : ℝ) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1))
    {d : ℝ} (hd : 0 < d) :
    TendstoUniformlyOn (shape p v) (fun t => p*t⁻¹) atTop (Icc d 1) := by
  have h := (amp_limit p hv).prodMk_nhds ((div_width p).sub_const 1)
  rw [zero_sub] at h
  have hc := compact_parameter (isCompact_Icc (a:=d) (b:=(1:ℝ))) h
    (fun w t => w.1 * t^w.2) (by
      apply ContinuousOn.mul (by fun_prop)
      apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx
      exact Or.inl (hd.trans_le hx.2.1).ne')
  unfold shape
  simpa only [Real.rpow_neg_one] using hc

lemma shape_uniform {p : ℝ} (hp : 0 ≤ p) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1))
    {d : ℝ} (hd : 0 < d) :
    TendstoUniformlyOn (shape p v) (fun t => p*t⁻¹) atTop
      {t | t ∈ Ioo (0:ℝ) 1 ∧ (0 < p → d ≤ t)} := by
  rcases hp.eq_or_lt with hh|hh
  · subst p
    unfold shape
    simpa only [amp,zero_div,mul_zero,zero_mul] using
      ((tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))).tendstoUniformlyOn_const
        {t | t ∈ Ioo (0:ℝ) 1 ∧ (0 < (0:ℝ) → d ≤ t)})
  exact (shape_uniform_aux p hv hd).mono (fun _ ht => ⟨ht.2 hh,ht.1.2.le⟩)

lemma shape_bounds {p : ℝ} (hp : 0 ≤ p) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ shape p v n t ∧
        (0 < p → c ≤ shape p v n t * Real.sqrt t) := by
  rcases hp.eq_or_lt with hz|hp'
  · subst p
    exact ⟨1,one_pos,Eventually.of_forall (by simp [shape,amp])⟩
  refine ⟨p/2,by positivity,?_⟩
  filter_upwards [(amp_limit p hv).eventually (lt_mem_nhds (show p/2 < p by linarith)),
    (div_width p).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n ha he
  intro t ht
  have hh : 0 < amp p v n := lt_trans (by positivity : 0 < p/2) ha
  have ht' := ht.1
  refine ⟨mul_nonneg hh.le (Real.rpow_nonneg ht'.le _),fun _ => ?_⟩
  rw [shape,mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add ht']
  have hh' : 1 ≤ t^(p/width n-1+1/2 : ℝ) := by
    nth_rw 1 [← Real.rpow_zero t]
    apply Real.rpow_le_rpow_of_exponent_ge ht' ht.2.le
    change p / width n < 1/2 at he
    linarith
  exact le_trans (le_of_lt ha) (le_mul_of_one_le_right hh.le hh')

end BetaSplit
end
end

-- Short
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def safe (p q d : ℝ) : Set ℝ :=
  {t | t ∈ Ioo (0:ℝ) 1 ∧ (0 < p → d ≤ t) ∧ (0 < q → d ≤ 1-t)}

lemma one_sub_in {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 1-t ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr ht.2,by linarith [ht.1]⟩

def shortForm (p q : ℝ) (ρ : ℕ → ℝ) (E : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  shape p (fun _ => 1) n t + shape q ρ n (1-t) + E n t

theorem short_edge {p q C : ℝ} {ρ : ℕ → ℝ} {E : ℕ → ℝ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : Tendsto ρ atTop (𝓝 1))
    (he : ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, |E n t| ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1,
      (0 < p → c ≤ (shortForm p q ρ E n t + C)*Real.sqrt t) ∧
      (0 < q → c ≤ (shortForm p q ρ E n t + C)*Real.sqrt (1-t)) := by
  obtain ⟨u,hu,hU⟩ := shape_bounds hp tendsto_const_nhds
  obtain ⟨v,hv,hV⟩ := shape_bounds hq hr
  refine ⟨min u v,lt_min hu hv,?_⟩
  filter_upwards [hU,hV,he] with n h1 h2 h3
  intro t ht
  specialize h1 t ht
  specialize h2 (1-t) (one_sub_in ht)
  have ht' := (abs_le.mp (h3 t ht)).1
  unfold shortForm
  constructor
  · intro h
    exact ((min_le_left u v).trans (h1.2 h)).trans
      (mul_le_mul_of_nonneg_right (by linarith [h2.1]) (Real.sqrt_nonneg t))
  · intro h
    exact ((min_le_right u v).trans (h2.2 h)).trans
      (mul_le_mul_of_nonneg_right (by linarith [h1.1]) (Real.sqrt_nonneg (1-t)))

theorem short_interior {p q d : ℝ} {ρ : ℕ → ℝ} {E : ℕ → ℝ → ℝ} {e : ℝ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : Tendsto ρ atTop (𝓝 1)) (hd : 0 < d)
    (he : TendstoUniformlyOn E e atTop (safe p q d))
    (hid : EqOn e (variation p q) (Icc 0 1)) :
    TendstoUniformlyOn (shortForm p q ρ E) (fun t => p*S t+q*S (1-t)) atTop (safe p q d) := by
  have hl := (shape_uniform hp tendsto_const_nhds hd).mono
    (show safe p q d ⊆ _ from fun _ h => ⟨h.1,h.2.1⟩)
  have hu := ((shape_uniform hq hr hd).comp (fun t : ℝ => 1-t)).mono
    (show safe p q d ⊆ _ from fun _ h => ⟨one_sub_in h.1,h.2.2⟩)
  refine ((hl.add hu).add he).congr_right ?_
  intro t ht
  simp only [Pi.add_apply,Function.comp_apply]
  rw [hid (Ioo_subset_Icc_self ht.1),S_split ht.1.1,S_split (one_sub_in ht.1).1]
  unfold variation
  ring

theorem short_from_correction {p q C : ℝ} {ρ : ℕ → ℝ} {a E : ℕ → ℝ → ℝ}
    {e : ℝ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : Tendsto ρ atTop (𝓝 1)) (hc : 0 < C)
    (ha : ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, width n*a n t = shortForm p q ρ E n t)
    (hm : ∀ᶠ n in atTop, Measurable (E n))
    (hb : ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, |E n t| ≤ C)
    (he : ContinuousOn e (Icc 0 1))
    (hl : ∀ d : ℝ, 0 < d → TendstoUniformlyOn E e atTop (safe p q d))
    (hf : ∀ m : ℤ, Tendsto
      (fun n => coeff (oddFreq m) (E n) - matchTail p q (oddFreq m) n) atTop (𝓝 0)) :
    ShortData p q a := by
  obtain ⟨c,hc',hed⟩ := short_edge hp hq hr hb
  have ht (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) : Tendsto (fun n => E n t) atTop (𝓝 (e t)) :=
    (hl _ (lt_min h.1 (one_sub_in h).1)).tendsto_at
      ⟨h, fun _ => min_le_left _ _, fun _ => min_le_right _ _⟩
  have hid : EqOn e (variation p q) (Icc 0 1) := by
    apply identify_limit he
    intro m
    have h := (coeff_dominated hm hb ht (oddFreq m)).sub (hf m)
    simpa only [sub_zero,sub_sub_cancel] using h
  refine ⟨⟨c,C,hc',hc,?_⟩,S,fun _ h => S_spec h.1,?_⟩
  · filter_upwards [hed,ha] with n h1 h2
    intro t ht
    rw [h2 t ht]
    exact h1 t ht
  intro d hd
  apply (short_interior hp hq hr hd (hl d hd) hid).congr
  filter_upwards [ha] with n hh
  exact fun t ht => (hh t ht.1).symm

end BetaSplit
end
end

-- Localization
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def logRatio (p q : ℝ) := Real.log (Real.Gamma (1+q) / Real.Gamma (1+p))
def rhoK (p q K : ℝ) := Real.exp ((logRatio p q + (p-q)*Real.log K)/K)
def rho (p q : ℝ) (n : ℕ) := rhoK p q (width n)

lemma rho_pos (p q : ℝ) (n : ℕ) : 0 < rho p q n := Real.exp_pos _

lemma rho_lim (p q : ℝ) : Tendsto (rho p q) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => Real.log (width n)/width n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp width_tendsto
  have hh := (div_width (logRatio p q)).add (hl.const_mul (p-q))
  simp only [mul_zero,add_zero] at hh
  unfold rho rhoK
  simp only [add_div,mul_div_assoc]
  simpa only [Function.comp_def,Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hh

lemma rho_power {p q K : ℝ} (_hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 1 ≤ K) {j : ℕ} (hj : (j:ℝ) ≤ K) :
    (rhoK p q K)^j ≤ Real.exp |logRatio p q| * (K^((j:ℝ)/K))^p := by
  have h0 := zero_lt_one.trans_le hk
  have hj' : (j:ℝ)/K ≤ 1 := (div_le_one h0).mpr hj
  have hn : 0 ≤ (j:ℝ)/K := by positivity
  unfold rhoK
  rw [← Real.exp_nat_mul,← Real.rpow_mul h0.le, Real.rpow_def_of_pos h0,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := (mul_le_mul_of_nonneg_right (le_abs_self (logRatio p q)) hn).trans
    (mul_le_of_le_one_right (abs_nonneg _) hj')
  have h₂ := mul_nonneg (mul_nonneg hq (Real.log_nonneg hk)) hn
  rw [show (j:ℝ) * ((logRatio p q + (p-q)*Real.log K)/K) =
    logRatio p q * ((j:ℝ)/K) + Real.log K * (((j:ℝ)/K)*p) -
      q * Real.log K * ((j:ℝ)/K) by ring]
  linarith

lemma power_linear {K u : ℝ} (hk : 1 ≤ K) (hu : 0 ≤ u) (hu' : u ≤ K) :
    K^(u/K) ≤ 1+u := by
  have h0 := zero_lt_one.trans_le hk
  have h := rpow_one_add_le_one_add_mul_self (s:=K-1) (by linarith)
    (show 0 ≤ u/K by positivity) ((div_le_one h0).mpr hu')
  rw [add_sub_cancel] at h
  refine h.trans ?_
  have hx : u/K*K = u := div_mul_cancel₀ _ h0.ne'
  linarith [mul_le_mul_of_nonneg_left (by linarith : K-1 ≤ K)
    (show 0 ≤ u/K by positivity)]

end BetaSplit
end
end

-- Recursion
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def posPower (p t : ℝ) := (max t 0)^p

lemma posPower_zero {p : ℝ} (hp : 0 < p) : ∀ t, t ≤ 0 → posPower p t = 0 :=
  fun _ ht => by rw [posPower,max_eq_right ht,Real.zero_rpow hp.ne']

lemma posPower_cont {p : ℝ} (hp : 0 < p) : Continuous (posPower p) :=
  (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hp.le)

end BetaSplit
end
end

-- RootIntegral
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def kernelU (p q : ℝ) (s : ℂ) (r : ℝ) : ℂ :=
  ((r^p : ℝ):ℂ) / (Real.Gamma (1+p) : ℂ) * (1 - (r:ℂ)/s)^(q:ℂ) * exp (-(r:ℂ))

def U (p q : ℝ) (s : ℂ) := ∫ r : ℝ in Ioi 0, kernelU p q s r

lemma pos_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    ((r:ℂ)*z)^(p:ℂ) = (↑(r^p:ℝ):ℂ) * z^(p:ℂ) := by
  have hr' := ofReal_ne_zero.mpr hr.ne'
  rw [ofReal_cpow hr.le, cpow_def_of_ne_zero (mul_ne_zero hr' hz),
    log_ofReal_mul hr hz,add_mul,Complex.exp_add,cpow_def_of_ne_zero hr',
    cpow_def_of_ne_zero hz,ofReal_log hr.le]

lemma pos_div_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z.im ≠ 0) (p : ℝ) :
    ((r:ℂ)/z)^(p:ℂ) = (↑(r^p:ℝ):ℂ) * z^(-(p:ℂ)) := by
  have hn : z ≠ 0 := fun h => hz (by simp [h])
  have harg : z.arg ≠ Real.pi := by
    intro h
    exact hz ((arg_eq_pi_iff.mp h).2)
  rw [div_eq_mul_inv,pos_mul_cpow hr (inv_ne_zero hn),inv_cpow z _ harg,cpow_neg]

lemma left_kernel {p q K v t : ℝ} (_hk : 0 < K) (hv : 0 < v) (ht : 0 < t) :
    integrand p q K v ((0:ℂ)+t*I) =
      (-(v:ℂ)*I)^(-(p:ℂ)) * kernelU p q (K*(-(v:ℂ)*I)) (v*t) := by
  have hn := ofReal_ne_zero.mpr hv.ne'
  have hi : (-(v:ℂ)*I).im ≠ 0 := by simpa using hv.ne'
  have he : ((v*t:ℝ):ℂ) / (-(v:ℂ)*I) = t*I := by
    rw [div_eq_iff (mul_ne_zero (neg_ne_zero.mpr hn) I_ne_zero),ofReal_mul]
    linear_combination ((t:ℂ)*v)*Complex.I_mul_I
  have he' : (v:ℂ)*((t:ℂ)*I)*I = -↑(v*t:ℝ) := by
    rw [ofReal_mul]; linear_combination ((v:ℂ)*t)*Complex.I_mul_I
  have hw : ((v*t:ℝ):ℂ) / ((K:ℂ)*(-(v:ℂ)*I)) = t*I/K := by
    rw [mul_comm (K:ℂ),← div_div,he]
  have h := pos_div_cpow (mul_pos hv ht) hi p
  rw [he] at h
  unfold integrand kernelU
  rw [zero_add,h,he',hw]
  ring

lemma left_U {p q K v : ℝ} (hk : 0 < K) (hv : 0 < v) :
    (v:ℂ)*ray p q K v 0 = (-(v:ℂ)*I)^(-(p:ℂ)) * U p q (K*(-(v:ℂ)*I)) := by
  let z := -(v:ℂ)*I
  have he := setIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ))
    (f:=fun t : ℝ => integrand p q K v ((0:ℂ)+t*I))
    (g:=fun t : ℝ => z^(-(p:ℂ)) * kernelU p q (K*z) (v*t)) measurableSet_Ioi
    (fun _ ht => left_kernel hk hv ht)
  unfold ray U
  rw [ofReal_zero,he,integral_const_mul,integral_comp_mul_left_Ioi _ _ hv,mul_zero,
    real_smul,ofReal_inv]
  dsimp [z]
  have h := ofReal_ne_zero.mpr hv.ne'
  field_simp

lemma rho_pow {p q : ℝ} {N : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hN : 0 < (N:ℝ)) :
    rhoK p q N ^ N = Real.Gamma (1+q) / Real.Gamma (1+p) * (N:ℝ)^(p-q) := by
  unfold rhoK
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hN.ne',Real.exp_add,logRatio,
      Real.exp_log (by positivity),Real.rpow_def_of_pos hN,mul_comm (p-q)]

end BetaSplit
end
end

-- RightIntegral
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def multiplier (p q K v : ℝ) : ℂ :=
  (↑(Real.Gamma (1+q) / Real.Gamma (1+p) * K^(p-q)) : ℂ)
    * exp (K*(v:ℂ)*I) * ((v:ℂ)*I)^(-(q:ℂ))

lemma right_kernel {p q K v t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 0 < K) (hv : 0 < v) (ht : 0 < t) :
    integrand p q K v ((K:ℂ)+t*I) =
      multiplier p q K v * kernelU q p (K*((v:ℂ)*I)) (v*t) := by
  have hn := ofReal_ne_zero.mpr hv.ne'
  have hi : ((v:ℂ)*I).im ≠ 0 := by simpa using hv.ne'
  have hK := ofReal_ne_zero.mpr hk.ne'
  have ha : (↑(v*t:ℝ):ℂ)/((v:ℂ)*I) = -(t*I) := by
    rw [div_eq_iff (mul_ne_zero hn I_ne_zero),ofReal_mul]
    linear_combination ((v:ℂ)*t)*Complex.I_mul_I
  let w : ℂ := 1 - (↑(v*t:ℝ):ℂ)/(K*((v:ℂ)*I))
  have hw : (K:ℂ)*w = K + t*I := by
    unfold w
    rw [mul_comm (K:ℂ) ((v:ℂ)*I),← div_div,ha]
    field_simp; ring
  have hw' : w ≠ 0 := by
    intro h
    rw [h,mul_zero] at hw
    have hh := congrArg Complex.re hw
    simp at hh
    linarith
  have hL := pos_mul_cpow hk hw' p
  rw [hw] at hL
  have hb : 1-((K:ℂ)+t*I)/K = (↑(v*t/K:ℝ):ℂ)/((v:ℂ)*I) := by
    rw [ofReal_div, div_right_comm, ha]
    field_simp; ring
  have hR := pos_div_cpow (div_pos (mul_pos hv ht) hk) hi q
  rw [← hb,Real.div_rpow (mul_pos hv ht).le hk.le] at hR
  have he' : (v:ℂ)*((K:ℂ)+t*I)*I = (K:ℂ)*v*I + -↑(v*t:ℝ) := by
    rw [ofReal_mul]; linear_combination ((v:ℂ)*t)*Complex.I_mul_I
  have hg := ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith : 0 < 1+q)).ne'
  have hg' := ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith : 0 < 1+p)).ne'
  have hu := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hk q).ne'
  unfold integrand multiplier kernelU
  rw [hL,hR, he',Complex.exp_add,Real.rpow_sub hk]
  simp only [ofReal_mul,ofReal_div]
  unfold w
  simp only [ofReal_mul]
  field_simp

lemma right_U {p q K v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 < K) (hv : 0 < v) :
    (v:ℂ)*ray p q K v K = multiplier p q K v * U q p (K*((v:ℂ)*I)) := by
  have he := setIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ))
    (f:=fun t : ℝ => integrand p q K v ((K:ℂ)+t*I))
    (g:=fun t : ℝ => multiplier p q K v * kernelU q p (K*((v:ℂ)*I)) (v*t)) measurableSet_Ioi
    (fun _ ht => right_kernel hp hq hk hv ht)
  unfold ray U
  rw [he,integral_const_mul,integral_comp_mul_left_Ioi _ _ hv,mul_zero,
    real_smul,ofReal_inv]
  have h := ofReal_ne_zero.mpr hv.ne'
  field_simp

def Lroot (p q : ℝ) (N : ℕ) (z : ℂ) :=
  endpointRoot N z p (U p q (N*z))
def Yroot (p q : ℝ) (N : ℕ) (z : ℂ) :=
  (rhoK p q N : ℂ) * exp (-z) * Lroot q p N (-z)

lemma left_power {p q v : ℝ} {N : ℕ} (hn : 0 < (N:ℝ)) (hv : 0 < v) :
    Lroot p q N (-(v:ℂ)*I) ^ N = (v:ℂ) * ray p q N v 0 := by
  have hN : N ≠ 0 := by exact_mod_cast hn.ne'
  rw [Lroot,endpointRoot_pow hN,left_U hn hv]
  simp only [ofReal_natCast]

lemma right_power {p q v : ℝ} {N : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : 0 < (N:ℝ)) (hv : 0 < v) :
    Yroot p q N (-(v:ℂ)*I) ^ N = (v:ℂ) * ray p q N v N := by
  have hN : N ≠ 0 := by exact_mod_cast hn.ne'
  rw [Yroot,Lroot,mul_pow,mul_pow,endpointRoot_pow hN,← ofReal_pow,rho_pow hp hq hn,
      ← exp_nat_mul, right_U hp hq hn hv]
  unfold multiplier
  simp only [neg_mul,neg_neg,ofReal_natCast,mul_assoc]

end BetaSplit
end
end

-- ULimit
section
open Complex MeasureTheory Set Filter Topology Bornology
noncomputable section
namespace BetaSplit

def gammaTail (p t : ℝ) := t^p * Real.exp (-t)
def major (p q t : ℝ) :=
  ((2:ℝ)^q / Real.Gamma (1+p)) * (gammaTail p t + gammaTail (p+q) t)

lemma gammaTail_int {p : ℝ} (hp : 0 ≤ p) : IntegrableOn (gammaTail p) (Ioi 0) := by
  unfold gammaTail
  simpa only [Real.rpow_one,neg_mul,one_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < p) zero_lt_one zero_lt_one

lemma major_int {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IntegrableOn (major p q) (Ioi 0) :=
  ((gammaTail_int hp).add (gammaTail_int (add_nonneg hp hq))).const_mul _

lemma factor_major {q t : ℝ} {s : ℂ} (hq : 0 ≤ q) (ht : 0 < t) (hs : 1 ≤ ‖s‖) :
    ‖1 - (t:ℂ)/s‖ ^ q ≤ (2:ℝ)^q*(1+t^q) := by
  have hd : ‖(t:ℂ)/s‖ ≤ t := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact div_le_self ht.le hs
  have hh : ‖1-(t:ℂ)/s‖ ≤ 1+t := by
    have := norm_sub_le (1:ℂ) (t/s)
    rw [norm_one] at this
    linarith
  obtain h|h := le_total t 1
  · exact (Real.rpow_le_rpow (norm_nonneg _) (by linarith : ‖1-(t:ℂ)/s‖ ≤ 2) hq).trans
      (le_mul_of_one_le_right (by positivity) (by have := Real.rpow_nonneg ht.le q; linarith))
  have hh' := Real.rpow_le_rpow (norm_nonneg _) (by linarith : ‖1-(t:ℂ)/s‖ ≤ 2*t) hq
  rw [Real.mul_rpow (by norm_num) ht.le] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

lemma kernel_major {p q t : ℝ} {s : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 < t) (hs : 1 ≤ ‖s‖) : ‖kernelU p q s t‖ ≤ major p q t := by
  have hg := Real.Gamma_pos_of_pos (show 0 < 1+p by linarith)
  unfold kernelU major gammaTail
  rw [norm_mul,norm_mul,norm_div,norm_cpow_real,norm_exp,neg_re,ofReal_re,
    norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hg,
    abs_of_pos (Real.rpow_pos_of_pos ht _),Real.rpow_add ht]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factor_major hq ht hs)
    (by positivity : 0 ≤ t^p / Real.Gamma (1+p))) (Real.exp_pos (-t)).le).trans_eq (by ring)

lemma kernel_lim (p q t : ℝ) :
    Tendsto (fun s : ℂ => kernelU p q s t) (cobounded ℂ)
      (𝓝 ((↑(gammaTail p t):ℂ)/(Real.Gamma (1+p):ℂ))) := by
  have ha := ((tendsto_inv₀_cobounded (α:=ℂ)).const_mul (t:ℂ)).const_sub 1
  rw [mul_zero,sub_zero] at ha
  have hb := (continuousAt_cpow_const (b:=(q:ℂ)) one_mem_slitPlane).tendsto.comp ha
  simp only [Function.comp_def] at hb
  rw [one_cpow] at hb
  have hh := (hb.const_mul ((↑(t^p:ℝ):ℂ)/(Real.Gamma (1+p):ℂ))).mul_const (exp (-(t:ℂ)))
  simp only [mul_one] at hh
  unfold kernelU gammaTail
  rw [ofReal_mul,ofReal_exp,ofReal_neg,mul_div_right_comm]
  simp only [div_eq_mul_inv] at *
  exact hh

lemma gammaTail_eval {p : ℝ} (hp : 0 ≤ p) :
    ∫ t in Ioi (0:ℝ), gammaTail p t = Real.Gamma (1+p) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1+p) zero_lt_one
  simpa only [one_mul,div_one,Real.one_rpow,add_sub_cancel_left,gammaTail] using h

theorem U_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (U p q) (cobounded ℂ) (𝓝 1) := by
  have : (cobounded ℂ).IsCountablyGenerated := by rw [← comap_norm_atTop]; infer_instance
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (l:=cobounded ℂ) (F:=kernelU p q)
    (f:=fun t => (↑(gammaTail p t):ℂ)/(Real.Gamma (1+p):ℂ)) (major p q)
    (Eventually.of_forall (fun s => by
      unfold kernelU
      apply Measurable.aestronglyMeasurable
      fun_prop)) (by
        filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact kernel_major hp hq ht hs)
    (major_int hp hq) (Eventually.of_forall (kernel_lim p q))
  rw [integral_div,integral_complex_ofReal,gammaTail_eval hp,div_self (ofReal_ne_zero.mpr
    (Real.Gamma_pos_of_pos (show 0 < 1+p by linarith)).ne')] at h
  exact h

theorem U_scaled {p q : ℝ} {z : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z ≠ 0) :
    Tendsto (fun n => U p q ((size n:ℂ)*z)) atTop (𝓝 1) := by
  refine (U_limit hp hq).comp (tendsto_norm_atTop_iff_cobounded.mp ?_)
  simp only [norm_mul,Complex.norm_natCast]
  exact width_tendsto.atTop_mul_const (norm_pos_iff.mpr hz)

end BetaSplit
end
end

-- RootLimit
section
open Complex MeasureTheory Set Filter Topology Bornology
noncomputable section
namespace BetaSplit

def kC (n : ℕ) := (size n:ℂ)
lemma kC_ne (n : ℕ) : kC n ≠ 0 := by
  have h := (wp n).ne'
  unfold kC
  exact_mod_cast (show (size n:ℝ) ≠ 0 from h)
lemma kC_inv : Tendsto (fun n => (kC n)⁻¹) atTop (𝓝 0) := by
  have h := continuous_ofReal.continuousAt.tendsto.comp width_tendsto.inv_tendsto_atTop
  simpa only [Pi.inv_apply,Function.comp_def,ofReal_inv,ofReal_zero,kC,width,ofReal_natCast] using h

theorem scaled_exp {g : ℕ → ℂ} {a : ℂ} (h : Tendsto (fun n => kC n*g n) atTop (𝓝 a)) :
    Tendsto (fun n => kC n*(exp (g n)-1)) atTop (𝓝 a) := by
  have hz : Tendsto g atTop (𝓝 0) := by
    have u := kC_inv.mul h
    rw [zero_mul] at u
    exact u.congr (fun n => inv_mul_cancel_left₀ (kC_ne n) (g n))
  have e : Tendsto (fun n => kC n * (exp (g n) - 1 - g n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have t := h.norm.mul hz.norm
    rw [norm_zero,mul_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    have hh := hz.norm
    rw [norm_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with n hn
    simp only [norm_mul,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_id_le hn.le) (norm_nonneg _)
  have t := e.add h
  rw [zero_add] at t
  exact t.congr (fun n => by ring)

lemma left_variation {p q : ℝ} {z : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z ≠ 0) :
    Tendsto (fun n => kC n * (Lroot p q (size n) z - 1)) atTop (𝓝 (-(p:ℂ) * log z)) := by
  let g (n : ℕ) := log z * (-(p:ℂ)/kC n) + log (U p q (kC n*z)) * (kC n)⁻¹
  have hu := U_scaled hp hq hz
  have hl := (hu.clog one_mem_slitPlane).const_add (-(p:ℂ) * log z)
  rw [log_one,add_zero] at hl
  have hg : Tendsto (fun n => kC n*g n) atTop (𝓝 (-(p:ℂ) * log z)) := by
    apply hl.congr
    intro n
    unfold g
    change -(p:ℂ)*log z + log (U p q (kC n*z)) = _
    have := kC_ne n
    field_simp
  apply (scaled_exp hg).congr'
  filter_upwards [hu.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))] with n hn
  unfold g Lroot endpointRoot kC
  rw [exp_add,cpow_def_of_ne_zero hz,cpow_def_of_ne_zero (show U p q (↑(size n)*z) ≠ 0 from hn)]

lemma left_limit {p q : ℝ} {z : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z ≠ 0) :
    Tendsto (fun n => Lroot p q (size n) z) atTop (𝓝 1) := by
  have h := (kC_inv.mul (left_variation hp hq hz)).add_const 1
  rw [zero_mul,zero_add] at h
  exact h.congr fun n => by rw [inv_mul_cancel_left₀ (kC_ne n),sub_add_cancel]

def firstLog (p q : ℝ) (z : ℂ) := -(p:ℂ)*log z + (q:ℂ)*log (-z)
def Gsum (p q : ℝ) (n : ℕ) (z : ℂ) := Lroot p q (size n) z + Yroot p q (size n) z

lemma rho_complex (p q : ℝ) : Tendsto (fun n => (rho p q n:ℂ)) atTop (𝓝 1) := by
  simpa only [Function.comp_def,ofReal_one] using
    (continuous_ofReal.continuousAt.tendsto.comp (rho_lim p q))

theorem G_variation {p q : ℝ} {z : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z ≠ 0)
    (he : exp (-z) = -1) : Tendsto
    (fun n => kC n*(Gsum p q n z - (1-(rho p q n:ℂ)))) atTop (𝓝 (firstLog p q z)) := by
  have h := (left_variation hp hq hz).sub
    ((rho_complex p q).mul (left_variation hq hp (neg_ne_zero.mpr hz)))
  rw [one_mul,neg_mul (q:ℂ),sub_neg_eq_add] at h
  refine h.congr ?_
  intro n
  unfold Gsum Yroot rho width
  rw [he]
  ring

theorem G_zero {p q : ℝ} {z : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z ≠ 0)
    (he : exp (-z) = -1) : Tendsto (fun n => Gsum p q n z) atTop (𝓝 0) := by
  have hh := (left_limit hp hq hz).add
    (((rho_complex p q).mul_const (exp (-z))).mul (left_limit hq hp (neg_ne_zero.mpr hz)))
  rw [he,one_mul,mul_one,add_neg_cancel] at hh
  unfold Gsum Yroot
  simp only [he]
  exact hh

lemma outer_variation {p q : ℝ} {z : ℂ} {D : ℕ → ℂ} {d : ℂ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z ≠ 0) (he : exp (-z) = -1)
    (hd : Tendsto (fun n => kC n * D n) atTop (𝓝 d)) :
    Tendsto (fun n => kC n*(exp (D n) * Gsum p q n z - (1-(rho p q n:ℂ))))
      atTop (𝓝 (firstLog p q z)) := by
  have h := (G_variation hp hq hz he).add ((scaled_exp hd).mul (G_zero hp hq hz he))
  rw [mul_zero,add_zero] at h
  exact h.congr fun n => by ring

lemma firstLog_scale (p q : ℝ) {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    firstLog p q (r*z) - firstLog p q z = (q-p:ℂ)*Real.log r := by
  unfold firstLog
  rw [log_ofReal_mul hr hz,← mul_neg, log_ofReal_mul hr (neg_ne_zero.mpr hz)]
  ring

end BetaSplit
end
end

-- LogFrequency
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def oddMult (j : ℕ) : ℝ := 2*(j:ℝ)+1
lemma odd_ge_one (j : ℕ) : 1 ≤ oddMult j := by
  unfold oddMult
  linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma wave_odd (j : ℕ) {u : ℝ} (hu : wave u 1 = -1) :
    wave (oddMult j * u) 1 = -1 := by
  rw [show wave (oddMult j * u) 1 = wave u (↑(2*j+1:ℕ)) by
        unfold wave oddMult; push_cast; congr 1; ring,
      wave_nat u hu,pow_succ, Even.neg_pow (even_two_mul j),one_pow,one_mul]

lemma wave_lip (u t : ℝ) : ‖wave u t - 1‖ ≤ 2 * |u| * |t| := by
  have he : ‖(↑(u*t):ℂ)*I‖ = |u| * |t| := by
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul]
  rw [mul_assoc,← he]
  by_cases h : ‖(↑(u*t):ℂ)*I‖ ≤ 1
  · exact norm_exp_sub_one_le h
  exact (norm_sub_le (wave u t) 1).trans (by rw [norm_wave,norm_one]; linarith)

def diffKernel (u t : ℝ) : ℂ := (↑(t⁻¹) : ℂ)*(wave u t-1)
def J (u : ℝ) : ℂ := ∫ t in (0:ℝ)..1, diffKernel u t

lemma diff_bound (u t : ℝ) : ‖diffKernel u t‖ ≤ 2*|u| := by
  rw [diffKernel,norm_mul,norm_real,Real.norm_eq_abs,abs_inv]
  by_cases h : t = 0
  · simp [h]
  refine (mul_le_mul_of_nonneg_left (wave_lip u t) (by positivity : 0 ≤ |t|⁻¹)).trans_eq ?_
  have hh := (abs_pos.mpr h).ne'
  field_simp

lemma diff_meas (u : ℝ) : Measurable (diffKernel u) := by
  unfold diffKernel wave; fun_prop

lemma diff_int (u a b : ℝ) : IntervalIntegrable (diffKernel u) volume a b := by
  refine (intervalIntegrable_const (c:=2*|u|)).mono_fun (diff_meas u).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*|u|)]
  exact diff_bound u t

def osc (u t : ℝ) : ℂ := (↑(t⁻¹) : ℂ)*wave u t

lemma osc_int (u : ℝ) {d : ℝ} (hd : 1 ≤ d) : IntervalIntegrable (osc u) volume 1 d := by
  apply ContinuousOn.intervalIntegrable_of_Icc hd
  refine (continuous_ofReal.comp_continuousOn
    (continuousOn_id.inv₀ ?_)).mul (wave_cont u).continuousOn
  intro t ht
  exact (zero_lt_one.trans_le ht.1).ne'

lemma change_freq (u a b : ℝ) {k : ℝ} (hk : 0 < k) (w : ℝ → ℂ)
    (hw' : ∀ x, w (k*x) = w x) :
    (∫ t in a..b, (↑(t⁻¹) : ℂ) * (wave (k*u) t - w t)) =
    ∫ t in k*a..k*b, (↑(t⁻¹) : ℂ) * (wave u t - w t) := by
  rw [← intervalIntegral.smul_integral_comp_mul_left,real_smul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [hw',show wave u (k*t) = wave (k*u) t by unfold wave;rw [mul_left_comm,← mul_assoc]]
  rw [← mul_assoc,ofReal_inv,ofReal_inv,ofReal_mul]
  have h := ofReal_ne_zero.mpr hk.ne'
  rw [mul_inv,← mul_assoc,mul_inv_cancel₀ h,one_mul]

lemma J_scale (u : ℝ) {k : ℝ} (hk : 1 ≤ k) :
    J (k*u) - J u = (∫ t in (1:ℝ)..k, osc u t) - (Real.log k:ℂ) := by
  have h0 := zero_lt_one.trans_le hk
  have h := change_freq u 0 1 h0 (fun _ => 1) (fun _ => rfl)
  rw [mul_zero,mul_one] at h
  change J (k*u) = ∫ t in (0:ℝ)..k, diffKernel u t at h
  rw [h,J,intervalIntegral.integral_interval_sub_left (diff_int _ _ _) (diff_int _ _ _)]
  have hi : IntervalIntegrable (fun t => (↑(t⁻¹:ℝ):ℂ)) volume 1 k := by
    apply ContinuousOn.intervalIntegrable_of_Icc hk
    exact continuous_ofReal.comp_continuousOn (continuousOn_id.inv₀
      (fun t ht => (zero_lt_one.trans_le ht.1).ne'))
  unfold diffKernel
  simp only [mul_sub,mul_one]
  change (∫ t in (1:ℝ)..k, osc u t - (↑(t⁻¹):ℂ)) = _
  rw [intervalIntegral.integral_sub (osc_int u hk) hi,intervalIntegral.integral_ofReal,
    integral_inv_of_pos zero_lt_one h0,div_one]

lemma tail_scale (u : ℝ) (hu : wave u 1 = -1) (j : ℕ) :
    coeff (oddMult j * u) tail - coeff u tail = -(∫ t in (1:ℝ)..oddMult j, osc u t) := by
  let w := fun n : ℕ => (2*j+1)*n+j
  have hw : Tendsto w atTop atTop := tendsto_atTop_mono
    (fun n => by dsimp [w]; nlinarith : ∀ n, id n ≤ w n) tendsto_id
  have h₁ := (fold_lim _ (wave_odd j hu)).sub ((fold_lim u hu).comp hw)
  apply tendsto_nhds_unique h₁
  refine tendsto_const_nhds.congr fun n => ?_
  have h := change_freq u 1 (oddMult n) (zero_lt_one.trans_le (odd_ge_one j))
    (fun _ => 0) (fun _ => rfl)
  simp only [mul_one,sub_zero,show oddMult j * oddMult n = oddMult (w n) by
    unfold oddMult w; push_cast; ring] at h
  have eq (x : ℝ) (m : ℕ) : cutTail x m = ∫ t in (1:ℝ)..oddMult m, osc x t := by
    unfold cutTail oddMult osc; push_cast; rfl
  simp only [Function.comp_apply,eq]
  change _ = (∫ t in (1:ℝ)..oddMult n, (↑(t⁻¹) : ℂ) * wave (oddMult j*u) t) - _
  rw [h]
  have hi := intervalIntegral.integral_interval_sub_left (osc_int u (odd_ge_one (w n)))
    (osc_int u (odd_ge_one j))
  unfold osc at *
  linear_combination hi

theorem shift_log (u : ℝ) (hu : wave u 1 = -1) (j : ℕ) :
    J (oddMult j*u) - J u + (coeff (oddMult j*u) tail - coeff u tail) =
      -(Real.log (oddMult j):ℂ) := by
  rw [J_scale u (odd_ge_one j),tail_scale u hu j]
  ring

end BetaSplit
end
end

-- FrequencyUnique
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

theorem coeff_sq_summable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Summable (fun n : ℤ => ‖coeff (oddFreq n) f‖^2) := by
  let g : ℝ → ℂ := fun x => (f x : ℂ) * wave Real.pi x
  have hc : ContinuousOn g (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hf).mul (wave_cont _).continuousOn
  have hlp : MemLp g 2 (volume.restrict (Ioc 0 1)) := by
    have ha : IntegrableOn g (Ioc 0 1) volume := (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    apply (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr
    exact (hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz (n : ℤ) : fourierCoeffOn zero_lt_one g n = coeff (oddFreq (-n)) f := by
    rw [fourierCoeffOn_eq_integral,sub_zero,div_one,one_smul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [smul_eq_mul,fourier_coe_apply]
    simp only [g,wave,oddFreq,ofReal_mul,ofReal_neg,ofReal_intCast,ofReal_add,
      ofReal_ofNat,ofReal_one,Int.cast_neg,div_one]
    rw [mul_left_comm,← exp_add]
    congr 2
    ring
  have hs := (hasSum_sq_fourierCoeffOn zero_lt_one hlp).summable.comp_injective
    (neg_injective (G:=ℤ))
  simpa only [Function.comp_def,hz,neg_neg] using hs

def Flat (f : ℝ → ℝ) :=
  ∀ u : ℝ, u ∈ ({Real.pi,-Real.pi} : Set ℝ) → ∀ j : ℕ,
    coeff (oddMult j*u) f = coeff u f

lemma flat_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hh : Flat f) :
    ∀ n : ℤ, coeff (oddFreq n) f = 0 := by
  have h (u : ℝ) (hu : u ∈ ({Real.pi,-Real.pi} : Set ℝ))
      (i : ℕ → ℤ) (hi : Function.Injective i) (he : ∀ j, oddFreq (i j) = oddMult j*u) :
      ∀ j, coeff (oddFreq (i j)) f = 0 := by
    have hs := (coeff_sq_summable hf).comp_injective hi
    simp only [Function.comp_def,he,hh u hu] at hs
    have hz := (summable_const_iff _).mp hs
    have h0 : coeff u f = 0 := by simpa using hz
    intro j
    rw [he,hh u hu,h0]
  intro n
  by_cases hn : 0 ≤ n
  · have he := h Real.pi (by simp) (fun j => j) (by intro a b ha; dsimp at ha; omega)
      (fun j => by simp [oddFreq,oddMult]) n.toNat
    simpa [Int.toNat_of_nonneg hn] using he
  · have he := h (-Real.pi) (by simp) (fun j => -(j:ℤ)-1) (by intro a b ha; dsimp at ha; omega)
      (fun j => by simp [oddFreq,oddMult];ring) (-n-1).toNat
    have hm : -↑(-n-1).toNat - 1 = n := by omega
    rw [hm] at he
    exact he

def freqDiff (f : ℝ → ℝ) (u : ℝ) (j : ℕ) := coeff (oddMult j*u) f - coeff u f

lemma identify_differences {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (he : ∀ u : ℝ, u ∈ ({Real.pi,-Real.pi} : Set ℝ) →
      ∀ j : ℕ, freqDiff f u j = freqDiff g u j) : EqOn f g (Icc 0 1) := by
  have h : Flat (fun x => f x - g x) := by
    intro u hu j
    have hc (v : ℝ) : coeff v (fun x => f x - g x) = coeff v f - coeff v g := by
      simp only [coeff,ofReal_sub,sub_mul]
      exact intervalIntegral.integral_sub (coeff_integrable hf _) (coeff_integrable hg _)
    rw [hc,hc]
    specialize he u hu j
    unfold freqDiff at he
    linear_combination he
  intro x hx
  exact sub_eq_zero.mp (odd_unique_zero (hf.sub hg) (flat_zero (hf.sub hg) h) x hx)

lemma base_wave {u : ℝ} (hu : u ∈ ({Real.pi,-Real.pi} : Set ℝ)) : wave u 1 = -1 := by
  have h : wave Real.pi 1 = -1 := by rw [wave,mul_one,Complex.exp_pi_mul_I]
  rcases hu with rfl|hh
  · exact h
  rw [mem_singleton_iff] at hh
  rw [hh]; exact wave_neg_one h

def Jdiff (u : ℝ) (j : ℕ) := J (oddMult j*u) - J u

lemma variation_diff (p q u : ℝ) (hu : wave u 1 = -1) (j : ℕ) :
    freqDiff (variation p q) u j =
      (q-p:ℂ)*Real.log (oddMult j) - ((p:ℂ)*Jdiff u j - (q:ℂ)*Jdiff (-u) j) := by
  have hr : ContinuousOn (fun x => tail (1-x)) (Icc 0 1) :=
    tail_cont.comp (continuousOn_const.sub continuousOn_id)
      (fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩)
  unfold freqDiff variation Jdiff
  rw [coeff_linear tail_cont hr,coeff_linear tail_cont hr,coeff_reflect (wave_odd j hu),
      coeff_reflect hu,← mul_neg]
  linear_combination (p:ℂ) * shift_log u hu j - (q:ℂ) * shift_log (-u) (wave_neg_one hu) j

end BetaSplit
end
end

-- ShapeFourier
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

abbrev Int01 {X : Type} [NormedAddCommGroup X] (f : ℝ → X) :=
  IntervalIntegrable f volume 0 1

lemma shape_int {p : ℝ} (hp : 0 ≤ p) (v : ℕ → ℝ) (n : ℕ) : Int01 (shape p v n) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    unfold shape
    simp only [amp,zero_div,mul_zero,zero_mul]
    exact intervalIntegrable_const
  have hpos := div_pos h (wp n)
  exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p/width n - 1)).const_mul _

lemma as_complex {a : ℝ → ℝ} (ha : Int01 a) : Int01 (fun t => (a t : ℂ)) := by
  unfold Int01 at *
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at ha ⊢
  exact Integrable.ofReal ha

lemma coeff_int {a : ℝ → ℝ} (ha : Int01 a) (u : ℝ) : Int01 (fun t => (a t : ℂ)*wave u t) :=
  (as_complex ha).mul_continuousOn (wave_cont u).continuousOn

lemma coeff_add {a b : ℝ → ℝ} (ha : Int01 a) (hb : Int01 b) (u : ℝ) :
    coeff u (fun x => a x+b x) = coeff u a+coeff u b := by
  simp only [coeff,ofReal_add,add_mul]
  exact intervalIntegral.integral_add (coeff_int ha u) (coeff_int hb u)

lemma int_reflect {a : ℝ → ℝ} (ha : Int01 a) : Int01 (fun t => a (1-t)) := by
  simpa only [sub_self,sub_zero] using (ha.comp_sub_left 1).symm

lemma bounded_int {a : ℝ → ℝ} {C : ℝ} (ha : Measurable a)
    (hb : ∀ t ∈ Ioo (0:ℝ) 1, |a t| ≤ C) : Int01 a := by
  unfold Int01
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrable_const C).mono' ha.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hb t ht

def scaledDiff (p : ℝ) (v : ℕ → ℝ) (n : ℕ) (u t : ℝ) :=
  (↑(shape p v n t) : ℂ) * (wave u t - 1)

lemma scaledDiff_bound {p : ℝ} (hp : 0 ≤ p) {v : ℕ → ℝ} {n : ℕ} {C : ℝ}
    (h : |amp p v n| ≤ C) (u t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖scaledDiff p v n u t‖ ≤ C*(2*|u|) := by
  have hx := ht.1
  rw [scaledDiff,norm_mul,norm_real,Real.norm_eq_abs,shape,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx _)]
  refine (mul_le_mul_of_nonneg_left (wave_lip u t) (by positivity :
    0 ≤ |amp p v n| * t^(p/width n-1))).trans ?_
  rw [abs_of_pos hx, mul_mul_mul_comm,Real.rpow_sub_one hx.ne',
    div_mul_cancel₀ _ hx.ne']
  exact (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one hx.le ht.2 (div_nonneg hp (wp n).le))).trans
      (mul_le_mul_of_nonneg_right h (by positivity))

lemma scaledDiff_lim {p : ℝ} (hp : 0 ≤ p) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1)) (u : ℝ) :
    Tendsto (fun n => ∫ t in (0:ℝ)..1, scaledDiff p v n u t) atTop (𝓝 ((p:ℂ)*J u)) := by
  rw [J,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F:=fun n => scaledDiff p v n u) (fun _ => (|p|+1)*(2*|u|))
  · apply Eventually.of_forall
    intro n
    apply Measurable.aestronglyMeasurable
    unfold scaledDiff shape wave
    fun_prop
  · filter_upwards [(amp_limit p hv).abs.eventually (gt_mem_nhds
      (show |p| < |p|+1 by linarith))] with n hn
    rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun t ht => scaledDiff_bound hp hn.le u t ht
  · exact intervalIntegrable_const
  rw [uIoc_of_le zero_le_one]
  refine Eventually.of_forall fun t ht => ?_
  have hh := (shape_uniform_aux p hv ht.1).tendsto_at (show t ∈ Icc t 1 from ⟨le_rfl,ht.2⟩)
  have h := (continuous_ofReal.continuousAt.tendsto.comp hh).mul_const (wave u t - 1)
  simpa only [Function.comp_def,scaledDiff,ofReal_mul,diffKernel,mul_assoc] using h

lemma freq_shape {p : ℝ} (hp : 0 ≤ p) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1))
    (u : ℝ) (j : ℕ) : Tendsto (fun n => freqDiff (shape p v n) u j) atTop (𝓝 ((p:ℂ)*Jdiff u j)) := by
  unfold Jdiff
  rw [mul_sub]
  refine ((scaledDiff_lim hp hv (oddMult j*u)).sub (scaledDiff_lim hp hv u)).congr ?_
  intro n
  have h (w : ℝ) : (∫ t in (0:ℝ)..1, scaledDiff p v n w t) =
      coeff w (shape p v n) - (∫ t in (0:ℝ)..1, (shape p v n t:ℂ)) := by
    simp only [scaledDiff,mul_sub,mul_one]
    exact intervalIntegral.integral_sub (coeff_int (shape_int hp v n) w)
      (as_complex (shape_int hp v n))
  rw [h,h,sub_sub_sub_cancel_right];rfl

end BetaSplit
end
end

-- Sampling
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def zfreq (u : ℝ) := -(u:ℂ)*I

lemma zfreq_ne {u : ℝ} (h : 1 < |u|) : zfreq u ≠ 0 := by
  have hn := abs_pos.mp (zero_lt_one.trans h)
  exact mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hn)) I_ne_zero

lemma wf_exp (u : ℝ) : exp (-zfreq u) = wave u 1 := by
  simp only [wave,mul_one,zfreq,neg_mul,neg_neg]

lemma far_base {u : ℝ} (hu : u ∈ ({Real.pi,-Real.pi} : Set ℝ)) : 1 < |u| := by
  have h : 1 < Real.pi := by linarith [Real.two_le_pi]
  rcases hu with rfl|hh
  · simpa only [abs_of_pos Real.pi_pos]
  rw [mem_singleton_iff] at hh
  rwa [hh,abs_neg,abs_of_pos Real.pi_pos]

lemma far_odd {u : ℝ} (hu : 1 < |u|) (j : ℕ) : 1 < |oddMult j*u| := by
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le (odd_ge_one j))]
  exact hu.trans_le (le_mul_of_one_le_left (abs_nonneg _) (odd_ge_one _))

def Samples (p q : ℝ) (D : ℕ → ℂ → ℂ) (l r : ℕ → ℝ) (a : ℕ → ℝ → ℝ) :=
  ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| →
    rawFourier 1 (l n) (r n) (a n) u = exp (D n (zfreq u)) * Gsum p q n (zfreq u)

def CorrLimit (D : ℕ → ℂ → ℂ) :=
  ∀ u : ℝ, 1 < |u| → ∃ d : ℂ, Tendsto (fun n => kC n*D n (zfreq u)) atTop (𝓝 d)

lemma coeff_raw (l r u : ℝ) (a : ℝ → ℝ) (hu : wave u 1 = -1) :
    rawFourier 1 l r a u = coeff u a + (l:ℂ) - (r:ℂ) := by
  rw [rawFourier,hu,coeff,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,mul_neg_one,sub_eq_add_neg]

theorem sample_differences {p q u : ℝ} {D : ℕ → ℂ → ℂ} {l r : ℕ → ℝ} {a : ℕ → ℝ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : CorrLimit D) (hs : Samples p q D l r a)
    (hu : u ∈ ({Real.pi,-Real.pi} : Set ℝ)) (j : ℕ) :
    Tendsto (fun n => kC n*freqDiff (a n) u j) atTop (𝓝 ((q-p:ℂ)*Real.log (oddMult j))) := by
  have hv := far_base hu
  have hh (v : ℝ) (hv' : 1 < |v|) (hw : wave v 1 = -1) :
      Tendsto (fun n => kC n*(rawFourier 1 (l n) (r n) (a n) v - (1-(rho p q n:ℂ))))
      atTop (𝓝 (firstLog p q (zfreq v))) := by
    obtain ⟨d,h⟩ := hd v hv'
    refine (outer_variation hp hq (zfreq_ne hv') ((wf_exp _).trans hw) h).congr' ?_
    filter_upwards [hs] with n hn
    rw [hn v hv']
  have h := (hh _ (far_odd hv j) (wave_odd j (base_wave hu))).sub (hh u hv (base_wave hu))
  rw [show zfreq (oddMult j*u) = oddMult j * zfreq u by unfold zfreq;push_cast;ring,
     firstLog_scale p q (zfreq_ne hv) (zero_lt_one.trans_le (odd_ge_one j))] at h
  refine h.congr fun n => ?_
  rw [coeff_raw _ _ _ _ (wave_odd j (base_wave hu)),coeff_raw _ _ _ _ (base_wave hu)]
  unfold freqDiff
  ring

lemma coeff_scale {n : ℕ} {a g : ℝ → ℝ}
    (h : ∀ t ∈ Ioo (0:ℝ) 1, width n * a t = g t) (u : ℝ) :
    kC n * coeff u a = coeff u g := by
  unfold coeff
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [← h t ht,ofReal_mul,← mul_assoc]
  simp only [width,ofReal_natCast,kC]

lemma coeff_form {p q : ℝ} {a E : ℕ → ℝ → ℝ} {n : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, width n * a n t = shortForm p q (rho p q) E n t)
    (hi : Int01 (E n)) {u : ℝ} (hu : wave u 1 = -1) :
    kC n * coeff u (a n) = coeff u (shape p (fun _ => 1) n) -
      coeff (-u) (shape q (rho p q) n) + coeff u (E n) := by
  have hL := shape_int hp (fun _ => 1) n
  have hR := int_reflect (shape_int hq (rho p q) n)
  rw [coeff_scale ha]
  unfold shortForm
  rw [coeff_add (hL.add hR) hi,coeff_add hL hR,coeff_reflect hu,sub_eq_add_neg]

lemma form_diffs {p q : ℝ} {a E : ℕ → ℝ → ℝ} {n : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, width n * a n t = shortForm p q (rho p q) E n t)
    (hi : Int01 (E n)) {u : ℝ} (hu : wave u 1 = -1) (j : ℕ) :
    kC n * freqDiff (a n) u j -
    (freqDiff (shape p (fun _ => 1) n) u j - freqDiff (shape q (rho p q) n) (-u) j) =
      freqDiff (E n) u j := by
  unfold freqDiff
  rw [mul_sub,coeff_form hp hq ha hi (wave_odd j hu),coeff_form hp hq ha hi hu,mul_neg]
  ring

def Remainder (p q : ℝ) (a : ℕ → ℝ → ℝ) : Prop :=
  ∃ (E : ℕ → ℝ → ℝ) (e : ℝ → ℝ) (C : ℝ), 0 < C ∧
    (∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, width n*a n t = shortForm p q (rho p q) E n t) ∧
    (∀ᶠ n in atTop, Measurable (E n)) ∧
    (∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, |E n t| ≤ C) ∧
    ContinuousOn e (Icc 0 1) ∧
    (∀ d : ℝ, 0 < d → TendstoUniformlyOn E e atTop (safe p q d))

theorem short_verified {p q : ℝ} {D : ℕ → ℂ → ℂ} {l r : ℕ → ℝ} {a : ℕ → ℝ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : CorrLimit D) (hs : Samples p q D l r a)
    (h : Remainder p q a) : ShortData p q a := by
  obtain ⟨E,e,C,hc,ha,hm,hb,he,hl⟩ := h
  have ht (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) : Tendsto (fun n => E n t) atTop (𝓝 (e t)) :=
    (hl _ (lt_min h.1 (one_sub_in h).1)).tendsto_at
      ⟨h, fun _ => min_le_left _ _, fun _ => min_le_right _ _⟩
  have hlim (u : ℝ) := coeff_dominated hm hb ht u
  have heq : EqOn e (variation p q) (Icc 0 1) := by
    apply identify_differences he (variation_cont p q)
    intro u hu j
    have ha' := sample_differences hp hq hd hs hu j
    have hL := freq_shape hp tendsto_const_nhds u j
    have hR := freq_shape hq (rho_lim p q) (-u) j
    have hf : Tendsto (fun n => freqDiff (E n) u j) atTop
        (𝓝 (freqDiff (variation p q) u j)) := by
      rw [variation_diff p q u (base_wave hu) j]
      refine (ha'.sub (hL.sub hR)).congr' ?_
      filter_upwards [ha,hm,hb] with n hn hm' hb'
      exact form_diffs hp hq hn (bounded_int hm' hb') (base_wave hu) j
    exact tendsto_nhds_unique ((hlim _).sub (hlim _)) hf
  refine short_from_correction hp hq (rho_lim p q) hc ha hm hb he hl ?_
  intro m
  have hcoeff : coeff (oddFreq m) e = coeff (oddFreq m) (variation p q) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    dsimp only
    rw [heq hx]
  have ht' := (hlim (oddFreq m)).sub (match_tail_limit p q _ (wave_one m))
  rw [hcoeff,sub_self] at ht'
  exact ht'

end BetaSplit
end
end

-- Half
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def edgeExponent (p : ℝ) (n : ℕ) := p*(1-1/width n)

end BetaSplit
end
end

-- Join
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def cTerm (u v : ℝ) : ℂ := -v*(1+(u:ℂ))
def dTerm (u v : ℝ) : ℂ :=
  (v:ℂ)*(v-1:ℂ)*(1+(u:ℂ))*(2+(u:ℂ))/2 - (cTerm u v)^2/2
def ell (z : ℂ) := log (2+exp z)
def Tmodel (p q : ℝ) (n : ℕ) (w : ℂ) :=
  exp ((-(p:ℂ)*log w + (cTerm p q/w)*(kC n)⁻¹ + (dTerm p q/w^2)*(kC n)⁻¹^2) * (kC n)⁻¹)
def Hsum (p q : ℝ) (n : ℕ) (z : ℂ) :=
  Tmodel p q n (ell z) + (rho p q n:ℂ) * exp (-z) * Tmodel q p n (ell (-z))
def jump (p q : ℝ) (n : ℕ) (z : ℂ) := log (Gsum p q n z/Hsum p q n z)
def jumpFirst (p q : ℝ) (z : ℂ) :=
  ((-(p:ℂ)*log z - (-(p:ℂ)*log (ell z))) +
    exp (-z) * (-(q:ℂ)*log (-z) - (-(q:ℂ)*log (ell (-z))))) / (1+exp (-z))

lemma T_variation (p q : ℝ) (w : ℂ) :
    Tendsto (fun n => kC n*(Tmodel p q n w-1)) atTop (𝓝 (-(p:ℂ)*log w)) := by
  unfold Tmodel
  apply scaled_exp
  have h := (((kC_inv.const_mul (cTerm p q / w)).const_add (-(p:ℂ)*log w)).add
    ((kC_inv.pow 2).const_mul (dTerm p q/w^2)))
  norm_num only [mul_zero,add_zero,zero_pow] at h
  refine h.congr fun n => ?_
  have hn := kC_ne n
  rw [← mul_assoc,mul_comm (kC n),mul_assoc,mul_inv_cancel₀ hn,mul_one]

lemma T_limit (p q : ℝ) (w : ℂ) :
    Tendsto (fun n => Tmodel p q n w) atTop (𝓝 1) := by
  have h := (kC_inv.mul (T_variation p q w)).add_const 1
  rw [zero_mul,zero_add] at h
  exact h.congr fun n => by rw [inv_mul_cancel_left₀ (kC_ne n),sub_add_cancel]

lemma H_limit (p q : ℝ) (z : ℂ) :
    Tendsto (fun n => Hsum p q n z) atTop (𝓝 (1+exp (-z))) := by
  have h := (T_limit p q (ell z)).add
    (((rho_complex p q).mul_const (exp (-z))).mul (T_limit q p (ell (-z))))
  rw [one_mul,mul_one] at h
  exact h

lemma G_limit {p q : ℝ} {z : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z ≠ 0) :
    Tendsto (fun n => Gsum p q n z) atTop (𝓝 (1+exp (-z))) := by
  have h := (left_limit hp hq hz).add
    (((rho_complex p q).mul_const (exp (-z))).mul (left_limit hq hp (neg_ne_zero.mpr hz)))
  rw [one_mul,mul_one] at h
  exact h

lemma scaled_log {g : ℕ → ℂ} {a : ℂ} (hg : Tendsto g atTop (𝓝 1))
    (ht : Tendsto (fun n => kC n * (g n-1)) atTop (𝓝 a)) :
    Tendsto (fun n => kC n * log (g n)) atTop (𝓝 a) := by
  have h := hasDerivAt_log one_mem_slitPlane
  have hd := (continuousAt_dslope_same.mpr h.differentiableAt).tendsto.comp hg
  rw [dslope_same,h.deriv,inv_one] at hd
  have he := ht.mul hd
  rw [mul_one] at he
  refine he.congr fun n => ?_
  rw [Function.comp_apply,mul_assoc,← smul_eq_mul (g n-1),sub_smul_dslope,log_one,sub_zero]

theorem jump_limit {p q : ℝ} {z : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hz : z ≠ 0) (hne : 1+exp (-z) ≠ 0) :
    Tendsto (fun n => kC n * jump p q n z) atTop (𝓝 (jumpFirst p q z)) := by
  have hL := (left_variation hp hq hz).sub (T_variation p q (ell z))
  have hR := (left_variation hq hp (neg_ne_zero.mpr hz)).sub (T_variation q p (ell (-z)))
  have hρ := (rho_complex p q).mul_const (exp (-z))
  rw [one_mul] at hρ
  have hh := H_limit p q z
  have h0 := (G_limit hp hq hz).div hh hne
  rw [div_self hne] at h0
  apply scaled_log h0
  have h := (hL.add (hρ.mul hR)).div hh hne
  refine h.congr' ?_
  filter_upwards [hh.eventually (isOpen_ne.mem_nhds hne)] with n hn
  simp only [Pi.div_apply]
  change Hsum p q n z ≠ 0 at hn
  rw [div_sub_one hn,← mul_div_assoc]
  congr 1
  unfold Hsum Gsum Yroot rho width
  ring

def line (c x : ℝ) := (x:ℂ)+(c:ℂ)*I

lemma line_ne {c : ℝ} (hc : |c| = 3/4) (x : ℝ) : line c x ≠ 0 := by
  intro h
  have e := congrArg Complex.im h
  simp [line] at e
  rw [e,abs_zero] at hc
  norm_num at hc

lemma near_real_ne {z : ℂ} (hz : |z.im| < 1) : 1 + exp (-z) ≠ 0 := by
  have h0 := abs_lt.mp hz
  have h1 := Real.cos_pos_of_mem_Ioo (x:=(-z).im)
    (by rw [neg_im]; constructor <;> linarith [h0.1,h0.2,Real.two_le_pi])
  intro h
  have he := congrArg Complex.re h
  rw [add_re,one_re,exp_re,zero_re] at he
  linarith [mul_pos (Real.exp_pos (-z).re) h1]

end BetaSplit
end
end

-- Correction
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def cauchy (f : ℂ → ℂ) (c : ℝ) (z : ℂ) :=
  ∫ x : ℝ, f (line c x) / (line c x-z)
def correction (p q : ℝ) (n : ℕ) (z : ℂ) :=
  (cauchy (jump p q n) (-3/4) z - cauchy (jump p q n) (3/4) z) / (2*Real.pi*I)
def JumpBound (p q : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ c : ℝ, |c| = 3/4 → ∀ x : ℝ,
    ‖kC n*jump p q n (line c x)‖ ≤ C * (1+x^2)⁻¹

lemma U_meas (p q : ℝ) : Measurable (U p q) := by
  unfold U
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right (f:=kernelU p q)
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry kernelU
  fun_prop

lemma jump_meas (p q : ℝ) (n : ℕ) : Measurable (jump p q n) := by
  have h := U_meas p q
  have h' := U_meas q p
  unfold jump Gsum Hsum Yroot Lroot endpointRoot Tmodel ell
  fun_prop

lemma line_gap {c u : ℝ} (hc : |c| = 3/4) (hu : 1 < |u|) (x : ℝ) :
    1/4 ≤ ‖line c x-zfreq u‖ := by
  apply le_trans _ (abs_im_le_norm _)
  simp only [line,zfreq,sub_im,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,neg_re,sub_neg_eq_add]
  have h := abs_add_le (c+u) (-c)
  rw [add_right_comm,add_neg_cancel,zero_add,abs_neg] at h
  linarith

theorem cauchy_limit {p q c u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hb : JumpBound p q) (hc : |c| = 3/4) (hu : 1 < |u|) :
    Tendsto (fun n => kC n * cauchy (jump p q n) c (zfreq u)) atTop
      (𝓝 (cauchy (jumpFirst p q) c (zfreq u))) := by
  obtain ⟨C,hC,hb⟩ := hb
  unfold cauchy
  simp only [← integral_const_mul, ← mul_div_assoc]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => 4*C*(1+x^2)⁻¹)
  · apply Eventually.of_forall
    intro n
    have hj := jump_meas p q n
    apply Measurable.aestronglyMeasurable
    unfold line; fun_prop
  · filter_upwards [hb] with n hn
    apply Eventually.of_forall
    intro x
    have hg := line_gap hc hu x
    rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖line c x-zfreq u‖)]
    have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ 4*C*(1+x^2)⁻¹ by positivity)
    linarith only [h,hn c hc x]
  · exact integrable_inv_one_add_sq.const_mul _
  apply Eventually.of_forall
  intro x
  have hs : |(line c x).im| < 1 := by simp [line,hc];norm_num
  exact (jump_limit hp hq (line_ne hc x) (near_real_ne hs)).div_const _

theorem correction_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hb : JumpBound p q) : CorrLimit (correction p q) := by
  intro u hu
  have h := ((cauchy_limit hp hq hb (by norm_num : |(-3:ℝ)/4| = 3/4) hu).sub
    (cauchy_limit hp hq hb (by norm_num : |(3:ℝ)/4| = 3/4) hu)).div_const (2*Real.pi*I)
  exact ⟨_,h.congr fun n => by rw [correction,mul_div_assoc',mul_sub]⟩

end BetaSplit
end
end

-- Explicit
section
open Complex MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace BetaSplit

def innerCorr (p q : ℝ) (n : ℕ) (z : ℂ) :=
  (cauchy (jump p q n) (-5/4) z - cauchy (jump p q n) (5/4) z) / (2*Real.pi*I)
def insideA (p q : ℝ) (n : ℕ) (z : ℂ) :=
  Hsum p q n z * exp (innerCorr p q n z)
def outsideA (p q : ℝ) (n : ℕ) (z : ℂ) :=
  exp (correction p q n z) * Gsum p q n z
def outsideB (p q : ℝ) (n : ℕ) (z : ℂ) :=
  outerB (size n) z (correction p q n z)
    (Lroot p q (size n) z) (Yroot p q (size n) z)

def trialA (p q : ℝ) (n : ℕ) (u : ℝ) :=
  if 1 < |u| then outsideA p q n (zfreq u) else insideA p q n (zfreq u)

def trialB (p q : ℝ) (n : ℕ) (u : ℝ) :=
  if 1 < |u| then outsideB p q n (zfreq u) else
    rawFourier (width n) 0 0 (betaWeight p q (width n)) u / insideA p q n (zfreq u)

def cesaro (F : ℝ → ℂ) (x : ℝ) (m : ℕ) :=
  (∫ u : ℝ in -(m:ℝ)..m,
      (1 - (|u|/(m:ℝ))) * (F u * wave (-u) x).re) / (2*Real.pi)
def inverseAt (F : ℝ → ℂ) (x : ℝ) :=
  if h : ∃ t, Tendsto (cesaro F x) atTop (𝓝 t) then h.choose else 0

lemma inverseAt_of_tendsto {F : ℝ → ℂ} {x t : ℝ}
    (h : Tendsto (cesaro F x) atTop (𝓝 t)) : inverseAt F x = t := by
  have h' : ∃ c, Tendsto (cesaro F x) atTop (𝓝 c) := ⟨_,h⟩
  rw [inverseAt,dif_pos h']
  exact tendsto_nhds_unique h'.choose_spec h

def aDens (p q : ℝ) (n : ℕ) :=
  (Ioo (0:ℝ) 1).indicator (inverseAt (trialA p q n))
def bDens (p q : ℝ) (n : ℕ) :=
  (Ioo (0:ℝ) (width n-1)).indicator (inverseAt (trialB p q n))
def atomL (p : ℝ) (_n : ℕ) : ℝ := if p = 0 then 1 else 0
def atomR (p q : ℝ) (n : ℕ) : ℝ := if q = 0 then rho p q n else 0

lemma left_mass_nn (p : ℝ) (n : ℕ) : 0 ≤ atomL p n := by unfold atomL;split <;> norm_num
lemma right_mass_nn (p q : ℝ) (n : ℕ) : 0 ≤ atomR p q n := by
  unfold atomR
  split
  · exact (rho_pos _ _ _).le
  exact le_rfl

lemma exterior_product {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ)
    {v : ℝ} (hv : 1 < v) :
    trialA p q n v * trialB p q n v =
    rawFourier (width n) 0 0 (betaWeight p q (width n)) v := by
  have hv0 : 0 < v := by linarith
  have h : 1 < |v| := hv.trans_le (le_abs_self v)
  rw [trialA,trialB,if_pos h,if_pos h,outsideA,outsideB,Gsum]
  change outerA _ _ _ * outerB _ _ _ _ _ = _
  rw [product_outer (even_size n),zfreq,left_power (wp n) hv0,right_power hp hq (wp n) hv0,
    ray_identity hp hq (width_gt n).le hv0]
  have hz := zfreq_ne h
  unfold zfreq at hz
  rw [div_eq_iff hz]
  unfold width
  linear_combination ((v:ℂ) * (ray p q (size n) v 0 - ray p q (size n) v (size n))) * Complex.I_mul_I

theorem product_on_positive {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ)
    {v : ℝ} (hv : 0 < v) (hne : v ≤ 1 → insideA p q n (zfreq v) ≠ 0) :
    trialA p q n v * trialB p q n v =
    rawFourier (width n) 0 0 (betaWeight p q (width n)) v := by
  by_cases h : 1 < v
  · exact exterior_product hp hq n h
  rw [trialA,trialB,abs_of_pos hv,if_neg h,if_neg h,mul_div_cancel₀ _ (hne (le_of_not_gt h))]

end BetaSplit
end
end

-- Nonvanish
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

lemma strip_cos {z : ℂ} (hz : |z.im| ≤ 5/4) : 0 < Real.cos z.im := by
  have h := abs_le.mp hz
  exact Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [h.1,h.2,Real.pi_gt_three])

lemma ell_lower {z : ℂ} (hz : |z.im| ≤ 5/4) : Real.log 2 ≤ ‖ell z‖ := by
  have h := mul_pos (Real.exp_pos z.re) (strip_cos hz)
  apply le_trans _ (re_le_norm _)
  rw [ell,log_re]
  apply Real.log_le_log (by norm_num)
  apply le_trans _ (re_le_norm _)
  rw [add_re,exp_re]
  norm_num;linarith

def modelArg (p q : ℝ) (n : ℕ) (w : ℂ) :=
  (-(p:ℂ)*log w + cTerm p q/w*(kC n)⁻¹ + dTerm p q/w^2*(kC n)⁻¹^2) * (kC n)⁻¹

def rad (p q : ℝ) (n : ℕ) :=
  (|p| * Real.pi + (‖cTerm p q‖/Real.log 2)*(width n)⁻¹ +
      (‖dTerm p q‖/(Real.log 2)^2)*(width n)⁻¹^2) * (width n)⁻¹

lemma rad_lim (p q : ℝ) : Tendsto (rad p q) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => (width n)⁻¹) atTop (𝓝 0) :=
    width_tendsto.inv_tendsto_atTop
  have hu := (((hi.const_mul (‖cTerm p q‖/Real.log 2)).const_add (|p| * Real.pi)).add
    ((hi.pow 2).const_mul (‖dTerm p q‖/(Real.log 2)^2))).mul hi
  rw [mul_zero] at hu
  exact hu

private lemma ofReal_mul_im (x : ℝ) (z : ℂ) : ((x:ℂ)*z).im = x*z.im := by simp [mul_im]
private lemma mul_ofReal_im (z : ℂ) (x : ℝ) : (z*x).im = z.im*x := by simp [mul_im]
private lemma ofReal_mul_re (x : ℝ) (z : ℂ) : ((x:ℂ)*z).re = x*z.re := by simp [mul_re]

lemma arg_est (p q : ℝ) (n : ℕ) {w : ℂ} (hw : Real.log 2 ≤ ‖w‖) :
    |(modelArg p q n w).im| ≤ rad p q n := by
  have h0 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h1 : |(-(p:ℂ)*log w).im| ≤ |p| * Real.pi := by
    rw [neg_mul,neg_im,abs_neg,ofReal_mul_im,log_im,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)
  have h2 : |(cTerm p q / w).im| ≤ ‖cTerm p q‖/Real.log 2 := by
    apply le_trans (abs_im_le_norm _)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) h0 hw
  have h3 : |(dTerm p q / w^2).im| ≤ ‖dTerm p q‖/(Real.log 2)^2 := by
    apply le_trans (abs_im_le_norm _)
    rw [norm_div,norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by gcongr)
  have hn : (kC n)⁻¹ = (↑((width n)⁻¹):ℂ) := by simp [kC,width]
  have hk := inv_pos.mpr (wp n)
  unfold modelArg rad
  rw [hn,← ofReal_pow,mul_ofReal_im,add_im,add_im,mul_ofReal_im,mul_ofReal_im,
    abs_mul,abs_of_pos hk]
  apply mul_le_mul_of_nonneg_right _ hk.le
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_right h2 hk.le
  rw [abs_mul,abs_of_pos (pow_pos hk _)]
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

lemma exp_pos_small {z : ℂ} (h : |z.im| < 3/2) : 0 < (exp z).re := by
  rw [exp_re]
  have h' := abs_lt.mp h
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    (by constructor <;> linarith [h'.1,h'.2,Real.pi_gt_three]))

theorem H_pos (p q : ℝ) : ∀ᶠ n in atTop, ∀ z : ℂ, |z.im| ≤ 5/4 → 0 < (Hsum p q n z).re := by
  filter_upwards [(rad_lim p q).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (rad_lim q p).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n h1 h2
  intro z hz
  have hz' : |(-z).im| ≤ 5/4 := by rwa [neg_im,abs_neg]
  have ha := (arg_est p q n (ell_lower hz)).trans_lt h1
  have hb := (arg_est q p n (ell_lower hz')).trans_lt h2
  have ha' := exp_pos_small (show |(modelArg p q n (ell z)).im| < 3/2 by linarith)
  have hb' := exp_pos_small (show |(-z+modelArg q p n (ell (-z))).im| < 3/2 by
    rw [add_im]
    exact (abs_add_le _ _).trans_lt (by linarith))
  change 0 < (exp (modelArg p q n (ell z)) +
    (rho p q n:ℂ) * exp (-z) * exp (modelArg q p n (ell (-z)))).re
  rw [add_re,mul_assoc,ofReal_mul_re,← exp_add]
  exact add_pos ha' (mul_pos (rho_pos p q n) hb')

theorem inner_ne (p q : ℝ) : ∀ᶠ n in atTop, ∀ z : ℂ, |z.im| ≤ 5/4 →
    insideA p q n z ≠ 0 := by
  filter_upwards [H_pos p q] with n hn
  intro z hz
  exact mul_ne_zero (fun h => (hn z hz).ne' (by rw [h,zero_re])) (exp_ne_zero _)

theorem exact_positive_axis {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ v : ℝ, 0 < v → trialA p q n v * trialB p q n v =
      rawFourier (width n) 0 0 (betaWeight p q (width n)) v := by
  filter_upwards [inner_ne p q] with n hn
  intro v hv
  apply product_on_positive hp hq n hv
  intro h
  apply hn
  rw [zfreq,mul_I_im,neg_re,ofReal_re,abs_neg,abs_of_pos hv]
  linarith

end BetaSplit
end
end

-- Reflection
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma rho_flip (p q : ℝ) (n : ℕ) : rho q p n = (rho p q n)⁻¹ := by
  have hh : logRatio q p = -logRatio p q := by
    unfold logRatio
    rw [← Real.log_inv,inv_div]
  unfold rho rhoK
  rw [hh,← Real.exp_neg]
  congr 1; ring

def swapScale (p q : ℝ) (n : ℕ) (z : ℂ) := (rho q p n:ℂ) * exp (-z)
lemma scale_ne (p q : ℝ) (n : ℕ) (z : ℂ) : swapScale p q n z ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr (rho_pos _ _ _).ne') (exp_ne_zero _)

lemma scale_cancel (p q : ℝ) (n : ℕ) (z : ℂ) :
    swapScale p q n z * swapScale q p n (-z) = 1 := by
  unfold swapScale
  rw [rho_flip p q n,ofReal_inv,neg_neg,exp_neg]
  have h := ofReal_ne_zero.mpr (rho_pos p q n).ne'
  have he := exp_ne_zero z
  field_simp

lemma G_flip (p q : ℝ) (n : ℕ) (z : ℂ) :
    Gsum q p n z = swapScale p q n z * Gsum p q n (-z) := by
  change Lroot q p (size n) z + swapScale p q n z * Lroot p q (size n) (-z) =
    _ * (Lroot p q (size n) (-z) + swapScale q p n (-z) * Lroot q p (size n) (- -z))
  rw [neg_neg,mul_add,← mul_assoc,scale_cancel,one_mul,add_comm]

lemma H_flip (p q : ℝ) (n : ℕ) (z : ℂ) :
    Hsum q p n z = swapScale p q n z * Hsum p q n (-z) := by
  change Tmodel q p n (ell z) + swapScale p q n z * Tmodel p q n (ell (-z)) =
    _ * (Tmodel p q n (ell (-z)) + swapScale q p n (-z) * Tmodel q p n (ell (- -z)))
  rw [neg_neg,mul_add,← mul_assoc,scale_cancel,one_mul,add_comm]

lemma jump_flip (p q : ℝ) (n : ℕ) (z : ℂ) : jump q p n z = jump p q n (-z) := by
  unfold jump
  rw [G_flip p q n z,H_flip p q n z,mul_div_mul_left _ _ (scale_ne _ _ _ _)]

lemma cauchy_flip (p q : ℝ) (n : ℕ) (c : ℝ) (z : ℂ) :
    cauchy (jump q p n) c z = -cauchy (jump p q n) (-c) (-z) := by
  unfold cauchy
  rw [← integral_neg_eq_self (fun x => jump q p n (line c x) / (line c x-z)) volume,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [jump_flip p q,show -(line c (-x)) = line (-c) x by unfold line;push_cast;ring,
    show line c (-x) - z = -(line (-c) x - -z) by unfold line;push_cast;ring,div_neg]

lemma branch_flip (p q : ℝ) (n : ℕ) (z : ℂ) :
    insideA q p n z = swapScale p q n z * insideA p q n (-z) ∧
    correction q p n z = correction p q n (-z) := by
  have h (c : ℝ) :
      cauchy (jump q p n) (-c) z - cauchy (jump q p n) c z =
      cauchy (jump p q n) (-c) (-z) - cauchy (jump p q n) c (-z) := by
    rw [cauchy_flip p q n (-c),cauchy_flip p q n c,neg_neg,neg_sub_neg]
  constructor
  · unfold insideA innerCorr
    rw [H_flip p q n z,neg_div,h (5/4),mul_assoc]
  unfold correction
  rw [neg_div,h (3/4)]

lemma geom_flip {N : ℕ} (hn : 1 ≤ N) (he : Even N) (z D L Y s : ℂ) :
    outerB N z D (s*Y) (s*L) = s^(N-1)*outerB N (-z) D L Y := by
  have ho : Odd (N-1) := Nat.Even.sub_odd hn he odd_one
  have hh : (∑ j ∈ Finset.range N, (-(s*L))^j * (s*Y)^(N-1-j)) =
      -(s^(N-1)) * ∑ j ∈ Finset.range N, (-Y)^j * L^(N-1-j) := by
    rw [← Finset.sum_range_reflect (fun j => (-(s*L))^j * (s*Y)^(N-1-j)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hc : N-1-(N-1-j) = j := by omega
    have hd : N-1-j+j=N-1 := by omega
    rw [hc,show s*Y=(-s)*(-Y) by ring,← neg_mul s L,mul_pow,mul_pow]
    rw [show -(s^(N-1))=(-s)^(N-1) by rw [ho.neg_pow]]
    conv_rhs => lhs; rw [← hd,pow_add]
    ring
  unfold outerB
  rw [hh,div_neg]
  ring

lemma outerB_flip (p q : ℝ) (n : ℕ) (z : ℂ) :
    outsideB q p n z = (swapScale p q n z)^(size n-1)*outsideB p q n (-z) := by
  have hn : 1 ≤ size n := by unfold size;omega
  have hL : Lroot q p (size n) z = swapScale p q n z * Yroot p q (size n) (-z) := by
    change _ = swapScale p q n z * (swapScale q p n (-z) * Lroot q p (size n) (- -z))
    rw [neg_neg,← mul_assoc,scale_cancel,one_mul]
  unfold outsideB
  rw [(branch_flip p q n z).2,hL]
  exact geom_flip hn (even_size n) _ _ _ _ _

end BetaSplit
end
end

-- Mirror
section
open Set MeasureTheory Complex Filter Topology
noncomputable section
namespace BetaSplit

lemma weight_flip {p q K x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 < K) (hx : x ∈ Ioo 0 K) :
    betaWeight q p K (K-x) = (Real.Gamma (1+p) / Real.Gamma (1+q) * K^(q-p)) *
      betaWeight p q K x := by
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < 1+p)
  have hg' := Real.Gamma_pos_of_pos (by linarith : 0 < 1+q)
  have hpk := Real.rpow_pos_of_pos hk p
  have hqk := Real.rpow_pos_of_pos hk q
  have ha : 1-(K-x)/K=x/K := by field_simp;ring
  have hb : 1-x/K=(K-x)/K := by field_simp
  unfold betaWeight
  rw [ha,hb,Real.div_rpow hx.1.le hk.le,Real.div_rpow (sub_nonneg.mpr hx.2.le) hk.le,
    Real.rpow_sub hk]
  field_simp

lemma wave_scale (v : ℝ) (m : ℕ) : wave v 1 ^ m = wave v m := by
  unfold wave
  rw [← exp_nat_mul]
  push_cast
  congr 1;ring

lemma wave_reflect (v d t : ℝ) :
    wave v (d-t) = wave v d * wave (-v) t := by
  rw [sub_eq_add_neg,wave_add]
  unfold wave
  rw [mul_neg,neg_mul]

lemma raw_flip {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (v : ℝ) :
    rawFourier (width n) 0 0 (betaWeight q p (width n)) v =
      (swapScale p q n (zfreq v))^(size n) *
      rawFourier (width n) 0 0 (betaWeight p q (width n)) (-v) := by
  let K := width n
  have hk : 0 < K := wp n
  let f (t : ℝ) := (betaWeight q p K t:ℂ)*wave v t
  have hi := intervalIntegral.integral_comp_sub_left (a:=0) (b:=K) f K
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le hk.le,
    intervalIntegral.integral_of_le hk.le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at hi
  have hm : swapScale p q n (zfreq v) ^ size n =
      (↑(Real.Gamma (1+p)/Real.Gamma (1+q)*K^(q-p)):ℂ) * wave v K := by
    rw [swapScale,wf_exp,mul_pow,wave_scale,← ofReal_pow]
    exact congrArg (fun r : ℝ => (r:ℂ)*wave v K) (rho_pow hq hp hk)
  simp only [rawFourier,ofReal_zero,add_zero,zero_mul]
  rw [hm,← integral_const_mul]
  refine hi.symm.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only [f]
  rw [weight_flip hp hq hk hx,wave_reflect,ofReal_mul]
  unfold K;ring

lemma trialB_flip {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (v : ℝ) :
    trialB q p n v = swapScale p q n (zfreq v) ^ (size n-1)*trialB p q n (-v) := by
  have hv : zfreq (-v) = -zfreq v := by unfold zfreq;push_cast;ring
  unfold trialB
  rw [abs_neg,hv]
  by_cases h : 1 < |v|
  · rw [if_pos h,if_pos h,outerB_flip p q]
  rw [if_neg h,if_neg h,raw_flip hp hq,(branch_flip p q n (zfreq v)).1]
  have hn : 1 ≤ size n := by unfold size;omega
  have hs := scale_ne p q n (zfreq v)
  have he (a : ℂ) : a^size n = a^(size n-1)*a := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [he]
  rw [mul_comm (_^(size n-1)),mul_assoc,mul_div_mul_left _ _ hs,mul_div_assoc]

def refMass (p q : ℝ) (n : ℕ) := rho q p n ^ (size n-1)
lemma refMass_pos (p q : ℝ) (n : ℕ) : 0 < refMass p q n := pow_pos (rho_pos _ _ _) _

lemma trialB_wave {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (v : ℝ) :
    trialB q p n v = (refMass p q n:ℂ) * wave v (width n-1) * trialB p q n (-v) := by
  have hn : 1 ≤ size n := by unfold size;omega
  rw [trialB_flip hp hq,swapScale,wf_exp,mul_pow,wave_scale,refMass,ofReal_pow,
    Nat.cast_sub hn,Nat.cast_one,width]

lemma cesaro_flip {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (x : ℝ) (m : ℕ) :
    cesaro (trialB q p n) (width n-1-x) m = refMass p q n * cesaro (trialB p q n) x m := by
  let f (u : ℝ) := (1 - |u| /(m:ℝ)) * (trialB p q n u * wave (-u) x).re
  have hi := intervalIntegral.integral_comp_neg (a:=-(m:ℝ)) (b:=(m:ℝ)) f
  rw [neg_neg] at hi
  unfold cesaro
  rw [← mul_div_assoc,← hi,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [f]
  rw [trialB_wave hp hq n u,abs_neg,neg_neg]
  have h : wave u (width n-1)*wave (-u) (width n-1-x) = wave u x := by
    unfold wave
    rw [← exp_add]
    push_cast
    congr 1
    ring
  rw [mul_assoc,mul_assoc,mul_left_comm (wave u (width n-1)),h]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  ring

theorem b_flip {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) (width n-1)) :
    bDens q p n (width n-1-x) = refMass p q n * bDens p q n x := by
  have hx' : width n-1-x ∈ Ioo (0:ℝ) (width n-1) :=
    ⟨sub_pos.mpr hx.2,by linarith [hx.1]⟩
  rw [bDens,bDens,indicator_of_mem hx',indicator_of_mem hx]
  by_cases h : ∃ t, Tendsto (cesaro (trialB p q n) x) atTop (𝓝 t)
  · obtain ⟨t,ht⟩ := h
    rw [inverseAt_of_tendsto ht]
    exact inverseAt_of_tendsto ((ht.const_mul _).congr fun m => (cesaro_flip hp hq n x m).symm)
  have h' : ¬ ∃ t, Tendsto (cesaro (trialB q p n) (width n-1-x)) atTop (𝓝 t) := by
    rintro ⟨t,ht⟩
    apply h
    refine ⟨_,(ht.const_mul (refMass p q n)⁻¹).congr ?_⟩
    intro m
    rw [cesaro_flip hp hq,inv_mul_cancel_left₀ (refMass_pos _ _ _).ne']
  rw [inverseAt,inverseAt,dif_neg h',dif_neg h,mul_zero]

end BetaSplit
end
end

-- Measurability
section
open Set MeasureTheory Complex Filter Topology
noncomputable section
namespace BetaSplit

lemma cauchy_meas {f : ℂ → ℂ} (hf : Measurable f) (c : ℝ) : Measurable (cauchy f c) := by
  unfold cauchy
  exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (f:=fun z : ℂ => fun x : ℝ => f (line c x) / (line c x - z))
    (by apply Measurable.stronglyMeasurable;unfold Function.uncurry line;fun_prop))

lemma inside_meas (p q : ℝ) (n : ℕ) : Measurable (insideA p q n) := by
  have h := cauchy_meas (jump_meas p q n)
  unfold insideA Hsum innerCorr Tmodel ell
  fun_prop

lemma corr_meas (p q : ℝ) (n : ℕ) : Measurable (correction p q n) := by
  have h := cauchy_meas (jump_meas p q n)
  unfold correction
  fun_prop

lemma Lroot_meas (p q : ℝ) (N : ℕ) : Measurable (Lroot p q N) := by
  have h := U_meas p q
  unfold Lroot endpointRoot;fun_prop

lemma Yroot_meas (p q : ℝ) (N : ℕ) : Measurable (Yroot p q N) := by
  have h := Lroot_meas q p N
  unfold Yroot;fun_prop

lemma trialA_meas (p q : ℝ) (n : ℕ) : Measurable (trialA p q n) := by
  have h := inside_meas p q n
  have hL := Lroot_meas p q (size n)
  have hR := Yroot_meas p q (size n)
  have hd := corr_meas p q n
  unfold trialA outsideA Gsum zfreq
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id.abs) <;> fun_prop

lemma trialB_meas {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    Measurable (trialB p q n) := by
  have h := inside_meas p q n
  have hL := Lroot_meas p q (size n)
  have hR := Yroot_meas p q (size n)
  have hd := corr_meas p q n
  have hf := (continuousOn_univ.mp (weight_analytic hp hq (wp n)).continuousOn).measurable
  unfold trialB outsideB outerB zfreq
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id.abs) <;> fun_prop

lemma cesaro_meas {F : ℝ → ℂ} (hF : Measurable F) (m : ℕ) :
    Measurable (fun x => cesaro F x m) := by
  have hh : -(m:ℝ) ≤ m := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  simp only [cesaro,intervalIntegral.integral_of_le hh]
  apply Measurable.div_const
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry wave
  fun_prop

lemma inverse_meas {F : ℝ → ℂ} (hF : Measurable F) : Measurable (inverseAt F) := by
  let S := {x | ∃ t, Tendsto (cesaro F x) atTop (𝓝 t)}
  have hm : MeasurableSet S :=
    measurableSet_exists_tendsto (f:=fun n x => cesaro F x n) (cesaro_meas hF)
  have hz : Sᶜ.domRestrict (inverseAt F) = fun _ => 0 := by
    funext x
    exact dif_neg (show ¬ ∃ t, Tendsto (cesaro F x.val) atTop (𝓝 t) from x.property)
  refine measurable_of_restrict_of_restrict_compl hm ?_ (hz ▸ measurable_const)
  refine measurable_of_tendsto_metrizable' (atTop : Filter ℕ)
    (f:=fun n (x : S) => cesaro F x.val n) (fun n => (cesaro_meas hF n).comp (f:=fun x : S => x.val) measurable_subtype_coe)
    (tendsto_pi_nhds.mpr ?_)
  intro x
  obtain ⟨t,ht⟩ := x.property
  change Tendsto (cesaro F x.val) atTop (𝓝 (inverseAt F x.val))
  rwa [inverseAt_of_tendsto ht]

lemma short_meas (p q : ℝ) (n : ℕ) : Measurable (aDens p q n) :=
  (inverse_meas (trialA_meas p q n)).indicator measurableSet_Ioo

lemma long_meas {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) : Measurable (bDens p q n) :=
  (inverse_meas (trialB_meas hp hq n)).indicator measurableSet_Ioo

end BetaSplit
end
end

-- Synthesis
section
open Set MeasureTheory ProbabilityTheory Complex Filter Topology
noncomputable section
namespace BetaSplit

def ExteriorInversion (p q : ℝ) :=
  ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| →
    rawFourier 1 (atomL p n) (atomR p q n) (aDens p q n) u = trialA p q n u ∧
    rawFourier (width n-1) 0 0 (bDens p q n) u = trialB p q n u

theorem short_integrable {p q : ℝ} {a : ℕ → ℝ → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : Remainder p q a) : ∀ᶠ n in atTop, IntegrableOn (a n) (Ioo 0 1) := by
  obtain ⟨E,e,C,_,ha,hm,hb,_⟩ := h
  filter_upwards [ha,hm,hb] with n hn hm' hb'
  have hi : Int01 (shortForm p q (rho p q) E n) :=
    ((shape_int hp (fun _ => 1) n).add
      (int_reflect (shape_int hq (rho p q) n))).add (bounded_int hm' hb')
  unfold Int01 at hi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  apply ((Integrable.const_mul hi (width n)⁻¹)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (congrArg (fun x : ℝ => (width n)⁻¹ * x) (hn t ht).symm).trans
    (inv_mul_cancel_left₀ (wp n).ne' _)

lemma weight_nonzero {p q K : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 < K) :
    rawFourier K 0 0 (betaWeight p q K) 0 ≠ 0 := by
  have hp' : 0 < 1+p := by linarith
  have hq' : 0 < 1+q := by linarith
  have hM : 0 < weightMass p q K := mul_pos hk (div_pos
    (mul_pos (Real.rpow_pos_of_pos hk p) (beta_pos hp' hq')) (Real.Gamma_pos_of_pos hp'))
  let := isProbabilityMeasureBeta hp' hq'
  have h := scale_beta_transform hp hq hk 0
  simp only [mul_zero,charFun_zero,probReal_univ,ofReal_one,mul_one] at h
  rw [h]
  exact ofReal_ne_zero.mpr hM.ne'

theorem long_integrable {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ExteriorInversion p q) : ∀ᶠ n in atTop, IntegrableOn (bDens p q n) (Ioo 0 (width n-1)) := by
  filter_upwards [h] with n hn
  by_contra he
  have hz (v : ℝ) (hv : 1 < v) : trialB p q n v = 0 := by
    rw [← (hn v (hv.trans_le (le_abs_self v))).2,rawFourier]
    have ht : ¬ Integrable (fun t => (bDens p q n t:ℂ)*wave v t) (volume.restrict (Ioo 0 (width n-1))) := by
      intro hi
      apply he
      apply hi.norm.mono' (long_meas hp hq n).aestronglyMeasurable
      exact Eventually.of_forall fun t => by simp [norm_wave]
    rw [integral_undef ht];simp
  have hzero : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℂ)) univ := fun _ _ => analyticAt_const
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (weight_analytic hp hq (wp n)) hzero isPreconnected_univ (mem_univ (2:ℝ)) (by
      filter_upwards [Ioi_mem_nhds (by norm_num : (1:ℝ) < 2)] with u hu
      rw [← exterior_product hp hq n hu,hz u hu,mul_zero])
  exact weight_nonzero hp hq (wp n) (heq (mem_univ _))

lemma exterior_samples {p q : ℝ} (h : ExteriorInversion p q) :
    Samples p q (correction p q) (atomL p) (atomR p q) (aDens p q) := by
  filter_upwards [h] with n hn
  intro v hv
  rw [(hn v hv).1,trialA,if_pos hv]
  rfl

lemma verified_rays {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ExteriorInversion p q) :
    ∀ᶠ n in atTop, RayFactors p q (size n) (atomL p n) (atomR p q n) (aDens p q n) (bDens p q n) := by
  filter_upwards [h] with n hn
  intro v hv
  have h1 := hv.trans_le (le_abs_self v)
  have hv0 : 0 < v := by linarith
  refine ⟨correction p q n (zfreq v), Lroot p q (size n) (zfreq v), Yroot p q (size n) (zfreq v),
    left_power (wp n) hv0,right_power hp hq (wp n) hv0,?_,?_⟩
  · rw [(hn v h1).1,trialA,if_pos h1]
    rfl
  · change rawFourier (width n-1) 0 0 (bDens p q n) v = _
    rw [(hn v h1).2,trialB,if_pos h1]
    rfl

end BetaSplit
end
end

-- SecondOrder
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit

def second (f : ℂ → ℂ) := dslope (dslope f 0) 0
lemma second_cont {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : ContinuousAt (second f) 0 := by
  obtain ⟨P,hP⟩ := hf
  exact hP.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope.continuousAt

lemma second_order (f : ℂ → ℂ) (z : ℂ) :
    f z - f 0 - deriv f 0*z = z^2 * second f z := by
  have h := sub_smul_dslope f 0 z
  have h' := sub_smul_dslope (dslope f 0) 0 z
  rw [sub_zero,smul_eq_mul] at h
  rw [sub_zero,smul_eq_mul,dslope_same] at h'
  unfold second
  linear_combination -h - z*h'

def polyP (q : ℝ) (z : ℂ) := (1-z)^(q:ℂ)

lemma polyP_smooth (q : ℝ) : AnalyticAt ℂ (polyP q) 0 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hh : ContinuousAt (fun z : ℂ => 1-z) 0 := by fun_prop
  filter_upwards [hh.eventually (isOpen_slitPlane.mem_nhds
    (show (1:ℂ)-0 ∈ slitPlane by simp))] with z hz
  exact (((hasDerivAt_id' z).const_sub 1).cpow_const hz).differentiableAt

lemma polyP_deriv (q : ℝ) : deriv (polyP q) 0 = -(q:ℂ) := by
  have h := ((hasDerivAt_id' (0:ℂ)).const_sub 1).cpow_const (c:=(q:ℂ))
    (by simp)
  unfold polyP
  simpa only [sub_zero,one_cpow,mul_one,mul_neg_one] using h.deriv

lemma polyP_order (q : ℝ) (w : ℂ) :
    polyP q w - 1 + (q:ℂ)*w = w^2 * second (polyP q) w := by
  have h := second_order (polyP q) w
  rwa [polyP_deriv,show polyP q 0 = 1 by simp [polyP],neg_mul,sub_neg_eq_add] at h

lemma polyP_bound {q : ℝ} (hq : 0 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ,
    ‖second (polyP q) w‖ ≤ C * (1+(1+‖w‖)^q) := by
  let d := second (polyP q)
  have ht : ContinuousAt d 0 := second_cont (polyP_smooth q)
  have he := ht.norm.eventually (gt_mem_nhds (by linarith : ‖d 0‖ < ‖d 0‖+1))
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp he
  let C := max (‖d 0‖+1) (1/δ^2 + q/δ)
  have hc : 0 < C := lt_of_lt_of_le (by positivity : 0 < ‖d 0‖+1) (le_max_left _ _)
  refine ⟨C,hc,?_⟩
  intro w
  have hb : 0 ≤ (1+‖w‖)^q := by positivity
  obtain h|h := lt_or_ge ‖w‖ δ
  · have hv : ‖d w‖ < ‖d 0‖+1 := hh (show w ∈ Metric.ball (0:ℂ) δ by simpa using h)
    exact (hv.le.trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right hc.le (by linarith))
  have hw := hδ.trans_le h
  have hv : ‖w‖^2 * ‖d w‖ ≤ (1+‖w‖)^q + 1 + q*‖w‖ := by
    rw [← norm_pow,← norm_mul,show d = second (polyP q) from rfl,← polyP_order]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le _ _).trans ?_
      rw [polyP,norm_cpow_real,norm_one]
      exact add_le_add (Real.rpow_le_rpow (norm_nonneg _)
        (by simpa using norm_sub_le (1:ℂ) w) hq) le_rfl
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
  have h₁ : 1/δ^2 * ‖w‖^2 ≥ 1 := by
    rw [one_div,inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr (by gcongr)
  have h₂ : q * ‖w‖ ≤ q/δ * ‖w‖^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hq hw.le)]
  have h₃ := mul_le_mul_of_nonneg_right (le_max_right (‖d 0‖+1) (1/δ^2 + q/δ)) (sq_nonneg ‖w‖)
  change _ ≤ C * ‖w‖^2 at h₃
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw)
  change ‖w‖^2 * ‖d w‖ ≤ _
  nlinarith only [hv,mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ 1+(1+‖w‖)^q),
    mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ 1+(1+‖w‖)^q),h₂,
    mul_nonneg (show 0 ≤ q/δ*‖w‖^2 by positivity) hb]

end BetaSplit
end
end

-- SecondKernel
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit

def jetKernel (p q : ℝ) (s : ℂ) (t : ℝ) :=
  s^2 * (kernelU p q s t - (gammaTail p t:ℂ)/(Real.Gamma (1+p):ℂ)
    + ((q:ℂ)/s)*((gammaTail (p+1) t:ℂ)/(Real.Gamma (1+p):ℂ)))

lemma gamma_shift {t : ℝ} (ht : 0 < t) (p a : ℝ) :
    gammaTail (p+a) t = gammaTail p t * t^a := by
  unfold gammaTail; rw [Real.rpow_add ht];ring

lemma jet_eq {s : ℂ} {t : ℝ} (hs : s ≠ 0) (ht : 0 < t) (p q : ℝ) :
    jetKernel p q s t = (gammaTail (p+2) t:ℂ)/(Real.Gamma (1+p):ℂ) *
      second (polyP q) (t/s) := by
  have he : kernelU p q s t = (gammaTail p t:ℂ)/(Real.Gamma (1+p):ℂ)*polyP q (t/s) := by
    unfold gammaTail kernelU polyP
    rw [ofReal_mul,ofReal_exp,ofReal_neg]
    ring
  rw [jetKernel,he,gamma_shift ht p 1,gamma_shift ht p 2,Real.rpow_one,Real.rpow_two,
    ofReal_mul,ofReal_mul,ofReal_pow]
  have h := polyP_order q ((t:ℂ)/s)
  have hx : ((t:ℂ)/s)^2 * s^2 = (t:ℂ)^2 := by rw [← mul_pow, div_mul_cancel₀ _ hs]
  linear_combination (s^2*((gammaTail p t:ℂ)/(Real.Gamma (1+p):ℂ))) * h +
    (((gammaTail p t:ℂ)/(Real.Gamma (1+p):ℂ)) * second (polyP q) (t/s))*hx

lemma jet_lim {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    Tendsto (fun s => jetKernel p q s t) (cobounded ℂ)
      (𝓝 ((gammaTail (p+2) t:ℂ)/(Real.Gamma (1+p):ℂ) * second (polyP q) 0)) := by
  have h := (tendsto_inv₀_cobounded (α:=ℂ)).const_mul (t:ℂ)
  rw [mul_zero] at h
  refine (((second_cont (polyP_smooth q)).tendsto.comp h).const_mul _).congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with s hs
  rw [jet_eq (norm_pos_iff.mp hs) ht,Function.comp_apply,div_eq_mul_inv (t:ℂ) s]

def jetMajor (p q C t : ℝ) :=
  C / Real.Gamma (1+p) * (gammaTail (p+2) t +
    (2:ℝ)^q * (gammaTail (p+2) t + gammaTail (p+2+q) t))

lemma jet_int {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (C : ℝ) :
    IntegrableOn (jetMajor p q C) (Ioi 0) :=
  let h := gammaTail_int (by linarith : 0 ≤ p+2)
  (h.add ((h.add (gammaTail_int (by linarith : 0 ≤ p+2+q))).const_mul _)).const_mul _

lemma jet_bound {p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hC : 0 < C)
    (hb : ∀ w : ℂ, ‖second (polyP q) w‖ ≤ C * (1+(1+‖w‖)^q))
    {s : ℂ} {t : ℝ} (hs : 1 ≤ ‖s‖) (ht : 0 < t) :
    ‖jetKernel p q s t‖ ≤ jetMajor p q C t := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hs)
  have h0 := Real.Gamma_pos_of_pos (by linarith : 0 < 1+p)
  have hv : 0 < gammaTail (p+2) t := by unfold gammaTail;positivity
  have hm : (1+t)^q ≤ (2:ℝ)^q*(1+t^q) := by
    have hf := factor_major hq ht (s:=-1) (by simp)
    rw [div_neg,div_one,sub_neg_eq_add,← ofReal_one,← ofReal_add,norm_real,
      Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+t)] at hf
    exact hf
  have hd : ‖(t:ℂ)/s‖ ≤ t := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact div_le_self ht.le hs
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1+‖(t:ℂ)/s‖)
    (by linarith : 1+‖(t:ℂ)/s‖ ≤ 1+t) hq
  rw [jet_eq hn ht,norm_mul,norm_div,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hv,abs_of_pos h0]
  refine (mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hh.trans hm)) hC.le)) (div_pos hv h0).le).trans_eq ?_
  rw [jetMajor,gamma_shift ht (p+2) q]
  ring

end BetaSplit
end
end

-- UExpansion
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit

lemma jet_integral {p q : ℝ} {s : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 1 ≤ ‖s‖) :
    (∫ t in Ioi (0:ℝ), jetKernel p q s t) = s^2 * (U p q s - 1 - cTerm p q/s) := by
  have h0 := Real.Gamma_pos_of_pos (by linarith : 0 < 1+p)
  have hn := ofReal_ne_zero.mpr h0.ne'
  have hk : IntegrableOn (kernelU p q s) (Ioi 0) := by
    refine (major_int hp hq).mono' (by apply Measurable.aestronglyMeasurable;unfold kernelU;fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact kernel_major hp hq ht hs
  have ht : 0 ≤ p+1 := by linarith
  have hi (u : ℝ) (hu : 0 ≤ u) :
      IntegrableOn (fun t => (gammaTail u t:ℂ)/(Real.Gamma (1+p):ℂ)) (Ioi 0) :=
    (Integrable.ofReal (gammaTail_int hu)).div_const _
  have hd : IntegrableOn (fun t => kernelU p q s t - (gammaTail p t:ℂ)/(Real.Gamma (1+p):ℂ)) (Ioi 0) := hk.sub (hi p hp)
  unfold jetKernel U
  rw [integral_const_mul,integral_add hd ((hi (p+1) ht).const_mul _),
    integral_sub hk (hi p hp),integral_const_mul,integral_div,integral_div,integral_complex_ofReal,
    integral_complex_ofReal,gammaTail_eval hp,gammaTail_eval ht,
    show 1+(p+1) = 1+p+1 by ring,Real.Gamma_add_one (by linarith : 1+p ≠ 0),ofReal_mul,
    div_self hn,mul_div_cancel_right₀ _ hn,cTerm]
  push_cast
  ring

lemma U_second {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ d : ℂ, Tendsto (fun s => s^2*(U p q s-1-cTerm p q/s)) (cobounded ℂ) (𝓝 d) := by
  have : (cobounded ℂ).IsCountablyGenerated := by rw [← comap_norm_atTop]; infer_instance
  obtain ⟨C,hC,hb⟩ := polyP_bound hq
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (l:=cobounded ℂ) (F:=jetKernel p q)
    (f:=fun t => (gammaTail (p+2) t:ℂ)/(Real.Gamma (1+p):ℂ) * second (polyP q) 0)
    (jetMajor p q C)
    (Eventually.of_forall (fun s => by
      unfold jetKernel kernelU gammaTail
      apply Measurable.aestronglyMeasurable
      fun_prop)) (by
        filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact jet_bound hp hq hC hb hs ht)
    (jet_int hp hq C) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact jet_lim ht p q)
  refine ⟨_,h.congr' ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with s hs
  exact jet_integral hp hq hs

lemma U_first {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun s => s*(U p q s-1)) (cobounded ℂ) (𝓝 (cTerm p q)) := by
  obtain ⟨d,hd⟩ := U_second hp hq
  have h := (hd.mul tendsto_inv₀_cobounded).add_const (cTerm p q)
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with s hs
  have hn := norm_pos_iff.mp hs
  field_simp;ring

lemma log_second :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ ∀ z, log (1+z)-z = z^2*g z := by
  let f (z : ℂ) := log (1+z)
  have ha : AnalyticAt ℂ f 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hh : ContinuousAt (fun z : ℂ => 1+z) 0 := by fun_prop
    filter_upwards [hh.eventually (isOpen_slitPlane.mem_nhds
      (show (1:ℂ)+0 ∈ slitPlane by simp))] with z hz
    exact (hasDerivAt_log hz).differentiableAt.comp z (differentiableAt_const _ |>.add differentiableAt_id)
  have hd : deriv f 0 = 1 := by
    have h := (hasDerivAt_log (show (1:ℂ)+0 ∈ slitPlane by simp)).comp (0:ℂ)
      ((hasDerivAt_id' (0:ℂ)).const_add 1)
    simpa [f,Function.comp_def] using! h.deriv
  refine ⟨second f,second_cont ha,fun z => ?_⟩
  have h := second_order f z
  rw [hd,one_mul,show f 0 = 0 by simp [f],sub_zero] at h
  exact h

theorem logU_second {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ d : ℂ, Tendsto (fun s => s^2*(log (U p q s)-cTerm p q/s)) (cobounded ℂ) (𝓝 d) := by
  obtain ⟨g,hc,he⟩ := log_second
  obtain ⟨d,hd⟩ := U_second hp hq
  have hv := (U_limit hp hq).sub_const (1:ℂ)
  rw [sub_self] at hv
  have h := hd.add (((U_first hp hq).pow 2).mul (hc.tendsto.comp hv))
  refine ⟨_,h.congr fun s => ?_⟩
  have hr := he (U p q s-1)
  rw [add_sub_cancel] at hr
  dsimp only [Function.comp_apply]
  linear_combination -(s^2)*hr

end BetaSplit
end
end

-- LineLimit
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit

def Band (c : ℝ) := 3/4 ≤ |c| ∧ |c| ≤ 5/4

lemma band_ne {c : ℝ} (hc : Band c) (x : ℝ) : line c x ≠ 0 := by
  intro h
  have e := congrArg Complex.im h
  simp [line] at e
  have := hc.1
  rw [e,abs_zero] at this
  norm_num at this

lemma strip_ne {z : ℂ} (hz : |z.im| ≤ 5/4) : 1+exp (-z) ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  rw [add_re,one_re,exp_re,neg_im,Real.cos_neg,zero_re] at e
  linarith [mul_pos (Real.exp_pos (-z).re) (strip_cos hz)]

lemma lift_log {f a : ℕ → ℂ} {d : ℂ} (hf : Tendsto f atTop (𝓝 1))
    (h : Tendsto (fun n => a n*(f n-1)) atTop (𝓝 d)) :
    Tendsto (fun n => a n * log (f n)) atTop (𝓝 d) := by
  have hd := hasDerivAt_log one_mem_slitPlane
  have hg := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hf
  rw [dslope_same,hd.deriv,inv_one] at hg
  have he := h.mul hg
  rw [mul_one] at he
  refine he.congr fun n => ?_
  rw [Function.comp_apply,mul_assoc,← smul_eq_mul (f n-1),sub_smul_dslope,log_one,sub_zero]

lemma lift_exp {g a : ℕ → ℂ} {d : ℂ} (hg : Tendsto g atTop (𝓝 0))
    (h : Tendsto (fun n => a n*g n) atTop (𝓝 d)) :
    Tendsto (fun n => a n * (exp (g n)-1)) atTop (𝓝 d) := by
  have hd := hasDerivAt_exp 0
  have ht := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hg
  rw [dslope_same,hd.deriv,exp_zero] at ht
  have he := h.mul ht
  rw [mul_one] at he
  refine he.congr fun n => ?_
  rw [Function.comp_apply,mul_assoc,← smul_eq_mul (g n)]
  congr 1
  simpa using sub_smul_dslope exp 0 (g n)

lemma line_far {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (c : ℕ → ℝ) :
    Tendsto (fun n => line (c n) (x n)) atTop (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply tendsto_atTop_mono _ hx
  intro n
  simpa [line] using re_le_norm (line (c n) (x n))

lemma line_exp {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {c : ℕ → ℝ} (hc : ∀ n, Band (c n)) (m : ℕ) :
    Tendsto (fun n => (line (c n) (x n))^m * exp (-(line (c n) (x n)))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hx).const_mul ((2:ℝ)^m)
  rw [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
  have ha := norm_le_abs_re_add_abs_im (line (c n) (x n))
  have hre : (line (c n) (x n)).re = x n := by simp [line]
  have him : (line (c n) (x n)).im = c n := by simp [line]
  rw [hre,him,abs_of_pos (by linarith : 0 < x n)] at ha
  rw [norm_mul,norm_pow,norm_exp,neg_re,hre,Function.comp_apply,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith [(hc n).2]) _)
    (Real.exp_pos _).le

lemma ell_id {z : ℂ} (hz : |z.im| ≤ 5/4) : ell z-z = log (1+2*exp (-z)) := by
  have ht : 0 < (2+exp z).re := by
    rw [add_re,exp_re]
    have hh := mul_pos (Real.exp_pos z.re) (strip_cos (show |z.im| ≤ 5/4 by linarith))
    norm_num;linarith
  have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl ht))
  have he : exp (ell z-z) = 1+2*exp (-z) := by
    have hne : 2+exp z ≠ 0 := fun h => ht.ne' (by rw [h,zero_re])
    rw [exp_sub,ell,exp_log hne,exp_neg]
    have hn := exp_ne_zero z
    field_simp;ring
  rw [← he,log_exp]
  all_goals
    rw [sub_im,ell,log_im]
    linarith [(abs_le.mp hz).1,(abs_le.mp hz).2,ha.1,ha.2,Real.pi_gt_three]

lemma ell_near {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) {c : ℕ → ℝ} (hc : ∀ n, Band (c n)) (m : ℕ) :
    Tendsto (fun n => (line (c n) (x n))^m * (ell (line (c n) (x n)) - line (c n) (x n)))
      atTop (𝓝 0) := by
  let z := fun n => line (c n) (x n)
  have he : Tendsto (fun n => exp (-z n)) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul,z] using line_exp hx hc 0
  have hg := (he.const_mul 2).const_add 1
  rw [mul_zero,add_zero] at hg
  have hh : Tendsto (fun n => (z n)^m * ((1+2*exp (-z n))-1)) atTop (𝓝 0) := by
    have h := (line_exp hx hc m).const_mul 2
    rw [mul_zero] at h
    exact h.congr fun n => by unfold z;ring
  refine (lift_log hg hh).congr ?_
  intro n
  rw [ell_id (show |(line (c n) (x n)).im| ≤ 5/4 by simpa [line] using (hc n).2)]

lemma log_ratio {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    log (w/z) = log w-log z := by
  have zn : z ≠ 0 := fun h => hz.ne' (by rw [h,zero_re])
  have wn : w ≠ 0 := fun h => hw.ne' (by rw [h,zero_re])
  have hz' := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hw' := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have he : exp (log w-log z) = w/z := by rw [exp_sub,exp_log wn,exp_log zn]
  rw [← he,log_exp]
  all_goals
    rw [sub_im,log_im,log_im]
    linarith [hz'.1,hz'.2,hw'.1,hw'.2]

end BetaSplit
end
end

-- LineScale
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit

def along (c : ℕ → ℝ) (x : ℕ → ℝ) (m : ℕ) := line (c m) (x m)
lemma along_im (c : ℕ → ℝ) (x : ℕ → ℝ) (m : ℕ) : (along c x m).im = c m := by simp [along,line]
lemma along_re (c : ℕ → ℝ) (x : ℕ → ℝ) (m : ℕ) : (along c x m).re = x m := by simp [along,line]
lemma ell_re {z : ℂ} (hz : |z.im| ≤ 5/4) : Real.log 2 ≤ (ell z).re := by
  rw [ell,log_re]
  apply Real.log_le_log (by norm_num)
  apply le_trans _ (re_le_norm _)
  rw [add_re,exp_re]
  have := mul_pos (Real.exp_pos z.re) (strip_cos hz)
  norm_num;linarith

lemma strip_ell_ne {z : ℂ} (hz : |z.im| ≤ 5/4) : ell z ≠ 0 := by
  intro he
  have ht := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le (ell_re hz)
  rw [he,zero_re] at ht
  exact lt_irrefl _ ht

variable {x : ℕ → ℝ} {c : ℕ → ℝ}

lemma ell_ratio (hx : Tendsto x atTop atTop) (hc : ∀ n, Band (c n)) :
    Tendsto (fun n => ell ((along c x) n)/(along c x) n) atTop (𝓝 1) := by
  have hh : Tendsto (fun n => ell ((along c x) n)-(along c x) n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul,along] using ell_near hx hc 0
  have h := (hh.mul (tendsto_inv₀_cobounded.comp (line_far hx c))).add_const 1
  rw [mul_zero,zero_add] at h
  refine h.congr fun n => ?_
  change (ell ((along c x) n)-(along c x) n)*((along c x) n)⁻¹ + 1 = _
  have hn : (along c x) n ≠ 0 := band_ne (hc n) _
  field_simp;ring

lemma line_log (hx : Tendsto x atTop atTop) (hc : ∀ n, Band (c n)) :
    Tendsto (fun n => (along c x) n^2*(log (ell ((along c x) n))-log ((along c x) n))) atTop (𝓝 0) := by
  have he : Tendsto (fun n => (along c x) n^2*(ell ((along c x) n)/(along c x) n - 1)) atTop (𝓝 0) := by
    refine (ell_near hx hc 1).congr fun n => ?_
    change (along c x) n^1*(ell ((along c x) n)-(along c x) n) = _
    have hn : (along c x) n ≠ 0 := band_ne (hc n) _
    field_simp
  refine (lift_log (ell_ratio hx hc) he).congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
  have hh : |((along c x) n).im| ≤ 5/4 := by rw [along_im];exact (hc n).2
  rw [log_ratio (by rw [along_re];exact hn)
    ((Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le (ell_re hh))]

lemma line_inv_delta (hx : Tendsto x atTop atTop) (hc : ∀ n, Band (c n)) :
    Tendsto (fun n => (along c x) n^2*(((along c x) n)⁻¹-(ell ((along c x) n))⁻¹)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => ell ((along c x) n)-(along c x) n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul,along] using ell_near hx hc 0
  have h := hh.div (ell_ratio hx hc) one_ne_zero
  rw [zero_div] at h
  refine h.congr fun n => ?_
  have hn : (along c x) n ≠ 0 := band_ne (hc n) _
  have he : ell ((along c x) n) ≠ 0 := strip_ell_ne (by rw [along_im];exact (hc n).2)
  rw [Pi.div_apply]
  field_simp

lemma k_norm (n : ℕ) : ‖kC n‖ = width n := by simp [kC,width]

lemma KZ_far {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) {z : ℕ → ℂ}
    (hz : ∀ n, 3/4 ≤ ‖z n‖) : Tendsto (fun n => kC (i n) * z n) atTop (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop_mono ?_ ((width_tendsto.comp hi).atTop_mul_const (by norm_num : (0:ℝ)<3/4))
  intro n
  rw [norm_mul,k_norm]
  exact mul_le_mul_of_nonneg_left (hz n) (wp _).le

lemma along_lower (hc : ∀ n, Band (c n)) : ∀ n, 3/4 ≤ ‖(along c x) n‖ := by
  intro n
  exact le_trans (by rw [along_im];exact (hc n).1) (abs_im_le_norm ((along c x) n))

def rootArg (p q : ℝ) (n : ℕ) (z : ℂ) :=
  (-(p:ℂ)*log z + log (U p q (kC n*z))) * (kC n)⁻¹

lemma root_exp (p q : ℝ) (n : ℕ) (z : ℂ) (hz : z ≠ 0) (hu : U p q (kC n*z) ≠ 0) :
    Lroot p q (size n) z = exp (rootArg p q n z) := by
  unfold rootArg Lroot endpointRoot kC at *
  rw [cpow_def_of_ne_zero hz,cpow_def_of_ne_zero hu,← exp_add]
  congr 1;ring

end BetaSplit
end
end

-- Dominant
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit
variable {x : ℕ → ℝ} {c : ℕ → ℝ} {p q : ℝ} {i : ℕ → ℕ}

lemma main_argument (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop) (hc : ∀ n, Band (c n))
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => (kC (i n)*(along c x) n^2)*(rootArg p q (i n) ((along c x) n)-modelArg p q (i n) (ell ((along c x) n))))
      atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := logU_second hp hq
  have hu := hd.comp (KZ_far hi (along_lower (x:=x) hc))
  have hi' : Tendsto (fun n => (kC (i n))⁻¹) atTop (𝓝 0) := kC_inv.comp hi
  have ht := (ell_ratio hx hc).inv₀ one_ne_zero
  have hs := (((line_log hx hc).const_mul (p:ℂ)).add
    (hu.mul (hi'.pow 2))).add (((line_inv_delta hx hc).mul hi').const_mul (cTerm p q))
  have h := hs.sub (((ht.pow 2).mul (hi'.pow 2)).const_mul (dTerm p q))
  simp only [zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,zero_add,sub_zero] at h
  refine h.congr fun n => ?_
  have hn : (along c x) n ≠ 0 := band_ne (hc n) _
  have he : ell ((along c x) n) ≠ 0 := strip_ell_ne (by rw [along_im];exact (hc n).2)
  have hk := kC_ne (i n)
  dsimp only [rootArg,modelArg,Function.comp_apply,Pi.inv_apply,Pi.pow_apply]
  field_simp
  ring

lemma main_ratio (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop) (hc : ∀ n, Band (c n))
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => kC (i n)*(along c x) n^2*(Lroot p q (size (i n)) ((along c x) n) /
      Tmodel p q (i n) (ell ((along c x) n))-1)) atTop (𝓝 0) := by
  have hm := main_argument hi hx hc hp hq
  have hi' : Tendsto (fun n => (kC (i n))⁻¹) atTop (𝓝 0) := kC_inv.comp hi
  have hz : Tendsto (fun n => ((along c x) n)⁻¹) atTop (𝓝 0) := tendsto_inv₀_cobounded.comp (line_far hx c)
  have hg : Tendsto (fun n => rootArg p q (i n) ((along c x) n)-modelArg p q (i n) (ell ((along c x) n)))
      atTop (𝓝 0) := by
    have ht := hm.mul (hi'.mul (hz.pow 2))
    rw [zero_mul] at ht
    apply ht.congr
    intro n
    have hk := kC_ne (i n)
    have hn : (along c x) n ≠ 0 := band_ne (hc n) _
    field_simp
  have hu := (U_limit hp hq).comp (KZ_far hi (along_lower (x:=x) hc))
  refine (lift_exp hg hm).congr' ?_
  filter_upwards [hu.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))] with n hn
  rw [root_exp p q _ _ (show (along c x) n ≠ 0 from band_ne (hc n) _) hn,exp_sub]
  rfl

lemma T_not_zero (p q : ℝ) (i : ℕ) (w : ℂ) : Tmodel p q i w ≠ 0 := exp_ne_zero _

lemma T_vary {w : ℕ → ℂ} {w₀ : ℂ} (hw : Tendsto w atTop (𝓝 w₀))
    (hp' : 0 < w₀.re) (hi : Tendsto i atTop atTop) (p q : ℝ) :
    Tendsto (fun n => kC (i n) * (Tmodel p q (i n) (w n)-1)) atTop
      (𝓝 (-(p:ℂ)*log w₀)) := by
  have hm : w₀ ∈ slitPlane := Or.inl hp'
  have hn : w₀ ≠ 0 := fun h => hp'.ne' (by rw [h,zero_re])
  have hi' : Tendsto (fun n => (kC (i n))⁻¹) atTop (𝓝 0) := kC_inv.comp hi
  have ha := (((hw.clog hm).const_mul (-(p:ℂ))).add
    (((tendsto_const_nhds (x:=cTerm p q)).div hw hn).mul hi'))
  have h := ha.add (((tendsto_const_nhds (x:=dTerm p q)).div (hw.pow 2) (pow_ne_zero _ hn)).mul
    (hi'.pow 2))
  simp only [zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,add_zero] at h
  let a n := modelArg p q (i n) (w n)
  have he : Tendsto (fun n => kC (i n)*a n) atTop (𝓝 (-(p:ℂ)*log w₀)) := by
    apply h.congr
    intro n
    dsimp only [Pi.div_apply,a,modelArg]
    rw [mul_comm (kC (i n)),mul_assoc,inv_mul_cancel₀ (kC_ne _),mul_one]
  have h' := he.mul hi'
  rw [mul_zero] at h'
  have ha' : Tendsto a atTop (𝓝 0) := h'.congr (fun n => by
    rw [mul_comm (kC (i n)),mul_assoc,mul_inv_cancel₀ (kC_ne _),mul_one])
  exact lift_exp ha' he

lemma T_weak {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 (log 2)))
    (hi : Tendsto i atTop atTop) (p q : ℝ) :
    Tendsto (fun n => kC (i n) * (Tmodel p q (i n) (w n)-1)) atTop
      (𝓝 (-(p:ℂ)*log (log 2))) := by
  have hp' : 0 < (log 2).re := by rw [log_re];norm_num;exact Real.log_pos (by norm_num)
  exact T_vary hw hp' hi p q

end BetaSplit
end
end

-- Minority
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit
variable {x : ℕ → ℝ} {c : ℕ → ℝ} {p q : ℝ} {i : ℕ → ℕ}

lemma log_small {z : ℕ → ℂ} (hz : Tendsto z atTop (cobounded ℂ)) :
    Tendsto (fun n => log (-z n)/z n) atTop (𝓝 0) := by
  have hn := tendsto_norm_atTop_iff_cobounded.mpr hz
  have hl : Tendsto (fun n => Real.log ‖z n‖/‖z n‖) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have ht := hl.add (hn.inv_tendsto_atTop.const_mul Real.pi)
  rw [mul_zero,add_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with n h
  have hb := norm_le_abs_re_add_abs_im (log (-z n))
  rw [log_re,norm_neg,abs_of_nonneg (Real.log_nonneg h),log_im] at hb
  rw [norm_div,Pi.inv_apply,← div_eq_mul_inv,← add_div]
  exact div_le_div_of_nonneg_right (hb.trans (add_le_add le_rfl (abs_arg_le_pi _))) (norm_nonneg _)

lemma logU_line (hi : Tendsto i atTop atTop) {z : ℕ → ℂ}
    (hz : ∀ n, 3/4 ≤ ‖z n‖) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => log (U p q (kC (i n)*z n))) atTop (𝓝 0) := by
  simpa only [log_one,Function.comp_apply] using ((U_limit hp hq).comp (KZ_far hi hz)).clog one_mem_slitPlane

lemma small_exp_bounded (g : ℂ) (hb : ‖exp g‖ ≤ 2) : ‖exp g - 1‖ ≤ 3*‖g‖ := by
  rcases le_total ‖g‖ 1 with he | he
  · linarith [norm_exp_sub_one_le he,norm_nonneg g]
  · have hh := norm_sub_le (exp g) 1
    rw [norm_one] at hh
    linarith

lemma root_exp_bound (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop)
    (hc : ∀ n, Band (c n)) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ‖exp (rootArg q p (i n) (-(along c x) n))‖ ≤ 2 := by
  have hn : ∀ n, 3/4 ≤ ‖-(along c x) n‖ := by intro n; rw [norm_neg];exact along_lower hc _
  have ht := ((logU_line hi hn hq hp).mul (kC_inv.comp hi)).cexp.norm
  rw [zero_mul,exp_zero,norm_one] at ht
  have hz := tendsto_norm_atTop_iff_cobounded.mpr (line_far hx c)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2)),
    hz.eventually (eventually_ge_atTop 1)] with n hu h
  refine le_trans ?_ hu
  rw [norm_exp,norm_exp,Real.exp_le_exp,rootArg,add_mul,add_re]
  apply add_le_of_nonpos_left
  have hk : (kC (i n))⁻¹ = (↑((width (i n))⁻¹):ℂ) := by simp [kC,width]
  rw [hk,neg_mul,neg_mul,neg_re,neg_nonpos]
  simp only [mul_re,mul_im,ofReal_im,mul_zero,zero_mul,sub_zero,ofReal_re,log_re,norm_neg]
  exact mul_nonneg (mul_nonneg hq (Real.log_nonneg h)) (inv_pos.mpr (wp _)).le

lemma minor_root (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop)
    (hc : ∀ n, Band (c n)) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => kC (i n)/(along c x) n * (Lroot q p (size (i n)) (-(along c x) n)-1)) atTop (𝓝 0) := by
  have hn : ∀ n, 3/4 ≤ ‖-(along c x) n‖ := by intro n; rw [norm_neg];exact along_lower hc _
  have hu := (U_limit hq hp).comp (KZ_far hi hn)
  have hz : Tendsto (fun n => ((along c x) n)⁻¹) atTop (𝓝 0) := tendsto_inv₀_cobounded.comp (line_far hx c)
  have ht := ((log_small (line_far hx c)).const_mul (-(q:ℂ))).add ((logU_line hi hn hq hp).mul hz)
  simp only [mul_zero,zero_add] at ht
  have he : Tendsto (fun n => kC (i n)/(along c x) n * rootArg q p (i n) (-(along c x) n)) atTop (𝓝 0) := by
    apply ht.congr
    intro n
    have hk := kC_ne (i n)
    have hh : (along c x) n ≠ 0 := band_ne (hc n) _
    change -(q:ℂ)*(log (-(along c x) n)/(along c x) n)+_ = _
    unfold rootArg
    field_simp
  have ha := he.norm.const_mul 3
  rw [norm_zero,mul_zero] at ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [root_exp_bound hi hx hc hp hq, hu.eventually
    (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))] with n hb hg
  rw [root_exp q p _ _ (show -(along c x) n ≠ 0 from neg_ne_zero.mpr (band_ne (hc n) _)) hg,
    norm_mul,norm_mul,mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (small_exp_bounded _ hb) (norm_nonneg _)

end BetaSplit
end
end

-- Denominator
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit
variable {x : ℕ → ℝ} {c : ℕ → ℝ} {p q : ℝ} {i : ℕ → ℕ}

lemma ell_grows (hx : Tendsto x atTop atTop) (hc : ∀ n, Band (c n)) :
    Tendsto (fun n => ‖ell ((along c x) n)‖) atTop atTop := by
  have h := (ell_ratio hx hc).norm
  rw [norm_one] at h
  have hz : Tendsto (fun n => ‖(along c x) n‖) atTop atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr (line_far hx c)
  refine (h.pos_mul_atTop one_pos hz).congr fun n => ?_
  rw [norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (show (along c x) n ≠ 0 from band_ne (hc n) _))]

lemma T_inv_bound (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop)
    (hc : ∀ n, Band (c n)) (p q : ℝ) :
    ∀ᶠ n in atTop, ‖(Tmodel p q (i n) (ell ((along c x) n)))⁻¹‖ ≤ 2*‖ell ((along c x) n)‖ := by
  let w n := ell ((along c x) n)
  let E n := (cTerm p q/w n*(kC (i n))⁻¹ + dTerm p q/w n^2*(kC (i n))⁻¹^2)*(kC (i n))⁻¹
  have hw : Tendsto (fun n => (w n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp (ell_grows hx hc))
  have hk : Tendsto (fun n => (kC (i n))⁻¹) atTop (𝓝 0) := kC_inv.comp hi
  have he : Tendsto E atTop (𝓝 0) := by
    have h := (((hw.const_mul (cTerm p q)).mul hk).add
      (((hw.pow 2).const_mul (dTerm p q)).mul (hk.pow 2))).mul hk
    rw [mul_zero] at h
    apply h.congr
    intro n
    dsimp only [E]
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_pow]
  have hb := he.neg.cexp.norm
  rw [neg_zero,exp_zero,norm_one] at hb
  filter_upwards [hb.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2)),
    (ell_grows hx hc).eventually (eventually_ge_atTop 1),
    (width_tendsto.comp hi).eventually (eventually_ge_atTop p)] with n he' hw' hk'
  have hh : Tmodel p q (i n) (w n) = exp (E n - (p:ℂ)*log (w n)*(kC (i n))⁻¹) := by
    unfold Tmodel E
    congr 1
    ring
  change ‖(Tmodel p q (i n) (w n))⁻¹‖ ≤ 2*‖w n‖
  rw [hh,←exp_neg,neg_sub,sub_eq_neg_add,exp_add,norm_mul]
  apply mul_le_mul he' _ (norm_nonneg _) (by norm_num)
  have hlog : 0 ≤ Real.log ‖w n‖ := Real.log_nonneg hw'
  have hp' : p*(width (i n))⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (wp _),one_mul]
    exact hk'
  have hwpos : 0 < ‖w n‖ := by change 1 ≤ ‖w n‖ at hw';linarith
  have hr : (kC (i n))⁻¹ = (↑((width (i n))⁻¹):ℂ) := by simp [kC,width]
  rw [norm_exp,hr,←Real.exp_log hwpos,Real.exp_le_exp]
  simp only [mul_re,mul_im,ofReal_im,mul_zero,zero_mul,sub_zero,ofReal_re,log_re]
  rw [mul_right_comm]
  exact mul_le_of_le_one_left hlog hp'

lemma exp_over_T (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop)
    (hc : ∀ n, Band (c n)) (p q : ℝ) (m : ℕ) :
    Tendsto (fun n => ((along c x) n^m * exp (-(along c x) n))/Tmodel p q (i n) (ell ((along c x) n))) atTop (𝓝 0) := by
  have h := (((line_exp hx hc (m+1)).mul (ell_ratio hx hc)).norm).const_mul 2
  rw [zero_mul,norm_zero,mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [T_inv_bound hi hx hc p q] with n hn
  have he : line (c n) (x n)^(m+1)*exp (-(line (c n) (x n)))*(ell ((along c x) n)/(along c x) n) =
      (along c x) n^m*exp (-(along c x) n)*ell ((along c x) n) := by
    have hne : (along c x) n ≠ 0 := band_ne (hc n) _
    change (along c x) n^(m+1)*exp (-(along c x) n)*(ell ((along c x) n)/(along c x) n) = _
    rw [pow_succ]
    field_simp
  rw [he,div_eq_mul_inv,norm_mul,norm_mul (_*exp _) (ell _),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

end BetaSplit
end
end

-- FarJump
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit
variable {x : ℕ → ℝ} {c : ℕ → ℝ} {p q : ℝ} {i : ℕ → ℕ}

lemma unscale {f a : ℕ → ℂ} {d : ℂ}
    (ha : ∀ n, a n ≠ 0) (hai : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0))
    (h : Tendsto (fun n => a n * (f n-1)) atTop (𝓝 d)) :
    Tendsto f atTop (𝓝 1) := by
  have ht := (hai.mul h).add_const 1
  rw [zero_mul,zero_add] at ht
  exact ht.congr fun n => by rw [inv_mul_cancel_left₀ (ha n),sub_add_cancel]

lemma reflected_ell (hx : Tendsto x atTop atTop) (hc : ∀ n, Band (c n)) :
    Tendsto (fun n => ell (-(along c x) n)) atTop (𝓝 (log 2)) := by
  have he : Tendsto (fun n => exp (-(along c x) n)) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul,along] using line_exp hx hc 0
  have ht := he.const_add 2
  rw [add_zero] at ht
  exact ht.clog (Or.inl (by norm_num))

lemma scaled_diff (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop)
    (hc : ∀ n, Band (c n)) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => kC (i n)/(along c x) n * (Lroot q p (size (i n)) (-(along c x) n) -
        Tmodel q p (i n) (ell (-(along c x) n)))) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => ((along c x) n)⁻¹) atTop (𝓝 0) := tendsto_inv₀_cobounded.comp (line_far hx c)
  have hd := (minor_root hi hx hc hp hq).sub ((T_weak (reflected_ell hx hc) hi q p).mul hz)
  rw [mul_zero,sub_zero] at hd
  exact hd.congr fun n => by simp only [div_eq_mul_inv];ring

lemma scaled_mix (k z a b l t r e : ℂ) (hz : z ≠ 0) (ha : a ≠ 0)
    (hh : a+r*e*b ≠ 0) :
    (k*z^2*(l/a-1) + r * (z^3*e/a) * (k/z * (t-b))) / (1+r*(e/a)*b) =
    k*z^2*((l+r*e*t)/(a+r*e*b)-1) := by
  have hd : 1+r*(e/a)*b = (a+r*e*b)/a := by field_simp
  rw [hd,div_div_eq_mul_div,div_sub_one hh]
  field_simp
  ring

lemma scaled_GH (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop)
    (hc : ∀ n, Band (c n)) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => kC (i n)*(along c x) n^2*(Gsum p q (i n) ((along c x) n) / Hsum p q (i n) ((along c x) n)-1))
      atTop (𝓝 0) := by
  have hr : Tendsto (fun n => (rho p q (i n):ℂ)) atTop (𝓝 1) := (rho_complex p q).comp hi
  have h1 := (main_ratio hi hx hc hp hq).add
    ((hr.mul (exp_over_T hi hx hc p q 3)).mul (scaled_diff hi hx hc hp hq))
  have ht := unscale (fun n => kC_ne (i n)) (kC_inv.comp hi) (T_weak (reflected_ell hx hc) hi q p)
  have h0 := exp_over_T hi hx hc p q 0
  simp only [pow_zero,one_mul] at h0
  have h2 := ((hr.mul h0).mul ht).const_add 1
  simp only [mul_zero,zero_mul,add_zero] at h1 h2
  have hh := h1.div h2 one_ne_zero
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [hi.eventually (H_pos p q)] with n hn
  have hh' := hn ((along c x) n) (by rw [along_im];exact (hc n).2)
  have hne : Hsum p q (i n) ((along c x) n) ≠ 0 := fun h => hh'.ne' (by rw [h,zero_re])
  exact scaled_mix _ _ _ _ _ _ _ _ (show (along c x) n ≠ 0 from band_ne (hc n) _)
    (T_not_zero p q (i n) (ell ((along c x) n))) hne

theorem far_jump (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop)
    (hc : ∀ n, Band (c n)) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => kC (i n)*(along c x) n^2*jump p q (i n) ((along c x) n)) atTop (𝓝 0) := by
  have hg := scaled_GH hi hx hc hp hq
  have hz : Tendsto (fun n => ((along c x) n)⁻¹) atTop (𝓝 0) := tendsto_inv₀_cobounded.comp (line_far hx c)
  have hi' : Tendsto (fun n => (kC (i n)*(along c x) n^2)⁻¹) atTop (𝓝 0) := by
    have ht := (kC_inv.comp hi).mul (hz.pow 2)
    rw [zero_mul] at ht
    exact ht.congr fun n => by rw [mul_inv,inv_pow];rfl
  have h := unscale (fun n => mul_ne_zero (kC_ne (i n))
    (pow_ne_zero 2 (show (along c x) n ≠ 0 from band_ne (hc n) _))) hi' hg
  exact lift_log h hg

end BetaSplit
end
end

-- FiniteJump
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit
variable {x : ℕ → ℝ} {c : ℕ → ℝ} {p q : ℝ} {i : ℕ → ℕ}

lemma L_vary {z : ℕ → ℂ} {z₀ : ℂ} (hi : Tendsto i atTop atTop)
    (hz : Tendsto z atTop (𝓝 z₀)) (hl : ∀ n, 3/4 ≤ ‖z n‖) (hs : z₀ ∈ slitPlane)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => kC (i n) * (Lroot p q (size (i n)) (z n)-1)) atTop
      (𝓝 (-(p:ℂ)*log z₀)) := by
  have hu := (U_limit hp hq).comp (KZ_far hi hl)
  have h := ((hz.clog hs).const_mul (-(p:ℂ))).add (logU_line hi hl hp hq)
  rw [add_zero] at h
  have hg : Tendsto (fun n => kC (i n) * rootArg p q (i n) (z n)) atTop
      (𝓝 (-(p:ℂ)*log z₀)) := by
    apply h.congr
    intro n
    rw [rootArg,mul_left_comm (kC (i n)) _ (kC (i n))⁻¹,mul_inv_cancel₀ (kC_ne _),mul_one]
  have h0 := (kC_inv.comp hi).mul hg
  rw [zero_mul] at h0
  have h' : Tendsto (fun n => rootArg p q (i n) (z n)) atTop (𝓝 0) :=
    h0.congr fun n => inv_mul_cancel_left₀ (kC_ne _) _
  refine (lift_exp h' hg).congr' ?_
  filter_upwards [hu.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))] with n hn
  have hz' : z n ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<3/4).trans_le (hl n))
  rw [root_exp p q _ _ hz' hn]

lemma T_strip {z : ℕ → ℂ} {z₀ : ℂ} (hi : Tendsto i atTop atTop)
    (hz : Tendsto z atTop (𝓝 z₀)) (hc : |z₀.im| ≤ 5/4) (p q : ℝ) :
    Tendsto (fun n => kC (i n) * (Tmodel p q (i n) (ell (z n))-1)) atTop
      (𝓝 (-(p:ℂ)*log (ell z₀))) := by
  have hp' : 0 < (2+exp z₀).re := by
    rw [add_re,exp_re]
    have h := mul_pos (Real.exp_pos z₀.re) (strip_cos hc)
    norm_num;linarith
  have ht : Tendsto (fun n => ell (z n)) atTop (𝓝 (ell z₀)) :=
    (hz.cexp.const_add 2).clog (Or.inl hp')
  exact T_vary ht ((Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le (ell_re hc)) hi p q

theorem finite_jump {r b : ℝ} (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop (𝓝 r))
    (hc : ∀ n, Band (c n)) (hc' : Tendsto c atTop (𝓝 b)) (hb : Band b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => kC (i n)*jump p q (i n) ((along c x) n)) atTop (𝓝 (jumpFirst p q (line b r))) := by
  let z := line b r
  have hz : Tendsto (along c x) atTop (𝓝 z) := (continuous_ofReal.continuousAt.tendsto.comp hx).add
    (hc'.ofReal.mul_const I)
  have him : |z.im| ≤ 5/4 := by simpa [z,line] using hb.2
  have hm : z.im ≠ 0 := by simpa [z,line] using (abs_pos.mp ((by norm_num : (0:ℝ) < 3/4).trans_le hb.1))
  have hl := along_lower (x:=x) hc
  have hl' : ∀ n, 3/4 ≤ ‖-(along c x) n‖ := by intro n; rw [norm_neg];exact hl _
  have hne := strip_ne him
  have hL := L_vary hi hz hl (Or.inr hm) hp hq
  have hR := L_vary hi hz.neg hl' (Or.inr (by simpa using hm)) hq hp
  have hT := T_strip hi hz (by linarith) p q
  have hU := T_strip hi hz.neg (by rw [neg_im,abs_neg];linarith) q p
  have hρ := ((rho_complex p q).comp hi).mul hz.neg.cexp
  rw [one_mul] at hρ
  have hk : Tendsto (fun n => (kC (i n))⁻¹) atTop (𝓝 0) := kC_inv.comp hi
  have hh : Tendsto (fun n => Hsum p q (i n) ((along c x) n)) atTop (𝓝 (1+exp (-z))) := by
    have ht := (unscale (fun n => kC_ne (i n)) hk hT).add
      (hρ.mul (unscale (fun n => kC_ne (i n)) hk hU))
    rw [mul_one] at ht
    exact ht
  have hj : Tendsto (fun n => kC (i n)*(Gsum p q (i n) ((along c x) n)/Hsum p q (i n) ((along c x) n)-1))
      atTop (𝓝 (jumpFirst p q z)) := by
    have h := ((hL.sub hT).add (hρ.mul (hR.sub hU))).div hh hne
    refine h.congr' ?_
    filter_upwards [hh.eventually (isOpen_ne.mem_nhds hne)] with n hn
    simp only [Pi.div_apply,Function.comp_apply]
    rw [div_sub_one hn,←mul_div_assoc]
    congr 1
    unfold Hsum Gsum Yroot rho width
    ring
  exact lift_log (unscale (fun n => kC_ne (i n)) hk hj) hj

end BetaSplit
end
end

-- JumpGlobal
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit
variable {x : ℕ → ℝ} {c : ℕ → ℝ} {p q : ℝ} {i : ℕ → ℕ}

def weighted (p q c : ℝ) (n : ℕ) (x : ℝ) :=
  (1+x^2)*‖kC n*jump p q n (line c x)‖

lemma weighted_far (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop atTop)
    (hc : ∀ n, Band (c n)) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => weighted p q (c n) (i n) (x n)) atTop (𝓝 0) := by
  have h := (far_jump hi hx hc hp hq).norm.const_mul 2
  rw [norm_zero,mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => by unfold weighted; positivity)
  filter_upwards [hx.eventually (eventually_ge_atTop 1)] with n hn
  have hl := re_le_norm ((along c x) n)
  rw [along_re] at hl
  have he : 1 + x n ^ 2 ≤ 2*‖(along c x) n‖^2 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ x n) hl 2
    nlinarith
  rw [mul_comm (kC (i n)),mul_assoc,norm_mul,norm_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

lemma weighted_finite {r b : ℝ} (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop (𝓝 r))
    (hc : ∀ n, Band (c n)) (hc' : Tendsto c atTop (𝓝 b)) (hb : Band b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => weighted p q (c n) (i n) (x n)) atTop
      (𝓝 ((1+r^2)*‖jumpFirst p q (line b r)‖)) :=
  ((hx.pow 2).const_add 1).mul (finite_jump hi hx hc hc' hb hp hq).norm

lemma right_bound (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ d : ℝ, Band d → ∀ x : ℝ, 0 ≤ x → weighted p q d n x ≤ C := by
  by_contra! h
  have he : ∀ m : ℕ, ∃ n : ℕ, ∃ d x : ℝ, m ≤ n ∧ Band d ∧ 0 ≤ x ∧ (m:ℝ) < weighted p q d n x := by
    intro m
    obtain ⟨n,hn,d,hd,y,hy,h'⟩ := frequently_atTop.mp (h (m:ℝ)) m
    exact ⟨n,d,y,hn,hd,hy,h'⟩
  choose j d y hj hd hy ht using he
  have hi : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hw : Tendsto (fun n => weighted p q (d n) (j n) (y n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (ht n).le) tendsto_natCast_atTop_atTop
  by_cases hh : Tendsto y atTop atTop
  · exact not_tendsto_atTop_of_tendsto_nhds (weighted_far hi hh hd hp hq) hw
  rw [tendsto_atTop] at hh
  push Not at hh
  obtain ⟨a,ha⟩ := hh
  choose f hf hb using frequently_atTop.mp ha
  have hft : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have hb' : ∀ n, (y ∘ f) n ∈ Icc 0 a := fun n => ⟨hy _,(hb n).le⟩
  obtain ⟨r,_,g,hg,hr⟩ := isCompact_Icc.tendsto_subseq hb'
  have hd' : ∀ n, (d ∘ f ∘ g) n ∈ Icc (-(5/4)) (5/4) := fun n => abs_le.mp (hd _).2
  obtain ⟨b,hb'',k,hk,hl⟩ := isCompact_Icc.tendsto_subseq hd'
  have hband : Band b := ⟨ge_of_tendsto hl.abs (Eventually.of_forall fun n => (hd _).1),
    abs_le.mpr hb''⟩
  exact not_tendsto_atTop_of_tendsto_nhds
    (weighted_finite (((hi.comp hft).comp hg.tendsto_atTop).comp hk.tendsto_atTop)
      (hr.comp hk.tendsto_atTop) (fun _ => hd _) hl hband hp hq)
    (((hw.comp hft).comp hg.tendsto_atTop).comp hk.tendsto_atTop)

theorem band_bound (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ d : ℝ, Band d → ∀ x : ℝ, weighted p q d n x ≤ C := by
  obtain ⟨A,hA⟩ := right_bound hp hq
  obtain ⟨B,hB⟩ := right_bound hq hp
  refine ⟨max 1 (max A B),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  filter_upwards [hA,hB] with n ha hb
  intro d hd t
  apply le_trans _ (le_max_right 1 (max A B))
  rcases le_total 0 t with h | h
  · exact (ha d hd t h).trans (le_max_left _ _)
  have ht : weighted p q d n t = weighted q p (-d) n (-t) := by
    have hflip : -line (-d) (-t) = line d t := by simp [line,add_comm]
    rw [weighted,weighted,jump_flip p q,hflip,neg_sq]
  rw [ht]
  exact (hb (-d) (by simpa [Band] using hd) _ (neg_nonneg.mpr h)).trans (le_max_right _ _)

lemma both_bound {b : ℝ} (hb : Band b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ, weighted p q b n x ≤ C := by
  obtain ⟨C,_,hh⟩ := band_bound hp hq
  exact ⟨C,hh.mono fun _ hn => hn b hb⟩

theorem jump_verified (hp : 0 ≤ p) (hq : 0 ≤ q) : JumpBound p q := by
  obtain ⟨A,hA⟩ := both_bound (b:=3/4) (by norm_num [Band]) hp hq
  obtain ⟨B,hB⟩ := both_bound (b:=-(3/4)) (by norm_num [Band]) hp hq
  refine ⟨max 1 (max A B),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  filter_upwards [hA,hB] with n ha hb
  intro c hc x
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ (le_max_right 1 (max A B))
  rcases (abs_eq (by norm_num : (0:ℝ)≤3/4)).mp hc with rfl | rfl
  · exact (ha x).trans (le_max_left _ _)
  · exact (hb x).trans (le_max_right _ _)

theorem correction_verified (hp : 0 ≤ p) (hq : 0 ≤ q) : CorrLimit (correction p q) :=
  correction_limit hp hq (jump_verified hp hq)

end BetaSplit
end
end

-- CauchyWeight
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def halfWeight (x : ℝ) := Real.sqrt (1+|x|) / (1+x^2)

lemma half_weight_int : Integrable halfWeight := by
  have h : Integrable (fun x : ℝ => (1+‖x‖)^(-(3/2):ℝ)) :=
    integrable_one_add_norm (by norm_num)
  apply (h.const_mul 2).mono'
  · apply Measurable.aestronglyMeasurable
    unfold halfWeight;fun_prop
  refine Eventually.of_forall fun x => ?_
  have hp : 0 < 1+|x| := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ halfWeight x by unfold halfWeight;positivity),
    Real.norm_eq_abs,Real.rpow_neg hp.le,← div_eq_mul_inv,
    show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add hp,Real.rpow_one,←Real.sqrt_eq_rpow,
    halfWeight,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_left_comm,←sq,Real.sq_sqrt hp.le]
  nlinarith [sq_nonneg (|x|-1),sq_abs x]

lemma zfreq_norm (u : ℝ) : ‖zfreq u‖ = |u| := by simp [zfreq]

lemma half_gap {c u : ℝ} (hc : |c| = 3/4) (hu : 1 < |u|) (x : ℝ) :
    ‖line c x‖*Real.sqrt |u| ≤
      5*Real.sqrt (1+|x|)*‖line c x-zfreq u‖ := by
  let D := ‖line c x-zfreq u‖
  have hd : 1/4 ≤ D := line_gap hc hu x
  have h1 : |x| ≤ D := by
    have ht := abs_re_le_norm (line c x-zfreq u)
    simpa [D,line,zfreq] using ht
  have h2 : |u| ≤ D+3/4 := by
    have ht := abs_im_le_norm (line c x-zfreq u)
    have hm : (line c x-zfreq u).im = c+u := by simp [line,zfreq]
    rw [hm] at ht
    have h := abs_add_le (c+u) (-c)
    rw [add_right_comm,add_neg_cancel,zero_add,abs_neg,hc] at h
    unfold D;linarith
  have h3 : ‖line c x‖ ≤ 1+|x| := by
    have ht := norm_le_abs_re_add_abs_im (line c x)
    simp [line,hc] at ht
    unfold line
    linarith
  have he : Real.sqrt (1+|x|)*Real.sqrt |u| ≤ 5*D := by
    rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (abs_nonneg u) (by linarith)
  calc
    _ ≤ (1+|x|)*Real.sqrt |u| := by gcongr
    _ = Real.sqrt (1+|x|)*(Real.sqrt (1+|x|)*Real.sqrt |u|) := by
      rw [←mul_assoc,←sq,Real.sq_sqrt (by positivity)]
    _ ≤ Real.sqrt (1+|x|)*(5*D) := by gcongr
    _ = _ := by unfold D;ring

lemma kernel_error {c u C x : ℝ} {f : ℂ} (hC : 0 ≤ C)
    (hc : |c| = 3/4) (hu : 1 < |u|) (hb : ‖f‖ ≤ C*(1+x^2)⁻¹) :
    ‖f/(line c x-zfreq u) + f/zfreq u‖ ≤
      (5*C/(|u| *Real.sqrt |u|))*halfWeight x := by
  have hd : 0 < ‖line c x-zfreq u‖ := lt_of_lt_of_le (by norm_num) (line_gap hc hu x)
  have hu' := zero_lt_one.trans hu
  have hx := norm_pos_iff.mp hd
  have hn := zfreq_ne hu
  have hh : f/(line c x-zfreq u)+f/zfreq u = f*line c x/((line c x-zfreq u)*zfreq u) := by
    field_simp;ring
  rw [hh,norm_div,norm_mul,norm_mul,zfreq_norm,div_le_iff₀ (by positivity)]
  have h := mul_le_mul hb (half_gap hc hu x) (by positivity)
    (by positivity : 0 ≤ C*(1+x^2)⁻¹)
  rw [← div_eq_mul_inv] at h
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos_of_pos hu')).mp
  unfold halfWeight
  convert h using 1 <;> field_simp

end BetaSplit
end
end

-- CauchyTail
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def lineMass (f : ℂ → ℂ) (c : ℝ) := ∫ x : ℝ, f (line c x)
def leadD (f : ℂ → ℂ) :=
  (lineMass f (3/4) - lineMass f (-3/4))/(2*Real.pi*I)

lemma line_mass_limit {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : |c| = 3/4) :
    Tendsto (fun n => kC n * lineMass (jump p q n) c) atTop
      (𝓝 (lineMass (jumpFirst p q) c)) := by
  obtain ⟨C,_,hb⟩ := jump_verified hp hq
  unfold lineMass
  simp only [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => C*(1+x^2)⁻¹)
  · apply Eventually.of_forall
    intro n
    have hj := jump_meas p q n
    apply Measurable.aestronglyMeasurable
    unfold line;fun_prop
  · filter_upwards [hb] with n hn
    exact Eventually.of_forall (hn _ hc)
  · exact integrable_inv_one_add_sq.const_mul _
  apply Eventually.of_forall
  intro x
  have hs : |(line c x).im| < 1 := by simp [line,hc];norm_num
  exact jump_limit hp hq (line_ne hc x) (near_real_ne hs)

theorem lead_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => kC n * leadD (jump p q n)) atTop (𝓝 (leadD (jumpFirst p q))) := by
  have h := ((line_mass_limit hp hq (c:=3/4) (by norm_num)).sub
    (line_mass_limit hp hq (c:=-3/4) (by norm_num))).div_const (2*Real.pi*I)
  exact h.congr fun n => by rw [leadD,mul_div_assoc',mul_sub]

lemma cauchy_err {f : ℂ → ℂ} {k : ℂ} {C c u : ℝ} (hC : 0 < C)
    (hc : |c| = 3/4) (hu : 1 < |u|) (hf : Measurable f)
    (hb : ∀ x : ℝ, ‖k*f (line c x)‖ ≤ C*(1+x^2)⁻¹) :
    ‖k*(cauchy f c (zfreq u)+lineMass f c/zfreq u)‖ ≤
      (5*C/(|u| * Real.sqrt |u|)) * ∫ x, halfWeight x := by
  let g x := k*f (line c x)
  have hg : Integrable g := by
    apply (integrable_inv_one_add_sq.const_mul C).mono'
    · apply Measurable.aestronglyMeasurable
      unfold g line;fun_prop
    exact Eventually.of_forall hb
  have hg' : Integrable (fun x => g x/(line c x-zfreq u)) := by
    apply (integrable_inv_one_add_sq.const_mul (4*C)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold g line;fun_prop
    refine Eventually.of_forall fun x => ?_
    have hl := line_gap hc hu x
    rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖line c x-zfreq u‖)]
    have hd := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*C*(1+x^2)⁻¹ by positivity)
    change ‖k*f (line c x)‖ ≤ _
    linarith only [hd,hb x]
  unfold cauchy lineMass
  rw [mul_add,mul_div_assoc',←integral_const_mul,←integral_const_mul,←integral_div,←integral_const_mul]
  simp only [←mul_div_assoc]
  rw [←integral_add hg' (hg.div_const (zfreq u))]
  apply norm_integral_le_of_norm_le (half_weight_int.const_mul _)
  exact Eventually.of_forall fun x => kernel_error hC.le hc hu (hb x)

theorem correction_tail {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| →
      ‖kC n * (correction p q n (zfreq u) - leadD (jump p q n)/zfreq u)‖ ≤
        B/(|u| * Real.sqrt |u|) := by
  obtain ⟨C,hC,hb⟩ := jump_verified hp hq
  let d := (2:ℂ)*Real.pi*I
  have hd : 0 < ‖d‖ := by simp [d,Real.pi_pos.ne']
  let M := ∫ x, halfWeight x
  refine ⟨|10*C*M/‖d‖|+1,by positivity,?_⟩
  filter_upwards [hb] with n hn
  intro u hu
  have h1 := cauchy_err hC (c:=-3/4) (by norm_num) hu (jump_meas p q n)
    (hn (-3/4) (by norm_num))
  have h2 := cauchy_err hC (c:=3/4) (by norm_num) hu (jump_meas p q n)
    (hn (3/4) (by norm_num))
  let A c := kC n*(cauchy (jump p q n) c (zfreq u)+lineMass (jump p q n) c/zfreq u)
  have hid : kC n * (correction p q n (zfreq u) - leadD (jump p q n)/zfreq u) =
      (A (-3/4) - A (3/4))/d := by
    unfold A d correction leadD
    simp only [div_eq_mul_inv];ring
  have hpos := zero_lt_one.trans hu
  rw [hid,norm_div]
  calc
    _ ≤ ((5*C/(|u| * Real.sqrt |u|))*M + (5*C/(|u| * Real.sqrt |u|))*M)/‖d‖ :=
      div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h1 h2)) hd.le
    _ = (10*C*M/‖d‖)/(|u| * Real.sqrt |u|) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [le_abs_self (10*C*M/‖d‖)]) (by positivity)

end BetaSplit
end
end

-- SignedOrder
section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BetaSplit

def pull (y : ℝ) (S : Set ℝ) := (fun x : ℝ => y+x) ⁻¹' S

lemma pull_meas {S : Set ℝ} (hS : MeasurableSet S) (y : ℝ) : MeasurableSet (pull y S) :=
  hS.preimage (by fun_prop)

lemma pull_left {S : Set ℝ} {W y : ℝ} (hl : S ⊆ Iic W) (hy : 0 ≤ y) :
    pull y S ⊆ Iic W :=
  fun _ hx => (le_add_of_nonneg_left hy).trans (hl hx)

lemma conv_upper {σ μ : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    {S : Set ℝ} (hS : MeasurableSet S) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᵐ y ∂σ, μ.real (pull y S) ≤ a) :
    (σ.conv μ).real S ≤ σ.real univ * a := by
  have h' : (σ.conv μ) S ≤ ∫⁻ _ : ℝ, ENNReal.ofReal a ∂σ := by
    rw [Measure.conv,Measure.map_apply (by fun_prop) hS,Measure.prod_apply (by exact hS.preimage (by fun_prop))]
    apply lintegral_mono_ae
    filter_upwards [h] with y hy
    change μ (pull y S) ≤ ENNReal.ofReal a
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal hy
  rw [lintegral_const] at h'
  have hh := ENNReal.toReal_mono (by finiteness) h'
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,mul_comm] at hh
  exact hh

lemma real_add_measure (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : Set ℝ) :
    (μ+ν).real S = μ.real S + ν.real S := by
  rw [measureReal_def,Measure.add_apply,ENNReal.toReal_add (by finiteness) (by finiteness)]
  rfl

theorem signed_contraction (σ P N F : Measure ℝ)
    [IsFiniteMeasure σ] [IsFiniteMeasure P] [IsFiniteMeasure N] [IsFiniteMeasure F]
    {W w : ℝ} (hsupp : ∀ᵐ y ∂σ, y ∈ Icc (0:ℝ) 1)
    (hs : σ.real univ < 1) (hw : σ.real univ*w < 1) (hw0 : 0 ≤ w)
    (he : P + σ.conv P = F + N + σ.conv N)
    (hr : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Iic W → ∀ y ∈ Icc (0:ℝ) 1,
      F.real (pull y S) ≤ w*F.real S)
    {D : Set ℝ} (hd : MeasurableSet D) (hdw : D ⊆ Iic W)
    (hp : P.real D = 0) (hn : N.real (Iic W) = N.real D) : N.real (Iic W) = 0 := by
  let s := σ.real univ
  let m := N.real (Iic W)
  have hs0 : 0 ≤ s := measureReal_nonneg
  have hm0 : 0 ≤ m := measureReal_nonneg
  have balance (S : Set ℝ) : P.real S + (σ.conv P).real S =
      F.real S + N.real S + (σ.conv N).real S := by
    rw [← real_add_measure,←real_add_measure,←real_add_measure,he]
  have aux (S : Set ℝ) (hS : MeasurableSet S) (hW : S ⊆ Iic W) :
      P.real S ≤ F.real S + N.real S + s*m := by
    have h : (σ.conv N).real S ≤ s*m := by
      apply conv_upper hS hm0
      filter_upwards [hsupp] with y hy
      exact measureReal_mono (pull_left hW hy.1)
    linarith only [balance S,h,show 0 ≤ (σ.conv P).real S from measureReal_nonneg]
  have bp : (σ.conv P).real D ≤ s*(w*F.real D+s*m) + (σ.conv N).real D := by
    let C := w*F.real D+s*m
    have hc : 0 ≤ C := add_nonneg (mul_nonneg hw0 measureReal_nonneg) (mul_nonneg hs0 hm0)
    have hle : (σ.conv P) D ≤ ∫⁻ y : ℝ, ENNReal.ofReal C + N (pull y D) ∂σ := by
      rw [Measure.conv,Measure.map_apply (by fun_prop) hd,Measure.prod_apply (by exact hd.preimage (by fun_prop))]
      apply lintegral_mono_ae
      filter_upwards [hsupp] with y hy
      have hu := aux (pull y D) (pull_meas hd _) (pull_left hdw hy.1)
      have hv : P.real (pull y D) ≤ C + N.real (pull y D) := by
        unfold C;linarith only [hu,hr D hd hdw y hy]
      have hh := ENNReal.ofReal_le_ofReal hv
      rw [ENNReal.ofReal_add hc measureReal_nonneg,measureReal_def,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
      exact hh
    rw [lintegral_add_left measurable_const,lintegral_const] at hle
    have hid : (∫⁻ y, N (pull y D) ∂σ) = (σ.conv N) D := by
      rw [Measure.conv,Measure.map_apply (by fun_prop) hd,Measure.prod_apply (by exact hd.preimage (by fun_prop))]
      rfl
    rw [hid] at hle
    have hh := ENNReal.toReal_mono (by finiteness) hle
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc,mul_comm] at hh
    exact hh
  have hs2 : s^2 < 1 := by change s < 1 at hs;nlinarith
  have hf := mul_le_mul_of_nonneg_right (show s*w ≤ 1 from hw.le)
    (show 0 ≤ F.real D from measureReal_nonneg)
  have hl : m ≤ s^2*m := by
    have h := balance D
    rw [hp,← hn] at h
    change 0 + _ = F.real D + m + _ at h
    linarith only [bp,h,hf]
  change m = 0
  exact le_antisymm (le_of_not_gt fun h => (not_lt_of_ge hl) (mul_lt_of_lt_one_left h hs2)) hm0

end BetaSplit
end
end

-- ACBounds
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace BetaSplit

lemma ac_set {a : ℝ → ℝ} {d : ℝ} (hm : Measurable a) (hp : ∀ t ∈ Ioo 0 d, 0 ≤ a t)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (acMeasure d a).real S = ∫ t in Ioo 0 d, S.indicator a t := by
  rw [← integral_indicator_one hS,acMeasure,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall (fun t => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [ENNReal.toReal_ofReal (hp t ht),smul_eq_mul]
  by_cases h : t ∈ S <;> simp [h]

lemma ac_total {a : ℝ → ℝ} {d : ℝ} (hm : Measurable a) (hp : ∀ t ∈ Ioo 0 d, 0 ≤ a t) :
    (acMeasure d a).real univ = ∫ t in Ioo 0 d, a t := by
  rw [ac_set hm hp MeasurableSet.univ,indicator_univ]

lemma ac_support (a : ℝ → ℝ) : ∀ᵐ y ∂acMeasure 1 a, y ∈ Icc (0:ℝ) 1 := by
  rw [ae_iff]
  unfold acMeasure
  apply withDensity_absolutelyContinuous
  rw [←ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact Ioo_subset_Icc_self ht

lemma weight_zero_nonneg {K q : ℝ} (hk : 0 < K) :
    ∀ t ∈ Ioo 0 K, 0 ≤ betaWeight 0 q K t := by
  intro t ht
  have h : 0 < 1-t/K := by rw [sub_pos,div_lt_iff₀ hk,one_mul];exact ht.2
  simpa [betaWeight] using (Real.rpow_nonneg h.le q)

lemma weight_zero_cont {K q : ℝ} (hq : 0 ≤ q) : Continuous (betaWeight 0 q K) := by
  unfold betaWeight
  simp only [Real.rpow_zero,one_mul,add_zero,Real.Gamma_one,div_one]
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hq)

lemma weight_zero_integrable {K q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn (betaWeight 0 q K) (Ioo 0 K) :=
  (weight_zero_cont hq).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma weight_translate {K q : ℝ} (hk : 0 < K) (hq : 0 ≤ q)
    (S : Set ℝ) (hS : MeasurableSet S) (hs : S ⊆ Iic (K/2)) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    (acMeasure K (betaWeight 0 q K)).real (pull y S) ≤
      Real.exp (2*q/K) * (acMeasure K (betaWeight 0 q K)).real S := by
  have hm := (weight_zero_cont (K:=K) hq).measurable
  have hp := weight_zero_nonneg (q:=q) hk
  let f := (Ioo 0 K).indicator (S.indicator (betaWeight 0 q K))
  have hf : Integrable f := ((weight_zero_integrable hq).indicator hS).integrable_indicator
    measurableSet_Ioo
  rw [ac_set hm hp (pull_meas hS _),ac_set hm hp hS,←integral_indicator measurableSet_Ioo,←integral_indicator measurableSet_Ioo]
  change _ ≤ _*(∫ t, f t)
  rw [← integral_add_left_eq_self f y,← integral_const_mul]
  apply integral_mono
  · exact ((weight_zero_integrable hq).indicator (pull_meas hS y)).integrable_indicator measurableSet_Ioo
  · exact (hf.comp_add_left y).const_mul _
  intro t
  have hfn : 0 ≤ f (y+t) := by
    unfold f
    by_cases ht : y+t ∈ Ioo 0 K
    · rw [indicator_of_mem ht]
      by_cases ha : y+t ∈ S
      · rw [indicator_of_mem ha]; exact hp _ ht
      simp [ha]
    simp [ht]
  have hnon := mul_nonneg (Real.exp_pos (2*q/K)).le hfn
  by_cases ht : t ∈ Ioo 0 K
  · rw [indicator_of_mem ht]
    by_cases hy' : t ∈ pull y S
    · change y+t ∈ S at hy'
      have hh : y+t ≤ K/2 := hs hy'
      have ha : y+t ∈ Ioo 0 K := ⟨add_pos_of_nonneg_of_pos hy.1 ht.1,by linarith⟩
      rw [indicator_of_mem (show t ∈ pull y S from hy')]
      change _ ≤ Real.exp (2*q/K) * f (y+t)
      unfold f
      rw [indicator_of_mem ha,indicator_of_mem hy']
      have hr := ratio_bound hq hk hh hy
      simpa [betaWeight,add_sub_cancel_left] using hr
    rw [indicator_of_notMem hy']
    exact hnon
  rw [indicator_of_notMem ht]
  exact hnon

end BetaSplit
end
end

-- ACMass
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

lemma shape_mass {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (∫ t in (0:ℝ)..1, shape q (rho 0 q) n t) =
      width n*rho 0 q n*(Real.Gamma (1+q/width n))⁻¹ := by
  have hh := div_pos hq (wp n)
  unfold shape amp
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1 < q/width n-1)),
    sub_add_cancel,Real.one_rpow,Real.zero_rpow hh.ne',sub_zero]
  have hk := (wp n).ne'
  have hg := (Real.Gamma_pos_of_pos (by linarith : 0 < 1+q/width n)).ne'
  have hq' := hq.ne'
  field_simp

lemma gamma_mass_error (q : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      width n*rho 0 q n*((Real.Gamma (1+q/width n))⁻¹-1) ≤ M := by
  let g t := (Real.Gamma t)⁻¹
  have hd : DifferentiableAt ℝ g 1 :=
    (Real.differentiableAt_Gamma (fun m => by have := Nat.cast_nonneg (α:=ℝ) m; linarith)).inv
      (by simp)
  have hw := (div_width q).const_add 1
  rw [add_zero] at hw
  have hh := ((rho_lim 0 q).mul_const q).mul ((continuousAt_dslope_same.mpr hd).tendsto.comp hw)
  let d := 1*q*dslope g 1 1
  refine ⟨|d|+1,by positivity,?_⟩
  filter_upwards [hh.eventually (ge_mem_nhds (show d < |d|+1 by linarith [le_abs_self d]))]
    with n hn
  refine le_trans (le_of_eq ?_) hn
  have he := sub_smul_dslope g 1 (1+q/width n)
  rw [add_sub_cancel_left,smul_eq_mul] at he
  have h1 : g 1 = 1 := by simp [g]
  rw [h1] at he
  change width n*rho 0 q n*(g (1+q/width n)-1) = rho 0 q n*q*dslope g 1 (1+q/width n)
  rw [←he]
  have hk := (wp n).ne'
  field_simp

theorem mass_control {q : ℝ} (hq : 0 < q) (hr : Remainder 0 q (aDens 0 q))
    (ha : ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ aDens 0 q n t) :
    let s n := (acMeasure 1 (aDens 0 q n)).real univ
    ∀ᶠ n in atTop, s n < 1 ∧ s n*Real.exp (2*q/width n) < 1 := by
  have hi := short_integrable le_rfl hq.le hr
  obtain ⟨M,hM,hg⟩ := gamma_mass_error q
  obtain ⟨E,e,C,hC,he,_,hb,_⟩ := hr
  apply mass_eventually (d:=logRatio 0 q) (C:=M+C) hq (by positivity) width_tendsto
  filter_upwards [hi,ha,he,hb,hg] with n hi' ha' he' hb' hg'
  rw [ac_total (short_meas 0 q n) ha']
  have hid : Real.exp ((logRatio 0 q - q*Real.log (width n))/width n) = rho 0 q n := by
    simp [rho,rhoK,sub_eq_add_neg]
  rw [hid]
  have hs := int_reflect (shape_int hq.le (rho 0 q) n)
  have ha'' : Int01 (aDens 0 q n) := by
    rwa [Int01,intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (ha''.const_mul (width n)) (hs.add (intervalIntegrable_const (c:=C))) (by
      intro t ht
      rw [he' t ht]
      simp only [shortForm,show shape 0 (fun _ => 1) n t = 0 by simp [shape,amp],zero_add]
      exact add_le_add le_rfl (abs_le.mp (hb' t ht)).2)
  have hh := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
    (shape q (rho 0 q) n) 1
  rw [sub_self,sub_zero,shape_mass hq] at hh
  rw [intervalIntegral.integral_add hs intervalIntegrable_const,hh,intervalIntegral.integral_const,
    sub_zero,one_smul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at h
  rw [←sub_le_iff_le_add',le_div_iff₀ (wp _)]
  linarith only [h,hg']

end BetaSplit
end
end

-- SignedFourier
section
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace BetaSplit

def upperPart (b : ℝ → ℝ) (t : ℝ) := max (b t) 0
def lowerPart (b : ℝ → ℝ) (t : ℝ) := max (-b t) 0
lemma upper_meas {b : ℝ → ℝ} (h : Measurable b) : Measurable (upperPart b) := by
  unfold upperPart;fun_prop
lemma lower_meas {b : ℝ → ℝ} (h : Measurable b) : Measurable (lowerPart b) := by
  unfold lowerPart;fun_prop
lemma up_pos {d : ℝ} {b : ℝ → ℝ} : ∀ t ∈ Ioo 0 d, 0 ≤ upperPart b t :=
  fun _ _ => le_max_right _ _
lemma down_pos {d : ℝ} {b : ℝ → ℝ} : ∀ t ∈ Ioo 0 d, 0 ≤ lowerPart b t :=
  fun _ _ => le_max_right _ _

lemma raw_int {b : ℝ → ℝ} {d : ℝ} (hi : IntegrableOn b (Ioo 0 d)) (u : ℝ) :
    Integrable (fun t => (b t:ℂ)*wave u t) (volume.restrict (Ioo 0 d)) := by
  apply hi.norm.mono'
  · exact ((hi.ofReal (𝕜:=ℂ)).aestronglyMeasurable).mul (wave_cont u).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by simp [norm_wave]

lemma raw_signed {b : ℝ → ℝ} {d : ℝ} (hi : IntegrableOn b (Ioo 0 d)) (u : ℝ) :
    rawFourier d 0 0 b u =
    rawFourier d 0 0 (upperPart b) u - rawFourier d 0 0 (lowerPart b) u := by
  have hp : IntegrableOn (upperPart b) (Ioo 0 d) := hi.pos_part
  have hn : IntegrableOn (lowerPart b) (Ioo 0 d) := hi.neg.pos_part
  simp only [rawFourier,Complex.ofReal_zero,add_zero,zero_mul]
  rw [←integral_sub (raw_int hp u) (raw_int hn u)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only [upperPart,lowerPart]
  rcases le_total 0 (b t) with h | h
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]

lemma ac_char {a : ℝ → ℝ} {d : ℝ} (hm : Measurable a) (hi : IntegrableOn a (Ioo 0 d))
    (hp : ∀ t ∈ Ioo 0 d, 0 ≤ a t) (u : ℝ) :
    charFun (acMeasure d a) u = rawFourier d 0 0 a u := by
  simpa [fullMeasure] using full_char hm hi hp (le_refl 0) (le_refl 0) u

lemma add_char (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (u : ℝ) :
    charFun (μ+ν) u = charFun μ u + charFun ν u := by
  simp only [charFun_apply_real,←Complex.ofReal_mul]
  exact integral_add_measure (wave_int u μ) (wave_int u ν)

lemma signed_balance {a b : ℝ → ℝ} {q K : ℝ} (hk : 1 < K) (hq : 0 ≤ q)
    (ham : Measurable a) (hbm : Measurable b)
    (hai : IntegrableOn a (Ioo 0 1)) (hbi : IntegrableOn b (Ioo 0 (K-1)))
    (hap : ∀ t ∈ Ioo 0 1, 0 ≤ a t)
    (he : ∀ u : ℝ, 1 < u → rawFourier 1 1 0 a u * rawFourier (K-1) 0 0 b u =
        rawFourier K 0 0 (betaWeight 0 q K) u) :
    let σ := acMeasure 1 a
    let P := acMeasure (K-1) (upperPart b)
    let N := acMeasure (K-1) (lowerPart b)
    P + σ.conv P = acMeasure K (betaWeight 0 q K) + N + σ.conv N := by
  have hk' := zero_lt_one.trans hk
  have hp : IntegrableOn (upperPart b) (Ioo 0 (K-1)) := hbi.pos_part
  have hn : IntegrableOn (lowerPart b) (Ioo 0 (K-1)) := hbi.neg.pos_part
  have hg := (raw_analytic zero_le_one ham hai hap zero_le_one le_rfl).mul
    ((raw_analytic (sub_nonneg.mpr hk.le) (upper_meas hbm) hp up_pos le_rfl le_rfl).sub
    (raw_analytic (sub_nonneg.mpr hk.le) (lower_meas hbm) hn down_pos le_rfl le_rfl))
  have hf := weight_analytic (p:=0) le_rfl hq hk'
  have hall := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hg hf
    isPreconnected_univ (mem_univ (2:ℝ)) (by
      filter_upwards [Ioi_mem_nhds (by norm_num : (1:ℝ)<2)] with v hv
      simp only [Pi.sub_apply,← raw_signed hbi]
      exact he v hv)
  let := ac_finite hai hap
  let := ac_finite hp up_pos
  let := ac_finite hn down_pos
  let := ac_finite (weight_zero_integrable hq) (weight_zero_nonneg hk')
  dsimp only
  apply Measure.ext_of_charFun
  funext u
  rw [add_char,add_char,add_char,charFun_conv,charFun_conv,ac_char ham hai hap,
    ac_char (upper_meas hbm) hp up_pos,ac_char (lower_meas hbm) hn down_pos,
    ac_char (weight_zero_cont hq).measurable (weight_zero_integrable hq) (weight_zero_nonneg hk'),
    ←hall (mem_univ u)]
  have haa : rawFourier 1 1 0 a u = 1 + rawFourier 1 0 0 a u := by simp [rawFourier,add_comm]
  simp only [Pi.sub_apply,haa]
  ring

end BetaSplit
end
end

-- AtomRecovery
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace BetaSplit

lemma upper_zero {b : ℝ → ℝ} {d W : ℝ} (hm : Measurable b) :
    (acMeasure d (upperPart b)).real (Iic W ∩ {x | b x < 0}) = 0 := by
  rw [ac_set (upper_meas hm) up_pos (measurableSet_Iic.inter (measurableSet_lt hm measurable_const))]
  have h : (Iic W ∩ {x | b x < 0}).indicator (upperPart b) = 0 := by
    funext t
    by_cases hh : t ∈ Iic W ∩ {x | b x < 0}
    · rw [indicator_of_mem hh,upperPart,max_eq_right (le_of_lt hh.2)];rfl
    rw [indicator_of_notMem hh];rfl
  rw [h];simp

lemma lower_set {b : ℝ → ℝ} {d W : ℝ} (hm : Measurable b) :
    (acMeasure d (lowerPart b)).real (Iic W) =
      (acMeasure d (lowerPart b)).real (Iic W ∩ {x | b x < 0}) := by
  rw [ac_set (lower_meas hm) down_pos measurableSet_Iic,
    ac_set (lower_meas hm) down_pos (measurableSet_Iic.inter (measurableSet_lt hm measurable_const))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases h : x ∈ Iic W
  · rw [indicator_of_mem h]
    rcases lt_or_ge (b x) 0 with h'|h'
    · rw [indicator_of_mem (show x ∈ Iic W ∩ {x | b x < 0} from ⟨h,h'⟩)]
    rw [indicator_of_notMem (show x ∉ Iic W ∩ {x | b x < 0} from fun a => h'.not_gt a.2)]
    exact max_eq_right (neg_nonpos.mpr h')
  simp [h]

lemma lower_zero_ae {b : ℝ → ℝ} {d W : ℝ} (hm : Measurable b)
    (hi : IntegrableOn b (Ioo 0 d))
    (h : (acMeasure d (lowerPart b)).real (Iic W) = 0) :
    ∀ᵐ x : ℝ, x ∈ Ioo 0 d → x ≤ W → 0 ≤ b x := by
  rw [ac_set (lower_meas hm) down_pos measurableSet_Iic] at h
  have hl : IntegrableOn (lowerPart b) (Ioo 0 d) := hi.neg.pos_part
  have ha := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (indicator_nonneg
    (s:=Iic W) (f:=lowerPart b) (fun _ _ => le_max_right _ _)))
    (hl.indicator measurableSet_Iic)).mp h
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp ha] with x hx
  intro hx' h'
  have hv := hx hx'
  rw [indicator_of_mem (mem_Iic.mpr h'),Pi.zero_apply,lowerPart] at hv
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq hv)

theorem measure_atom_half {a b : ℝ → ℝ} {q K : ℝ} (hk : 1 < K) (hq : 0 ≤ q)
    (ham : Measurable a) (hbm : Measurable b)
    (hai : IntegrableOn a (Ioo 0 1)) (hbi : IntegrableOn b (Ioo 0 (K-1)))
    (hap : ∀ t ∈ Ioo 0 1, 0 ≤ a t)
    (he : ∀ u : ℝ, 1 < u → rawFourier 1 1 0 a u * rawFourier (K-1) 0 0 b u =
        rawFourier K 0 0 (betaWeight 0 q K) u)
    (hs : (acMeasure 1 a).real univ < 1)
    (hw : (acMeasure 1 a).real univ * Real.exp (2*q/K) < 1) :
    ∀ᵐ x : ℝ, x ∈ Ioo 0 (K-1) → x ≤ K/2 → 0 ≤ b x := by
  have hk' := zero_lt_one.trans hk
  have hp : IntegrableOn (upperPart b) (Ioo 0 (K-1)) := hbi.pos_part
  have hn : IntegrableOn (lowerPart b) (Ioo 0 (K-1)) := hbi.neg.pos_part
  let := ac_finite hai hap
  let := ac_finite hp up_pos
  let := ac_finite hn down_pos
  let := ac_finite (weight_zero_integrable hq) (weight_zero_nonneg hk')
  have h := signed_balance hk hq ham hbm hai hbi hap he
  exact lower_zero_ae hbm hbi (signed_contraction _ _ _ _ (ac_support a) hs hw
    (Real.exp_pos _).le h (weight_translate hk' hq)
    (measurableSet_Iic.inter (measurableSet_lt hbm measurable_const)) inter_subset_left
    (upper_zero hbm) (lower_set hbm))

lemma positive_a {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p+q)
    (hi : ExteriorInversion p q) (hr : Remainder p q (aDens p q)) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ aDens p q n t := by
  obtain ⟨he,s,ho,hm⟩ := short_verified hp hq (correction_verified hp hq) (exterior_samples hi) hr
  filter_upwards [short_of_estimates p q hp hq hs (fun n x => width n*aDens p q n x) s ho he hm]
    with n hn
  exact fun t ht => (pos_of_mul_pos_right (hn t ht) (wp n).le).le

theorem atomic_recovery {q : ℝ} (hq : 0 < q)
    (hi : ExteriorInversion 0 q) (hr : Remainder 0 q (aDens 0 q)) :
    ∀ᶠ n in atTop, ∀ᵐ x : ℝ, x ∈ Ioo 0 (width n-1) → x ≤ width n/2 → 0 ≤ bDens 0 q n x := by
  have ha := positive_a le_rfl hq.le (by linarith) hi hr
  filter_upwards [ha,hi,mass_control hq hr ha,short_integrable le_rfl hq.le hr,
    long_integrable le_rfl hq.le hi] with n ha' hi' hm hs hl
  refine measure_atom_half (width_gt n) hq.le (short_meas _ _ n) (long_meas le_rfl hq.le n)
    hs hl ha' ?_ hm.1 hm.2
  intro v hv
  have ht := hi' v (hv.trans_le (le_abs_self v))
  simp only [atomL,if_true,atomR,hq.ne',if_false] at ht
  rw [ht.1,ht.2,exterior_product le_rfl hq.le n hv]

end BetaSplit
end
end

-- JoinAE
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def LeftAE (p q : ℝ) :=
  ∀ᶠ n in atTop, ∀ᵐ x : ℝ, x ∈ Ioo 0 (width n-1) → x ≤ width n/2 → 0 ≤ bDens p q n x

theorem ae_pair {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : LeftAE p q) (hr : LeftAE q p) :
    ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict (Ioo 0 (width n-1)), 0 ≤ bDens p q n x := by
  filter_upwards [hl,hr] with n hn hm
  have hv := ((volume : Measure ℝ).measurePreserving_sub_left (width n-1)).quasiMeasurePreserving.ae hm
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hn,hv] with x hx hy
  intro h
  rcases le_total x (width n/2) with ht | ht
  · exact hx h ht
  have hh : width n-1-x ∈ Ioo (0:ℝ) (width n-1) := ⟨sub_pos.mpr h.2,by linarith [h.1]⟩
  have ha := hy hh (by linarith : width n-1-x ≤ width n/2)
  rw [b_flip hp hq n x h] at ha
  exact nonneg_of_mul_nonneg_right ha (refMass_pos p q n)

lemma raw_upper {b : ℝ → ℝ} {d : ℝ} (h : ∀ᵐ x ∂volume.restrict (Ioo 0 d), 0 ≤ b x) (u : ℝ) :
    rawFourier d 0 0 (upperPart b) u = rawFourier d 0 0 b u := by
  unfold rawFourier
  congr 2
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [upperPart,max_eq_left hx]

theorem decompose_ae {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p+q)
    (hi : ExteriorInversion p q) (hr : Remainder p q (aDens p q))
    (hl : LeftAE p q) (hw : LeftAE q p) : Decomposes (1+p) (1+q) := by
  obtain ⟨n,ha,hb,hai,hbi,hf⟩ := ((positive_a hp hq hs hi hr).and
    ((ae_pair hp hq hl hw).and ((short_integrable hp hq hr).and
      ((long_integrable hp hq hi).and (verified_rays hp hq hi))))).exists
  refine exterior_criterion hp hq (width_gt n) (even_size n) (left_mass_nn p n)
    (right_mass_nn p q n) (short_meas p q n) (upper_meas (long_meas hp hq n)) hai
    (show IntegrableOn (upperPart (bDens p q n)) (Ioo 0 (width n-1)) volume from hbi.pos_part)
    ha up_pos ?_
  intro v hv
  obtain ⟨D,L,Y,hA,hB,hF⟩ := RayFactors.onExterior hp hq (width_gt n).le hf v hv
  exact ⟨D,L,Y,hA,(raw_upper hb v).trans hB,hF⟩

end BetaSplit
end
end

-- GammaSplit
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def gammaCoeff (p q : ℝ) (n : ℕ) :=
  (p:ℂ) + cTerm p q / kC n + kC n * leadD (jump p q n)
def gammaBase (p : ℝ) (n : ℕ) (z : ℂ) :=
  exp ((-(p:ℂ) * log (1+z)) * (kC n)⁻¹)
def gammaModel (p q : ℝ) (n : ℕ) (z : ℂ) :=
  gammaBase p n z * (1 + gammaCoeff p q n / (1+z) * (kC n)⁻¹)
def fullModel (p q : ℝ) (n : ℕ) (z : ℂ) :=
  gammaModel p q n z + (rho p q n:ℂ) * exp (-z) * gammaModel q p n (-z)
def scaledW (p q : ℝ) (n : ℕ) (u : ℝ) :=
  kC n * (trialA p q n u - fullModel p q n (zfreq u))
def realInverse (F : ℝ → ℂ) (t : ℝ) : ℝ :=
  (∫ u : ℝ, (F u * wave (-u) t).re) / (2*Real.pi)

def adjSlope (t : ℝ) := -dslope Real.exp 0 (-t)
def sideAdj (p q : ℝ) (n : ℕ) (t : ℝ) :=
  (p * adjSlope t + (gammaCoeff p q n).re * Real.exp (-t)) /
    Real.Gamma (1+p/width n) * t^(p/width n)
def errA (p q : ℝ) (n : ℕ) (t : ℝ) :=
  sideAdj p q n t + rho p q n * sideAdj q p n (1-t) + realInverse (scaledW p q n) t

def aSpec (p q : ℝ) (n : ℕ) :=
  (Ioo (0:ℝ) 1).indicator (fun t => (width n)⁻¹ * shortForm p q (rho p q) (errA p q) n t)

lemma adjSlope_cont : Continuous adjSlope := by
  have h : Continuous (dslope Real.exp 0) := continuousOn_univ.mp
    ((continuousOn_dslope (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 0)).mpr
      ⟨Real.continuous_exp.continuousOn,Real.differentiableAt_exp⟩)
  exact (h.comp continuous_neg).neg

lemma adjSlope_eq (t : ℝ) : t * adjSlope t = Real.exp (-t) - 1 := by
  simpa [adjSlope,smul_eq_mul] using sub_smul_dslope Real.exp 0 (-t)

lemma scaledW_meas (p q : ℝ) (n : ℕ) : Measurable (scaledW p q n) := by
  have ht := trialA_meas p q n
  unfold scaledW fullModel gammaModel gammaBase zfreq
  fun_prop

lemma realInverse_meas {F : ℝ → ℂ} (hf : Measurable F) : Measurable (realInverse F) := by
  unfold realInverse
  apply Measurable.div_const
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry wave
  fun_prop

lemma errA_meas (p q : ℝ) (n : ℕ) : Measurable (errA p q n) := by
  have ht := realInverse_meas (scaledW_meas p q n)
  have hs := adjSlope_cont.measurable
  unfold errA sideAdj
  fun_prop

lemma spec_meas (p q : ℝ) (n : ℕ) : Measurable (aSpec p q n) := by
  have ht := errA_meas p q n
  unfold aSpec shortForm shape
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

end BetaSplit
end
end

-- ShiftLog
section
open Complex Set Filter Topology MeasureTheory Bornology
noncomputable section
namespace BetaSplit

lemma zfreq_re (u : ℝ) : (zfreq u).re = 0 := by simp [zfreq]
lemma zfreq_neg (u : ℝ) : zfreq (-u) = -zfreq u := by simp [zfreq]

lemma shift_square (u : ℝ) : ‖1+zfreq u‖ ^ 2 = 1+|u|^2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  simp [zfreq,sq]

lemma shift_large (u : ℝ) : 1 ≤ ‖1+zfreq u‖ ∧ |u| ≤ ‖1+zfreq u‖ := by
  have h := shift_square u
  have hn := norm_nonneg (1+zfreq u)
  constructor <;> nlinarith [sq_nonneg |u|]

lemma shift_ne (u : ℝ) : 1+zfreq u ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (shift_large u).1)

lemma shift_log_est {u : ℝ} (hu : 1 < |u|) :
    ‖log (1+zfreq u) - log (zfreq u) - (1+zfreq u)⁻¹‖ ≤ 2/|u|^2 := by
  let z := zfreq u
  have h : 1+z ≠ 0 := shift_ne u
  have hn : z ≠ 0 := zfreq_ne hu
  have harg := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr (le_of_eq (zfreq_re u).symm))
  have harg' := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl
    (show 0 < (1+z).re by simp [z,zfreq_re])))
  have he : exp (log z - log (1+z)) = 1 + -(1+z)⁻¹ := by
    rw [exp_sub,exp_log hn,exp_log h]
    field_simp;ring
  have hl : log (1 + -(1+z)⁻¹) = log z - log (1+z) := by
    change -(Real.pi/2) ≤ z.arg ∧ z.arg ≤ Real.pi/2 at harg
    rw [← he,log_exp] <;> rw [sub_im,log_im,log_im] <;>
      linarith [harg.1,harg.2,harg'.1,harg'.2]
  have hs : 4/3 ≤ ‖1+z‖ := by
    have hh : ‖1+z‖^2 = 1+|u|^2 := shift_square u
    nlinarith [norm_nonneg (1+z)]
  have hsmall : ‖-(1+z)⁻¹‖ ≤ 3/4 := by
    rw [norm_neg,norm_inv,inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖1+z‖)]
    linarith
  have hrem := norm_log_one_add_sub_self_le (hsmall.trans_lt (by norm_num : (3:ℝ)/4<1))
  have hb : (1-‖-(1+z)⁻¹‖)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖-(1+z)⁻¹‖)]
    linarith
  have hc := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖-(1+z)⁻¹‖)
  rw [hl,show log z-log (1+z)- -(1+z)⁻¹ = -(log (1+z)-log z-(1+z)⁻¹) by ring,
    norm_neg] at hrem
  have h1 : ‖log (1+z)-log z-(1+z)⁻¹‖ ≤ 2 * ‖-(1+z)⁻¹‖^2 := by linarith
  rw [norm_neg,norm_inv,inv_pow,←div_eq_mul_inv] at h1
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num)
    (pow_pos (one_pos.trans hu) _) (pow_le_pow_left₀ (abs_nonneg _) (shift_large u).2 _))

lemma inv_shift_est {u : ℝ} (hu : 1 < |u|) :
    ‖(zfreq u)⁻¹-(1+zfreq u)⁻¹‖ ≤ 1/|u|^2 := by
  have h := shift_ne u
  have hn := zfreq_ne hu
  rw [show (zfreq u)⁻¹-(1+zfreq u)⁻¹ = 1/(zfreq u*(1+zfreq u)) by field_simp;ring,
    norm_div,norm_mul,norm_one,zfreq_norm,sq]
  exact div_le_div_of_nonneg_left one_pos.le (mul_pos (one_pos.trans hu) (one_pos.trans hu))
    (mul_le_mul_of_nonneg_left (shift_large u).2 (abs_nonneg _))

lemma base_norm {p : ℝ} (hp : 0 ≤ p) (n : ℕ) (u : ℝ) :
    ‖gammaBase p n (zfreq u)‖ ≤ 1 := by
  have hk : (kC n)⁻¹ = (↑((width n)⁻¹):ℂ) := by simp [kC,width]
  rw [gammaBase,norm_exp,Real.exp_le_one_iff,hk,neg_mul,neg_mul,neg_re,neg_nonpos]
  simp only [mul_re,mul_im,ofReal_im,mul_zero,zero_mul,sub_zero,ofReal_re,log_re]
  exact mul_nonneg (mul_nonneg hp (Real.log_nonneg (shift_large u).1)) (inv_pos.mpr (wp _)).le

end BetaSplit
end
end

-- IntegrableTail
section
open Complex MeasureTheory Set Filter Topology Bornology
noncomputable section
namespace BetaSplit

def TailBound (F : ℕ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| →
    ‖F n u‖ ≤ C / (|u| * Real.sqrt |u|)

variable {F G : ℕ → ℝ → ℂ} {p q : ℝ}

lemma TailBound.add (hf : TailBound F) (hg : TailBound G) :
    TailBound (fun n u => F n u + G n u) := by
  obtain ⟨C,hc,hf⟩ := hf
  obtain ⟨D,hd,hg⟩ := hg
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  filter_upwards [hf,hg] with n hn hm
  intro u hu
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add (hn u hu) (hm u hu))

lemma TailBound.mul_left (hf : TailBound F) (G : ℕ → ℝ → ℂ)
    {A : ℝ} (ha : 0 ≤ A) (hg : ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| → ‖G n u‖ ≤ A) :
    TailBound (fun n u => G n u * F n u) := by
  obtain ⟨C,hc,hf⟩ := hf
  refine ⟨A*C,mul_nonneg ha hc,?_⟩
  filter_upwards [hf,hg] with n hn hm
  intro u hu
  rw [norm_mul,mul_div_assoc]
  exact mul_le_mul (hm u hu) (hn u hu) (norm_nonneg _) ha

lemma TailBound.mul_limit (hf : TailBound F) {a : ℕ → ℂ} {l : ℂ}
    (ha : Tendsto a atTop (𝓝 l)) :
    TailBound (fun n u => a n * F n u) := by
  apply hf.mul_left _ (by positivity : 0 ≤ ‖l‖+1)
  filter_upwards [ha.norm.eventually_le_const (show ‖l‖ < ‖l‖+1 by linarith)] with n h
  exact fun _ _ => h

lemma TailBound.congr (hf : TailBound F)
    (he : ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| → F n u = G n u) : TailBound G := by
  obtain ⟨C,hc,hf⟩ := hf
  refine ⟨C,hc,?_⟩
  filter_upwards [hf,he] with n hn hm
  intro u hu
  rw [←hm u hu]
  exact hn u hu

lemma TailBound.of_square {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| → ‖F n u‖ ≤ C/|u|^2) : TailBound F := by
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with n hn
  intro u hu
  have hpos := zero_lt_one.trans hu
  apply (hn u hu).trans
  apply div_le_div_of_nonneg_left hc (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hpos.le,by nlinarith⟩) hpos.le

lemma TailBound.flip (hf : TailBound F) : TailBound (fun n u => F n (-u)) := by
  obtain ⟨C,hc,hf⟩ := hf
  refine ⟨C,hc,?_⟩
  filter_upwards [hf] with n hn
  intro u hu
  simpa only [abs_neg] using hn (-u) (by rwa [abs_neg])

lemma large_K {P : ℂ → Prop} (h : ∀ᶠ z in cobounded ℂ, P z) :
    ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| → P (kC n*zfreq u) := by
  rw [← comap_norm_atTop,eventually_comap] at h
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  filter_upwards [width_tendsto.eventually (eventually_ge_atTop R)] with n hn
  intro u hu
  apply hR _ _ _ rfl
  rw [norm_mul,k_norm,zfreq_norm]
  exact le_trans hn (le_mul_of_one_le_right (wp n).le hu.le)

theorem logU_tail (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TailBound (fun n u => log (U p q (kC n*zfreq u)) - cTerm p q/(kC n*zfreq u)) := by
  obtain ⟨d,hd⟩ := logU_second hp hq
  apply TailBound.of_square (by positivity : 0 ≤ ‖d‖+1)
  filter_upwards [large_K (hd.norm.eventually_le_const (by linarith : ‖d‖ < ‖d‖+1))] with n hn
  intro u hu
  have hpos := zero_lt_one.trans hu
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hh := hn u hu
  rw [norm_mul,norm_pow,norm_mul,k_norm,zfreq_norm] at hh
  apply le_trans _ hh
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le
    (le_mul_of_one_le_left hpos.le (width_gt n).le) _) (norm_nonneg _)

lemma gammaCoeff_limit (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (gammaCoeff p q) atTop (𝓝 ((p:ℂ)+leadD (jumpFirst p q))) := by
  have h := ((kC_inv.const_mul (cTerm p q)).const_add (p:ℂ)).add (lead_limit hp hq)
  rw [mul_zero,add_zero] at h
  exact h.congr fun n => by rw [gammaCoeff,div_eq_mul_inv]

end BetaSplit
end
end

-- ScaledExponent
section
open Complex MeasureTheory Set Filter Topology Bornology
noncomputable section
namespace BetaSplit
variable {p q : ℝ}

def ampArg (p q : ℝ) (n : ℕ) (u : ℝ) :=
  (p:ℂ) * (log (1+zfreq u)-log (zfreq u)) + log (U p q (kC n*zfreq u)) +
    kC n * correction p q n (zfreq u)

lemma arg_tail (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TailBound (fun n u => ampArg p q n u - gammaCoeff p q n / (1+zfreq u)) := by
  have h1 : TailBound (fun _ u => log (1+zfreq u)-log (zfreq u)-(1+zfreq u)⁻¹) :=
    TailBound.of_square (by norm_num : (0:ℝ) ≤ 2) (Eventually.of_forall fun _ _ hu => shift_log_est hu)
  have h2 : TailBound (fun _ u => (zfreq u)⁻¹-(1+zfreq u)⁻¹) :=
    TailBound.of_square one_pos.le (Eventually.of_forall fun _ _ hu => inv_shift_est hu)
  have h3 : TailBound (fun n u => kC n * (correction p q n (zfreq u) -
      leadD (jump p q n)/zfreq u)) := by
    obtain ⟨C,hc,h⟩ := correction_tail hp hq
    exact ⟨C,hc.le,h⟩
  have h4 := (kC_inv.const_mul (cTerm p q)).add (lead_limit hp hq)
  apply ((((h1.mul_limit (tendsto_const_nhds (x:=(p:ℂ)))).add
    (logU_tail hp hq)).add h3).add (h2.mul_limit h4)).congr
  apply Eventually.of_forall
  intro n u _
  simp only [ampArg,gammaCoeff,div_eq_mul_inv,mul_inv]
  ring

lemma arg_first (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| → ‖ampArg p q n u‖ ≤ C/|u| := by
  obtain ⟨C,hc,h⟩ := arg_tail hp hq
  let M := ‖(p:ℂ)+leadD (jumpFirst p q)‖+1
  have hm : 0 < M := by unfold M;positivity
  refine ⟨C+M,by positivity,?_⟩
  filter_upwards [h,(gammaCoeff_limit hp hq).norm.eventually_le_const
    (show ‖(p:ℂ)+leadD (jumpFirst p q)‖ < M by unfold M;linarith)] with n hn he
  intro u hu
  have hh := one_pos.trans hu
  rw [add_div]
  apply le_trans (norm_le_norm_sub_add (ampArg p q n u) (gammaCoeff p q n/(1+zfreq u)))
  apply add_le_add
  · exact (hn u hu).trans (div_le_div_of_nonneg_left hc hh
      (le_mul_of_one_le_right hh.le (Real.one_le_sqrt.mpr hu.le)))
  rw [norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hh (shift_large u).2).trans
    (div_le_div_of_nonneg_right he hh.le)

lemma exp_tail (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TailBound (fun n u => kC n * (exp (ampArg p q n u * (kC n)⁻¹)-1) -
      gammaCoeff p q n / (1+zfreq u)) := by
  obtain ⟨C,hc,h⟩ := arg_first hp hq
  have hh : TailBound (fun n u => kC n * (exp (ampArg p q n u*(kC n)⁻¹) - 1 -
      ampArg p q n u*(kC n)⁻¹)) := by
    apply TailBound.of_square (sq_nonneg C)
    filter_upwards [h,width_tendsto.eventually (eventually_ge_atTop C)] with n hn hw
    intro u hu
    have hu' := one_pos.trans hu
    have hk := wp n
    have h1 : ‖ampArg p q n u*(kC n)⁻¹‖ ≤ 1 := by
      rw [norm_mul,norm_inv,k_norm,←div_eq_mul_inv,div_le_iff₀ hk,one_mul]
      exact (hn u hu).trans ((div_le_self hc.le hu.le).trans hw)
    rw [norm_mul,k_norm]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_id_le h1) hk.le)
    rw [norm_mul,norm_inv,k_norm,mul_pow,inv_pow,←div_eq_mul_inv,←mul_div_assoc]
    calc
      _ = ‖ampArg p q n u‖^2/width n := by field_simp
      _ ≤ ‖ampArg p q n u‖^2 := div_le_self (sq_nonneg _) (width_gt n).le
      _ ≤ _ := by rw [←div_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hn u hu) _
  refine (hh.add (arg_tail hp hq)).congr (Eventually.of_forall fun n u _ => ?_)
  rw [mul_sub (kC n),mul_left_comm (kC n) (ampArg p q n u),mul_inv_cancel₀ (kC_ne _),mul_one]
  ring

lemma gamma_ratio {n : ℕ} {u : ℝ} (hu : 1 < |u|) (hne : U p q (kC n*zfreq u) ≠ 0) :
    exp (correction p q n (zfreq u)) * Lroot p q (size n) (zfreq u) =
      gammaBase p n (zfreq u) * exp (ampArg p q n u*(kC n)⁻¹) := by
  rw [root_exp p q _ _ (zfreq_ne hu) hne,gammaBase,←exp_add,←exp_add]
  congr 1
  unfold rootArg ampArg
  have hk := kC_ne n
  field_simp
  ring

def leftW (p q : ℝ) (n : ℕ) (u : ℝ) :=
  kC n * (exp (correction p q n (zfreq u)) * Lroot p q (size n) (zfreq u) -
    gammaModel p q n (zfreq u))

lemma left_tail (hp : 0 ≤ p) (hq : 0 ≤ q) : TailBound (leftW p q) := by
  have h := (exp_tail hp hq).mul_left (fun n u => gammaBase p n (zfreq u)) one_pos.le
    (Eventually.of_forall fun n u _ => base_norm hp n u)
  apply h.congr
  filter_upwards [large_K ((U_limit hp hq).eventually
    (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0)))] with n hn
  intro u hu
  rw [leftW,gamma_ratio hu (hn u hu),gammaModel]
  have hk := kC_ne n
  field_simp
  ring

end BetaSplit
end
end

-- ModelLimit
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def ConvergesC (f : ℕ → ℂ) := ∃ l, Tendsto f atTop (𝓝 l)
def VariationC (i : ℕ → ℕ) (f : ℕ → ℂ) := ConvergesC (fun n => kC (i n)*(f n-1))
variable {p q : ℝ} {i : ℕ → ℕ} {f g : ℕ → ℂ}

lemma VariationC.lim (hf : VariationC i f) (hi : Tendsto i atTop atTop) :
    Tendsto f atTop (𝓝 1) :=
  unscale (fun n => kC_ne (i n)) (kC_inv.comp hi) hf.choose_spec

lemma VariationC.mul (hf : VariationC i f) (hg : VariationC i g) (hi : Tendsto i atTop atTop) :
    VariationC i (fun n => f n*g n) := by
  have h := (hf.choose_spec.mul (hg.lim hi)).add hg.choose_spec
  exact ⟨_,h.congr fun n => by ring⟩

lemma VariationC.diff (hf : VariationC i f) (hg : VariationC i g) :
    ConvergesC (fun n => kC (i n)*(f n-g n)) :=
  ⟨_,(hf.choose_spec.sub hg.choose_spec).congr fun n => by ring⟩

lemma var_exp (hi : Tendsto i atTop atTop) (hf : ConvergesC (fun n => kC (i n)*f n)) :
    VariationC i (fun n => exp (f n)) := by
  obtain ⟨a,ha⟩ := hf
  have h := (kC_inv.comp hi).mul ha
  rw [zero_mul] at h
  have hz : Tendsto f atTop (𝓝 0) := h.congr fun n => inv_mul_cancel_left₀ (kC_ne _) _
  exact ⟨_,lift_exp hz ha⟩

lemma gamma_var {z : ℕ → ℂ} {z₀ : ℂ} (hi : Tendsto i atTop atTop)
    (hz : Tendsto z atTop (𝓝 z₀)) (hr : z₀.re = 0) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    VariationC i (fun n => gammaModel p q (i n) (z n)) := by
  have hh := hz.const_add 1
  have h0 : 0 < (1+z₀).re := by simp [hr]
  have hn : 1+z₀ ≠ 0 := fun h => h0.ne' (by rw [h,zero_re])
  have hb : VariationC i (fun n => gammaBase p (i n) (z n)) := by
    apply var_exp hi
    have h := (hh.clog (Or.inl h0)).const_mul (-(p:ℂ))
    exact ⟨_,h.congr fun n => by
      rw [mul_left_comm (kC (i n)) _ (kC (i n))⁻¹,mul_inv_cancel₀ (kC_ne _),mul_one]⟩
  apply hb.mul _ hi
  have hc := ((gammaCoeff_limit hp hq).comp hi).div hh hn
  refine ⟨_,hc.congr fun n => ?_⟩
  rw [add_sub_cancel_left,mul_left_comm (kC (i n)) _ (kC (i n))⁻¹,
    mul_inv_cancel₀ (kC_ne _),mul_one]
  rfl

lemma W_split (p q : ℝ) (n : ℕ) {u : ℝ} (hu : 1 < |u|) :
    scaledW p q n u = leftW p q n u + (rho p q n:ℂ)*wave u 1*leftW q p n (-u) := by
  have hf : correction q p n (-zfreq u) = correction p q n (zfreq u) := by
    simpa only [neg_neg] using (branch_flip p q n (-zfreq u)).2
  unfold scaledW leftW fullModel
  rw [trialA,if_pos hu,zfreq_neg,hf,outsideA,Gsum,Yroot,wf_exp]
  unfold rho width
  ring

lemma W_tail (hp : 0 ≤ p) (hq : 0 ≤ q) : TailBound (scaledW p q) := by
  have hg : ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| → ‖(rho p q n : ℂ)*wave u 1‖ ≤ 2 := by
    have ht := (rho_complex p q).norm
    rw [norm_one] at ht
    filter_upwards [ht.eventually_le_const (by norm_num : (1:ℝ)<2)] with n hn
    intro u _
    rwa [norm_mul,norm_wave,mul_one]
  have hh := (left_tail hq hp).flip.mul_left (fun n u => (rho p q n:ℂ)*wave u 1)
    (by norm_num : (0:ℝ) ≤ 2) hg
  exact ((left_tail hp hq).add hh).congr
    (Eventually.of_forall fun n _ hu => (W_split p q n hu).symm)

lemma leftW_limit (hp : 0 ≤ p) (hq : 0 ≤ q) {u : ℝ} (hu : 1 < |u|) :
    ConvergesC (fun n => leftW p q n u) := by
  have he : VariationC id (fun n => exp (correction p q n (zfreq u))) :=
    var_exp tendsto_id (correction_verified hp hq u hu)
  have hl : VariationC id (fun n => Lroot p q (size n) (zfreq u)) :=
    ⟨_,left_variation hp hq (zfreq_ne hu)⟩
  exact (he.mul hl tendsto_id).diff (gamma_var tendsto_id tendsto_const_nhds (zfreq_re u) hp hq)

lemma highW_limit (hp : 0 ≤ p) (hq : 0 ≤ q) {u : ℝ} (hu : 1 < |u|) :
    ConvergesC (fun n => scaledW p q n u) := by
  have h := leftW_limit hq hp (u:=-u) (by rwa [abs_neg])
  have ht := (leftW_limit hp hq hu).choose_spec.add
    (((rho_complex p q).mul_const (wave u 1)).mul h.choose_spec)
  exact ⟨_,ht.congr fun n => (W_split p q n hu).symm⟩

end BetaSplit
end
end

-- InnerLimit
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit
variable {p q c r : ℝ} {i : ℕ → ℕ} {u : ℕ → ℝ}

lemma zfreq_im (x : ℝ) : (zfreq x).im = -x := by simp [zfreq]
lemma line_im (x c : ℝ) : (line c x).im = c := by simp [line]

lemma inner_gap {v : ℝ} (hc : |c| = 5/4) (hv : |v| ≤ 1) (x : ℝ) :
    1/4 ≤ ‖line c x-zfreq v‖ := by
  apply le_trans _ (abs_im_le_norm _)
  rw [sub_im,line_im,zfreq_im,sub_neg_eq_add]
  have h := abs_add_le (c+v) (-v)
  rw [add_assoc,add_neg_cancel,add_zero,abs_neg] at h
  linarith

lemma inner_cauchy (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : |c| = 5/4)
    (hi : Tendsto i atTop atTop) (hu : Tendsto u atTop (𝓝 r)) (hl : ∀ n, |u n| ≤ 1) :
    Tendsto (fun n => kC (i n) * cauchy (jump p q (i n)) c (zfreq (u n))) atTop
      (𝓝 (cauchy (jumpFirst p q) c (zfreq r))) := by
  have hband : Band c := by unfold Band;rw [hc];norm_num
  obtain ⟨C,hC⟩ := both_bound hband hp hq
  have hr : |r| ≤ 1 := le_of_tendsto hu.abs (Eventually.of_forall hl)
  have hv : Tendsto (fun n => zfreq (u n)) atTop (𝓝 (zfreq r)) :=
    (show Continuous zfreq by unfold zfreq;fun_prop).continuousAt.tendsto.comp hu
  unfold cauchy
  simp only [←integral_const_mul,←mul_div_assoc]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => 4*|C| *(1+x^2)⁻¹)
  · apply Eventually.of_forall
    intro n
    have hj := jump_meas p q (i n)
    apply Measurable.aestronglyMeasurable
    unfold line;fun_prop
  · filter_upwards [hi.eventually hC] with n hn
    apply Eventually.of_forall
    intro x
    have h := inner_gap hc (hl n) x
    have hb : ‖kC (i n)*jump p q (i n) (line c x)‖ ≤ |C| *(1+x^2)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      exact (hn x).trans (le_abs_self C)
    rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖line c x-zfreq (u n)‖)]
    have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*|C| *(1+x^2)⁻¹ by positivity)
    linarith only [hx,hb]
  · exact integrable_inv_one_add_sq.const_mul _
  apply Eventually.of_forall
  intro x
  have hne : line c x - zfreq r ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (inner_gap hc hr x))
  have h := jump_limit hp hq (band_ne hband x) (strip_ne (by rw [line_im,hc]))
  exact (h.comp hi).div (hv.const_sub _) hne

lemma inner_var (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : Tendsto i atTop atTop) (hu : Tendsto u atTop (𝓝 r)) (hl : ∀ n, |u n| ≤ 1) :
    VariationC i (fun n => exp (innerCorr p q (i n) (zfreq (u n)))) := by
  apply var_exp hi
  have h := ((inner_cauchy hp hq (c:=-5/4) (by norm_num) hi hu hl).sub
    (inner_cauchy hp hq (c:=5/4) (by norm_num) hi hu hl)).div_const (2*Real.pi*I)
  exact ⟨_,h.congr fun n => by rw [innerCorr,mul_div_assoc',mul_sub]⟩

lemma lowW_limit (hp : 0 ≤ p) (hq : 0 ≤ q) (hi : Tendsto i atTop atTop)
    (hu : Tendsto u atTop (𝓝 r)) (hl : ∀ n, |u n| ≤ 1) :
    ConvergesC (fun n => scaledW p q (i n) (u n)) := by
  have h := inner_var hp hq hi hu hl
  have hv : Tendsto (fun n => zfreq (u n)) atTop (𝓝 (zfreq r)) :=
    (show Continuous zfreq by unfold zfreq;fun_prop).continuousAt.tendsto.comp hu
  have hr : |r| ≤ 1 := le_of_tendsto hu.abs (Eventually.of_forall hl)
  have hz : |(zfreq r).im| ≤ 5/4 := by rw [zfreq_im,abs_neg];linarith
  have ht : VariationC i (fun n => Tmodel p q (i n) (ell (zfreq (u n)))) :=
    ⟨_,T_strip hi hv hz p q⟩
  have hs : VariationC i (fun n => Tmodel q p (i n) (ell (-zfreq (u n)))) :=
    ⟨_,T_strip hi hv.neg (by rwa [neg_im,abs_neg]) q p⟩
  have h1 := (ht.mul h hi).diff (gamma_var hi hv (zfreq_re _) hp hq)
  have h2 := (hs.mul h hi).diff (gamma_var hi hv.neg (by rw [neg_re,zfreq_re,neg_zero]) hq hp)
  have hh := h1.choose_spec.add ((((rho_complex p q).comp hi).mul hv.neg.cexp).mul h2.choose_spec)
  refine ⟨_,hh.congr fun n => ?_⟩
  rw [scaledW,trialA,if_neg (not_lt.mpr (hl n)),insideA,Hsum,fullModel]
  simp only [Function.comp_apply]
  ring

lemma W_limit (hp : 0 ≤ p) (hq : 0 ≤ q) (u : ℝ) : ConvergesC (fun n => scaledW p q n u) := by
  rcases lt_or_ge 1 |u| with h | h
  · exact highW_limit hp hq h
  exact lowW_limit hp hq tendsto_id tendsto_const_nhds (fun _ => h)

theorem lowW_bound (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ 1 → ‖scaledW p q n u‖ ≤ C := by
  by_contra! h
  have he : ∀ m : ℕ, ∃ j : ℕ, ∃ x : ℝ, m ≤ j ∧ |x| ≤ 1 ∧ (m:ℝ) < ‖scaledW p q j x‖ := by
    intro m
    obtain ⟨n,hn,y,hy,h'⟩ := frequently_atTop.mp (h (m:ℝ)) m
    exact ⟨n,y,hn,hy,h'⟩
  choose j y hj hy ht using he
  have hi : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hw : Tendsto (fun n => ‖scaledW p q (j n) (y n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (ht n).le) tendsto_natCast_atTop_atTop
  have hy' : ∀ n, y n ∈ Icc (-1) 1 := fun n => abs_le.mp (hy n)
  obtain ⟨a,_,f,hf,hf'⟩ := isCompact_Icc.tendsto_subseq hy'
  obtain ⟨l,h⟩ := lowW_limit hp hq (hi.comp hf.tendsto_atTop) hf' (fun n => hy (f n))
  exact not_tendsto_atTop_of_tendsto_nhds h.norm (hw.comp hf.tendsto_atTop)

end BetaSplit
end
end

-- UniformInverse
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

lemma weight_half_low {x : ℝ} (hx : |x| ≤ 1) : 1 ≤ 2 * halfWeight x := by
  rw [halfWeight,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he : 1 ≤ Real.sqrt (1+|x|) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (abs_nonneg _))
  nlinarith [sq_abs x,abs_nonneg x]

lemma weight_half_high {x : ℝ} (hx : 1 < |x|) :
    1 / (|x| * Real.sqrt |x|) ≤ 2 * halfWeight x := by
  have hpos := one_pos.trans hx
  rw [halfWeight,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2*|x|^2 := by nlinarith [sq_abs x]
    _ = 2 * Real.sqrt |x| * (|x| * Real.sqrt |x|) := by
      rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hpos.le];ring
    _ ≤ _ := by gcongr; linarith

theorem W_major {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ᶠ n in atTop, ∀ u, ‖scaledW p q n u‖ ≤ g u := by
  obtain ⟨C,hc,hh⟩ := W_tail hp hq
  obtain ⟨D,hl⟩ := lowW_bound hp hq
  refine ⟨_,half_weight_int.const_mul (max C |D| *2),?_⟩
  filter_upwards [hh,hl] with n h1 h2
  intro u
  rw [mul_assoc]
  rcases lt_or_ge 1 |u| with hu|hu
  · apply (h1 u hu).trans
    rw [div_eq_mul_one_div]
    exact mul_le_mul (le_max_left _ _) (weight_half_high hu) (by positivity) (by positivity)
  exact (h2 u hu).trans ((le_abs_self _).trans ((le_max_right _ _).trans
    (le_mul_of_one_le_right (by positivity) (weight_half_low hu))))

lemma inv_kernel_bound (z : ℂ) (u t : ℝ) : ‖(z*wave (-u) t).re‖ ≤ ‖z‖ := by
  rw [Real.norm_eq_abs]
  exact (abs_re_le_norm _).trans (by rw [norm_mul,norm_wave,mul_one])

lemma inv_kernel_int {F : ℝ → ℂ} (hF : Integrable F) (t : ℝ) :
    Integrable (fun u => (F u * wave (-u) t).re) := by
  apply hF.norm.mono'
  · exact (hF.aestronglyMeasurable.mul (show Continuous (fun u => wave (-u) t) by
      unfold wave;fun_prop).aestronglyMeasurable).re
  exact Eventually.of_forall fun u => inv_kernel_bound _ u t

lemma inverse_cont {F : ℝ → ℂ} (hF : Integrable F) : Continuous (realInverse F) := by
  unfold realInverse
  apply Continuous.div_const
  exact continuous_of_dominated (fun t => (inv_kernel_int hF t).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun u => inv_kernel_bound (F u) u t) hF.norm
    (Eventually.of_forall fun u => by unfold wave;fun_prop)

lemma inverse_lipschitz {F G : ℝ → ℂ} (hF : Integrable F) (hG : Integrable G) (t : ℝ) :
    dist (realInverse F t) (realInverse G t) ≤ (∫ u, ‖F u-G u‖) / (2*Real.pi) := by
  rw [realInverse,realInverse,Real.dist_eq,←sub_div,abs_div,
    abs_of_pos (show 0 < 2*Real.pi by positivity),←integral_sub (inv_kernel_int hF t) (inv_kernel_int hG t)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hF.sub hG).norm
  refine Eventually.of_forall fun u => ?_
  simpa only [sub_mul,sub_re,Pi.sub_apply] using inv_kernel_bound (F u-G u) u t

lemma uniform_inverse {F : ℕ → ℝ → ℂ} (hm : ∀ n, Measurable (F n))
    {g : ℝ → ℝ} (hg : Integrable g) (hb : ∀ᶠ n in atTop, ∀ u, ‖F n u‖ ≤ g u)
    (hl : ∀ u, ConvergesC (fun n => F n u)) :
    ∃ H : ℝ → ℝ, Continuous H ∧ TendstoUniformly (fun n => realInverse (F n)) H atTop := by
  choose f hf using hl
  have hfm := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hf)
  have hf' : ∀ u, ‖f u‖ ≤ g u := fun u =>
    le_of_tendsto (hf u).norm (hb.mono fun _ hn => hn u)
  have hfi := hg.mono' hfm.aestronglyMeasurable (Eventually.of_forall hf')
  have hu : Tendsto (fun n => ∫ u, ‖f u - F n u‖) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (F:=fun n u => ‖f u-F n u‖)
      (f:=fun _ => (0:ℝ)) (fun u => g u+g u)
      (Eventually.of_forall fun n => (hfm.sub (hm n)).norm.aestronglyMeasurable)
      (hb.mono fun n hn => Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hf' u) (hn u))) (hg.add hg)
      (Eventually.of_forall fun u => by simpa using ((hf u).const_sub (f u)).norm)
    rwa [integral_zero] at h
  refine ⟨realInverse f,inverse_cont hfi,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  have hu' := hu.div_const (2*Real.pi)
  rw [zero_div] at hu'
  filter_upwards [hb,hu'.eventually_lt_const hε] with n hn he
  exact fun t => lt_of_le_of_lt (inverse_lipschitz hfi
    (hg.mono' (hm n).aestronglyMeasurable (Eventually.of_forall hn)) t) he

end BetaSplit
end
end

-- PowerUniform
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit
variable {p q : ℝ} {v : ℕ → ℝ}

def sideLimit (p q : ℝ) (t : ℝ) :=
  p * adjSlope t + ((p:ℂ)+leadD (jumpFirst p q)).re * Real.exp (-t)

lemma side_cont (p q : ℝ) : Continuous (sideLimit p q) := by
  have h := adjSlope_cont
  unfold sideLimit
  fun_prop

def scaledCore (p q : ℝ) (v : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  amp p v n * adjSlope t + (v n * ((gammaCoeff p q n).re / Real.Gamma (1+p/width n))) * Real.exp (-t)

lemma side_as_core (p q : ℝ) (v : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    v n * sideAdj p q n t = scaledCore p q v n t * t^(p/width n) := by
  unfold sideAdj scaledCore amp
  simp only [div_eq_mul_inv]
  ring

lemma core_uniform (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : Tendsto v atTop (𝓝 1)) :
    TendstoUniformlyOn (scaledCore p q v) (sideLimit p q) atTop (Icc 0 1) := by
  have h := hv.mul ((continuous_re.continuousAt.tendsto.comp (gammaCoeff_limit hp hq)).div (gamma_width p) one_ne_zero)
  rw [div_one,one_mul] at h
  have ha := adjSlope_cont
  exact compact_parameter isCompact_Icc ((amp_limit p hv).prodMk_nhds h)
    (fun w t => w.1 * adjSlope t + w.2 * Real.exp (-t)) (by
      unfold Function.uncurry;fun_prop)

lemma uniform_bdd {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : TendstoUniformlyOn F f atTop (Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, |F n t| ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|B|+1,by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with n hn
  intro t ht
  have h1 := hn t ht
  rw [dist_comm,Real.dist_eq] at h1
  have h2 := hB t ht
  rw [Real.norm_eq_abs] at h2
  have he := abs_add_le (F n t-f t) (f t)
  rw [sub_add_cancel] at he
  linarith [le_abs_self B]

lemma side_bdd (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : Tendsto v atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, |v n*sideAdj p q n t| ≤ C := by
  obtain ⟨C,hc,h⟩ := uniform_bdd (side_cont p q) (core_uniform hp hq hv)
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with n hn
  intro t ht
  rw [side_as_core,abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one ht.1.le ht.2.le
    (div_nonneg hp (wp n).le))).trans (hn t (Ioo_subset_Icc_self ht))

lemma side_uniform (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : Tendsto v atTop (𝓝 1))
    {d : ℝ} (hd : 0 < d) :
    TendstoUniformlyOn (fun n t => v n * sideAdj p q n t) (sideLimit p q) atTop
      {t | t ∈ Ioo (0:ℝ) 1 ∧ (0 < p → d ≤ t)} := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp only [side_as_core,zero_div,Real.rpow_zero,mul_one]
    exact (core_uniform le_rfl hq hv).mono (fun _ ht => Ioo_subset_Icc_self ht.1)
  have hb := hv.mul ((continuous_re.continuousAt.tendsto.comp (gammaCoeff_limit hp hq)).div (gamma_width p) one_ne_zero)
  rw [div_one,one_mul] at hb
  have ha := adjSlope_cont
  have hu := compact_parameter (isCompact_Icc (a:=d) (b:=1))
    (((amp_limit p hv).prodMk_nhds hb).prodMk_nhds (div_width p))
    (fun w t => (w.1.1*adjSlope t + w.1.2*Real.exp (-t))*t^w.2) (by
      apply ContinuousOn.mul (by fun_prop)
      apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx
      exact Or.inl (hd.trans_le hx.2.1).ne')
  simp only [Real.rpow_zero,mul_one] at hu
  simp only [side_as_core]
  exact hu.mono (fun _ ht => ⟨ht.2 h,ht.1.2.le⟩)

end BetaSplit
end
end

-- SpecRemainder
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

theorem W_integrable {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, Integrable (scaledW p q n) := by
  obtain ⟨g,hg,hb⟩ := W_major hp hq
  filter_upwards [hb] with n hn
  exact hg.mono' (scaledW_meas p q n).aestronglyMeasurable (Eventually.of_forall hn)

theorem spec_remainder {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Remainder p q (aSpec p q) := by
  obtain ⟨g,hg,hb⟩ := W_major hp hq
  obtain ⟨H,hH,hu⟩ := uniform_inverse (scaledW_meas p q) hg hb (W_limit hp hq)
  obtain ⟨A,hA,ha⟩ := side_bdd hp hq (tendsto_const_nhds (x:=(1:ℝ)))
  obtain ⟨B,hB,hb'⟩ := side_bdd hq hp (rho_lim p q)
  obtain ⟨C,hC,hc⟩ := uniform_bdd hH (hu.tendstoUniformlyOn (s:=Icc 0 1))
  refine ⟨errA p q,fun t => sideLimit p q t + sideLimit q p (1-t) + H t,
    A+B+C,by positivity,?_,Eventually.of_forall (errA_meas _ _),?_,?_,?_⟩
  · exact Eventually.of_forall fun n t ht => by
      rw [aSpec,indicator_of_mem ht,mul_inv_cancel_left₀ (wp n).ne']
  · filter_upwards [ha,hb',hc] with n h1 h2 h3
    intro t ht
    have he := h1 t ht
    rw [one_mul] at he
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add he (h2 _ (one_sub_in ht)))) (h3 t (Ioo_subset_Icc_self ht)))
  · exact ((side_cont p q).add ((side_cont q p).comp (continuous_const.sub continuous_id))).add
      hH |>.continuousOn
  intro d hd
  have hl := side_uniform hp hq (tendsto_const_nhds (x:=(1:ℝ))) hd
  simp only [one_mul] at hl
  have hr := (side_uniform hq hp (rho_lim p q) hd).comp (fun t => 1-t)
  have hl' := hl.mono (show safe p q d ⊆ _ from fun _ ht => ⟨ht.1,ht.2.1⟩)
  have hr' := hr.mono (show safe p q d ⊆ _ from fun _ ht => ⟨one_sub_in ht.1,ht.2.2⟩)
  exact (hl'.add hr').add hu.tendstoUniformlyOn

end BetaSplit
end
end

-- GammaFourier
section
open Complex MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace BetaSplit

def gammaSymbol (s u : ℝ) : ℂ := exp (-(s:ℂ)*log (1+zfreq u))

lemma real_gamma_mgf {s t : ℝ} (hs : 0 < s) (ht : t < 1) :
    mgf id (gammaMeasure s 1) t = (1-t)^(-s) := by
  have hr := sub_pos.mpr ht
  have hg := Real.Gamma_pos_of_pos hs
  change (∫ x, Real.exp (t * id x) ∂volume.withDensity (fun x => ENNReal.ofReal (gammaPDFReal s 1 x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal s 1).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he (x : ℝ) :
      (ENNReal.ofReal (gammaPDFReal s 1 x)).toReal • Real.exp (t * id x) =
      (Ici (0:ℝ)).indicator (fun y => (Real.Gamma s)⁻¹ *
        (y^(s-1)*Real.exp (-((1-t)*y)))) x := by
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hs one_pos _),smul_eq_mul,id]
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr hx),gammaPDFReal,if_pos hx,mul_assoc,
        ←Real.exp_add,show -(1*x)+t*x = -((1-t)*x) by ring,Real.one_rpow,one_div,mul_assoc]
    rw [indicator_of_notMem (mt mem_Ici.mp hx),gammaPDFReal,if_neg hx,zero_mul]
  simp only [he]
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_const_mul,Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr,one_div,
    Real.inv_rpow hr.le,Real.rpow_neg hr.le]
  field_simp

lemma gamma_exp_set {s : ℝ} (hs : 0 < s) :
    Iio (1:ℝ) ⊆ integrableExpSet id (gammaMeasure s 1) := by
  intro t ht
  change t < 1 at ht
  change Integrable (fun x => Real.exp (t * id x)) (gammaMeasure s 1)
  by_contra h
  have he := real_gamma_mgf hs ht
  rw [mgf,integral_undef h] at he
  exact (Real.rpow_pos_of_pos (sub_pos.mpr ht) (-s)).ne he

lemma complex_gamma_mgf {s : ℝ} (hs : 0 < s) :
    EqOn (complexMGF id (gammaMeasure s 1)) (fun z => exp (-(s:ℂ)*log (1-z)))
      {z : ℂ | z.re < 1} := by
  have ha : AnalyticOnNhd ℂ (complexMGF id (gammaMeasure s 1)) {z : ℂ | z.re < 1} :=
    fun _ hz => analyticAt_complexMGF (interior_maximal (gamma_exp_set hs) isOpen_Iio hz)
  have hb : AnalyticOnNhd ℂ (fun z => exp (-(s:ℂ)*log (1-z))) {z : ℂ | z.re < 1} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_re continuous_const)
    apply DifferentiableOn.cexp
    apply DifferentiableOn.mul (differentiableOn_const _)
    apply DifferentiableOn.clog ((differentiableOn_const _).sub differentiableOn_id)
    exact fun z hz => Or.inl (by change 0 < (1-z).re;rw [sub_re,one_re];exact sub_pos.mpr hz)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq ha hb
    (convex_halfSpace_re_lt 1).isPreconnected (z₀:=0) (by simp) ?_
  have h : ∃ᶠ t : ℝ in 𝓝[≠] 0, complexMGF id (gammaMeasure s 1) t =
      exp (-(s:ℂ)*log (1-(t:ℂ))) := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht
    change t < 1 at ht
    rw [complexMGF_ofReal,real_gamma_mgf hs ht,Real.rpow_def_of_pos (sub_pos.mpr ht),
      ofReal_exp,ofReal_mul,ofReal_neg,ofReal_log (sub_pos.mpr ht).le,ofReal_sub,ofReal_one,mul_comm]
  rw [frequently_iff_seq_forall] at h ⊢
  obtain ⟨x,hx,he⟩ := h
  refine ⟨fun n => (x n:ℂ),?_,he⟩
  rw [tendsto_nhdsWithin_iff] at hx ⊢
  exact ⟨by simpa using hx.1.ofReal,by simpa using hx.2⟩

lemma gamma_char {s : ℝ} (hs : 0 < s) (u : ℝ) :
    charFun (gammaMeasure s 1) u = gammaSymbol s u := by
  have h := complex_gamma_mgf hs (x:=(u:ℂ)*I) (by simp)
  rw [complexMGF_id_mul_I] at h
  simpa [gammaSymbol,zfreq,sub_eq_add_neg] using h

end BetaSplit
end
end

-- TentIntegral
section
open Complex MeasureTheory Set Filter Topology Bornology
open scoped FourierTransform
noncomputable section
namespace BetaSplit

def tentVal (t : ℝ) := 2 * ∫ y in (0:ℝ)..1, (1-y)*Real.cos (y*t)
def fejer (t : ℝ) := tentVal t / (2*Real.pi)
def freqTent (y : ℝ) : ℂ := ↑(max (1-|y|) 0)

lemma tentVal_eq {t : ℝ} (ht : t ≠ 0) :
    tentVal t = 2*((1-Real.cos t)/t^2) := by
  let f (y : ℝ) := ((1-y)*Real.sin (y*t))/t - Real.cos (y*t)/t^2
  have hd : ∀ y ∈ uIcc (0:ℝ) 1, HasDerivAt f ((1-y)*Real.cos (y*t)) y := by
    intro y _
    have h := (hasDerivAt_id' y).mul_const t
    have h' := ((((hasDerivAt_id' y).const_sub 1).mul h.sin).div_const t).sub
      (h.cos.div_const (t^2))
    convert! h' using 1
    field_simp
    ring
  rw [tentVal,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [f,one_mul,sub_self,zero_mul,zero_div,Real.sin_zero,Real.cos_zero,mul_zero]
  ring

lemma tentVal_nonneg (t : ℝ) : 0 ≤ tentVal t := by
  by_cases h : t = 0
  · subst t
    unfold tentVal
    apply mul_nonneg (by norm_num)
    apply intervalIntegral.integral_nonneg zero_le_one
    intro y hy
    simpa using sub_nonneg.mpr hy.2
  rw [tentVal_eq h]
  exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (Real.cos_le_one t)) (sq_nonneg _))

lemma tentVal_neg (t : ℝ) : tentVal (-t) = tentVal t := by simp [tentVal]

lemma tentVal_cont : Continuous tentVal := by
  unfold tentVal
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply continuous_const.mul
  apply continuous_of_dominated (bound:=fun _ => (1:ℝ))
  · exact fun t => Continuous.aestronglyMeasurable (by fun_prop)
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hy.2) (Real.abs_cos_le_one _)).trans
      (sub_le_self _ hy.1.le)
  · exact integrable_const _
  · exact Eventually.of_forall fun _ => by fun_prop

lemma tentVal_tail {t : ℝ} (ht : t ≠ 0) : tentVal t ≤ 4/t^2 := by
  rw [tentVal_eq ht,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos t]) (sq_nonneg _)

lemma tentVal_int : Integrable tentVal := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    tentVal_cont.continuousOn
  apply (integrable_inv_one_add_sq.const_mul (8+2*|C|)).mono' tentVal_cont.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_or_gt |x| 1 with hx|hx
  · have ht : 1+x^2 ≤ 2 := by nlinarith [sq_abs x,abs_nonneg x]
    have hs := mul_le_mul (hC x (abs_le.mp hx)) ht (by positivity) ((norm_nonneg _).trans (hC x (abs_le.mp hx)))
    linarith [le_abs_self C]
  have hn : x ≠ 0 := abs_pos.mp (one_pos.trans hx)
  have hs := (le_div_iff₀ (sq_pos_of_ne_zero hn)).mp (tentVal_tail hn)
  rw [Real.norm_eq_abs,abs_of_nonneg (tentVal_nonneg _)]
  have ht : 1 ≤ x^2 := by nlinarith [sq_abs x]
  nlinarith [mul_le_mul_of_nonneg_left ht (tentVal_nonneg x),abs_nonneg C]

lemma tent_wave (t : ℝ) :
    (∫ y in (-1:ℝ)..1, (↑(1-|y|):ℂ)*wave y t) = (tentVal t:ℂ) := by
  let f (y : ℝ) := (↑(1-|y|):ℂ)*wave y t
  have hf : Continuous f := by unfold f wave;fun_prop
  have h1 := intervalIntegral.integral_comp_neg (a:=0) (b:=1) f
  rw [neg_zero] at h1
  change (∫ y in (-1:ℝ)..1, f y) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ 0) (hf.intervalIntegrable 0 _),←h1,
    ←intervalIntegral.integral_add ((show Continuous (fun x => f (-x)) from hf.comp continuous_neg).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),tentVal,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  change f (-y) + f y = _
  unfold f wave
  rw [abs_neg,abs_of_nonneg hy.1,neg_mul]
  apply Complex.ext <;>
    simp only [add_re,add_im,mul_re,mul_im,ofReal_im,ofReal_re,exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg] <;> ring

end BetaSplit
end
end

-- TentMass
section
open Complex MeasureTheory Set Filter Topology Bornology
open scoped FourierTransform
noncomputable section
namespace BetaSplit

lemma freqTent_cont : Continuous freqTent := by unfold freqTent;fun_prop

lemma tent_cut (x : ℝ) :
    freqTent x = (Ioc (-1:ℝ) 1).indicator (fun t => (↑(1-|t|):ℂ)) x := by
  unfold freqTent
  by_cases hx : x ∈ Ioc (-1:ℝ) 1
  · rw [indicator_of_mem hx,max_eq_left (sub_nonneg.mpr (abs_le.mpr ⟨hx.1.le,hx.2⟩))]
  have hh : 1 ≤ |x| := le_of_not_gt fun h =>
    hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  rw [indicator_of_notMem hx,max_eq_right (sub_nonpos.mpr hh),ofReal_zero]

lemma freqTent_int : Integrable freqTent := by
  rw [funext tent_cut]
  exact IntegrableOn.integrable_indicator
    ((show Continuous (fun t : ℝ => (↑(1-|t|):ℂ)) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) measurableSet_Ioc

lemma tent_transform (w : ℝ) :
    𝓕 freqTent w = (tentVal (2*Real.pi*w):ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,←tentVal_neg,←tent_wave,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ←integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [tent_cut,smul_eq_mul]
  by_cases h : v ∈ Ioc (-1:ℝ) 1
  · rw [indicator_of_mem h,indicator_of_mem h,wave,mul_comm (exp _)]
    rw [show -2*Real.pi*v*w = v* -(2*Real.pi*w) by ring]
  rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

lemma fejer_mass : (∫ x : ℝ, fejer x) = 1 := by
  have hp : 0 < 2*Real.pi := by positivity
  have hi : Integrable (𝓕 freqTent) := by
    rw [funext tent_transform]
    exact ((integrable_comp_mul_left_iff tentVal hp.ne').mpr tentVal_int).ofReal
  have hh := freqTent_int.fourierInv_fourier_eq hi (freqTent_cont.continuousAt (x:=0))
  rw [Real.fourierInv_eq] at hh
  simp only [inner_zero_right,tent_transform] at hh
  have ht : (∫ x : ℝ, tentVal (2*Real.pi*x)) = 1 := by
    simpa only [integral_complex_ofReal,ofReal_re,one_re] using congrArg Complex.re (show (∫ v : ℝ, (tentVal (2*Real.pi*v):ℂ)) = 1 by simpa [freqTent] using hh)
  rw [Measure.integral_comp_mul_left tentVal,abs_of_pos (inv_pos.mpr hp),smul_eq_mul] at ht
  unfold fejer
  rw [integral_div,div_eq_inv_mul]
  exact ht

lemma fejer_decay :
    Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * fejer x) (cobounded ℝ) (𝓝 0) := by
  simp only [Module.finrank_self,pow_one]
  have h := (tendsto_norm_cobounded_atTop (E:=ℝ)).inv_tendsto_atTop.const_mul (4/(2*Real.pi))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (div_nonneg (tentVal_nonneg _) (by positivity))) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with x hx
  have hx' := norm_pos_iff.mp hx
  have hp : 0 < 2*Real.pi := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (tentVal_tail hx') hp.le) (norm_nonneg _))
  rw [←sq_abs x,←Real.norm_eq_abs]
  change ‖x‖ * (4/‖x‖^2/(2*Real.pi)) ≤ (4/(2*Real.pi))*‖x‖⁻¹
  field_simp
  norm_num

lemma fejer_approx {f : ℝ → ℝ} (hi : Integrable f) {t : ℝ} (hc : ContinuousAt f t) :
    Tendsto (fun n : ℕ => ∫ x : ℝ, (n:ℝ) * fejer (n*(t-x)) * f x) atTop (𝓝 (f t)) := by
  have h := tendsto_integral_comp_smul_smul_of_integrable'
    (fun t => div_nonneg (tentVal_nonneg t) (by positivity : 0 ≤ 2*Real.pi))
    fejer_mass fejer_decay hi hc
  simpa only [fejer,Function.comp_def,Module.finrank_self,pow_one,smul_eq_mul] using
    h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

end BetaSplit
end
end

-- ComplexMean
section
open Complex MeasureTheory Set Filter Topology Bornology
noncomputable section
namespace BetaSplit

def cWindow (m : ℕ) (u : ℝ) : ℂ := ↑(1-|u|/(m:ℝ))
def cMean (F : ℝ → ℂ) (t : ℝ) (m : ℕ) :=
  (↑((2*Real.pi)⁻¹):ℂ) * ∫ u in -(m:ℝ)..m, cWindow m u * (F u * wave (-u) t)

lemma cWindow_int {F : ℝ → ℂ} {m : ℕ}
    (h : IntervalIntegrable F volume (-(m:ℝ)) m) (t : ℝ) :
    IntervalIntegrable (fun u => cWindow m u * (F u * wave (-u) t)) volume (-(m:ℝ)) m := by
  apply IntervalIntegrable.continuousOn_mul
  · exact h.mul_continuousOn (by unfold wave;fun_prop)
  unfold cWindow;fun_prop

lemma mean_re {F : ℝ → ℂ} {m : ℕ}
    (h : IntervalIntegrable F volume (-(m:ℝ)) m) (t : ℝ) :
    cesaro F t m = (cMean F t m).re := by
  have hle : -(m:ℝ) ≤ m := neg_le_self (by positivity)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (cWindow_int h t)
  have he := integral_re hi
  change (∫ u in Ioc (-(m:ℝ)) m, (cWindow m u * (F u * wave (-u) t)).re) =
    (∫ u in Ioc (-(m:ℝ)) m, cWindow m u * (F u * wave (-u) t)).re at he
  unfold cesaro cMean
  rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,←he,div_eq_inv_mul]
  simp only [cWindow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

lemma mean_add {F G : ℝ → ℂ} {m : ℕ}
    (hf : IntervalIntegrable F volume (-(m:ℝ)) m)
    (hg : IntervalIntegrable G volume (-(m:ℝ)) m) (t : ℝ) :
    cMean (fun u => F u + G u) t m = cMean F t m + cMean G t m := by
  unfold cMean
  simp only [add_mul,mul_add]
  rw [intervalIntegral.integral_add (cWindow_int hf t) (cWindow_int hg t),mul_add]

lemma mean_const_mul (F : ℝ → ℂ) (a : ℂ) (t : ℝ) (m : ℕ) :
    cMean (fun u => a * F u) t m = a * cMean F t m := by
  unfold cMean
  simp only [mul_assoc a,mul_left_comm (cWindow m _) a,intervalIntegral.integral_const_mul]
  ring

lemma mean_reflect (F : ℝ → ℂ) (d t : ℝ) (m : ℕ) :
    cMean (fun u => wave u d * F (-u)) t m = cMean F (d-t) m := by
  let f (u : ℝ) := cWindow m u * (F u * wave (-u) (d-t))
  have hi := intervalIntegral.integral_comp_neg (a:=-(m:ℝ)) (b:=(m:ℝ)) f
  rw [neg_neg] at hi
  unfold cMean
  congr 1
  refine Eq.trans ?_ hi
  apply intervalIntegral.integral_congr
  intro u _
  simp only [f,cWindow,abs_neg,neg_neg,wave_reflect]
  ring

lemma mean_one (t : ℝ) {m : ℕ} (hm : 0 < m) :
    cMean (fun _ => 1) t m = (↑((m:ℝ)*fejer (m*t)):ℂ) := by
  have hp : 0 < (m:ℝ) := by positivity
  let f (u : ℝ) := cWindow m u * wave (-u) t
  have hi := intervalIntegral.integral_comp_mul_left (a:=(-1:ℝ)) (b:=1) f hp.ne'
  rw [mul_neg, mul_one,real_smul, ofReal_inv] at hi
  have he : (∫ x : ℝ in -1..1, f (m*x)) = (tentVal (m*t):ℂ) := by
    rw [←tentVal_neg,←tent_wave]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [f,cWindow]
    rw [abs_mul,abs_of_pos hp,mul_div_cancel_left₀ _ hp.ne',wave,wave,
      show -(↑m*u)*t = u * -(m*t) by ring]
  have e : (∫ u in -(m:ℝ)..m, f u) = (m:ℂ) * (tentVal (m*t):ℂ) := by
    rw [←he,hi,ofReal_natCast,mul_inv_cancel_left₀ (by exact_mod_cast hp.ne')]
  unfold cMean fejer
  simp only [one_mul]
  rw [e]
  push_cast
  ring

lemma atom_mean_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (cMean (fun _ => 1) t) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (m:ℝ)*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have hc : Tendsto (fun m : ℕ => (m:ℝ)*t) atTop (cobounded ℝ) := by
    rw [←tendsto_norm_atTop_iff_cobounded]
    simp only [Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp h
  have h' := (fejer_decay.comp hc).div_const t
  rw [zero_div] at h'
  have hh := (Complex.continuous_ofReal.tendsto 0).comp h'
  rw [ofReal_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Function.comp_apply,Module.finrank_self,pow_one,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (m:ℝ)*t),mean_one t hm]
  congr 1
  field_simp

end BetaSplit
end
end

-- MeanChar
section
open Complex MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace BetaSplit

lemma mean_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) {m : ℕ} (hm : 0 < m) :
    cMean (charFun μ) t m = (↑(∫ x, (m:ℝ)*fejer (m*(t-x)) ∂μ):ℂ) := by
  let a := Ioc (-(m:ℝ)) (m:ℝ)
  have hle : -(m:ℝ) ≤ m := neg_le_self (by positivity)
  let g (u x : ℝ) := cWindow m u * (wave u x * wave (-u) t)
  have hb : Integrable (fun u => ‖cWindow m u‖) (volume.restrict a) := by
    exact ((show Continuous (cWindow m) by unfold cWindow;fun_prop).norm.continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
  have hg : Integrable (Function.uncurry g) ((volume.restrict a).prod μ) := by
    apply (hb.mul_prod (integrable_const (μ:=μ) (1:ℝ))).mono'
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry g cWindow wave
      fun_prop
    exact Eventually.of_forall fun z => by
      simp only [Function.uncurry,g,norm_mul,norm_wave,mul_one,le_refl]
  have he (u : ℝ) : cWindow m u * (charFun μ u * wave (-u) t) = ∫ x, g u x ∂μ := by
    simp only [g,integral_const_mul,integral_mul_const,charFun_apply_real,wave,ofReal_mul]
  have hr (x : ℝ) : (↑((2*Real.pi)⁻¹):ℂ) * (∫ u in a, g u x) =
        (↑((m:ℝ)*fejer (m*(t-x))):ℂ) := by
    rw [←mean_one (t-x) hm,cMean,intervalIntegral.integral_of_le hle]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u _
    dsimp only [g]
    rw [one_mul,wave_reflect,neg_neg,mul_comm (wave u x)]
  unfold cMean
  simp only [he, intervalIntegral.integral_of_le hle]
  rw [integral_integral_swap hg,← integral_const_mul]
  simp only [hr,integral_complex_ofReal]

lemma gamma_real_int {s : ℝ} (hs : 0 < s) : Integrable (gammaPDFReal s 1) := by
  rw [← lintegral_ofReal_ne_top_iff_integrable
    (measurable_gammaPDFReal s 1).aestronglyMeasurable
    (Eventually.of_forall (gammaPDFReal_nonneg hs one_pos))]
  change (∫⁻ x, gammaPDF s 1 x) ≠ ⊤
  rw [lintegral_gammaPDF_eq_one hs one_pos]
  exact ENNReal.one_ne_top

lemma gamma_real_cont (s : ℝ) {t : ℝ} (ht : 0 < t) : ContinuousAt (gammaPDFReal s 1) t := by
  have hc : ContinuousAt (fun x : ℝ => (1:ℝ)^s / Real.Gamma s * x^(s-1) * Real.exp (-(1*x))) t := by
    exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht.ne'))).mul
      ((continuousAt_const.mul continuousAt_id).neg.rexp)
  refine hc.congr ?_
  filter_upwards [lt_mem_nhds ht] with x hx
  have hx' : 0 < x := hx
  simp only [gammaPDFReal,if_pos hx'.le]

lemma gamma_mean {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (cMean (gammaSymbol s) t) atTop (𝓝 (gammaPDFReal s 1 t:ℂ)) := by
  have := isProbabilityMeasure_gammaMeasure hs one_pos
  apply (fejer_approx (gamma_real_int hs) (gamma_real_cont s ht)).ofReal.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [←funext (gamma_char hs),mean_charFun _ _ hm]
  change _ = (↑(∫ x, (m:ℝ)*fejer (m*(t-x)) ∂volume.withDensity
    (fun x => ENNReal.ofReal (gammaPDFReal s 1 x))):ℂ)
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal s 1).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hs one_pos _),smul_eq_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

end BetaSplit
end
end

-- MeanIntegrable
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

lemma window_bound {m : ℕ} {u : ℝ} (hu : u ∈ Ioc (-(m:ℝ)) (m:ℝ)) :
    |1 - |u| / (m:ℝ)| ≤ 1 := by
  have hb := (abs_le.mpr ⟨hu.1.le, hu.2⟩ : |u| ≤ (m:ℝ))
  have hc : 0 < (m:ℝ) := by linarith [hu.1,hu.2]
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hc).mpr hb))]
  exact sub_le_self _ (by positivity)

lemma mean_integrable {F : ℝ → ℂ} (hi : Integrable F) (t : ℝ) :
    Tendsto (cesaro F t) atTop (𝓝 (realInverse F t)) := by
  let f (u : ℝ) := (F u * wave (-u) t).re
  let g (m : ℕ) := (Ioc (-(m:ℝ)) (m:ℝ)).indicator (fun u => (1-|u|/(m:ℝ))*f u)
  have hf : Integrable f := inv_kernel_int hi t
  have hlim : Tendsto (fun m => ∫ u, g m u) atTop (𝓝 (∫ u, f u)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => ‖f u‖) _ hf.norm
    · intro m
      exact Eventually.of_forall fun u => by
        by_cases hu : u ∈ Ioc (-(m:ℝ)) (m:ℝ)
        · rw [show g m u = _ from indicator_of_mem hu _, norm_mul,Real.norm_eq_abs (1-_)]
          exact mul_le_of_le_one_left (norm_nonneg _) (window_bound hu)
        rw [show g m u = _ from indicator_of_notMem hu _,norm_zero]
        exact norm_nonneg _
    · apply Eventually.of_forall
      intro u
      have hr : Tendsto (fun m : ℕ => |u|/(m:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hh := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub hr).mul_const (f u)
      rw [sub_zero,one_mul] at hh
      apply hh.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_gt_atTop |u|)] with m hm
      have hu : u ∈ Ioc (-(m:ℝ)) (m:ℝ) := ⟨(abs_lt.mp hm).1,(abs_lt.mp hm).2.le⟩
      simp only [g,indicator_of_mem hu]
    · intro m
      exact ((show Continuous (fun u : ℝ => 1-|u|/(m:ℝ)) by fun_prop).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).indicator measurableSet_Ioc
  apply (hlim.div_const (2*Real.pi)).congr'
  exact Eventually.of_forall fun m => by
    simp only [g,f,cesaro,integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (neg_le_self (by positivity : 0 ≤ (m:ℝ)))]

end BetaSplit
end
end

-- ModelMean
section
open Complex MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def baseVal (p : ℝ) (n : ℕ) (t : ℝ) :=
  (p/width n)/Real.Gamma (1+p/width n) * t^(p/width n-1) * Real.exp (-t)
def sideVal (p q : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ↑(baseVal p n t) + (gammaCoeff p q n * (kC n)⁻¹) *
    (gammaPDFReal (1+p/width n) 1 t:ℂ)
def sideFreq (p q : ℝ) (n : ℕ) (u : ℝ) := gammaModel p q n (zfreq u)

lemma gamma_symbol_cont (s : ℝ) : Continuous (gammaSymbol s) := by
  apply Continuous.cexp
  apply Continuous.mul continuous_const
  apply Continuous.clog
  · unfold zfreq; fun_prop
  intro u
  exact Or.inl (by rw [add_re,one_re,zfreq_re];norm_num)

lemma base_mean {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (n : ℕ) :
    Tendsto (cMean (gammaSymbol (p/width n)) t) atTop (𝓝 (baseVal p n t:ℂ)) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    have he : gammaSymbol 0 = (fun _ => 1) := by ext u; simp [gammaSymbol]
    simpa [baseVal,he] using atom_mean_zero ht
  have hs := div_pos h (wp n)
  have he : baseVal p n t = gammaPDFReal (p/width n) 1 t := by
    rw [gammaPDFReal,if_pos ht.le, Real.one_rpow,one_mul,baseVal,add_comm 1,
      Real.Gamma_add_one hs.ne',←div_div,div_self hs.ne']
  rw [he]
  exact gamma_mean hs ht

lemma side_freq_eq (p q : ℝ) (n : ℕ) (u : ℝ) :
    sideFreq p q n u = gammaSymbol (p/width n) u + (gammaCoeff p q n * (kC n)⁻¹) *
      gammaSymbol (1+p/width n) u := by
  have h : (↑(width n):ℂ) = kC n := by simp [width,kC]
  have h' : gammaBase p n (zfreq u) = gammaSymbol (p/width n) u := by
    unfold gammaBase gammaSymbol
    rw [ofReal_div,h]
    congr 1
    ring
  have he : gammaSymbol (1+p/width n) u = gammaSymbol (p/width n) u * (1+zfreq u)⁻¹ := by
    unfold gammaSymbol
    rw [ofReal_add,ofReal_one,neg_add_rev,add_mul,neg_one_mul,exp_add,exp_neg,
      exp_log (shift_ne u)]
  rw [sideFreq,gammaModel,h',he]
  ring

lemma side_freq_cont (p q : ℝ) (n : ℕ) : Continuous (sideFreq p q n) := by
  rw [funext (side_freq_eq p q n)]
  exact (gamma_symbol_cont _).add (continuous_const.mul (gamma_symbol_cont _))

lemma side_mean {p t : ℝ} (q : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (n : ℕ) :
    Tendsto (cMean (sideFreq p q n) t) atTop (𝓝 (sideVal p q n t)) := by
  have hs := add_pos_of_pos_of_nonneg one_pos (div_nonneg hp (wp n).le)
  apply ((base_mean hp ht n).add ((gamma_mean hs ht).const_mul
    (gammaCoeff p q n * (kC n)⁻¹))).congr'
  apply Eventually.of_forall
  intro m
  rw [funext (side_freq_eq p q n),mean_add (G:=fun x => gammaCoeff p q n * (kC n)⁻¹ * gammaSymbol (1+p/width n) x)
    ((gamma_symbol_cont _).intervalIntegrable _ _)
    ((continuous_const.mul (gamma_symbol_cont _)).intervalIntegrable _ _),mean_const_mul]

lemma side_re {t : ℝ} (ht : 0 < t) (p q : ℝ) (n : ℕ) :
    (sideVal p q n t).re = (width n)⁻¹ * (shape p (fun _ => 1) n t + sideAdj p q n t) := by
  have h : (↑(width n):ℂ) = kC n := by simp [width,kC]
  have hpow : t^(p/width n) = t^(p/width n-1)*t := by
    rw [Real.rpow_sub_one ht.ne',div_mul_cancel₀ _ ht.ne']
  rw [sideVal,←h,←ofReal_inv,add_re,ofReal_re,mul_re,ofReal_im,mul_zero,sub_zero,
    ofReal_re,mul_re,ofReal_im,mul_zero,sub_zero,ofReal_re,baseVal,
    gammaPDFReal,if_pos ht.le,Real.one_rpow,one_mul,add_sub_cancel_left,shape,amp,sideAdj,hpow]
  rw [show Real.exp (-t) = 1 + t*adjSlope t by linarith [adjSlope_eq t]]
  ring

end BetaSplit
end
end

-- DensityIdentity
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace BetaSplit

def modelFreq (p q : ℝ) (n : ℕ) (u : ℝ) := fullModel p q n (zfreq u)

lemma model_freq_eq (p q : ℝ) (n : ℕ) (u : ℝ) :
    modelFreq p q n u = sideFreq p q n u +
      (rho p q n:ℂ) * (wave u 1 * sideFreq q p n (-u)) := by
  rw [modelFreq,fullModel,sideFreq,sideFreq,zfreq_neg,wf_exp,mul_assoc]

lemma model_cont (p q : ℝ) (n : ℕ) : Continuous (modelFreq p q n) := by
  rw [funext (model_freq_eq p q n)]
  exact (side_freq_cont _ _ _).add (continuous_const.mul
    ((show Continuous (fun u => wave u 1) by unfold wave;fun_prop).mul
      ((side_freq_cont _ _ _).comp continuous_neg)))

lemma model_mean {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : t ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    Tendsto (cMean (modelFreq p q n) t) atTop
      (𝓝 (sideVal p q n t + (rho p q n:ℂ) * sideVal q p n (1-t))) := by
  apply ((side_mean q hp ht.1 n).add
    ((side_mean p hq (one_sub_in ht).1 n).const_mul (rho p q n:ℂ))).congr'
  apply Eventually.of_forall
  intro m
  have hc : Continuous (fun u => (rho p q n:ℂ) * (wave u 1 * sideFreq q p n (-u))) :=
    continuous_const.mul ((show Continuous (fun u => wave u 1) by unfold wave;fun_prop).mul
      ((side_freq_cont _ _ _).comp continuous_neg))
  rw [funext (model_freq_eq p q n),mean_add ((side_freq_cont _ _ _).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),mean_const_mul,mean_reflect]

lemma trial_split (p q : ℝ) (n : ℕ) :
    trialA p q n = fun u => modelFreq p q n u + (kC n)⁻¹ * scaledW p q n u := by
  ext u : 1
  rw [scaledW,modelFreq,inv_mul_cancel_left₀ (kC_ne n),add_sub_cancel]

lemma short_mean_eq {p q : ℝ} {n : ℕ} (hi : Integrable (scaledW p q n)) (t : ℝ) (m : ℕ) :
    cesaro (trialA p q n) t m =
      (cMean (modelFreq p q n) t m).re + (width n)⁻¹ * cesaro (scaledW p q n) t m := by
  have h : (↑(width n):ℂ) = kC n := by simp [width,kC]
  have hf := (model_cont p q n).intervalIntegrable (μ:=volume) (-(m:ℝ)) (m:ℝ)
  have hg : IntervalIntegrable (fun u => (kC n)⁻¹ * scaledW p q n u) volume (-(m:ℝ)) m :=
    (hi.const_mul _).intervalIntegrable
  rw [trial_split,mean_re (hf.add hg),mean_add hf hg,mean_const_mul,mean_re hi.intervalIntegrable,
    add_re,←h,←ofReal_inv,mul_re,ofReal_im,ofReal_re,zero_mul,sub_zero]

theorem short_mean {p q t : ℝ} {n : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : Integrable (scaledW p q n)) (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (cesaro (trialA p q n) t) atTop
      (𝓝 ((width n)⁻¹ * shortForm p q (rho p q) (errA p q) n t)) := by
  have hm := ((continuous_re.tendsto _).comp (model_mean hp hq ht n)).add ((mean_integrable hi t).const_mul (width n)⁻¹)
  rw [add_re,mul_re,ofReal_im,zero_mul,sub_zero,ofReal_re,side_re ht.1,
    side_re (one_sub_in ht).1] at hm
  rw [funext (short_mean_eq hi t)]
  convert! hm using 2
  unfold shortForm errA shape amp
  ring

theorem short_densities_equal {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, aDens p q n = aSpec p q n := by
  filter_upwards [W_integrable hp hq] with n hi
  funext t
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · rw [aDens,aSpec,indicator_of_mem ht,indicator_of_mem ht]
    exact inverseAt_of_tendsto (short_mean hp hq hi ht)
  rw [aDens,aSpec,indicator_of_notMem ht,indicator_of_notMem ht]

theorem remainder_verified {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Remainder p q (aDens p q) := by
  obtain ⟨E,e,C,hc,he,hr⟩ := spec_remainder hp hq
  refine ⟨E,e,C,hc,?_,hr⟩
  filter_upwards [he,short_densities_equal hp hq] with n hn hh
  rw [hh]
  exact hn

end BetaSplit
end
end

-- IntegralHolomorphic
section
open Filter MeasureTheory Complex Set Metric Topology
noncomputable section
namespace BetaSplit

lemma integral_diff {μ : Measure ℝ} {F : ℂ → ℝ → ℂ} {z : ℂ} {g : ℝ → ℝ} {S : Set ℂ}
    (hS : S ∈ 𝓝 z) (hm : ∀ w, AEStronglyMeasurable (F w) μ)
    (hg : Integrable g μ)
    (hh : ∀ᵐ t ∂μ, ∀ w ∈ S, DifferentiableAt ℂ (fun u => F u t) w ∧ ‖F w t‖ ≤ g t) :
    DifferentiableAt ℂ (fun u => ∫ t, F u t ∂μ) z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hS
  have hr2 : 0 < r/2 := by positivity
  let D := fun w t => deriv (fun u => F u t) w
  have hz := mem_of_mem_nhds hS
  have hi : Integrable (F z) μ := hg.mono' (hm _) (hh.mono fun t ht => (ht z hz).2)
  have hd : AEStronglyMeasurable (D z) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
      (f:=fun u t => u⁻¹ • (F (z+u) t - F z t))
      (fun u => ((hm (z+u)).sub (hm z)).const_smul (u⁻¹)) ?_
    exact hh.mono fun t ht => (ht z hz).1.hasDerivAt.tendsto_slope_zero
  have hbd : ∀ᵐ t ∂μ, ∀ w ∈ ball z (r/2), ‖D w t‖ ≤ g t / (r/2) := by
    filter_upwards [hh] with t ht
    intro w hw
    have sub : closedBall w (r/2) ⊆ S := by
      intro u hu
      apply hs
      rw [mem_ball]
      exact lt_of_le_of_lt (dist_triangle u w z) (by linarith [mem_closedBall.mp hu,mem_ball.mp hw])
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hr2
    · have dd : DifferentiableOn ℂ (fun u => F u t) (closedBall w (r/2)) :=
        fun a ha => (ht a (sub ha)).1.differentiableWithinAt
      exact dd.diffContOnCl_ball Subset.rfl
    exact fun a ha => (ht a (sub (sphere_subset_closedBall ha))).2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z hr2) (Eventually.of_forall hm) hi (F':=D) hd hbd (hg.div_const _) ?_).2.differentiableAt
  exact hh.mono fun t ht w hw => (ht w (hs (ball_subset_ball (half_le_self hr.le) hw))).1.hasDerivAt

lemma kernel_diff {w : ℂ} (hw : w.im ≠ 0) {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    DifferentiableAt ℂ (fun v => kernelU p q v t) w := by
  have hw0 : w ≠ 0 := fun h => hw (by rw [h,zero_im])
  have ha : 1-(t:ℂ)/w ∈ slitPlane := by
    right
    rw [sub_im,one_im,div_im,ofReal_re,ofReal_im,zero_mul,zero_div,zero_sub,zero_sub,neg_neg]
    exact div_ne_zero (mul_ne_zero ht.ne' hw) (normSq_pos.mpr hw0).ne'
  unfold kernelU
  apply DifferentiableAt.mul _ (differentiableAt_const _)
  exact (differentiableAt_const _).mul (((differentiableAt_const _).sub
    ((differentiableAt_const _).div differentiableAt_id hw0)).cpow_const ha)

theorem U_diff {w : ℂ} (hw : 1 < ‖w‖) (hn : w.im ≠ 0) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    DifferentiableAt ℂ (U p q) w := by
  apply integral_diff (S:={z : ℂ | 1 < ‖z‖ ∧ z.im ≠ 0}) _
    (fun z => by unfold kernelU;fun_prop) (major_int hp hq)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun v hv => ⟨kernel_diff hv.2 ht p q,kernel_major hp hq ht hv.1.le⟩
  exact ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_ne_fun continuous_im continuous_const)).mem_nhds ⟨hw,hn⟩

end BetaSplit
end
end

-- BandHolomorphic
section
open Complex Filter Topology Bornology Set MeasureTheory
noncomputable section
namespace BetaSplit

lemma T_diff {z : ℂ} (hz : |z.im| ≤ 5/4) (p q : ℝ) (n : ℕ) :
    DifferentiableAt ℂ (fun w => Tmodel p q n (ell w)) z := by
  have hs : 2+exp z ∈ slitPlane := by
    left
    rw [add_re,exp_re]
    have := mul_pos (Real.exp_pos z.re) (strip_cos hz)
    norm_num;linarith
  have he : DifferentiableAt ℂ ell z :=
    ((differentiableAt_const _).add differentiableAt_id.cexp).clog hs
  have hl : ell z ∈ slitPlane :=
    Or.inl ((Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le (ell_re hz))
  have hn := slitPlane_ne_zero hl
  unfold Tmodel
  exact (((((differentiableAt_const _).mul (he.clog hl)).add
    (((differentiableAt_const _).div he hn).mul (differentiableAt_const _))).add
    (((differentiableAt_const _).div (he.pow 2) (pow_ne_zero _ hn)).mul
      (differentiableAt_const _))).mul (differentiableAt_const _)).cexp

lemma H_diff {z : ℂ} (hz : |z.im| ≤ 5/4) (p q : ℝ) (n : ℕ) :
    DifferentiableAt ℂ (Hsum p q n) z := by
  have h : |(-z).im| ≤ 5/4 := by rwa [neg_im,abs_neg]
  exact (T_diff hz p q n).add (((differentiableAt_const _).mul
    differentiableAt_id.neg.cexp).mul ((T_diff h q p n).comp z differentiableAt_id.neg))

lemma far_uniform {P : ℂ → Prop} (hh : ∀ᶠ w in cobounded ℂ, P w) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 ≤ ‖z‖ → P (kC n*z) := by
  rw [← comap_norm_atTop,eventually_comap] at hh
  obtain ⟨x,hx⟩ := eventually_atTop.mp hh
  filter_upwards [(width_tendsto.atTop_mul_const (by norm_num : (0:ℝ)<3/4)).eventually
    (eventually_ge_atTop x)] with n hn
  intro z hz
  apply hx ‖kC n*z‖ _ _ rfl
  rw [norm_mul,k_norm]
  exact hn.trans (mul_le_mul_of_nonneg_left hz (wp _).le)

lemma root_arg_small (p q : ℝ) : ∀ᶠ n in atTop, ∀ z : ℂ,
    |(rootArg p q n z).im| < 1/4 := by
  have hh := width_tendsto.inv_tendsto_atTop.const_mul (|p| * Real.pi + Real.pi)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with n hn
  intro z
  have he : (kC n)⁻¹ = (↑((width n)⁻¹):ℂ) := by simp [kC,width]
  have hk := inv_pos.mpr (wp n)
  rw [rootArg,he,mul_ofReal_im,abs_mul,abs_of_pos hk,add_im,
      neg_mul,neg_im,ofReal_mul_im,log_im,log_im]
  apply lt_of_le_of_lt _ hn
  apply mul_le_mul_of_nonneg_right _ hk.le
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_arg_le_pi _))
  rw [abs_neg,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)

lemma exterior_roots {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 ≤ |z.im| →
      DifferentiableAt ℂ (Lroot p q (size n)) z ∧
      Lroot p q (size n) z = exp (rootArg p q n z) := by
  have hh := ((U_limit hp hq).eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)).and
    (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1))
  filter_upwards [far_uniform hh] with n hn
  intro z hz
  have hl := hz.trans (abs_im_le_norm _)
  obtain ⟨hu,hw⟩ := hn z hl
  have hzn := abs_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) hz)
  have hz' : z ∈ slitPlane := Or.inr hzn
  have hi : (kC n * z).im ≠ 0 := by
    rw [show kC n = (↑(width n):ℂ) by simp [kC,width],ofReal_mul_im]
    exact mul_ne_zero (wp n).ne' hzn
  refine ⟨?_,root_exp _ _ _ _ (slitPlane_ne_zero hz') (slitPlane_ne_zero hu)⟩
  have hd := (U_diff hw hi hp hq).comp z ((differentiableAt_const (kC n)).mul differentiableAt_id)
  exact (differentiableAt_id.cpow_const hz').mul (hd.cpow_const hu)

lemma slit_div {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) : u/v ∈ slitPlane := by
  by_cases h : (u/v).im = 0
  · left
    have hn : v ≠ 0 := fun e => hv.ne' (by rw [e,zero_re])
    have he := congrArg re (div_mul_cancel₀ u hn)
    rw [mul_re,h,zero_mul,sub_zero] at he
    exact pos_of_mul_pos_left (he.symm ▸ hu) hv.le
  exact Or.inr h

theorem jump_diff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, Band z.im →
      DifferentiableAt ℂ (jump p q n) z ∧ Gsum p q n z ≠ 0 ∧ Hsum p q n z ≠ 0 := by
  filter_upwards [exterior_roots hp hq,exterior_roots hq hp,root_arg_small p q,
    root_arg_small q p,H_pos p q] with n h1 h2 hs ht hh
  intro z hz
  obtain ⟨hl,he⟩ := h1 z hz.1
  obtain ⟨hr,hf⟩ := h2 (-z) (by rw [neg_im,abs_neg];exact hz.1)
  have hG : DifferentiableAt ℂ (Gsum p q n) z :=
    hl.add (((differentiableAt_const _).mul differentiableAt_id.neg.cexp).mul
      (hr.comp z differentiableAt_id.neg))
  have hg : 0 < (Gsum p q n z).re := by
    have ha := exp_pos_small (show |(rootArg p q n z).im| < 3/2 by linarith [hs z])
    have hb := exp_pos_small (show |(-z+rootArg q p n (-z)).im| < 3/2 by
      rw [add_im,neg_im]
      apply (abs_add_le _ _).trans_lt
      rw [abs_neg]
      linarith [ht (-z),hz.2])
    rw [Gsum,Yroot,he,hf,add_re,mul_assoc,ofReal_mul_re,←exp_add]
    exact add_pos ha (mul_pos (rho_pos p q n) hb)
  have hv := hh z hz.2
  have hn : Hsum p q n z ≠ 0 := fun h => hv.ne' (by rw [h,zero_re])
  exact ⟨(hG.div (H_diff hz.2 p q n) hn).clog (slit_div hg hv),
    fun h => hg.ne' (by rw [h,zero_re]),hn⟩

end BetaSplit
end
end

-- LinePole
section
open Filter Topology MeasureTheory Complex Set
noncomputable section
namespace BetaSplit

def poleLine (d x : ℝ) := (line d x)⁻¹
def poleMass (d : ℝ) := -(↑(d⁻¹*|d| * Real.pi):ℂ) * I

lemma pole_cont {d : ℝ} (hd : d ≠ 0) : Continuous (poleLine d) := by
  apply Continuous.inv₀
  · unfold line; fun_prop
  intro x hx
  exact hd (by simpa [line] using congrArg im hx)

lemma pole_pair {d : ℝ} (hd : d ≠ 0) (x : ℝ) :
    poleLine d x + poleLine d (-x) =
    (-2*I) * (↑(d⁻¹*(1+(d⁻¹*x)^2)⁻¹):ℂ) := by
  have hn : ∀ y : ℝ, line d y ≠ 0 := fun y h => hd (by simpa [line] using congrArg im h)
  have he : line d x * line d (-x) = -((x:ℂ)^2+(d:ℂ)^2) := by
    unfold line
    push_cast
    linear_combination (d:ℂ)^2 * Complex.I_sq
  have he' : (x:ℂ)^2+(d:ℂ)^2 ≠ 0 :=
    neg_ne_zero.mp (he ▸ mul_ne_zero (hn x) (hn (-x)))
  rw [poleLine,poleLine,inv_add_inv (hn x) (hn (-x)),he]
  have hd' : (d:ℂ) ≠ 0 := ofReal_ne_zero.mpr hd
  push_cast
  rw [show line d x + line d (-x) = 2*↑d*I by simp [line];ring,
      show 1+((d:ℂ)⁻¹*x)^2 = ((x:ℂ)^2+(d:ℂ)^2)/d^2 by field_simp;ring]
  field_simp

lemma pole_limit {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun T : ℝ => ∫ x in -T..T, poleLine d x) atTop (𝓝 (poleMass d)) := by
  let f := fun x : ℝ => (1+x^2)⁻¹
  have hi : Integrable (fun x => d⁻¹ * f (d⁻¹*x)) := by
    exact ((integrable_comp_mul_left_iff f (inv_ne_zero hd)).mpr integrable_inv_one_add_sq).const_mul _
  have h := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left,smul_eq_mul,
    show (∫ x, f x) = Real.pi from integral_univ_inv_one_add_sq] at h
  have ht := h.ofReal.const_mul (-I)
  rw [show -I * (↑(d⁻¹*(|d| * Real.pi)):ℂ) = poleMass d by rw [poleMass,←mul_assoc];ring] at ht
  apply ht.congr
  intro T
  have hc := pole_cont hd
  have he := intervalIntegral.integral_add (hc.intervalIntegrable (-T) T)
    ((hc.comp continuous_neg).intervalIntegrable (-T) T) (μ:=volume)
  simp only [Function.comp_apply,pole_pair hd,intervalIntegral.integral_comp_neg,
    neg_neg,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal] at he
  unfold f
  simp only [id_eq,intervalIntegral.integral_const_mul]
  linear_combination 1/2 * he

lemma translated_pole {c : ℝ} {z : ℂ} (hc : c ≠ z.im) :
    Tendsto (fun T : ℝ => ∫ x in z.re+(-T)..z.re+T, (line c x-z)⁻¹)
      atTop (𝓝 (poleMass (c-z.im))) := by
  apply (pole_limit (sub_ne_zero.mpr hc)).congr
  intro T
  rw [←intervalIntegral.integral_comp_add_left]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [poleLine,show line (c-z.im) x = line c (z.re+x)-z by
    apply Complex.ext <;> simp [line]]

end BetaSplit
end
end

-- LineIntegrals
section
open Complex Filter Topology Set MeasureTheory
noncomputable section
namespace BetaSplit

@[simp] lemma line_re (d x : ℝ) : (line d x).re = x := by simp [line]
@[simp] lemma im_line (d x : ℝ) : (line d x).im = d := by simp [line]
@[simp] lemma line_re_im (z : ℂ) : line z.im z.re = z := re_add_im z

lemma line_distance (d x : ℝ) (z : ℂ) : |d-z.im| ≤ ‖line d x-z‖ := by
  simpa using abs_im_le_norm (line d x-z)

lemma line_cauchy_bound (f : ℂ → ℂ) {d : ℝ} {z : ℂ} (hd : d ≠ z.im) (x : ℝ) :
    ‖f (line d x)/(line d x-z)‖ ≤ ‖f (line d x)‖ / |d-z.im| := by
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr hd))
    (line_distance _ _ _)

lemma line_cauchy_int {f : ℂ → ℂ} {d : ℝ} {z : ℂ}
    (hi : Integrable (fun x => f (line d x))) (hd : d ≠ z.im) :
    Integrable (fun x => f (line d x)/(line d x-z)) := by
  apply (hi.norm.div_const |d-z.im|).mono'
  · simp only [div_eq_mul_inv]
    exact hi.aestronglyMeasurable.mul (show Measurable (fun x => (line d x - z)⁻¹)
      by unfold line;fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (line_cauchy_bound f hd)

lemma line_cauchy_diff {f : ℂ → ℂ} {d : ℝ} {z : ℂ}
    (hi : Integrable (fun x => f (line d x))) (hd : d ≠ z.im) :
    DifferentiableAt ℂ (cauchy f d) z := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hd)
  let a := |d-z.im| / 2
  have ha : 0 < a := by unfold a;positivity
  have hs : {w : ℂ | a < |d-w.im|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_im).abs).mem_nhds
      (by change a < |d-z.im|; unfold a;linarith)
  have hm : ∀ w : ℂ, AEStronglyMeasurable (fun x => f (line d x)/(line d x-w)) volume := by
    intro w
    simp only [div_eq_mul_inv]
    exact hi.aestronglyMeasurable.mul (show Measurable (fun x => (line d x - w)⁻¹)
      by unfold line;fun_prop).aestronglyMeasurable
  apply integral_diff (F:=fun w x => f (line d x)/(line d x-w)) hs hm (hi.norm.div_const a)
  apply Eventually.of_forall
  intro x w hw
  change a < |d-w.im| at hw
  have he : d ≠ w.im := sub_ne_zero.mp (abs_pos.mp (ha.trans hw))
  have hn : line d x - w ≠ 0 := sub_ne_zero.mpr fun h => he (by rw [←h,im_line])
  exact ⟨(differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id) hn,
    (line_cauchy_bound f he x).trans (div_le_div_of_nonneg_left (norm_nonneg _) ha hw.le)⟩

structure BandData (f : ℂ → ℂ) (C : ℝ) : Prop where
  pos : 0 < C
  diff : ∀ z : ℂ, Band z.im → DifferentiableAt ℂ f z
  bd : ∀ z : ℂ, Band z.im → ‖f z‖ ≤ C*(1+z.re^2)⁻¹

lemma BandData.line_int {f : ℂ → ℂ} {C d : ℝ} (hf : BandData f C) (hd : Band d) :
    Integrable (fun x => f (line d x)) := by
  apply (integrable_inv_one_add_sq.const_mul C).mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hf.diff (line d x) (by simpa using hd)).continuousAt.comp
      (show ContinuousAt (line d) x by unfold line;fun_prop)
  exact Eventually.of_forall fun x => by
    simpa using hf.bd (line d x) (by simpa using hd)

theorem jump_data {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, BandData (jump p q n) (C/width n) := by
  obtain ⟨C,hC,hh⟩ := band_bound hp hq
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,jump_diff hp hq] with n hm hd
  refine ⟨div_pos hC (wp _),fun z hz => (hd z hz).1,?_⟩
  intro z hz
  have he := hm _ hz z.re
  rw [weighted,line_re_im,norm_mul,k_norm,mul_left_comm] at he
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (wp n)]
  exact (by rw [mul_comm (width n),mul_comm (1+z.re^2)] at he;exact he)

end BetaSplit
end
end

-- RectShift
section
open Complex Filter Topology Set MeasureTheory
noncomputable section
namespace BetaSplit

lemma rect_identity (f : ℂ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {z : ℂ | z.im ∈ Icc a b}) (l r : ℝ) :
    ((∫ x in l..r, f (line a x)) - (∫ x in l..r, f (line b x))) +
      I * (∫ y in a..b, f (line y r)) - I * (∫ y in a..b, f (line y l)) = 0 := by
  have hd : DifferentiableOn ℂ f (uIcc (line a l).re (line b r).re ×ℂ
      uIcc (line a l).im (line b r).im) := by
    rw [im_line,im_line,uIcc_of_le hab]
    exact hf.mono (fun _ hz => (mem_reProdIm.mp hz).2)
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (line a l) (line b r) hd
  simp only [line_re,im_line,smul_eq_mul] at h
  exact h

lemma rect_shift {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {z : ℂ | z.im ∈ Icc a b})
    {l r : ℝ → ℝ} {A B : ℂ}
    (ha : Tendsto (fun t => ∫ x in l t..r t, f (line a x)) atTop (𝓝 A))
    (hb : Tendsto (fun t => ∫ x in l t..r t, f (line b x)) atTop (𝓝 B))
    (hl : Tendsto (fun t => ∫ y in a..b, f (line y (l t))) atTop (𝓝 0))
    (hr : Tendsto (fun t => ∫ y in a..b, f (line y (r t))) atTop (𝓝 0)) :
    A = B := by
  have h := ((ha.sub hb).add (hr.const_mul I)).sub (hl.const_mul I)
  rw [mul_zero,add_zero,sub_zero] at h
  exact sub_eq_zero.mp (tendsto_nhds_unique h
    (tendsto_const_nhds.congr fun t => (rect_identity f hab hf (l t) (r t)).symm))

lemma dslope_band {a b : ℝ} {f : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hf : BandData f C) (hs : ∀ d ∈ Icc a b, Band d) (ha : a ≠ z.im) (hb : b ≠ z.im) :
    DifferentiableOn ℂ (dslope f z) {w : ℂ | w.im ∈ Icc a b} := by
  have hd : DifferentiableOn ℂ f {w : ℂ | w.im ∈ Icc a b} :=
    fun w hw => (hf.diff w (hs _ hw)).differentiableWithinAt
  by_cases h : z.im ∈ Icc a b
  · have hm : {w : ℂ | w.im ∈ Icc a b} ∈ 𝓝 z :=
      continuous_im.continuousAt.preimage_mem_nhds (Icc_mem_nhds (lt_of_le_of_ne h.1 ha)
        (lt_of_le_of_ne h.2 hb.symm))
    exact (Complex.differentiableOn_dslope hm).mpr hd
  exact (differentiableOn_dslope_of_notMem (s:={w : ℂ | w.im ∈ Icc a b}) (a:=z) h).mpr hd

lemma slope_line_limit {d C : ℝ} {f : ℂ → ℂ} {z : ℂ} (hf : BandData f C)
    (hd : Band d) (hn : d ≠ z.im) :
    Tendsto (fun T : ℝ => ∫ x in z.re+(-T)..z.re+T, dslope f z (line d x)) atTop
      (𝓝 (cauchy f d z - f z * poleMass (d-z.im))) := by
  have hi := line_cauchy_int (hf.line_int hd) hn
  have hs := intervalIntegral_tendsto_integral hi
    (tendsto_atBot_add_const_left _ z.re tendsto_neg_atTop_atBot)
    (tendsto_atTop_add_const_left _ z.re tendsto_id)
  apply (hs.sub ((translated_pole hn).const_mul (f z))).congr
  intro T
  have hne : ∀ x, line d x ≠ z := fun x h => hn (by rw [←h,im_line])
  have hc : Continuous (fun x => f z * (line d x-z)⁻¹) := by
    apply continuous_const.mul
    apply Continuous.inv₀
    · unfold line;fun_prop
    exact fun x => sub_ne_zero.mpr (hne _)
  simp only [id_eq]
  rw [←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub hi.intervalIntegrable (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [dslope_of_ne _ (hne x),slope_def_field,sub_div,div_eq_mul_inv (f z)]

lemma slope_wall {a b C : ℝ} {f : ℂ → ℂ} (z : ℂ) (hf : BandData f C)
    (hab : a ≤ b) (hs : ∀ d ∈ Icc a b, Band d) {l : ℝ → ℝ}
    (hl : ∀ t : ℝ, |l t - z.re| = |t|) :
    Tendsto (fun t => ∫ y in a..b, dslope f z (line y (l t))) atTop (𝓝 0) := by
  have he := ((tendsto_const_nhds (x:=(C+‖f z‖))).div_atTop (tendsto_id (α:=ℝ))).mul_const |b-a|
  rw [zero_mul] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hw := hs y (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hy))
  have hg := abs_re_le_norm (line y (l t)-z)
  rw [sub_re,line_re,hl,abs_of_pos ht] at hg
  have hn := sub_ne_zero.mp (norm_pos_iff.mp (ht.trans_le hg))
  rw [dslope_of_ne _ hn,slope_def_field,norm_div]
  have hb := hf.bd (line y (l t)) (by simpa using hw)
  have hk := hf.pos
  apply div_le_div₀ (by positivity) _ ht hg
  apply (norm_sub_le _ _).trans
  exact add_le_add_left (hb.trans (mul_le_of_le_one_right hk.le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))) _

end BetaSplit
end
end

-- CauchyJump
section
open Complex Filter Topology Set MeasureTheory
noncomputable section
namespace BetaSplit

lemma cauchy_move {f : ℂ → ℂ} {C a b : ℝ} {z : ℂ}
    (hf : BandData f C) (hab : a ≤ b) (hs : ∀ d ∈ Icc a b, Band d)
    (ha : a ≠ z.im) (hb : b ≠ z.im) :
    cauchy f a z - cauchy f b z = f z * (poleMass (a-z.im)-poleMass (b-z.im)) := by
  have he := rect_shift hab (dslope_band hf hs ha hb)
    (slope_line_limit hf (hs a ⟨le_rfl,hab⟩) ha)
    (slope_line_limit hf (hs b ⟨hab,le_rfl⟩) hb)
    (slope_wall z hf hab hs (by intro t; simp))
    (slope_wall z hf hab hs (by intro t; simp))
  linear_combination he

lemma pole_low {x : ℝ} (hx : x < 0) : poleMass x = Real.pi * I := by
  rw [poleMass,abs_of_neg hx,mul_neg,inv_mul_cancel₀ hx.ne,neg_one_mul,ofReal_neg,neg_neg]

lemma pole_high {x : ℝ} (hx : 0 < x) : poleMass x = -(Real.pi:ℂ) * I := by
  rw [poleMass,abs_of_pos hx,inv_mul_cancel₀ hx.ne',one_mul]

lemma cauchy_overlap {f : ℂ → ℂ} {C : ℝ} {z : ℂ} (hf : BandData f C)
    (ha : 3/4 < |z.im|) (hb : |z.im| < 5/4) :
    (cauchy f (-5/4) z - cauchy f (5/4) z)/(2*Real.pi*I) -
    (cauchy f (-3/4) z - cauchy f (3/4) z)/(2*Real.pi*I) = f z := by
  have hl := (abs_lt.mp hb).1
  have hr := (abs_lt.mp hb).2
  have hn : -3/4 ≠ z.im := by intro h;rw [←h] at ha;norm_num at ha
  have hp : 3/4 ≠ z.im := by intro h;rw [←h] at ha;norm_num at ha
  have hm := cauchy_move hf (by norm_num : (-5/4:ℝ) ≤ -3/4)
    (fun d hd => by
      unfold Band;rw [abs_of_nonpos (by linarith [hd.2] : d ≤ 0)]
      constructor <;> linarith [hd.1,hd.2]) (by linarith) hn
  have ht := cauchy_move hf (by norm_num : (3/4:ℝ) ≤ 5/4)
    (fun d hd => by
      unfold Band;rw [abs_of_nonneg (by linarith [hd.1] : 0 ≤ d)]
      exact hd) hp (by linarith)
  rw [←sub_div,div_eq_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)]
  rw [pole_low (by linarith : -5/4-z.im < 0)] at hm
  rw [pole_high (by linarith : 0 < 5/4-z.im)] at ht
  rcases lt_abs.mp ha with h|h
  · rw [pole_low (by linarith : -3/4-z.im < 0)] at hm
    rw [pole_low (by linarith : 3/4-z.im < 0)] at ht
    linear_combination hm + ht
  rw [pole_high (by linarith : 0 < -3/4-z.im)] at hm
  rw [pole_high (by linarith : 0 < 3/4-z.im)] at ht
  linear_combination hm + ht

theorem match_A {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 < |z.im| → |z.im| < 5/4 →
      insideA p q n z = outsideA p q n z := by
  obtain ⟨_,_,hh⟩ := jump_data hp hq
  filter_upwards [hh,jump_diff hp hq] with n hf hd
  intro z ha hb
  have he : innerCorr p q n z - correction p q n z = jump p q n z := cauchy_overlap hf ha hb
  obtain ⟨_,hg,ht⟩ := hd z ⟨ha.le,hb.le⟩
  rw [insideA,outsideA,sub_eq_iff_eq_add.mp he,exp_add, jump,exp_log (div_ne_zero hg ht)]
  field_simp

end BetaSplit
end
end

-- OuterAnalytic
section
open Complex Filter Topology Set MeasureTheory ProbabilityTheory
noncomputable section
namespace BetaSplit

def betaLap (p q : ℝ) (n : ℕ) (z : ℂ) :=
  (weightMass p q (width n):ℂ) *
    complexMGF id (betaMeasure (1+p) (1+q)) (-(width n:ℂ)*z)

lemma betaLap_axis {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (u : ℝ) :
    betaLap p q n (zfreq u) = rawFourier (width n) 0 0 (betaWeight p q (width n)) u := by
  rw [betaLap,zfreq,←mul_assoc,neg_mul_neg,←ofReal_mul,complexMGF_id_mul_I]
  simpa only [inv_mul_cancel_left₀ (wp n).ne'] using (scale_beta_transform hp hq (wp n) (width n*u)).symm

lemma betaLap_diff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    Differentiable ℂ (betaLap p q n) := by
  let μ := betaMeasure (1+p) (1+q)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasureBeta (by linarith : 0 < 1+p) (by linarith : 0 < 1+q)
  have h : integrableExpSet id μ = univ := by
    apply eq_univ_of_forall
    intro r
    change Integrable (fun x : ℝ => Real.exp (r*x)) μ
    apply Integrable.of_bound (C := Real.exp (|r| * 1)) (by fun_prop)
    have hs : ∀ᵐ x ∂μ, x ∈ Icc 0 1 := ae_iff.mpr (beta_lives _ _)
    filter_upwards [hs] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_monotone (mul_le_mul (le_abs_self r) hx.2 hx.1 (abs_nonneg r))
  intro z
  have he : AnalyticAt ℂ (complexMGF id μ) (-(width n:ℂ)*z) :=
    analyticAt_complexMGF (by simp [h])
  exact (differentiableAt_const _).mul
    (he.differentiableAt.comp z ((differentiableAt_const _).mul differentiableAt_id))

lemma inside_diff {p q C : ℝ} {n : ℕ} {z : ℂ} (hf : BandData (jump p q n) C)
    (hz : |z.im| < 5/4) : DifferentiableAt ℂ (insideA p q n) z := by
  have hl := line_cauchy_diff (hf.line_int (d:=-5/4) (by norm_num [Band]))
    (z:=z) (by linarith [(abs_lt.mp hz).1])
  have hr := line_cauchy_diff (hf.line_int (d:=5/4) (by norm_num [Band]))
    (z:=z) (abs_lt.mp hz).2.ne'
  exact (H_diff hz.le p q n).mul ((hl.sub hr).div_const _).cexp

lemma correction_diff {p q C : ℝ} {n : ℕ} {z : ℂ} (hf : BandData (jump p q n) C)
    (hz : 3/4 < |z.im|) : DifferentiableAt ℂ (correction p q n) z := by
  have hl := line_cauchy_diff (hf.line_int (d:=-3/4) (by norm_num [Band]))
    (z:=z) (by intro h;rw [←h] at hz;norm_num at hz)
  have hr := line_cauchy_diff (hf.line_int (d:=3/4) (by norm_num [Band]))
    (z:=z) (by intro h;rw [←h] at hz;norm_num at hz)
  exact (hl.sub hr).div_const _

lemma outside_diff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 < |z.im| →
      DifferentiableAt ℂ (outsideA p q n) z ∧ DifferentiableAt ℂ (outsideB p q n) z := by
  obtain ⟨_,_,hh⟩ := jump_data hp hq
  filter_upwards [hh,exterior_roots hp hq,exterior_roots hq hp] with n hf h1 h2
  intro z hz
  have hl := (h1 z hz.le).1
  have hr := (h2 (-z) (by rw [neg_im,abs_neg];exact hz.le)).1
  have hy : DifferentiableAt ℂ (Yroot p q (size n)) z :=
    ((differentiableAt_const _).mul differentiableAt_id.neg.cexp).mul
      (hr.comp z differentiableAt_id.neg)
  have hd := correction_diff hf hz
  have hn : z ≠ 0 := fun h => by rw [h,zero_im,abs_zero] at hz;norm_num at hz
  refine ⟨hd.cexp.mul (hl.add hy),?_⟩
  unfold outsideB outerB
  apply DifferentiableAt.mul (hd.neg.cexp.div differentiableAt_id hn)
  exact DifferentiableAt.fun_sum (fun j _ => (hy.neg.pow j).mul (hl.pow _))

lemma outside_flip_A (p q : ℝ) (n : ℕ) (z : ℂ) :
    outsideA q p n z = swapScale p q n z * outsideA p q n (-z) := by
  rw [outsideA,outsideA,(branch_flip p q n z).2,G_flip p q,mul_left_comm]

lemma product_freq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ)
    {u : ℝ} (hu : 1 < |u|) :
    outsideA p q n (zfreq u) * outsideB p q n (zfreq u) = betaLap p q n (zfreq u) := by
  have aux {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 1 < v) :
      outsideA a b n (zfreq v) * outsideB a b n (zfreq v) =
      rawFourier (width n) 0 0 (betaWeight a b (width n)) v := by
    have hh := hv.trans_le (le_abs_self v)
    simpa only [trialA,trialB,if_pos hh] using exterior_product ha hb n hv
  rw [betaLap_axis hp hq]
  rcases lt_abs.mp hu with h|h
  · exact aux hp hq h
  have hh : 1 ≤ size n := by unfold size;omega
  rw [outside_flip_A q p,outerB_flip q p,raw_flip hq hp,←zfreq_neg,
    mul_mul_mul_comm,←pow_succ',Nat.sub_add_cancel hh,aux hq hp (by linarith)]

end BetaSplit
end
end

-- EntireFactors
section
open Complex Filter Topology Set MeasureTheory
noncomputable section
namespace BetaSplit

def liftA (p q : ℝ) (n : ℕ) (z : ℂ) :=
  if 1 < |z.im| then outsideA p q n z else insideA p q n z
def liftB (p q : ℝ) (n : ℕ) (z : ℂ) :=
  if 1 < |z.im| then outsideB p q n z else betaLap p q n z / insideA p q n z

@[simp] lemma freq_im (u : ℝ) : (zfreq u).im = -u := by simp [zfreq]

lemma lift_axis {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (u : ℝ) :
    liftA p q n (zfreq u) = trialA p q n u ∧ liftB p q n (zfreq u) = trialB p q n u := by
  simp only [liftA,liftB,trialA,trialB,freq_im,abs_neg,betaLap_axis hp hq,and_self]

lemma freq_continue {f g : ℂ → ℂ} (hf : ∀ z : ℂ, 3/4 < |z.im| → DifferentiableAt ℂ f z)
    (hg : Differentiable ℂ g) (he : ∀ u : ℝ, 1 < |u| → f (zfreq u) = g (zfreq u)) :
    ∀ z : ℂ, 3/4 < |z.im| → f z = g z := by
  have aux (s : Set ℂ) (hs : IsOpen s) (h : IsPreconnected s)
      (hu : ∀ z ∈ s, 3/4 < |z.im|) (v : ℝ) (hv : 1 < |v|) (hz : zfreq v ∈ s) : EqOn f g s := by
    have hf' : DifferentiableOn ℂ f s := fun z hz => (hf z (hu z hz)).differentiableWithinAt
    apply (hf'.analyticOnNhd hs).eqOn_of_preconnected_of_frequently_eq
      (hg.differentiableOn.analyticOnNhd hs) h hz
    have ht : Tendsto zfreq (𝓝[≠] v) (𝓝[≠] (zfreq v)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(show Continuous zfreq by unfold zfreq;fun_prop).continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu'
      intro e
      exact hu' (by simpa using congrArg im (show zfreq u = zfreq v from e))
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (continuous_abs.continuousAt.preimage_mem_nhds (lt_mem_nhds hv))] with u hu'
    exact he u hu'
  intro z hz
  rcases lt_abs.mp hz with h | h
  · exact aux _ (isOpen_lt continuous_const continuous_im) (convex_halfSpace_im_gt (3/4)).isPreconnected
      (fun w hw => lt_abs.mpr (Or.inl hw)) (-2) (by norm_num) (by simp;norm_num) h
  exact aux _ (isOpen_lt continuous_im continuous_const) (convex_halfSpace_im_lt (-3/4)).isPreconnected
    (fun w hw => lt_abs.mpr (Or.inr (by change w.im < -3/4 at hw;linarith)))
    2 (by norm_num) (by simp;norm_num) (by change z.im < -3/4;linarith)

theorem outer_exact {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 < |z.im| →
      outsideA p q n z * outsideB p q n z = betaLap p q n z := by
  filter_upwards [outside_diff hp hq] with n hn
  exact freq_continue (f:=fun z => outsideA p q n z * outsideB p q n z)
    (fun z hz => (hn z hz).1.mul (hn z hz).2) (betaLap_diff hp hq n)
    (fun u hu => product_freq hp hq n hu)

theorem match_B {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 < |z.im| → |z.im| < 5/4 →
      betaLap p q n z / insideA p q n z = outsideB p q n z := by
  filter_upwards [outer_exact hp hq,match_A hp hq,inner_ne p q] with n he hm hn
  intro z ha hb
  rw [←he z ha,←hm z ha hb,mul_div_cancel_left₀ _ (hn _ hb.le)]

lemma glue_diff {f g : ℂ → ℂ} (hi : ∀ z : ℂ, |z.im| < 5/4 → DifferentiableAt ℂ f z)
    (ho : ∀ z : ℂ, 3/4 < |z.im| → DifferentiableAt ℂ g z)
    (he : ∀ z : ℂ, 3/4 < |z.im| → |z.im| < 5/4 → f z = g z) :
    Differentiable ℂ (fun z => if 1 < |z.im| then g z else f z) := by
  intro z
  rcases lt_or_ge 1 |z.im| with h|h
  · apply (ho z (by linarith)).congr_of_eventuallyEq
    filter_upwards [continuous_im.abs.continuousAt.preimage_mem_nhds (lt_mem_nhds h)] with w hw
    exact if_pos hw
  apply (hi z (by linarith)).congr_of_eventuallyEq
  filter_upwards [continuous_im.abs.continuousAt.preimage_mem_nhds
    (gt_mem_nhds (by linarith : |z.im| < 5/4))] with w hw
  split
  · exact (he w (by linarith) hw).symm
  rfl

theorem entire_factors {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, Differentiable ℂ (liftA p q n) ∧ Differentiable ℂ (liftB p q n) ∧
      ∀ z : ℂ, liftA p q n z * liftB p q n z = betaLap p q n z := by
  obtain ⟨_,_,hh⟩ := jump_data hp hq
  filter_upwards [hh,match_A hp hq,match_B hp hq,outer_exact hp hq,
    outside_diff hp hq,inner_ne p q] with n hf hA hB he ho hn
  refine ⟨glue_diff (fun z hz => inside_diff hf hz) (fun z hz => (ho z hz).1) hA,
    glue_diff (fun z hz => (betaLap_diff hp hq n z).div (inside_diff hf hz) (hn z hz.le))
      (fun z hz => (ho z hz).2) hB,?_⟩
  intro z
  unfold liftA liftB
  split
  · exact he z (by linarith)
  exact mul_div_cancel₀ _ (hn _ (by linarith))

end BetaSplit
end
end

-- SupportBound
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def RightGrowth (F : ℂ → ℂ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C*(1+z.re)

def damp (F : ℂ → ℂ) (t : ℝ) (z : ℂ) := F z * exp (z*t)
def windowLine (F : ℂ → ℂ) (t s : ℝ) (n : ℕ) (z : ℂ) :=
  (1+(s:ℂ)*I*z/(n:ℂ)) * damp F t z
def momentLine (F : ℂ → ℂ) (t : ℝ) (n : ℕ) (d : ℝ) :=
  ∫ x in (0:ℝ)..n, ((x:ℂ)/(n:ℂ)) * damp F t (line d x)

lemma damp_bound {F : ℂ → ℂ} {C : ℝ} (hb : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C*(1+z.re))
    (t d : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖damp F t (line d x)‖ ≤ C*(1+x)*Real.exp (x*t) := by
  rw [damp,norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,line_re]
  exact mul_le_mul_of_nonneg_right (by simpa using hb (line d x) (by simpa)) (Real.exp_pos _).le

lemma exp_int_moment {t : ℝ} (ht : t < 0) (m : ℕ) :
    IntegrableOn (fun x : ℝ => x^m * Real.exp (x*t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < (m:ℝ))
    (by norm_num : (0:ℝ)<1) (neg_pos.mpr ht)
  simpa only [Real.rpow_natCast,Real.rpow_one,neg_neg,neg_mul,mul_comm t] using h

lemma moment_zero {F : ℂ → ℂ} (hg : RightGrowth F) {t : ℝ} (ht : t < 0) (d : ℕ → ℝ) :
    Tendsto (fun n => momentLine F t n (d n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hg
  let g := fun x : ℝ => x * (C*(1+x)*Real.exp (x*t))
  have hi : IntegrableOn g (Ioi 0) := by
    have he : g = fun x : ℝ => C*(x^1*Real.exp (x*t)+x^2*Real.exp (x*t)) := by
      funext x;unfold g;ring
    rw [he]
    exact ((exp_int_moment ht 1).add (exp_int_moment ht 2)).const_mul C
  have he : Tendsto (fun n : ℕ => (∫ x in Ioi (0:ℝ), g x)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  have hh : IntervalIntegrable (fun x => g x/(n:ℝ)) volume 0 n := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hn'.le]
    exact (hi.mono_set Ioc_subset_Ioi_self).div_const _
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le hn'.le _ hh)
  · rw [intervalIntegral.integral_of_le hn'.le,integral_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    apply setIntegral_mono_set hi _ (Eventually.of_forall fun _ hx => hx.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    change 0 ≤ g x
    unfold g;positivity
  apply Eventually.of_forall
  intro x hx
  rw [norm_mul,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hx.1,
    Complex.norm_natCast,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (damp_bound hb t _ hx.1.le)
    hx.1.le) hn'.le

lemma quadratic_exp_limit {t : ℝ} (ht : t < 0) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*Real.exp ((n:ℝ)*t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (neg_pos.mpr ht))).div_const (t^2)
  rw [zero_div] at h
  apply h.congr
  intro n
  simp only [Function.comp_apply,mul_neg,neg_neg]
  have hn := ht.ne
  field_simp

lemma window_diff {F : ℂ → ℂ} (hd : Differentiable ℂ F) (t s : ℝ) (n : ℕ) :
    Differentiable ℂ (windowLine F t s n) := by
  unfold windowLine damp
  fun_prop

lemma wall_zero {F : ℂ → ℂ} (hg : RightGrowth F) {t : ℝ} (ht : t < 0)
    {s : ℝ} (hs : |s| = 1) :
    Tendsto (fun n : ℕ => ∫ y in (0:ℝ)..s*n, windowLine F t s n (line y n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hg
  have he := (quadratic_exp_limit ht).const_mul (6*C)
  rw [mul_zero] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by positivity
  have ha : |s*(n:ℝ)-0| = n := by rw [sub_zero,abs_mul,hs,one_mul,abs_of_pos hn0]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=3 * (C*(1+n)*Real.exp (n*t))) _)
  · rw [ha]
    calc
      _ ≤ 3 * (C*(2*n)*Real.exp (n*t)) * n := by gcongr;linarith
      _ = _ := by ring
  intro y hy
  have h : |y| ≤ (n:ℝ) := by
    have hh := abs_le.mp (le_of_eq ha)
    rw [sub_zero] at hh
    rw [mem_uIoc] at hy
    rw [abs_le]
    rcases hy with hy|hy <;> constructor <;> linarith [hh.1,hh.2,hy.1,hy.2]
  have h' : ‖line y n‖ ≤ 2*(n:ℝ) := by
    have hx := norm_le_abs_re_add_abs_im (line y n)
    rw [line_re,im_line,abs_of_pos hn0] at hx
    linarith
  rw [windowLine,norm_mul]
  apply mul_le_mul _ (damp_bound hb t _ hn0.le) (norm_nonneg _) (by norm_num)
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_div,norm_mul,norm_mul,norm_I,norm_real,Real.norm_eq_abs,
    hs,mul_one,one_mul,Complex.norm_natCast]
  linarith [(div_le_iff₀ hn0).mpr h']

end BetaSplit
end
end

-- HalfContour
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def halfCut (F : ℂ → ℂ) (t s : ℝ) (n : ℕ) :=
  ∫ y in (0:ℝ)..s*n, windowLine F t s n (line y 0)
def shiftErr (F : ℂ → ℂ) (t s : ℝ) (n : ℕ) :=
  (s:ℂ)*(momentLine F t n 0 - momentLine F t n (s*n)) +
    (∫ y in (0:ℝ)..s*n, windowLine F t s n (line y n))

lemma half_identity {F : ℂ → ℂ} (hd : Differentiable ℂ F) (t : ℝ)
    {s : ℝ} (hs : |s| = 1) {n : ℕ} (hn : 0 < n) :
    halfCut F t s n = shiftErr F t s n - I * ∫ x in (0:ℝ)..n, damp F t (line 0 x) := by
  have hi := integral_boundary_rect_eq_zero_of_differentiableOn (windowLine F t s n)
    (line 0 0) (line (s*n) n) (window_diff hd t s n).differentiableOn
  simp only [im_line,line_re,smul_eq_mul] at hi
  have h0 : (∫ x in (0:ℝ)..n, windowLine F t s n (line 0 x)) =
      (∫ x in (0:ℝ)..n, damp F t (line 0 x)) + (s:ℂ)*I*momentLine F t n 0 := by
    have hc : Continuous (fun x : ℝ => damp F t (line 0 x)) := by
      have hc := hd.continuous
      unfold damp line;fun_prop
    have hc' : Continuous (fun x : ℝ => (s:ℂ)*I*((x:ℂ)/n*damp F t (line 0 x))) :=
      continuous_const.mul ((continuous_ofReal.div_const _).mul hc)
    rw [momentLine,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [windowLine,line,ofReal_zero,zero_mul,add_zero]
    ring
  have h1 : (∫ x in (0:ℝ)..n, windowLine F t s n (line (s*n) x)) =
      (s:ℂ)*I*momentLine F t n (s*n) := by
    rw [momentLine,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [windowLine]
    have he : 1+(s:ℂ)*I*line (s*n) x/n = (s:ℂ)*I*((x:ℂ)/n) := by
      have h' : (s:ℂ)^2 = 1 := by exact_mod_cast (by rw [←sq_abs,hs,one_pow] : s^2 = 1)
      have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [line,ofReal_mul,ofReal_natCast]
      field_simp
      linear_combination (n:ℂ) * (s:ℂ)^2 * Complex.I_sq - (n:ℂ) * h'
    rw [he,mul_assoc]
  change ((∫ x in (0:ℝ)..n, windowLine F t s n (line 0 x)) -
      (∫ x in (0:ℝ)..n, windowLine F t s n (line (s*n) x))) +
      I * (∫ y in (0:ℝ)..s*n, windowLine F t s n (line y n)) -
      I * halfCut F t s n = 0 at hi
  rw [h0,h1] at hi
  have hh : (∫ x in (0:ℝ)..n, damp F t (line 0 x)) + I*shiftErr F t s n -
      I*halfCut F t s n = 0 := by
    unfold shiftErr
    linear_combination hi
  linear_combination I * hh + (halfCut F t s n - shiftErr F t s n)*Complex.I_sq

lemma shift_zero {F : ℂ → ℂ} (hg : RightGrowth F) {t : ℝ} (ht : t < 0)
    {s : ℝ} (hs : |s| = 1) : Tendsto (shiftErr F t s) atTop (𝓝 0) := by
  have h := (((moment_zero hg ht (fun _ => 0)).sub
    (moment_zero hg ht (fun n => s*n))).const_mul (s:ℂ)).add (wall_zero hg ht hs)
  rw [sub_zero,mul_zero,zero_add] at h
  exact h

lemma half_axis (F : ℂ → ℂ) (t : ℝ) (n : ℕ) (s : ℝ) (x : ℝ) (hx : s*x = |x|) :
    windowLine F t s n (line x 0) =
      cWindow n (-x) * (F (zfreq (-x)) * wave (- -x) t) := by
  have hz : zfreq (-x) = line x 0 := by simp [zfreq,line]
  rw [windowLine,hz,cWindow,abs_neg,←hx,damp,wave,neg_neg]
  rw [show line x 0*(t:ℂ) = ↑(x*t)*I by simp [line];ring]
  congr 1
  simp only [line,ofReal_sub,ofReal_mul,ofReal_div,ofReal_zero,ofReal_one,zero_add,ofReal_natCast]
  linear_combination (s:ℂ)*x/(n:ℂ) * Complex.I_sq

lemma half_mean {F : ℂ → ℂ} (hd : Differentiable ℂ F) (t : ℝ) (n : ℕ) :
    cMean (fun u => F (zfreq u)) t n =
      (↑((2*Real.pi)⁻¹):ℂ)*(halfCut F t 1 n - halfCut F t (-1) n) := by
  let g (x : ℝ) := cWindow n x * (F (zfreq x) * wave (-x) t)
  have hc : Continuous (fun x => g (-x)) := by
    have hc := hd.continuous
    unfold g zfreq cWindow wave;fun_prop
  have h := intervalIntegral.integral_comp_neg (a:=-(n:ℝ)) (b:=(n:ℝ)) g
  rw [neg_neg] at h
  unfold cMean
  congr 1
  refine h.symm.trans ?_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable 0 _)]
  have h1 : halfCut F t 1 n = (∫ x in (0:ℝ)..n, g (-x)) := by
    rw [halfCut,one_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ n)] at hx
    exact half_axis F t n 1 x (by rw [one_mul,abs_of_nonneg hx.1])
  have h2 : halfCut F t (-1) n = -(∫ x in -(n:ℝ)..0, g (-x)) := by
    rw [halfCut,neg_one_mul,intervalIntegral.integral_symm]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by simp : -(n:ℝ) ≤ 0)] at hx
    exact half_axis F t n (-1) x (by rw [neg_one_mul,abs_of_nonpos hx.2])
  rw [h1,h2,sub_neg_eq_add,add_comm]

theorem support_negative {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hg : RightGrowth F)
    {t : ℝ} (ht : t < 0) :
    Tendsto (cMean (fun u => F (zfreq u)) t) atTop (𝓝 0) := by
  have h := ((shift_zero hg ht (s:=1) (by simp)).sub
    (shift_zero hg ht (s:=-1) (by simp))).const_mul (↑((2*Real.pi)⁻¹):ℂ)
  rw [sub_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [half_mean hd,half_identity hd t (by simp) hn,half_identity hd t (by simp) hn,
    sub_sub_sub_cancel_right]

end BetaSplit
end
end

-- CorrGrowth
section
open MeasureTheory Complex Set Filter Topology ProbabilityTheory
noncomputable section
namespace BetaSplit

lemma cauchy_growth {f : ℂ → ℂ} {d C : ℝ} {z : ℂ}
    (hf : BandData f C) (hd : Band d) (hs : 1/4 ≤ |d-z.im|) :
    ‖cauchy f d z‖ ≤ 4*C*Real.pi := by
  have hp := hf.pos
  have hg := integrable_inv_one_add_sq.const_mul (4*C)
  unfold cauchy
  apply le_trans (norm_integral_le_of_norm_le hg _)
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]
  apply Eventually.of_forall
  intro x
  have hz := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) hs
  apply (line_cauchy_bound f (sub_ne_zero.mp (abs_pos.mp hz)) x).trans
  have hh := hf.bd (line d x) (by simpa using hd)
  rw [line_re] at hh
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num : (0:ℝ)<1/4) hs).trans
    (by linarith)

lemma corr_growth {f : ℂ → ℂ} {C d : ℝ} {z : ℂ}
    (hf : BandData f C) (hd : Band d)
    (hl : 1/4 ≤ |-d-z.im|) (hr : 1/4 ≤ |d-z.im|) :
    ‖(cauchy f (-d) z - cauchy f d z)/(2*Real.pi*I)‖ ≤ 4*C := by
  rw [norm_div,norm_mul,norm_I,mul_one,norm_mul,norm_ofNat,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,div_le_iff₀ (by positivity)]
  apply (norm_sub_le _ _).trans
  linarith [cauchy_growth hf (d:=-d) (by simpa [Band] using hd) hl,cauchy_growth hf hd hr]

lemma inner_growth {p q C : ℝ} {n : ℕ} {z : ℂ} (hf : BandData (jump p q n) C)
    (hz : |z.im| ≤ 1) : ‖innerCorr p q n z‖ ≤ 4*C := by
  rw [innerCorr,neg_div]
  apply corr_growth hf (by norm_num [Band])
  · exact le_abs.mpr (Or.inr (by linarith [(abs_le.mp hz).1]))
  exact le_abs.mpr (Or.inl (by linarith [(abs_le.mp hz).2]))

lemma outer_growth {p q C : ℝ} {n : ℕ} {z : ℂ} (hf : BandData (jump p q n) C)
    (hz : 1 < |z.im|) : ‖correction p q n z‖ ≤ 4*C := by
  rw [correction,neg_div]
  apply corr_growth hf (by norm_num [Band]) <;> rw [le_abs] <;> rcases lt_abs.mp hz with h|h
  all_goals first | left;linarith | right;linarith

lemma exp_norm_le {z : ℂ} {K : ℝ} (h : ‖z‖ ≤ K) : ‖exp z‖ ≤ Real.exp K := by
  rw [norm_exp]
  exact Real.exp_monotone ((re_le_norm _).trans h)

lemma lap_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖betaLap p q n z‖ ≤ ‖(weightMass p q (width n):ℂ)‖ := by
  let μ := betaMeasure (1+p) (1+q)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasureBeta (by linarith : 0 < 1+p) (by linarith : 0 < 1+q)
  rw [betaLap,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply norm_complexMGF_le_mgf.trans
  let a := (-(width n:ℂ)*z).re
  have ha : a ≤ 0 := by
    simp [a,mul_re]
    exact mul_nonneg (wp n).le hz
  have hs : ∀ᵐ x ∂μ, x ∈ Icc 0 1 := ae_iff.mpr (beta_lives _ _)
  have h : (fun x => Real.exp (a*id x)) ≤ᵐ[μ] (fun _ => (1:ℝ)) := by
    filter_upwards [hs] with x hx
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha hx.1)
  change (∫ x : ℝ, Real.exp (a*id x) ∂μ) ≤ 1
  exact (integral_mono_of_nonneg (Eventually.of_forall fun x => (Real.exp_pos _).le)
    (integrable_const _) h).trans (by simp)

end BetaSplit
end
end

-- OuterGrowth
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma Lroot_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 1 < ‖z‖ →
      ‖Lroot p q (size n) z‖ ≤ Real.exp 1 * ‖z‖^(-(p/width n)) := by
  have hh := ((U_limit hp hq).clog one_mem_slitPlane).norm
  rw [log_one,norm_zero] at hh
  have h' := ((U_limit hp hq).eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))).and
    (hh.eventually (ge_mem_nhds zero_lt_one))
  filter_upwards [far_uniform h'] with n hn
  intro z hz
  obtain ⟨hu,hb⟩ := hn z (by linarith)
  have h : (kC n)⁻¹ = (↑((width n)⁻¹):ℂ) := by simp [kC,width]
  have hw := width_gt n
  have hk := wp n
  have hr : (log (U p q (kC n*z))).re * (width n)⁻¹ ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right ((re_le_norm _).trans hb) (inv_pos.mpr hk).le)
    rw [one_mul]
    exact inv_le_one_of_one_le₀ hw.le
  have hnz := one_pos.trans hz
  rw [root_exp _ _ _ _ (norm_pos_iff.mp hnz) hu,norm_exp,Real.rpow_def_of_pos hnz,
    ← Real.exp_add,Real.exp_le_exp,rootArg,h]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,add_re,neg_re,
    neg_im,neg_zero,log_re]
  rw [log_re] at hr
  linarith only [hr,show -(p*Real.log ‖z‖) * (width n)⁻¹ =
    Real.log ‖z‖ * -(p / width n) by ring]

lemma y_root_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 1 < |z.im| → 0 ≤ z.re →
      ‖Lroot p q (size n) z‖ ≤ Real.exp 1 ∧
      ‖Yroot p q (size n) z‖ ≤ rho p q n * Real.exp 1 := by
  filter_upwards [Lroot_bound hp hq,Lroot_bound hq hp] with n hl hr
  intro z hz h
  have hn := hz.trans_le (abs_im_le_norm z)
  have hk := wp n
  have hb {r : ℝ} (h : 0 ≤ r) : Real.exp 1 * ‖z‖^(-(r/width n)) ≤ Real.exp 1 :=
    mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hn.le (by exact neg_nonpos.mpr (div_nonneg h hk.le)))
  refine ⟨(hl z hn).trans (hb hp),?_⟩
  have hh := hr (-z) (by rwa [norm_neg])
  rw [norm_neg] at hh
  change ‖(rho p q n:ℂ)*exp (-z)*Lroot q p (size n) (-z)‖ ≤ _
  have hρ := rho_pos p q n
  rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hρ,norm_exp,neg_re]
  exact mul_le_mul (mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.mpr (by linarith)))
    (hh.trans (hb hq)) (norm_nonneg _) hρ.le

def polyBound (p q : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (size n), (rho p q n * Real.exp 1)^j * (Real.exp 1)^(size n - 1 - j)

lemma outer_bounds {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, 1 < |z.im| → 0 ≤ z.re →
      ‖outsideA p q n z‖ ≤ A ∧ ‖outsideB p q n z‖ ≤ B/‖z‖ := by
  obtain ⟨C,hC,hf⟩ := jump_data hp hq
  filter_upwards [hf,y_root_bound hp hq] with n hd hb
  let D := 4*(C/width n)
  have hρ := rho_pos p q n
  have hP : 0 ≤ polyBound p q n := by unfold polyBound; positivity
  refine ⟨Real.exp D * (Real.exp 1 + rho p q n * Real.exp 1),
    Real.exp D * (polyBound p q n + 1),by positivity,by positivity,?_⟩
  intro z hz h
  obtain ⟨hl,hr⟩ := hb z hz h
  have hc : ‖correction p q n z‖ ≤ D := outer_growth hd hz
  constructor
  · rw [outsideA,norm_mul,Gsum]
    exact mul_le_mul (exp_norm_le hc) ((norm_add_le _ _).trans
      (add_le_add hl hr)) (norm_nonneg _) (Real.exp_pos _).le
  rw [outsideB,outerB,norm_mul,norm_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul (exp_norm_le (by rwa [norm_neg] : ‖-correction p q n z‖ ≤ D))
    _ (norm_nonneg _) (Real.exp_pos _).le
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,norm_pow,norm_pow,norm_neg]
  gcongr

end BetaSplit
end
end

-- StripGrowth
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma ell_upper {z : ℂ} (hz : |z.im| ≤ 1) (h : 0 ≤ z.re) :
    ‖ell z‖ ≤ (Real.log 3+z.re) + Real.pi := by
  have hh : 0 < (ell z).re := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le
    (ell_re (by linarith))
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_pos hh,ell,log_re,log_im]
  apply add_le_add _ (abs_arg_le_pi _)
  have he : ‖2+exp z‖ ≤ 3*Real.exp z.re := by
    have he := norm_add_le (2:ℂ) (exp z)
    rw [norm_ofNat,norm_exp] at he
    linarith [Real.one_le_exp_iff.mpr h]
  have hp : 0 < ‖2+exp z‖ := by
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [add_re,exp_re]
    have := mul_pos (Real.exp_pos z.re) (strip_cos (by linarith : |z.im| ≤ 5/4))
    norm_num;linarith
  simpa [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (Real.exp_pos _).ne'] using
    Real.log_le_log hp he

def dBound (p q : ℝ) (n : ℕ) :=
  (‖cTerm p q‖ / Real.log 2 * (width n)⁻¹ +
    ‖dTerm p q‖ / (Real.log 2)^2 * (width n)⁻¹^2) * (width n)⁻¹

lemma t_real {w : ℂ} (hw : Real.log 2 ≤ ‖w‖) (p q : ℝ) (n : ℕ) :
    |(modelArg p q n w).re + p/width n * Real.log ‖w‖| ≤ dBound p q n := by
  let K := kC n
  have hK : K⁻¹ = (↑((width n)⁻¹):ℂ) := by simp [K,kC,width]
  let u := (cTerm p q/w*K⁻¹ + dTerm p q/w^2*K⁻¹^2)*K⁻¹
  have he : modelArg p q n w = u - (p:ℂ)*log w*K⁻¹ := by unfold modelArg u K;ring
  have hr : ((p:ℂ)*log w*K⁻¹).re = p/width n * Real.log ‖w‖ := by
    rw [hK]
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero,log_re]
    ring
  rw [he,sub_re,hr,sub_add_cancel]
  apply (abs_re_le_norm _).trans
  unfold u dBound
  have hk : ‖K‖ = width n := k_norm n
  have h0 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hn := wp n
  rw [norm_mul,norm_inv,hk]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_inv,hk,norm_div,norm_pow]
  gcongr

def tBound (p q : ℝ) (n : ℕ) :=
  Real.exp (dBound p q n - p/width n * Real.log (Real.log 2))

lemma t_upper {p : ℝ} (hp : 0 ≤ p) (q : ℝ) (n : ℕ) {w : ℂ} (hw : Real.log 2 ≤ ‖w‖) :
    ‖Tmodel p q n w‖ ≤ tBound p q n := by
  change ‖exp (modelArg p q n w)‖ ≤ _
  rw [norm_exp,tBound,Real.exp_le_exp]
  have he := (abs_le.mp (t_real hw p q n)).2
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (Real.log_pos (by norm_num : (1:ℝ) < 2)) hw)
    (div_nonneg hp (wp n).le)]

lemma t_lower {p : ℝ} (hp : 0 ≤ p) (q : ℝ) {n : ℕ} (hn : p ≤ width n)
    {z : ℂ} (hz : |z.im| ≤ 1) (h : 0 ≤ z.re) :
    ‖(Tmodel p q n (ell z))⁻¹‖ ≤
      (Real.exp (dBound p q n) * (1+Real.log 3+Real.pi)) * (1+z.re) := by
  have hw := ell_lower (by linarith : |z.im| ≤ 5/4)
  have hp' := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hw
  have hy : 0 < 1+‖ell z‖ := by positivity
  have ht := (abs_le.mp (t_real hw p q n)).1
  have hg : p/width n * Real.log ‖ell z‖ ≤ Real.log (1+‖ell z‖) := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp' (by linarith : ‖ell z‖ ≤ 1+‖ell z‖))
      (div_nonneg hp (wp n).le))
    exact mul_le_of_le_one_left (Real.log_nonneg (by linarith)) ((div_le_one (wp _)).mpr hn)
  change ‖(exp (modelArg p q n (ell z)))⁻¹‖ ≤ _
  rw [←exp_neg,norm_exp,neg_re,mul_assoc]
  have he : 1+‖ell z‖ ≤ (1+Real.log 3+Real.pi)*(1+z.re) := by
    nlinarith [ell_upper hz h,mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)) h,
      mul_nonneg Real.pi_pos.le h]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [← Real.exp_log hy,← Real.exp_add,Real.exp_le_exp]
  linarith

lemma h_lower {p q : ℝ} (hp : 0 ≤ p) :
    ∀ᶠ n in atTop, ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.im| ≤ 1 → 0 ≤ z.re →
      ‖(Hsum p q n z)⁻¹‖ ≤ C*(1+z.re) := by
  have h0 : 0 < Real.cos (1/4) := Real.cos_pos_of_mem_Ioo
    (by constructor <;> linarith [Real.pi_gt_three])
  filter_upwards [(rad_lim p q).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (rad_lim q p).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    width_tendsto.eventually (eventually_ge_atTop p)] with n h1 h2 hn
  refine ⟨(Real.cos (1/4))⁻¹ * (Real.exp (dBound p q n) * (1+Real.log 3+Real.pi)),by positivity,?_⟩
  intro z hz h
  have hz' : |(-z).im| ≤ 5/4 := by rw [neg_im,abs_neg];linarith
  have ha := (arg_est p q n (ell_lower (by linarith : |z.im| ≤ 5/4))).trans_lt h1
  have hb := (arg_est q p n (ell_lower hz')).trans_lt h2
  have hR := exp_pos_small (show |(-z+modelArg q p n (ell (-z))).im| < 3/2 by
    rw [add_im];exact (abs_add_le _ _).trans_lt (by linarith))
  have hL : Real.cos (1/4)*‖Tmodel p q n (ell z)‖ ≤ ‖Hsum p q n z‖ := by
    apply le_trans _ (re_le_norm _)
    change Real.cos (1/4)*‖exp (modelArg p q n (ell z))‖ ≤
      (exp (modelArg p q n (ell z)) + (rho p q n:ℂ)*exp (-z)*exp (modelArg q p n (ell (-z)))).re
    rw [norm_exp,add_re,mul_assoc,←exp_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_re]
    apply le_add_of_le_of_nonneg _ (mul_pos (rho_pos _ _ _) hR).le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simpa using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) ha.le
  rw [norm_inv,mul_assoc]
  have he := one_div_le_one_div_of_le (mul_pos h0 (norm_pos_iff.mpr (T_not_zero p q n (ell z)))) hL
  simp only [one_div] at he
  apply he.trans
  rw [mul_inv,←norm_inv]
  simpa only [one_div] using mul_le_mul_of_nonneg_left (t_lower hp q hn hz h) (inv_pos.mpr h0).le

end BetaSplit
end
end

-- SupportBoth
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma inner_bounds {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, |z.im| ≤ 1 → 0 ≤ z.re →
      ‖insideA p q n z‖ ≤ A ∧
      ‖betaLap p q n z / insideA p q n z‖ ≤ B*(1+z.re) := by
  obtain ⟨C,_,hh⟩ := jump_data hp hq
  filter_upwards [hh,h_lower (q:=q) hp] with n hf h
  obtain ⟨K,hK,hb⟩ := h
  let D := 4*(C/width n)
  let M := ‖(weightMass p q (width n):ℂ)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hr := rho_pos p q n
  have ht : 0 < tBound p q n := Real.exp_pos _
  have ht' : 0 < tBound q p n := Real.exp_pos _
  refine ⟨(tBound p q n + rho p q n*tBound q p n)*Real.exp D,
    (M+1)*K*Real.exp D,by positivity,by positivity,?_⟩
  intro z hz hz'
  have he : ‖innerCorr p q n z‖ ≤ D := inner_growth hf hz
  constructor
  · rw [insideA,norm_mul]
    apply mul_le_mul _ (exp_norm_le he) (norm_nonneg _) (by positivity)
    rw [Hsum]
    apply (norm_add_le _ _).trans
    apply add_le_add (t_upper hp q n (ell_lower (by linarith)))
    rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_exp,neg_re]
    exact mul_le_mul (mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (by linarith)))
      (t_upper hq p n (ell_lower (by rw [neg_im,abs_neg];linarith))) (norm_nonneg _) hr.le
  rw [div_eq_mul_inv,insideA,mul_inv,←exp_neg,norm_mul,norm_mul]
  have hl : ‖betaLap p q n z‖ ≤ M+1 := (lap_bound hp hq n hz').trans
    (le_add_of_nonneg_right zero_le_one)
  apply le_trans (mul_le_mul hl (mul_le_mul (hb z hz hz')
    (exp_norm_le (by rwa [norm_neg] : ‖-innerCorr p q n z‖ ≤ D)) (norm_nonneg _)
      (by positivity)) (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem growth_pair {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, RightGrowth (liftA p q n) ∧ RightGrowth (liftB p q n) := by
  filter_upwards [inner_bounds hp hq,outer_bounds hp hq] with n hi ho
  obtain ⟨a,b,ha,hb,hi⟩ := hi
  obtain ⟨c,d,hc,hd,ho⟩ := ho
  refine ⟨⟨max a c,by positivity,?_⟩,⟨max b d,by positivity,?_⟩⟩
  · intro z hz
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ max a c)
      (le_add_of_nonneg_right hz))
    rw [liftA]
    split
    · exact (ho z (by assumption) hz).1.trans (le_max_right _ _)
    exact (hi z (by linarith) hz).1.trans (le_max_left _ _)
  intro z hz
  rw [liftB]
  split
  · rename_i h
    have hn := h.trans_le (abs_im_le_norm z)
    exact (ho z h hz).2.trans ((div_le_self hd.le hn.le).trans
      ((le_max_right b d).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right hz))))
  exact (hi z (by linarith) hz).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

lemma trialA_reflected (p q : ℝ) (n : ℕ) (u : ℝ) :
    trialA p q n u = (rho p q n:ℂ) * (wave u 1 * trialA q p n (-u)) := by
  rw [trialA,trialA,abs_neg,zfreq_neg,←mul_assoc,←wf_exp]
  split
  · exact outside_flip_A q p n _
  exact (branch_flip q p n _).1

def VanishesOff (F : ℝ → ℂ) (d : ℝ) :=
  ∀ t : ℝ, t ∉ Icc (0:ℝ) d → Tendsto (cMean F t) atTop (𝓝 0)

lemma negative_sides {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ t : ℝ, t < 0 →
      Tendsto (cMean (trialA p q n) t) atTop (𝓝 0) ∧
      Tendsto (cMean (trialB p q n) t) atTop (𝓝 0) := by
  filter_upwards [entire_factors hp hq,growth_pair hp hq] with n he hg
  intro t ht
  have ha := support_negative he.1 hg.1 ht
  have hb := support_negative he.2.1 hg.2 ht
  simp only [(lift_axis hp hq n _).1] at ha
  simp only [(lift_axis hp hq n _).2] at hb
  exact ⟨ha,hb⟩

lemma vanish_reflect {F G : ℝ → ℂ} {d : ℝ} {c : ℂ}
    (h : ∀ u : ℝ, F u = c * (wave u d * G (-u)))
    (hf : ∀ t : ℝ, t < 0 → Tendsto (cMean F t) atTop (𝓝 0))
    (hg : ∀ t : ℝ, t < 0 → Tendsto (cMean G t) atTop (𝓝 0)) : VanishesOff F d := by
  intro t ht
  by_cases h0 : t < 0
  · exact hf t h0
  have h1 : d < t := lt_of_not_ge fun h => ht ⟨le_of_not_gt h0,h⟩
  have he := (hg (d-t) (sub_neg.mpr h1)).const_mul c
  rw [mul_zero] at he
  apply he.congr
  intro n
  rw [funext h,mean_const_mul,mean_reflect]

theorem support_both {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, VanishesOff (trialA p q n) 1 ∧
      VanishesOff (trialB p q n) (width n-1) := by
  filter_upwards [negative_sides hp hq,negative_sides hq hp] with n hl hr
  refine ⟨vanish_reflect (trialA_reflected p q n) (fun t ht => (hl t ht).1)
    (fun t ht => (hr t ht).1),?_⟩
  apply vanish_reflect (G:=trialB q p n) (c:=(refMass q p n:ℂ)) _
    (fun t ht => (hl t ht).2) (fun t ht => (hr t ht).2)
  intro u
  rw [trialB_wave hq hp,mul_assoc]

end BetaSplit
end
end

-- BackFourier
section
open MeasureTheory Complex Set Filter Topology
open scoped FourierTransform ComplexConjugate
noncomputable section
namespace BetaSplit

def direct (a : ℝ → ℂ) (u : ℝ) := ∫ x : ℝ, a x * wave u x
def back (W : ℝ → ℂ) (t : ℝ) :=
  (↑((2*Real.pi)⁻¹):ℂ) * direct W (-t)

lemma direct_int {a : ℝ → ℂ} (ha : Integrable a) (u : ℝ) :
    Integrable (fun x => a x * wave u x) := by
  apply ha.norm.mono' (ha.aestronglyMeasurable.mul
    (show Continuous (wave u) by unfold wave;fun_prop).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by rw [Pi.mul_apply,norm_mul,norm_wave,mul_one]

lemma direct_cont {a : ℝ → ℂ} (ha : Integrable a) : Continuous (direct a) := by
  apply continuous_of_dominated (fun u => (direct_int ha u).aestronglyMeasurable)
    _ ha.norm
  · exact Eventually.of_forall fun x => by unfold wave;fun_prop
  exact fun u => Eventually.of_forall fun x => by rw [norm_mul,norm_wave,mul_one]

lemma back_cont {W : ℝ → ℂ} (hw : Integrable W) : Continuous (back W) :=
  continuous_const.mul ((direct_cont hw).comp continuous_neg)

lemma back_scale (W : ℝ → ℂ) (t : ℝ) :
    back W t = (↑((2*Real.pi)⁻¹):ℂ) * 𝓕 W ((2*Real.pi)⁻¹*t) := by
  rw [back,direct,Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [smul_eq_mul,mul_comm (exp _),wave,show -2*Real.pi*u*((2*Real.pi)⁻¹*t) = -t*u by
    field_simp]

theorem direct_back {W : ℝ → ℂ} (hw : Integrable W) (hc : Continuous W)
    (hb : Integrable (back W)) (u : ℝ) : direct (back W) u = W u := by
  have hp : 0 < 2*Real.pi := by positivity
  have hr : (↑(2*Real.pi):ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hf : Integrable (𝓕 W) := by
    rw [←integrable_comp_mul_left_iff _ (inv_ne_zero hp.ne')]
    refine (hb.const_mul (↑(2*Real.pi):ℂ)).congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [back_scale,ofReal_inv,mul_inv_cancel_left₀ hr]
  have hi := hw.fourierInv_fourier_eq hf (hc.continuousAt (x:=u))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hi
  have hh := Measure.integral_comp_mul_left
    (fun t => back W t * wave u t) (2*Real.pi)
  rw [abs_of_pos (inv_pos.mpr hp),real_smul] at hh
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr (inv_ne_zero hp.ne'))
  rw [direct,←hh,← hi,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [back_scale,inv_mul_cancel_left₀ hp.ne',smul_eq_mul,mul_assoc,
    mul_comm (𝓕 W x),wave,show -2*Real.pi*x* -u = u*(2*Real.pi*x) by ring]

lemma mean_back {W : ℝ → ℂ} (hw : Integrable W) (t : ℝ) :
    Tendsto (cMean W t) atTop (𝓝 (back W t)) := by
  let f := fun u => W u * wave (-u) t
  let g := fun n : ℕ => (Ioc (-(n:ℝ)) (n:ℝ)).indicator (fun u => cWindow n u * f u)
  have hf : Integrable f := by
    simpa only [f,wave,neg_mul,mul_comm t] using direct_int hw (-t)
  have ht : Tendsto (fun n => ∫ u, g n u) atTop (𝓝 (∫ u, f u)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => ‖f u‖) _ hf.norm
    · intro n
      apply Eventually.of_forall
      intro x
      by_cases h : x ∈ Ioc (-(n:ℝ)) (n:ℝ)
      · rw [show g n x = _ from indicator_of_mem h _,norm_mul,cWindow,norm_real,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (window_bound h)
      simp [g,indicator_of_notMem h]
    · apply Eventually.of_forall
      intro x
      have he : Tendsto (fun n : ℕ => |x|/(n:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h := (he.const_sub 1).ofReal.mul_const (f x)
      rw [sub_zero,ofReal_one,one_mul] at h
      apply h.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_gt_atTop |x|)] with n hn
      have hx : x ∈ Ioc (-(n:ℝ)) n := ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
      simp only [g,indicator_of_mem hx,cWindow]
    · intro n
      exact ((show Continuous (cWindow n) by unfold cWindow;fun_prop).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).indicator measurableSet_Ioc
  have he : back W t = (↑((2*Real.pi)⁻¹):ℂ) * ∫ u, f u := by
    simp only [back,direct,f,wave,neg_mul,mul_comm t]
  rw [he]
  apply (ht.const_mul _).congr
  intro n
  simp only [g,f,cMean,integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (neg_le_self (by positivity : 0 ≤ (n:ℝ)))]

end BetaSplit
end
end

-- EndpointModel
section
open MeasureTheory ProbabilityTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def EndpointModel (F : ℝ → ℂ) (l : ℂ) :=
  Continuous F ∧ ∃ a : ℝ → ℂ, Integrable a ∧ (∀ u, F u = direct a u + l) ∧
    ∀ x : ℝ, x ≠ 0 → Tendsto (cMean F x) atTop (𝓝 (a x))

def EndpointExpansion (F : ℝ → ℂ) (d l r : ℝ) :=
  ∃ L R : ℝ → ℂ, EndpointModel L l ∧ EndpointModel R r ∧
    Integrable (fun u => F u - (L u + wave u d * R (-u)))

lemma direct_smul (f : ℝ → ℂ) (c : ℂ) (u : ℝ) :
    direct (fun x => c * f x) u = c * direct f u := by
  simp only [direct,mul_assoc,integral_const_mul]

lemma direct_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (u : ℝ) :
    direct (fun x => f x + g x) u = direct f u + direct g u := by
  simp only [direct,add_mul,integral_add (direct_int hf u) (direct_int hg u)]

lemma direct_flip (f : ℝ → ℂ) (d u : ℝ) :
    direct (fun x => f (d-x)) u = wave u d * direct f (-u) := by
  rw [direct,←integral_sub_left_eq_self _ volume d,direct,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [sub_sub_cancel,wave_reflect]
  ring

lemma EndpointModel.smul {F : ℝ → ℂ} {l : ℂ} (h : EndpointModel F l) (c : ℂ) :
    EndpointModel (fun u => c * F u) (c*l) := by
  obtain ⟨hc,a,ha,he,ht⟩ := h
  refine ⟨continuous_const.mul hc,fun x => c*a x,ha.const_mul c,?_,?_⟩
  · intro u
    dsimp only
    rw [he,direct_smul,mul_add]
  intro x hx
  apply ((ht x hx).const_mul c).congr
  intro m
  rw [mean_const_mul]

lemma EndpointModel.add {F G : ℝ → ℂ} {l r : ℂ}
    (h : EndpointModel F l) (k : EndpointModel G r) :
    EndpointModel (fun u => F u + G u) (l+r) := by
  obtain ⟨hc,a,ha,he,ht⟩ := h
  obtain ⟨hc',b,hb,he',ht'⟩ := k
  refine ⟨hc.add hc',fun x => a x + b x,ha.add hb,?_,?_⟩
  · intro u
    dsimp only
    rw [he,he',direct_add ha hb]
    ring
  intro x hx
  apply ((ht x hx).add (ht' x hx)).congr
  intro m
  rw [mean_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]

lemma atom_model : EndpointModel (fun _ => 1) 1 := by
  refine ⟨continuous_const,fun _ => 0,integrable_zero _ _ _,by simp [direct],?_⟩
  intro x hx
  rcases hx.lt_or_gt with h|h
  · apply (atom_mean_zero (neg_pos.mpr h)).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [mean_one _ hm,mean_one _ hm,mul_neg,fejer,tentVal_neg]
    rfl
  exact atom_mean_zero h

lemma gamma_model {s : ℝ} (hs : 0 < s) : EndpointModel (gammaSymbol s) 0 := by
  refine ⟨gamma_symbol_cont _,fun x => ↑(gammaPDFReal s 1 x),(gamma_real_int hs).ofReal,?_,?_⟩
  · intro u
    rw [←gamma_char hs,charFun_apply_real,add_zero]
    change (∫ x, exp ((u:ℂ)*x*I) ∂volume.withDensity
      (fun x => ENNReal.ofReal (gammaPDFReal s 1 x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal s 1).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hs one_pos _),real_smul,direct,wave,ofReal_mul]
  intro x hx
  rcases hx.lt_or_gt with h|h
  · have hc : ContinuousAt (gammaPDFReal s 1) x := by
      refine (continuousAt_const (y:=(0:ℝ))).congr ?_
      filter_upwards [gt_mem_nhds h] with y hy
      simp only [gammaPDFReal,if_neg (not_le.mpr (show y < 0 from hy))]
    have := isProbabilityMeasure_gammaMeasure hs one_pos
    apply (fejer_approx (gamma_real_int hs) hc).ofReal.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [←funext (gamma_char hs),mean_charFun _ _ hm]
    change _ = (↑(∫ y, (m:ℝ)*fejer (m*(x-y)) ∂volume.withDensity
      (fun y => ENNReal.ofReal (gammaPDFReal s 1 y))):ℂ)
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal s 1).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hs one_pos _),smul_eq_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  exact gamma_mean hs h

lemma side_endpoint {p : ℝ} (hp : 0 ≤ p) (q : ℝ) (n : ℕ) :
    EndpointModel (sideFreq p q n) (atomL p n) := by
  have h : EndpointModel (gammaSymbol (p/width n)) (atomL p n) := by
    rcases hp.eq_or_lt with h|h
    · subst p
      have he : gammaSymbol 0 = fun _ => 1 := by ext x; simp [gammaSymbol]
      simpa [atomL,he] using atom_model
    simpa [atomL,h.ne'] using gamma_model (div_pos h (wp n))
  rw [funext (side_freq_eq p q n)]
  simpa only [mul_zero,add_zero] using h.add ((gamma_model
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg hp (wp n).le))).smul
      (gammaCoeff p q n * (kC n)⁻¹))

theorem short_expansion {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, EndpointExpansion (trialA p q n) 1 (atomL p n) (atomR p q n) := by
  filter_upwards [W_integrable hp hq] with n hi
  have he : (rho p q n:ℂ) * atomL q n = (atomR p q n:ℂ) := by
    by_cases h : q = 0 <;> simp [atomL,atomR,h]
  refine ⟨_,_,side_endpoint hp q n,he ▸ (side_endpoint hq p n).smul (rho p q n:ℂ),?_⟩
  apply (hi.const_mul (kC n)⁻¹).congr
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [scaledW,inv_mul_cancel_left₀ (kC_ne n)]
  change trialA p q n u - modelFreq p q n u = _
  rw [model_freq_eq,mul_left_comm (wave u 1)]

end BetaSplit
end
end

-- Restore
section
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace BetaSplit

def SymFreq (F : ℝ → ℂ) := ∀ u, F (-u) = conj (F u)

lemma retrieve {F : ℝ → ℂ} {d l r : ℝ} (hd : 0 < d)
    (hc : Continuous F) (he : EndpointExpansion F d l r) (hs : VanishesOff F d) :
    ∃ f : ℝ → ℂ, Integrable f ∧ (∀ x ∉ Icc 0 d, f x = 0) ∧
      (∀ x ∈ Ioo 0 d, Tendsto (cMean F x) atTop (𝓝 (f x))) ∧
      (∀ u, direct f u + l + (r:ℂ)*wave u d = F u) := by
  obtain ⟨L,R,⟨hl,a,ha,he,ht⟩,⟨hr,b,hb,hf,hu⟩,hw⟩ := he
  let G := fun u => wave u d * R (-u)
  let W := fun u => F u - (L u + G u)
  let g := fun x => a x + b (d-x)
  have hg : Integrable g := ha.add
    (((volume : Measure ℝ).measurePreserving_sub_left d).integrable_comp_of_integrable hb)
  have hG : Continuous G := (show Continuous (fun u => wave u d) by unfold wave;fun_prop).mul
    (hr.comp continuous_neg)
  have hW : Continuous W := hc.sub (hl.add hG)
  let f := fun t => g t + back W t
  have hm (x : ℝ) (hx : x ≠ 0) (hy : d-x ≠ 0) :
      Tendsto (cMean F x) atTop (𝓝 (f x)) := by
    apply (((ht x hx).add (hu (d-x) hy)).add (mean_back hw x)).congr
    intro n
    have h1 := hl.intervalIntegrable (μ:=volume) (-(n:ℝ)) n
    have h2 := hG.intervalIntegrable (μ:=volume) (-(n:ℝ)) n
    have hh : cMean F x n = cMean (fun u => L u + G u) x n + cMean W x n := by
      rw [←mean_add (F:=fun u => L u + G u) (G:=W) (h1.add h2) hw.intervalIntegrable]
      simp only [W,add_sub_cancel]
    rw [hh,mean_add h1 h2,show cMean G x n = _ from mean_reflect R d x n]
  have h0 : ∀ x ∉ Icc 0 d, f x = 0 := by
    intro x hx
    have hx' : x ≠ 0 := fun h => hx (by rw [h]; exact left_mem_Icc.mpr hd.le)
    have hy : d-x ≠ 0 := sub_ne_zero.mpr fun h => hx (by rw [←h]; exact right_mem_Icc.mpr hd.le)
    exact tendsto_nhds_unique (hm x hx' hy) (hs x hx)
  have hi : Integrable f := by
    have hi' : IntegrableOn f (Icc 0 d) := hg.integrableOn.add
      ((back_cont hw).continuousOn.integrableOn_Icc)
    have he' : (Icc 0 d).indicator f = f := by
      funext x
      by_cases hx : x ∈ Icc 0 d
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx,h0 x hx]
    exact he' ▸ hi'.integrable_indicator measurableSet_Icc
  have hk : Integrable (back W) := by
    apply (hi.sub hg).congr
    exact Eventually.of_forall fun x => by simp [f]
  refine ⟨f,hi,h0,fun x hx => hm x hx.1.ne' (sub_pos.mpr hx.2).ne',?_⟩
  intro u
  have hb' : Integrable (fun t => b (d-t)) :=
    ((volume : Measure ℝ).measurePreserving_sub_left d).integrable_comp_of_integrable hb
  unfold f
  rw [direct_add hg hk,direct_back hw hW hk]
  unfold g
  rw [direct_add ha hb',direct_flip,he,hf]
  ring

lemma real_direct {f : ℝ → ℂ} (hi : Integrable f)
    (hf : SymFreq (direct f)) (u : ℝ) :
    direct (fun x => (↑(f x).re:ℂ)) u = direct f u := by
  have he : direct (fun x => conj (f x)) u = conj (direct f (-u)) := by
    rw [direct,direct,← integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp [wave,map_mul,← exp_conj]
  rw [hf,starRingEnd_self_apply] at he
  have hci : Integrable (fun x => conj (f x)) := by
    apply hi.norm.mono'
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by simp
  have hh := direct_add hi hci u
  rw [he] at hh
  have hd : (fun x => f x + conj (f x)) = fun x => (2:ℂ)*↑(f x).re := by
    funext x
    rw [add_conj,ofReal_mul,ofReal_ofNat]
  rw [hd,direct_smul] at hh
  linear_combination (1/2:ℂ) * hh

theorem restore {F : ℝ → ℂ} {d l r : ℝ} (hd : 0 < d)
    (hc : Continuous F) (he : EndpointExpansion F d l r)
    (hs : VanishesOff F d) (hh : SymFreq F) (u : ℝ) :
    rawFourier d l r ((Ioo (0:ℝ) d).indicator (inverseAt F)) u = F u := by
  obtain ⟨f,hi,h0,h1,h2⟩ := retrieve hd hc he hs
  have hf : SymFreq (direct f) := by
    intro v
    have h := h2 (-v)
    rw [hh v,←h2 v,map_add,map_add,conj_ofReal,map_mul,conj_ofReal,
      show conj (wave v d) = wave (-v) d by simp [wave,← exp_conj]] at h
    exact add_right_cancel (add_right_cancel h)
  have hi' (x : ℝ) (hx : x ∈ Ioo 0 d) : inverseAt F x = (f x).re := by
    apply inverseAt_of_tendsto
    apply ((continuous_re.tendsto _).comp (h1 x hx)).congr
    intro m
    exact (mean_re (hc.intervalIntegrable _ _) x).symm
  rw [rawFourier,←h2 u,←real_direct hi hf,direct]
  congr 2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (0:ℝ) d)
    (f:=fun x => (↑(f x).re:ℂ)*wave u x) (μ:=volume)
    (by intro x hx; simp [h0 x hx]),integral_Icc_eq_integral_Ioc,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp only [indicator_of_mem hx,hi' x hx]

end BetaSplit
end
end

-- Conjugate
section
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace BetaSplit

lemma U_star {s : ℂ} (hs : s.im ≠ 0) (p q : ℝ) :
    U p q (conj s) = conj (U p q s) := by
  rw [U,U,←integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hs' : s ≠ 0 := fun e => hs (by rw [e,zero_im])
  have he : 1-(t:ℂ)/s ∈ slitPlane := by
    right
    rw [sub_im,one_im,div_im,ofReal_re,ofReal_im,zero_mul,zero_div,zero_sub,zero_sub,neg_neg]
    exact div_ne_zero (mul_ne_zero ht'.ne' hs) (normSq_pos.mpr hs').ne'
  have hp := conj_cpow (1-(t:ℂ)/s) (q:ℂ) (slitPlane_arg_ne_pi he)
  simp only [map_sub,map_one,map_div₀,conj_ofReal] at hp
  simp only [kernelU,map_mul,map_div₀,conj_ofReal,←exp_conj,map_neg,hp]

lemma T_star {z : ℂ} (hz : |z.im| ≤ 5/4) (p q : ℝ) (n : ℕ) :
    Tmodel p q n (ell (conj z)) = conj (Tmodel p q n (ell z)) := by
  have hs : 2+exp z ∈ slitPlane := by
    left
    rw [add_re,exp_re]
    have := mul_pos (Real.exp_pos z.re) (strip_cos hz)
    norm_num;linarith
  have hl : ell z ∈ slitPlane :=
    Or.inl ((Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le (ell_re hz))
  have he : ell (conj z) = conj (ell z) := by
    rw [ell,ell,log_conj _ (slitPlane_arg_ne_pi hs) |>.symm,map_add,map_ofNat,exp_conj]
  rw [he,Tmodel,Tmodel,log_conj _ (slitPlane_arg_ne_pi hl),←exp_conj]
  simp [cTerm,dTerm,kC,map_ofNat]

lemma H_star {z : ℂ} (hz : |z.im| ≤ 5/4) (p q : ℝ) (n : ℕ) :
    Hsum p q n (conj z) = conj (Hsum p q n z) := by
  rw [Hsum,Hsum,T_star hz,←map_neg,T_star (by rwa [neg_im,abs_neg] : |(-z).im| ≤ 5/4),exp_conj]
  simp

lemma root_star {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 ≤ |z.im| →
      Lroot p q (size n) (conj z) = conj (Lroot p q (size n) z) := by
  have h := far_uniform ((U_limit hp hq).eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  filter_upwards [h,exterior_roots hp hq] with n hn he
  intro z hz
  have h' : 3/4 ≤ |(conj z).im| := by rwa [conj_im,abs_neg]
  have hs : z ∈ slitPlane := Or.inr (abs_pos.mp (by linarith : 0 < |z.im|))
  have hu := hn z (hz.trans (abs_im_le_norm _))
  have ha : conj (kC n) = kC n := by simp [kC]
  have hi : (kC n*z).im ≠ 0 := by
    simp only [kC,mul_im,natCast_re,natCast_im,zero_mul,add_zero]
    exact mul_ne_zero (wp n).ne' (abs_pos.mp (by linarith))
  rw [(he _ h').2,(he _ hz).2,rootArg,rootArg,←exp_conj,log_conj _ (slitPlane_arg_ne_pi hs),
    show kC n * conj z = conj (kC n*z) by rw [map_mul,ha],U_star hi,
    log_conj _ (slitPlane_arg_ne_pi hu)]
  simp [ha]

lemma roots_star {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 ≤ |z.im| →
      Lroot p q (size n) (conj z) = conj (Lroot p q (size n) z) ∧
      Yroot p q (size n) (conj z) = conj (Yroot p q (size n) z) ∧
      Gsum p q n (conj z) = conj (Gsum p q n z) := by
  filter_upwards [root_star hp hq,root_star hq hp] with n hl hr
  intro z hz
  have hy : Yroot p q (size n) (conj z) = conj (Yroot p q (size n) z) := by
    rw [Yroot,Yroot,←map_neg,hr (-z) (by rwa [neg_im,abs_neg]),exp_conj]
    simp
  exact ⟨hl z hz,hy,by rw [Gsum,Gsum,hl z hz,hy,map_add]⟩

lemma jump_star {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, Band z.im →
      jump p q n (conj z) = conj (jump p q n z) := by
  obtain ⟨C,hC,hf⟩ := jump_data hp hq
  have hh : Tendsto (fun n => C/width n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop width_tendsto
  filter_upwards [hf,roots_star hp hq,hh.eventually (gt_mem_nhds Real.pi_pos)] with n hd hs hn
  intro z hz
  have ha : (Gsum p q n z/Hsum p q n z).arg ≠ Real.pi := by
    have h := hd.bd z hz
    have hl : ‖jump p q n z‖ ≤ C/width n :=
      h.trans (mul_le_of_le_one_right (div_nonneg hC.le (wp n).le)
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))
    simpa only [jump,log_im] using ((im_le_norm (jump p q n z)).trans_lt (hl.trans_lt hn)).ne
  rw [jump,jump,(hs z hz.1).2.2,H_star hz.2,←map_div₀,log_conj _ ha]

end BetaSplit
end
end

-- RealFactors
section
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace BetaSplit

lemma cauchy_star {f : ℂ → ℂ} (h : ∀ z, Band z.im → f (conj z) = conj (f z))
    {d : ℝ} (hd : Band d) (z : ℂ) : cauchy f (-d) (conj z) = conj (cauchy f d z) := by
  rw [cauchy,cauchy,←integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show line (-d) x = conj (line d x) by simp [line],h _ (by simpa using hd),map_div₀,map_sub]

lemma corr_star {f : ℂ → ℂ} (h : ∀ z, Band z.im → f (conj z) = conj (f z))
    {d : ℝ} (hd : Band d) (z : ℂ) :
    (cauchy f (-d) (conj z) - cauchy f d (conj z))/(2*Real.pi*I) =
    conj ((cauchy f (-d) z - cauchy f d z)/(2*Real.pi*I)) := by
  have he := cauchy_star h (d:=-d) (by simpa [Band] using hd) z
  rw [neg_neg] at he
  rw [cauchy_star h hd z,he,map_div₀,map_sub,map_mul,map_mul,map_ofNat,conj_ofReal,conj_I,
    mul_neg,div_neg,←neg_div,neg_sub]

lemma inner_star {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, |z.im| ≤ 1 → insideA p q n (conj z) = conj (insideA p q n z) := by
  filter_upwards [jump_star hp hq] with n hn
  intro z hz
  have h : innerCorr p q n (conj z) = conj (innerCorr p q n z) := by
    simpa only [innerCorr,neg_div] using corr_star hn (d:=5/4) (by norm_num [Band]) z
  rw [insideA,insideA,H_star (by linarith),h,exp_conj,map_mul]

lemma outer_star {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 1 < |z.im| →
      outsideA p q n (conj z) = conj (outsideA p q n z) ∧
      outsideB p q n (conj z) = conj (outsideB p q n z) := by
  filter_upwards [jump_star hp hq,roots_star hp hq] with n hn hr
  intro z hz
  obtain ⟨hl,hy,hg⟩ := hr z (by linarith)
  have h : correction p q n (conj z) = conj (correction p q n z) := by
    simpa only [correction,neg_div] using corr_star hn (d:=3/4) (by norm_num [Band]) z
  constructor
  · rw [outsideA,outsideA,h,hg,exp_conj,map_mul]
  rw [outsideB,outsideB,h,hl,hy]
  simp only [outerB,map_mul,map_neg,map_div₀,map_sum,map_pow,←exp_conj]

lemma raw_star (d : ℝ) (a : ℝ → ℝ) : SymFreq (rawFourier d 0 0 a) := by
  intro u
  simp only [rawFourier,ofReal_zero,zero_mul,add_zero,←integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [wave,←exp_conj]

theorem sym_pair {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, SymFreq (trialA p q n) ∧ SymFreq (trialB p q n) := by
  filter_upwards [inner_star hp hq,outer_star hp hq] with n hi ho
  have he (u : ℝ) : zfreq (-u) = conj (zfreq u) := by simp [zfreq]
  constructor
  · intro u
    rw [trialA,trialA,abs_neg,he]
    split
    · exact (ho _ (by simpa)).1
    exact hi _ (by rw [freq_im,abs_neg];linarith)
  intro u
  rw [trialB,trialB,abs_neg,he]
  split
  · exact (ho _ (by simpa)).2
  rw [hi _ (by rw [freq_im,abs_neg];linarith),raw_star _ _ u,map_div₀]

theorem cont_pair {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, Continuous (trialA p q n) ∧ Continuous (trialB p q n) := by
  filter_upwards [entire_factors hp hq] with n he
  have hz : Continuous zfreq := by unfold zfreq;fun_prop
  constructor
  · simpa only [Function.comp_def,(lift_axis hp hq n _).1] using he.1.continuous.comp hz
  simpa only [Function.comp_def,(lift_axis hp hq n _).2] using he.2.1.continuous.comp hz

theorem short_inversion {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ u, rawFourier 1 (atomL p n) (atomR p q n) (aDens p q n) u =
      trialA p q n u := by
  filter_upwards [short_expansion hp hq,cont_pair hp hq,sym_pair hp hq,support_both hp hq]
    with n he hc hh hs
  exact restore one_pos hc.1 he hs.1 hh.1

end BetaSplit
end
end

-- LongTail
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def longTerm (p q : ℝ) (n j : ℕ) (u : ℝ) :=
  exp (-correction p q n (zfreq u)) / zfreq u *
    ((-Yroot p q (size n) (zfreq u))^j * Lroot p q (size n) (zfreq u)^(size n-1-j))

lemma long_meas_term (p q : ℝ) (n j : ℕ) : Measurable (longTerm p q n j) := by
  have hc := corr_meas p q n
  have hl := Lroot_meas p q (size n)
  have hr := Yroot_meas p q (size n)
  unfold longTerm zfreq
  fun_prop

lemma long_sum (p q : ℝ) (n : ℕ) (u : ℝ) (hu : 1 < u) :
    trialB p q n u = ∑ j ∈ Finset.range (size n), longTerm p q n j u := by
  rw [trialB,if_pos (hu.trans_le (le_abs_self u)),outsideB,outerB,Finset.mul_sum]
  rfl

lemma long_estimates {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 < u →
        ‖exp (-correction p q n (zfreq u))‖ ≤ C ∧
        ‖Yroot p q (size n) (zfreq u)‖ ≤
          (rho p q n * Real.exp 1) * u ^ (-(q/width n)) ∧
        ‖Lroot p q (size n) (zfreq u)‖ ≤ Real.exp 1 * u ^ (-(p/width n)) := by
  obtain ⟨C,_,hh⟩ := jump_data hp hq
  filter_upwards [hh,Lroot_bound hp hq,Lroot_bound hq hp] with n hf hl hr
  refine ⟨Real.exp (4*(C/width n)),Real.exp_pos _,?_⟩
  intro u hu
  have he : ‖zfreq u‖ = u := (zfreq_norm _).trans (abs_of_pos (one_pos.trans hu))
  have hz : 1 < |(zfreq u).im| := by rw [freq_im,abs_neg,abs_of_pos (one_pos.trans hu)];exact hu
  have ha := hl (zfreq u) (by rwa [he])
  have hb := hr (-zfreq u) (by rwa [norm_neg,he])
  rw [he] at ha
  rw [norm_neg,he] at hb
  refine ⟨exp_norm_le (by rw [norm_neg];exact outer_growth hf hz),?_,ha⟩
  have hh := rho_pos p q n
  change ‖(rho p q n:ℂ) * exp (-zfreq u) * Lroot q p (size n) (-zfreq u)‖ ≤ _
  rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hh,wf_exp,norm_wave,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hh.le

def decayIndex (p q : ℝ) (n j : ℕ) :=
  (-(q/width n))*j + (-(p/width n))*(↑(size n-1-j):ℝ)

lemma long_decay {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ j : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 < u →
      ‖longTerm p q n j u‖ ≤ C * u^(decayIndex p q n j - 1) := by
  filter_upwards [long_estimates hp hq] with n hn
  obtain ⟨C,hC,hh⟩ := hn
  intro j
  refine ⟨C*((rho p q n*Real.exp 1)^j*(Real.exp 1)^(size n-1-j)),?_⟩
  intro u hu
  have hu' := one_pos.trans hu
  obtain ⟨hD,hR,hL⟩ := hh u hu
  rw [longTerm,norm_mul,norm_div,zfreq_norm,abs_of_pos hu',norm_mul,norm_pow,norm_neg,
    norm_pow,Real.rpow_sub_one hu'.ne',decayIndex,Real.rpow_add hu',
    Real.rpow_mul_natCast hu'.le,Real.rpow_mul_natCast hu'.le]
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_right hD hu'.le)
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hR j)
      (pow_le_pow_left₀ (norm_nonneg _) hL (size n-1-j))
      (by positivity) (by have := rho_pos p q n;positivity)) (by positivity) (by positivity))
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem long_term_int {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    ∀ᶠ n in atTop, ∀ j : ℕ, 0 < p ∨ 0 < j →
      IntegrableOn (longTerm p q n j) (Ioi 1) := by
  filter_upwards [long_decay hp hq.le] with n hn
  intro j hj
  have hk := wp n
  have ha : decayIndex p q n j - 1 < -1 := by
    have he : 0 < q/width n * j + p/width n * (↑(size n-1-j):ℝ) := by
      by_cases h : j = 0
      · subst j
        have hpos : 0 < p := hj.resolve_right (lt_irrefl 0)
        have hs : 0 < (↑(size n-1-0):ℝ) := by exact_mod_cast (by unfold size;omega : 0 < size n-1-0)
        positivity
      have hpos := Nat.pos_of_ne_zero h
      positivity
    unfold decayIndex
    linarith
  obtain ⟨C,hb⟩ := hn j
  exact ((integrableOn_Ioi_rpow_of_lt ha one_pos).const_mul C).mono'
    (long_meas_term p q n j).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => hb u hu)

end BetaSplit
end
end

-- LongAtomTail
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def zeroExp (q : ℝ) (n : ℕ) (u : ℝ) :=
  log (U 0 q (kC n*zfreq u)) - ampArg 0 q n u * (kC n)⁻¹

lemma zero_exp_bound {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ u : ℝ, 1 < |u| →
      ‖zeroExp q n u‖ ≤ C/|u| ∧ ‖zeroExp q n u‖ ≤ 1 := by
  obtain ⟨B,hB,hb⟩ := logU_tail (le_refl 0) hq
  obtain ⟨A,hA,ha⟩ := arg_first (le_refl 0) hq
  have hl := ((U_limit (le_refl 0) hq).clog one_mem_slitPlane).norm
  rw [log_one,norm_zero] at hl
  have hw : Tendsto (fun n => A/width n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop width_tendsto
  refine ⟨B+‖cTerm 0 q‖+A,by positivity,?_⟩
  filter_upwards [hb,ha,large_K (hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))),
    hw.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n h1 h2 h3 h4
  intro u hu
  have hu' := one_pos.trans hu
  have hn := wp n
  have hk := width_gt n
  have he : ‖ampArg 0 q n u*(kC n)⁻¹‖ ≤ A/|u|/width n := by
    rw [norm_mul,norm_inv,k_norm,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (h2 u hu) hn.le
  constructor
  · rw [zeroExp,add_div,add_div]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (he.trans (div_le_self (by positivity) hk.le))
    apply (norm_le_norm_sub_add _ (cTerm 0 q/(kC n*zfreq u))).trans
    apply add_le_add
    · exact (h1 u hu).trans (div_le_div_of_nonneg_left hB hu'
        (le_mul_of_one_le_right hu'.le (Real.one_le_sqrt.mpr hu.le)))
    rw [norm_div,norm_mul,k_norm,zfreq_norm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hu' (le_mul_of_one_le_left hu'.le hk.le)
  apply (norm_sub_le _ _).trans
  have hg := he.trans ((div_le_div_of_nonneg_right (div_le_self hA.le hu.le) hn.le).trans h4)
  linarith [h3 u hu]

lemma long_zero_formula {q u : ℝ} {n : ℕ} (hu : 1 < |u|)
    (hne : U 0 q (kC n*zfreq u) ≠ 0) :
    longTerm 0 q n 0 u = exp (zeroExp q n u) * (zfreq u)⁻¹ := by
  have hs : 1 ≤ size n := by unfold size;omega
  rw [longTerm,pow_zero,one_mul,tsub_zero,root_exp 0 q n _ (zfreq_ne hu) hne,← exp_nat_mul,
    Nat.cast_sub hs,Nat.cast_one,div_eq_mul_inv,mul_right_comm,←exp_add]
  congr 2
  change -correction 0 q n (zfreq u) + (kC n - 1)*rootArg 0 q n (zfreq u) = _
  unfold zeroExp ampArg rootArg
  rw [ofReal_zero,neg_zero,zero_mul,zero_add,zero_mul,zero_add]
  have hk := kC_ne n
  field_simp
  ring

lemma gamma_one (u : ℝ) : gammaSymbol 1 u = (1+zfreq u)⁻¹ := by
  rw [gammaSymbol,ofReal_one,neg_one_mul,exp_neg,exp_log (shift_ne u)]

lemma long_atom_bound {q : ℝ} (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∃ C : ℝ, ∀ u : ℝ, 1 < u →
      ‖longTerm 0 q n 0 u - gammaSymbol 1 u‖ ≤ C * u^((-2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := zero_exp_bound hq
  have h' := (U_limit (le_refl 0) hq).eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))
  filter_upwards [h,large_K h'] with n hn he
  refine ⟨2*C+1,?_⟩
  intro u hu
  have hp := one_pos.trans hu
  have hu' := hu.trans_le (le_abs_self _)
  obtain ⟨hg,hg'⟩ := hn u hu'
  rw [long_zero_formula hu' (he u hu'),gamma_one]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((zfreq u)⁻¹) _).trans
  rw [← sub_one_mul,norm_mul,norm_inv,zfreq_norm]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right
    ((norm_exp_sub_one_le hg').trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
    (by positivity)) (inv_shift_est hu'))
  rw [abs_of_pos hp,Real.rpow_neg hp.le,Real.rpow_two]
  exact le_of_eq (by ring)

lemma long_zero_integrable {q : ℝ} (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, IntegrableOn (fun u => longTerm 0 q n 0 u - gammaSymbol 1 u) (Ioi 1) := by
  filter_upwards [long_atom_bound hq] with n hn
  obtain ⟨C,hb⟩ := hn
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) one_pos
  apply (h.const_mul C).mono' ((long_meas_term _ _ _ _).sub
    (gamma_symbol_cont 1).measurable).aestronglyMeasurable
  exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu => hb u hu

end BetaSplit
end
end

-- LongExpansion
section
open Complex Set MeasureTheory Filter Topology
open scoped Pointwise ComplexConjugate
noncomputable section
namespace BetaSplit

def leadingB (p : ℝ) (u : ℝ) := if p = 0 then gammaSymbol 1 u else 0

lemma leading_model (p : ℝ) : EndpointModel (leadingB p) 0 := by
  by_cases h : p = 0
  · rw [show leadingB p = gammaSymbol 1 by funext u;simp [leadingB,h]]
    exact gamma_model one_pos
  have he : leadingB p = fun _ => 0 := by funext u;simp [leadingB,h]
  rw [he]
  simpa only [zero_mul] using (gamma_model one_pos).smul 0

lemma leading_sym (p : ℝ) : SymFreq (leadingB p) := by
  intro u
  by_cases h : p = 0 <;> simp [leadingB,h,gamma_one,zfreq]

lemma leading_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    ∀ᶠ n in atTop, IntegrableOn (fun u => longTerm p q n 0 u - leadingB p u) (Ioi 1) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simpa [leadingB] using long_zero_integrable hq.le
  filter_upwards [long_term_int hp hq] with n hn
  simpa [leadingB,h.ne'] using hn 0 (Or.inl h)

theorem long_positive_freq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    ∀ᶠ n in atTop, IntegrableOn (fun u => trialB p q n u - leadingB p u) (Ioi 1) := by
  filter_upwards [long_term_int hp hq,leading_term hp hq] with n hn hz
  let s := Finset.range (size n)
  have h0 : 0 ∈ s := Finset.mem_range.mpr (by unfold size;omega)
  have hi : IntegrableOn (fun u => ∑ j ∈ s.erase 0, longTerm p q n j u) (Ioi 1) :=
    integrable_finsetSum _ (fun j hj => hn j (Or.inr (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)))
  apply (hi.add hz).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change (∑ j ∈ s.erase 0, longTerm p q n j u) + (longTerm p q n 0 u - leadingB p u) = _
  rw [long_sum p q n u hu,←s.sum_erase_add (fun j => longTerm p q n j u) h0,add_sub_assoc]

lemma integrable_sym {F : ℝ → ℂ} (hc : Continuous F) (hh : SymFreq F)
    (hi : IntegrableOn F (Ioi 1)) : Integrable F := by
  have ht : IntegrableOn F (-(Ioi (1:ℝ))) := by
    apply hi.comp_neg.norm.mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun u => by simp [hh u]
  have ho : IntegrableOn F (Icc (-1) 1 ∪ Ioi 1 ∪ -(Ioi (1:ℝ))) :=
    (hc.integrableOn_Icc.union hi).union ht
  rw [←integrableOn_univ]
  apply ho.mono_set
  intro u _
  rcases lt_or_ge u (-1) with h|h
  · right
    exact Set.mem_neg.mpr (show 1 < -u by linarith)
  left
  rcases le_or_gt u 1 with h'|h'
  · exact Or.inl ⟨h,h'⟩
  exact Or.inr h'

theorem long_remainder {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    ∀ᶠ n in atTop, Integrable (fun u => trialB p q n u - leadingB p u) := by
  filter_upwards [long_positive_freq hp hq,cont_pair hp hq.le,sym_pair hp hq.le] with n hi hc hh
  exact integrable_sym (hc.2.sub (leading_model p).1)
    (fun u => by simp only [hh.2 u,leading_sym p u,map_sub]) hi

lemma long_expand_right {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    ∀ᶠ n in atTop, EndpointExpansion (trialB p q n) (width n-1) 0 0 := by
  filter_upwards [long_remainder hp hq] with n hn
  have he : EndpointModel (fun _ => 0) 0 := by
    simpa only [zero_mul] using (leading_model p).smul 0
  refine ⟨leadingB p,fun _ => 0,by simpa using leading_model p,by simpa using he,?_⟩
  simp only [mul_zero,add_zero]
  exact hn

lemma long_expand_left {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, EndpointExpansion (trialB p q n) (width n-1) 0 0 := by
  filter_upwards [long_remainder hq hp] with n hn
  let c := (refMass q p n:ℂ)
  have he : EndpointModel (fun _ => 0) 0 := by
    simpa only [zero_mul] using (leading_model p).smul 0
  refine ⟨fun _ => 0,fun u => c * leadingB q u,by simpa using he,
    by simpa only [mul_zero,ofReal_zero] using (leading_model q).smul c,?_⟩
  have hi := hn.comp_neg
  have hw : Continuous (fun u => wave u (width n-1)) := by unfold wave;fun_prop
  have hm := (hi.const_mul c).aestronglyMeasurable
  have ht : Integrable (fun u => wave u (width n-1) * (c*(trialB q p n (-u)-leadingB q (-u)))) := by
    apply (hi.const_mul c).norm.mono' (hw.aestronglyMeasurable.mul hm)
    exact Eventually.of_forall fun u => by simp [norm_wave]
  apply ht.congr
  apply Eventually.of_forall
  intro u
  dsimp only [c]
  rw [trialB_wave hq hp.le]
  ring

theorem long_expansion {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p+q) :
    ∀ᶠ n in atTop, EndpointExpansion (trialB p q n) (width n-1) 0 0 := by
  rcases hq.eq_or_lt with h|h
  · exact long_expand_left (by linarith) hq
  exact long_expand_right hp h

end BetaSplit
end
end

-- Inverted
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace BetaSplit

theorem long_inversion {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p+q) :
    ∀ᶠ n in atTop, ∀ u, rawFourier (width n-1) 0 0 (bDens p q n) u = trialB p q n u := by
  filter_upwards [long_expansion hp hq hs,cont_pair hp hq,sym_pair hp hq,support_both hp hq]
    with n he hc hh hz
  exact restore (sub_pos.mpr (width_gt n)) hc.2 he hz.2 hh.2

theorem inversion_verified {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p+q) :
    ExteriorInversion p q := by
  filter_upwards [short_inversion hp hq,long_inversion hp hq hs] with n ha hb
  exact fun u _ => ⟨ha u,hb u⟩

theorem short_positive_verified {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p+q) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) 1, 0 < aDens p q n t := by
  obtain ⟨he,s,ho,hm⟩ := short_verified hp hq (correction_verified hp hq)
    (exterior_samples (inversion_verified hp hq hs)) (remainder_verified hp hq)
  filter_upwards [short_of_estimates p q hp hq hs (fun n x => width n*aDens p q n x) s ho he hm]
    with n hn
  exact fun t ht => pos_of_mul_pos_right (hn t ht) (wp n).le

theorem zero_side_verified {q : ℝ} (hq : 0 < q) : LeftAE 0 q :=
  atomic_recovery hq (inversion_verified le_rfl hq.le (by linarith)) (remainder_verified le_rfl hq.le)

end BetaSplit
end
end

-- TiltRect
section
open Complex Set Filter Topology MeasureTheory
noncomputable section
namespace BetaSplit

def moved (F : ℂ → ℂ) (h u : ℝ) := F ((h:ℂ)+zfreq u)
def tilted (F : ℂ → ℂ) (t h : ℝ) (z : ℂ) := damp F t ((h:ℂ)+z)
def shortWall (F : ℂ → ℂ) (t h d : ℝ) (n : ℕ) :=
  ∫ x in (0:ℝ)..h, ((x:ℂ)/(n:ℂ))*damp F t (line d x)

lemma short_wall_limit {F : ℂ → ℂ} (hg : RightGrowth F) (t : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (d : ℕ → ℝ) :
    Tendsto (fun n => shortWall F t h (d n) n) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hg
  have he : Tendsto (fun n : ℕ => h/(n:ℝ)*(C*(1+h)*Real.exp (h*|t|)) * |h-0|) atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x:=h)).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const (C*(1+h)*Real.exp (h*|t|))
    simpa using hh.mul_const |h-0|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _)
  apply Eventually.of_forall
  intro n
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hh] at hx
  rw [norm_mul,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hx.1,Complex.norm_natCast]
  apply mul_le_mul (div_le_div_of_nonneg_right hx.2 (by positivity))
    ((damp_bound hb _ _ hx.1.le).trans _) (norm_nonneg _) (by positivity)
  have hxx := hx.2
  have ht := le_abs_self t
  exact mul_le_mul (by gcongr) (Real.exp_monotone (mul_le_mul_of_nonneg_left ht hx.1.le |>.trans
    (mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)))) (Real.exp_pos _).le (by positivity)

def movedErr (F : ℂ → ℂ) (t h s : ℝ) (n : ℕ) :=
  (s:ℂ)*(shortWall F t h 0 n - shortWall F t h (s*n) n) +
    (∫ y in (0:ℝ)..s*n, windowLine F t s n (line y h))

lemma move_identity {F : ℂ → ℂ} (hd : Differentiable ℂ F) (t h : ℝ)
    {s : ℝ} (hs : |s| = 1) {n : ℕ} (hn : 0 < n) :
    halfCut F t s n = movedErr F t h s n - I * ∫ x in (0:ℝ)..h, damp F t (line 0 x) := by
  have hi := integral_boundary_rect_eq_zero_of_differentiableOn (windowLine F t s n)
    (line 0 0) (line (s*n) h) (window_diff hd t s n).differentiableOn
  simp only [im_line,line_re,smul_eq_mul] at hi
  have h0 : (∫ x in (0:ℝ)..h, windowLine F t s n (line 0 x)) =
      (∫ x in (0:ℝ)..h, damp F t (line 0 x)) + (s:ℂ)*I*shortWall F t h 0 n := by
    have hc : Continuous (fun x : ℝ => damp F t (line 0 x)) := by
      have hc := hd.continuous
      unfold damp line;fun_prop
    have hc' : Continuous (fun x : ℝ => (s:ℂ)*I*((x:ℂ)/n*damp F t (line 0 x))) :=
      continuous_const.mul ((continuous_ofReal.div_const _).mul hc)
    rw [shortWall,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [windowLine,line,ofReal_zero,zero_mul,add_zero]
    ring
  have h1 : (∫ x in (0:ℝ)..h, windowLine F t s n (line (s*n) x)) =
      (s:ℂ)*I*shortWall F t h (s*n) n := by
    rw [shortWall,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [windowLine]
    have he : 1+(s:ℂ)*I*line (s*n) x/n = (s:ℂ)*I*((x:ℂ)/n) := by
      have h' : (s:ℂ)^2 = 1 := by exact_mod_cast (by rw [←sq_abs,hs,one_pow] : s^2 = 1)
      have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [line,ofReal_mul,ofReal_natCast]
      field_simp
      linear_combination (n:ℂ) * (s:ℂ)^2 * Complex.I_sq - (n:ℂ) * h'
    rw [he,mul_assoc]
  change ((∫ x in (0:ℝ)..h, windowLine F t s n (line 0 x)) -
      (∫ x in (0:ℝ)..h, windowLine F t s n (line (s*n) x))) +
      I * (∫ y in (0:ℝ)..s*n, windowLine F t s n (line y h)) -
      I * halfCut F t s n = 0 at hi
  rw [h0,h1] at hi
  have hh : (∫ x in (0:ℝ)..h, damp F t (line 0 x)) + I*movedErr F t h s n -
      I*halfCut F t s n = 0 := by
    unfold movedErr
    linear_combination hi
  linear_combination I * hh + (halfCut F t s n - movedErr F t h s n)*Complex.I_sq

end BetaSplit
end
end

-- TiltMean
section
open Complex Set Filter Topology MeasureTheory
noncomputable section
namespace BetaSplit

def RightDecay (F : ℂ → ℂ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 < |z.im| → 0 ≤ z.re → ‖F z‖ ≤ C/‖z‖

lemma right_decay_sequence {F : ℂ → ℂ} (hb : RightDecay F) (t : ℝ)
    {h : ℝ} (hh : 0 ≤ h) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => damp F t (line (n*y) h)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hd⟩ := hb
  have hl : Tendsto (fun n : ℕ => |(n:ℝ)*y|) atTop atTop := by
    simp only [abs_mul,Nat.abs_cast]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hy)
  have hr := ((tendsto_const_nhds (x:=C)).div_atTop hl).mul_const (Real.exp (h*t))
  rw [zero_mul] at hr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hl.eventually (eventually_gt_atTop 1)] with n hn
  rw [damp,norm_mul,norm_exp,mul_re,ofReal_im,mul_zero,sub_zero,ofReal_re,line_re]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have he := hd (line (n*y) h) (by rwa [im_line]) (by simpa)
  exact he.trans (div_le_div_of_nonneg_left hc.le (one_pos.trans hn)
    (by simpa using abs_im_le_norm (line (n*y) h)))

lemma mean_vanish {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hg : RightGrowth F)
    (hb : RightDecay F) (t s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ => ((n:ℂ)⁻¹)*(∫ y in (0:ℝ)..s*n, damp F t (line y h))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hg⟩ := hg
  let f := fun y : ℝ => damp F t (line y h)
  have hc : Continuous f := by
    have h' := hd.continuous
    unfold f damp line;fun_prop
  have aux (a b : ℝ) :
      Tendsto (fun n : ℕ => ∫ y in Ioc a b, f (n*y)) atTop (𝓝 0) := by
    have he := tendsto_integral_of_dominated_convergence
      (μ:=volume.restrict (Ioc a b)) (F:=fun n : ℕ => fun y => f (n*y)) (f:=fun _ => (0:ℂ))
      (fun _ => C*(1+h)*Real.exp (h*t)) (fun n => by fun_prop)
      (integrable_const _) (fun n => Eventually.of_forall fun y => damp_bound hg t _ hh)
      ((ae_restrict_of_ae (volume.ae_ne (0:ℝ))).mono fun y hy => right_decay_sequence hb t hh hy)
    simpa only [integral_zero] using he
  have he := (aux 0 s).sub (aux s 0)
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (∫ y in (0:ℝ)..s, f (n*y)) = _
  rw [intervalIntegral.integral_comp_mul_left f (by positivity : (n:ℝ) ≠ 0),
    mul_zero,mul_comm (n:ℝ) s,real_smul,ofReal_inv,ofReal_natCast]

lemma moved_diff {F : ℂ → ℂ} (hd : Differentiable ℂ F) (h : ℝ) :
    Differentiable ℂ (fun z => F ((h:ℂ)+z)) :=
  hd.comp ((differentiable_const _).add differentiable_id)

lemma wall_adjust {F : ℂ → ℂ} (hd : Differentiable ℂ F) (t h s : ℝ) (n : ℕ) :
    (∫ y in (0:ℝ)..s*n, windowLine F t s n (line y h)) =
      (Real.exp (h*t):ℂ) * halfCut (fun z => F ((h:ℂ)+z)) t s n +
      (s:ℂ)*I*h*((n:ℂ)⁻¹ * ∫ y in (0:ℝ)..s*n, damp F t (line y h)) := by
  rw [halfCut,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul ((n:ℂ)⁻¹),
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro y _
    dsimp only [windowLine,damp]
    have he : line y h = (h:ℂ)+line y 0 := by simp [line]
    rw [he,add_mul (h:ℂ),exp_add,ofReal_exp,ofReal_mul]
    ring
  all_goals
    have h' := hd.continuous
    apply Continuous.intervalIntegrable
    simp only [windowLine,damp,line]
    fun_prop

lemma move_err_limit {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hg : RightGrowth F)
    (hb : RightDecay F) (t s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n => movedErr F t h s n -
      (Real.exp (h*t):ℂ)*halfCut (fun z => F ((h:ℂ)+z)) t s n) atTop (𝓝 0) := by
  have he := (((short_wall_limit hg t hh (fun _ => 0)).sub
    (short_wall_limit hg t hh (fun n => s*n))).const_mul (s:ℂ)).add
      ((mean_vanish hd hg hb t s hh).const_mul ((s:ℂ)*I*h))
  rw [sub_zero,mul_zero,mul_zero,add_zero] at he
  apply he.congr
  intro n
  dsimp only [movedErr]
  rw [wall_adjust hd]
  ring

theorem move_mean {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hg : RightGrowth F)
    (hb : RightDecay F) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n => cMean (fun u => F (zfreq u)) t n - (Real.exp (h*t):ℂ)*cMean (moved F h) t n)
      atTop (𝓝 0) := by
  have he := ((move_err_limit hd hg hb t 1 hh).sub
    (move_err_limit hd hg hb t (-1) hh)).const_mul (↑((2*Real.pi)⁻¹):ℂ)
  rw [sub_zero,mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold moved
  rw [half_mean hd,half_mean (moved_diff hd h),
    move_identity hd t h (by simp) hn,move_identity hd t h (by simp) hn]
  ring

end BetaSplit
end
end

-- ShiftSymbols
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def highTerm (p q : ℝ) (n j : ℕ) (z : ℂ) :=
  exp (-correction p q n z) / z *
    (Lroot q p (size n) (-z)^j * Lroot p q (size n) z^(size n-1-j))

lemma liftB_out {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 < |z.im| → liftB p q n z = outsideB p q n z := by
  filter_upwards [match_B hp hq] with n hn
  intro z hz
  rw [liftB]
  split
  · rfl
  exact hn z hz (by linarith)

lemma outside_series (p q : ℝ) (n : ℕ) (z : ℂ) :
    outsideB p q n z = ∑ j ∈ Finset.range (size n),
      ((-rho p q n:ℝ):ℂ)^j * exp (-(j:ℂ)*z) * highTerm p q n j z := by
  rw [outsideB,outerB,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hh : -Yroot p q (size n) z =
      (↑(-rho p q n):ℂ)*exp (-z)*Lroot q p (size n) (-z) := by
    rw [Yroot,ofReal_neg,neg_mul,neg_mul]
    rfl
  rw [hh,mul_pow,mul_pow,neg_mul,←mul_neg,exp_nat_mul,highTerm]
  ring

lemma power_root_limit_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 1 ≤ |z.im| → ∀ j ≤ size n,
      ‖Lroot p q (size n) z ^ j‖ ≤ Real.exp 1 * ‖z‖^((-(p/width n))*(j:ℝ)) := by
  have hh := ((U_limit hp hq).clog one_mem_slitPlane).norm
  rw [log_one,norm_zero] at hh
  filter_upwards [exterior_roots hp hq,far_uniform (hh.eventually (ge_mem_nhds zero_lt_one))]
    with n he hb
  intro z hz j hj
  have h := (by norm_num : (3/4:ℝ) ≤ 1).trans hz
  have hn := one_pos.trans_le (hz.trans (abs_im_le_norm z))
  have hu := (re_le_norm _).trans (hb z (h.trans (abs_im_le_norm z)))
  rw [log_re] at hu
  have hk : (kC n)⁻¹ = (↑((width n)⁻¹):ℂ) := by simp [kC,width]
  have hc : (j:ℝ) ≤ width n := Nat.cast_le.mpr hj
  have hw := wp n
  have hd : j * (Real.log ‖U p q (kC n*z)‖ * (width n)⁻¹) ≤ 1 := by
    rw [←mul_assoc,←div_eq_mul_inv,div_le_one hw]
    exact (mul_le_of_le_one_right (by positivity) hu).trans hc
  rw [(he z h).2,←exp_nat_mul,norm_exp,Real.rpow_def_of_pos hn,←Real.exp_add,Real.exp_le_exp,
    rootArg,hk]
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero,natCast_re,natCast_im,
    add_re,neg_re,neg_im,neg_zero,log_re]
  rw [div_eq_mul_inv]
  linarith only [hd]

lemma high_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ j < size n, ∀ z : ℂ, 1 ≤ |z.im| →
      ‖highTerm p q n j z‖ ≤ Real.exp 3 * ‖z‖^(decayIndex p q n j - 1) := by
  obtain ⟨C,hC,hh⟩ := jump_data hp hq
  have he : Tendsto (fun n => 4*(C/width n)) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun n => C/width n) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop width_tendsto).const_mul 4
  filter_upwards [hh,he.eventually (ge_mem_nhds zero_lt_one),
    power_root_limit_bound hp hq,power_root_limit_bound hq hp] with n hd he hl hr
  intro j hj z hz
  have hc : ‖correction p q n z‖ ≤ 4*(C/width n) := by
    rw [correction,neg_div]
    apply corr_growth hd (by norm_num [Band]) <;> rw [le_abs] <;> rcases le_abs.mp hz with h|h
    all_goals first | left;linarith | right;linarith
  have hD := exp_norm_le (z:=-correction p q n z) (K:=1) (by rw [norm_neg];exact hc.trans he)
  have hR := hr (-z) (by rwa [neg_im,abs_neg]) j hj.le
  rw [norm_neg] at hR
  have hL := hl z hz (size n-1-j) (by omega)
  have hn := one_pos.trans_le (hz.trans (abs_im_le_norm z))
  rw [highTerm,norm_mul,norm_div,norm_mul]
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_right hD hn.le)
    (mul_le_mul hR hL (norm_nonneg _) (by positivity)) (by positivity) (by positivity))
  rw [decayIndex,Real.rpow_sub_one hn.ne',Real.rpow_add hn,show (3:ℝ)=1+(1+1) by norm_num,
    Real.exp_add,Real.exp_add]
  exact le_of_eq (by ring)

lemma high_diff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ j, ∀ z : ℂ, 1 ≤ |z.im| → DifferentiableAt ℂ (highTerm p q n j) z := by
  obtain ⟨_,_,hh⟩ := jump_data hp hq
  filter_upwards [hh,exterior_roots hp hq,exterior_roots hq hp] with n hd hl hr
  intro j z hz
  have h := lt_of_lt_of_le (by norm_num : (3/4:ℝ) < 1) hz
  have hz' : z ≠ 0 := fun he => by norm_num [he] at hz
  exact ((correction_diff hd h).neg.cexp.div differentiableAt_id hz').mul
    ((((hr (-z) (by rw [neg_im,abs_neg];exact h.le)).1.comp z differentiableAt_id.neg).pow j).mul
      ((hl z h.le).1.pow _))

end BetaSplit
end
end

-- BoxBound
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma weighted_box_bound {G : ℂ → ℂ} {C : ℝ} {m : ℕ} {x y : ℝ}
    (hm : 1 ≤ (m:ℝ)) (hx : |x| ≤ (m:ℝ)) (hy : y ∈ Icc 1 (m:ℝ))
    (hg : ∀ z : ℂ, 1 ≤ z.im → ‖G z‖ ≤ C) (s : ℝ) :
    ‖windowLine G s 1 m (line y x)‖ ≤ 3*C*Real.exp (x*s) := by
  have hb : ‖line y x‖ ≤ 2*(m:ℝ) := by
    have h := norm_le_abs_re_add_abs_im (line y x)
    rw [line_re,im_line,abs_of_pos (one_pos.trans_le hy.1)] at h
    linarith [hy.2]
  rw [windowLine,damp,norm_mul,norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,
    sub_zero,line_re,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul _ (hg _ (by rw [im_line];exact hy.1)) (norm_nonneg _) (by norm_num)
  apply (norm_add_le _ _).trans
  rw [ofReal_one,one_mul,norm_one,norm_div,norm_mul,norm_I,one_mul,Complex.norm_natCast]
  linarith [(div_le_iff₀ (one_pos.trans_le hm)).mpr hb]

lemma horizontal_box {G : ℂ → ℂ} {C s r y : ℝ} {m : ℕ}
    (hm : 1 ≤ (m:ℝ)) (hr : |r| = (m:ℝ)) (hy : y ∈ Icc 1 (m:ℝ))
    (hc : 0 < C) (hg : ∀ z : ℂ, 1 ≤ z.im → ‖G z‖ ≤ C)
    (hs : s ≠ 0) (he : r*s ≤ 0) :
    ‖∫ x in (0:ℝ)..r, windowLine G s 1 m (line y x)‖ ≤ 3*C/|s| := by
  have h : (∫ x in (0:ℝ)..r, 3*C*Real.exp (x*s)) =
      3*C * ((Real.exp (r*s)-1)/s) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_right
      Real.exp hs,zero_mul,integral_exp,Real.exp_zero,smul_eq_mul,div_eq_inv_mul]
  apply le_trans (intervalIntegral.norm_integral_le_abs_of_norm_le
    (g:=fun x => 3*C*Real.exp (x*s)) _ (Continuous.intervalIntegrable (by fun_prop) _ _))
  · rw [h,abs_mul,abs_of_pos (by positivity : 0 < 3*C),abs_div,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (abs_nonneg s)
    apply mul_le_of_le_one_right (by positivity)
    exact abs_le.mpr (by constructor <;> linarith [Real.exp_pos (r*s),Real.exp_le_one_iff.mpr he])
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  apply weighted_box_bound hm _ hy hg
  rw [←hr,abs_le]
  rw [mem_uIoc] at hx
  rcases hx with h|h <;> constructor <;> linarith [h.1,h.2,le_abs_self r,neg_le_abs r]

lemma box_integral {G : ℂ → ℂ} {C s : ℝ} {m : ℕ}
    (hm : 1 ≤ (m:ℝ)) (hc : 0 < C)
    (hd : ∀ z : ℂ, 1 ≤ z.im → DifferentiableAt ℂ G z)
    (hg : ∀ z : ℂ, 1 ≤ z.im → ‖G z‖ ≤ C) (hs : s ≠ 0) :
    ‖∫ y in (1:ℝ)..m, windowLine G s 1 m (line y 0)‖ ≤ 9*C/|s| := by
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, |r| = (m:ℝ) ∧ r*s = -((m:ℝ)*|s|) := by
    rcases hs.lt_or_gt with h|h
    · exact ⟨m,by simp,by rw [abs_of_neg h,mul_neg,neg_neg]⟩
    exact ⟨-(m:ℝ),by simp,by rw [abs_of_pos h,neg_mul]⟩
  have h0 : r*s ≤ 0 := by rw [he];exact neg_nonpos.mpr (by positivity)
  let g := windowLine G s 1 m
  have hdiff : DifferentiableOn ℂ g {z : ℂ | z.im ∈ Icc 1 (m:ℝ)} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have := hd z hz.1
    unfold g windowLine damp; fun_prop
  have ha := horizontal_box hm hr (y:=1) ⟨le_rfl,hm⟩ hc hg hs h0
  have hb := horizontal_box hm hr (y:=m) ⟨hm,le_rfl⟩ hc hg hs h0
  have hv : ‖I * ∫ y in (1:ℝ)..m, g (line y r)‖ ≤ 3*C/|s| := by
    rw [norm_mul,norm_I,one_mul]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=3*C*Real.exp (r*s)) (fun y hy => weighted_box_bound hm hr.le
        (Ioc_subset_Icc_self (by rwa [uIoc_of_le hm] at hy)) hg s)).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hm),he,Real.exp_neg]
    have hs' := abs_pos.mpr hs
    have hf : (m:ℝ)*|s| ≤ Real.exp ((m:ℝ)*|s|) := by linarith [Real.add_one_le_exp ((m:ℝ)*|s|)]
    rw [le_div_iff₀ hs',show 3*C*(Real.exp ((m:ℝ)*|s|))⁻¹*(m-1)*|s| =
      3*C*(((m:ℝ)-1)*|s|/Real.exp ((m:ℝ)*|s|)) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have h := sub_eq_zero.mp (rect_identity g hm hdiff 0 r)
  have e : ‖I * ∫ y in (1:ℝ)..m, g (line y 0)‖ = ‖∫ y in (1:ℝ)..m, g (line y 0)‖ := by
    rw [norm_mul,norm_I,one_mul]
  change ‖∫ y in (1:ℝ)..m, g (line y 0)‖ ≤ _
  rw [←e,←h]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ha hb)) hv).trans (by exact le_of_eq (by ring)))

end BetaSplit
end
end

-- HighProfile
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def profile (G : ℂ → ℂ) (h s : ℝ) (m : ℕ) :=
  ∫ y in (1:ℝ)..m, windowLine (fun z => G ((h:ℂ)+z)) s 1 m (line y 0)

lemma abs_profile {G : ℂ → ℂ} {C a : ℝ} (ha : a < 0) (hc : 0 < C)
    (hg : ∀ z : ℂ, 1 ≤ z.im → ‖G z‖ ≤ C*‖z‖^(a-1)) (s h : ℝ) {m : ℕ} (hm : 1 ≤ (m:ℝ)) :
    ‖profile G h s m‖ ≤ C/(-a) := by
  have ha' : a-1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt ha' one_pos).const_mul C
  have hv : IntervalIntegrable (fun y => C*y^(a-1)) volume 1 m := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm]
    exact IntegrableOn.mono_set hi Ioc_subset_Ioi_self
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le hm _ hv)
  · rw [intervalIntegral.integral_of_le hm]
    apply le_trans (setIntegral_mono_set (t:=Ioi 1) hi _ (Eventually.of_forall fun _ h => h.1))
    · rw [integral_const_mul,integral_Ioi_rpow_of_lt ha' one_pos,Real.one_rpow,sub_add_cancel]
      exact le_of_eq (by ring)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have := one_pos.trans (show 1 < y from hy)
    change 0 ≤ C*y^(a-1)
    positivity
  apply Eventually.of_forall
  intro y hy
  have hy' := one_pos.trans hy.1
  have hw : ‖1+(↑(1:ℝ):ℂ)*I*line y 0/m‖ ≤ 1 := by
    rw [show 1+(↑(1:ℝ):ℂ)*I*line y 0/m = ↑(1-y/(m:ℝ)) by
      simp only [line,ofReal_zero,zero_add,ofReal_one,one_mul,ofReal_sub,ofReal_div,ofReal_natCast]
      linear_combination ((y:ℂ)/m)*Complex.I_sq, norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one (one_pos.trans_le hm)).mpr hy.2))]
    exact sub_le_self _ (by positivity)
  rw [windowLine,damp,norm_mul,norm_mul,norm_exp,mul_re,line_re,ofReal_im,mul_zero,
    zero_mul,sub_zero,Real.exp_zero,mul_one]
  apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
  have he : ((h:ℂ)+line y 0).im = y := by simp
  apply (hg _ (by rw [he];exact hy.1.le)).trans
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact Real.rpow_le_rpow_of_nonpos hy' (by simpa only [he] using im_le_norm ((h:ℂ)+line y 0))
    (by linarith)

lemma decay_nonpos {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n j : ℕ) :
    decayIndex p q n j ≤ 0 := by
  unfold decayIndex
  apply add_nonpos
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hq (wp n).le)) (by positivity)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hp (wp n).le)) (by positivity)

lemma decay_close {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {n j : ℕ} {t : ℝ}
    (hn : 8 ≤ width n) (ht : t ≤ width n / 2) (hj : |t-j| ≤ 1) :
    decayIndex p q n j ≤ -(p/4) := by
  have h : (j:ℝ) ≤ width n / 2 + 1 := by linarith [(abs_le.mp hj).1]
  have h' : (j:ℝ)+1 ≤ width n := by linarith
  have hl : j+1 ≤ size n := by unfold width at h';exact_mod_cast h'
  have hm : size n-1-j = size n-(j+1) := by omega
  have he : (↑(size n-1-j):ℝ) = width n - (j+1:ℝ) := by rw [hm,Nat.cast_sub hl];push_cast;rfl
  rw [decayIndex,he]
  apply le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg hq (wp n).le)) (by positivity)))
  rw [neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,le_div_iff₀ (wp n)]
  nlinarith

theorem profile_estimate {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ j < size n, ∀ h t : ℝ, t ≤ width n/2 → ∀ m : ℕ, 1 ≤ (m:ℝ) →
      ‖profile (highTerm p q n j) h (t-j) m‖ ≤
        ((18+8/p)*Real.exp 3)/(1+|t-j|) := by
  filter_upwards [high_bound hp.le hq,high_diff hp.le hq,width_tendsto.eventually
    (eventually_ge_atTop 8)] with n hb hd hn
  intro j hj h t ht m hm
  have hs : ∀ z : ℂ, 1 ≤ z.im →
      ‖highTerm p q n j z‖ ≤ Real.exp 3 * ‖z‖^(decayIndex p q n j - 1) :=
    fun z hz => hb j hj z (hz.trans (le_abs_self _))
  rcases le_or_gt |t-j| 1 with h1|h1
  · have hh := decay_close hp hq hn ht h1
    have ha : decayIndex p q n j < 0 := by linarith
    apply (abs_profile ha (Real.exp_pos _) hs (t-j) h hm).trans
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    calc
      _ ≤ Real.exp 3 * 2 := by gcongr;linarith
      _ = 8/p * Real.exp 3 * (p/4) := by field_simp;ring
      _ ≤ _ := by gcongr <;> linarith
  have hf : ∀ z : ℂ, 1 ≤ z.im → DifferentiableAt ℂ
      (fun w => highTerm p q n j ((h:ℂ)+w)) z :=
    fun z hz => (hd j _ (by simp;exact hz.trans (le_abs_self z.im))).comp z
      ((differentiableAt_const _).add differentiableAt_id)
  have hg : ∀ z : ℂ, 1 ≤ z.im → ‖highTerm p q n j ((h:ℂ)+z)‖ ≤ Real.exp 3 := by
    intro z hz
    have hv : 1 ≤ ((h:ℂ)+z).im := by simpa
    exact (hs _ hv).trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos (hv.trans (im_le_norm _))
        (by linarith [decay_nonpos hp.le hq n j])))
  apply (box_integral hm (Real.exp_pos _) hf hg (abs_pos.mp (one_pos.trans h1))).trans
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  calc
    _ ≤ 9*Real.exp 3*(2*|t-j|) := by gcongr;linarith
    _ = 18*Real.exp 3*|t-j| := by ring
    _ ≤ _ := by gcongr;linarith [show 0 < 8/p by positivity]

end BetaSplit
end
end

-- WallSplit
section
open MeasureTheory Complex Set Filter Topology ProbabilityTheory
open scoped ComplexConjugate
noncomputable section
namespace BetaSplit

lemma lap_star (p q : ℝ) (n : ℕ) (z : ℂ) :
    betaLap p q n (conj z) = conj (betaLap p q n z) := by
  simp only [betaLap,complexMGF,map_mul,conj_ofReal,←integral_conj,←exp_conj,map_neg]

lemma long_star {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, liftB p q n (conj z) = conj (liftB p q n z) := by
  filter_upwards [inner_star hp hq,outer_star hp hq] with n hi ho
  intro z
  simp only [liftB,conj_im,abs_neg]
  split
  · exact (ho _ (by assumption)).2
  rw [hi z (by linarith),lap_star,map_div₀]

lemma liftB_decay {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, RightDecay (liftB p q n) := by
  filter_upwards [outer_bounds hp hq] with n hn
  obtain ⟨_,d,_,hd,hb⟩ := hn
  refine ⟨d,hd,?_⟩
  intro z hz hz'
  rw [liftB,if_pos hz]
  exact (hb _ hz hz').2

lemma cut_symm {F : ℂ → ℂ} (hs : ∀ z, F (conj z) = conj (F z)) (t : ℝ) (m : ℕ) :
    halfCut F t (-1) m = -conj (halfCut F t 1 m) := by
  rw [halfCut,halfCut,neg_one_mul,one_mul,intervalIntegral.integral_symm]
  congr 1
  have h := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=(m:ℝ))
    (fun y => windowLine F t (-1) m (line y 0))
  rw [neg_zero] at h
  rw [←h,intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ m),
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ m),←integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [windowLine,damp]
  rw [show line (-y) 0 = conj (line y 0) by simp [line],hs]
  simp [map_div₀,←exp_conj]

lemma moved_half {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    (hs : ∀ z, F (conj z) = conj (F z)) (h t : ℝ) (m : ℕ) :
    (cMean (moved F h) t m).re =
      (halfCut (fun z => F ((h:ℂ)+z)) t 1 m).re / Real.pi := by
  unfold moved
  rw [half_mean (moved_diff hd h),cut_symm (F:=fun z => F ((h:ℂ)+z))
    (by intro z;simpa using hs ((h:ℂ)+z))]
  simp only [sub_neg_eq_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,add_re,conj_re]
  field_simp
  ring

def lowPiece (F : ℂ → ℂ) (h t : ℝ) :=
  ∫ y in (0:ℝ)..1, damp (fun z => F ((h:ℂ)+z)) t (line y 0)
def lowCut (F : ℂ → ℂ) (h t : ℝ) (m : ℕ) :=
  ∫ y in (0:ℝ)..1, windowLine (fun z => F ((h:ℂ)+z)) t 1 m (line y 0)

lemma low_limit {F : ℂ → ℂ} (hc : Continuous F) (h t : ℝ) :
    Tendsto (lowCut F h t) atTop (𝓝 (lowPiece F h t)) := by
  let f (y : ℝ) := damp (fun z => F ((h:ℂ)+z)) t (line y 0)
  let g (y : ℝ) := I*line y 0*f y
  have hf : Continuous f := by unfold f damp line;fun_prop
  have hg : Continuous g := by unfold g line;fun_prop
  have hu := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have he := tendsto_const_nhds (x:=lowPiece F h t) |>.add
    ((hu.ofReal).mul_const (∫ y in (0:ℝ)..1, g y))
  rw [ofReal_zero,zero_mul,add_zero] at he
  apply he.congr
  intro m
  change (∫ y in (0:ℝ)..1, f y) + (↑((m:ℝ)⁻¹):ℂ) * (∫ y in (0:ℝ)..1, g y) = _
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add
    (hf.intervalIntegrable _ _) (show IntervalIntegrable (fun y => (↑((m:ℝ)⁻¹):ℂ)*g y) volume 0 1 from
      (continuous_const.mul hg).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [g,f,windowLine,ofReal_inv,ofReal_natCast,ofReal_one]
  ring

end BetaSplit
end
end

-- HighSum
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def coef (p q : ℝ) (n j : ℕ) (h : ℝ) : ℝ :=
  (-rho p q n)^j * Real.exp (-h*j)

lemma profile_sum {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ h t : ℝ, ∀ m : ℕ, 1 ≤ (m:ℝ) →
    halfCut (fun z => liftB p q n ((h:ℂ)+z)) t 1 m =
      lowCut (liftB p q n) h t m + ∑ j ∈ Finset.range (size n),
        (coef p q n j h:ℂ) * profile (highTerm p q n j) h (t-j) m := by
  filter_upwards [liftB_out hp hq,high_diff hp hq,entire_factors hp hq] with n ho hd he
  intro h t m hm
  let f (j : ℕ) (y : ℝ) := (coef p q n j h:ℂ) *
    windowLine (fun z => highTerm p q n j ((h:ℂ)+z)) (t-j) 1 m (line y 0)
  have hi (j : ℕ) (_ : j ∈ Finset.range (size n)) : IntervalIntegrable (f j) volume 1 m := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm]
    have hc : ContinuousOn (fun y => highTerm p q n j ((h:ℂ)+line y 0)) (Icc 1 (m:ℝ)) := by
      intro y hy
      apply ContinuousAt.continuousWithinAt
      exact (hd j _ (by simp;exact hy.1.trans (le_abs_self y))).continuousAt.comp
        (show ContinuousAt (fun y => (h:ℂ)+line y 0) y by unfold line;fun_prop)
    unfold f windowLine damp
    have hl : Continuous (fun y => line y 0) := by unfold line;fun_prop
    fun_prop
  have hc : Continuous (fun y => windowLine (fun z => liftB p q n ((h:ℂ)+z)) t 1 m (line y 0)) := by
    have := he.2.1.continuous
    unfold windowLine damp line;fun_prop
  rw [halfCut,one_mul,←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ 1) (hc.intervalIntegrable 1 _)]
  congr 1
  simp only [profile,←intervalIntegral.integral_const_mul]
  rw [←intervalIntegral.integral_finsetSum hi]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hm] at hy
  have hz : 3/4 < |((h:ℂ)+line y 0).im| := by simp;linarith [hy.1,le_abs_self y]
  simp only [windowLine,damp,ho _ hz,outside_series,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [f,windowLine,damp,coef,ofReal_mul,ofReal_pow,ofReal_exp,ofReal_neg,ofReal_natCast,
    ofReal_sub]
  rw [show -(j:ℂ)*((h:ℂ)+line y 0) = -(h:ℂ)*j+line y 0*(-(j:ℂ)) by ring,
    exp_add,show line y 0*((t:ℂ)-j) = line y 0*(-(j:ℂ))+line y 0*t by ring,exp_add]
  ring

def tiltTerm (p q : ℝ) (n j : ℕ) (h t : ℝ) (m : ℕ) : ℂ :=
  (↑((-rho p q n)^j * Real.exp (h*(t-j))):ℂ) * profile (highTerm p q n j) h (t-j) m

def tiltLow (p q : ℝ) (n : ℕ) (h t : ℝ) : ℝ :=
  Real.exp (h*t)*(lowPiece (liftB p q n) h t).re

lemma tilt_expand {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ h t : ℝ, ∀ m : ℕ, 1 ≤ (m:ℝ) →
    Real.pi * ((Real.exp (h*t):ℂ) * cMean (moved (liftB p q n) h) t m).re =
      Real.exp (h*t)*(lowCut (liftB p q n) h t m).re +
        (∑ j ∈ Finset.range (size n), tiltTerm p q n j h t m).re := by
  filter_upwards [entire_factors hp hq,long_star hp hq,profile_sum hp hq] with n he hs ha
  intro h t m hm
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,moved_half he.2.1 hs,ha h t m hm,
    mul_left_comm,mul_div_cancel₀ _ Real.pi_ne_zero,add_re,mul_add]
  congr 1
  rw [←re_ofReal_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [tiltTerm,show h*(t-j)=h*t+-h*j by ring,Real.exp_add,coef]
  push_cast
  ring

end BetaSplit
end
end

-- TiltFormula
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

theorem tilt_formula {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ h : ℝ, 0 ≤ h → ∀ t ∈ Ioo (0:ℝ) (width n-1),
      Tendsto (fun m => (∑ j ∈ Finset.range (size n), tiltTerm p q n j h t m).re)
        atTop (𝓝 (Real.pi * bDens p q n t - tiltLow p q n h t)) := by
  filter_upwards [long_expansion hp.le hq (by linarith),cont_pair hp.le hq,
    support_both hp.le hq,entire_factors hp.le hq,growth_pair hp.le hq,liftB_decay hp.le hq,
    tilt_expand hp.le hq] with n he hc hs hd hg hb ht
  intro h hh t hx
  obtain ⟨f,_,_,hf,_⟩ := retrieve (sub_pos.mpr (width_gt n)) hc.2 he hs.2
  have h1 := move_mean hd.2.1 hg.2 hb t hh
  simp only [(lift_axis hp.le hq n _).2] at h1
  have h2 := (hf t hx).sub h1
  simp only [sub_zero,sub_sub_cancel] at h2
  have hi : bDens p q n t = (f t).re := by
    rw [bDens,indicator_of_mem hx]
    apply inverseAt_of_tendsto
    apply ((continuous_re.tendsto _).comp (hf t hx)).congr
    intro m
    exact (mean_re (hc.2.intervalIntegrable _ _) t).symm
  have hu := (((continuous_re.tendsto _).comp h2).const_mul Real.pi).sub
    (((continuous_re.tendsto _).comp (low_limit hd.2.1.continuous h t)).const_mul (Real.exp (h*t)))
  rw [hi,tiltLow]
  apply hu.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  dsimp only [Function.comp_apply]
  rw [ht h t m (by exact_mod_cast hm),add_sub_cancel_left]

def tailWeight (p q : ℝ) (n j : ℕ) (h t : ℝ) :=
  rho p q n^j * Real.exp (h*(t-j)) / (1+|t-j|)

def profConst (p : ℝ) := (18+8/p)*Real.exp 3

lemma term_bound {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ j < size n, ∀ h t : ℝ, t ≤ width n/2 → ∀ m : ℕ, 1 ≤ (m:ℝ) →
      ‖tiltTerm p q n j h t m‖ ≤ profConst p * tailWeight p q n j h t := by
  filter_upwards [profile_estimate hp hq] with n hn
  intro j hj h t ht m hm
  rw [tiltTerm,norm_mul,norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,
    abs_of_pos (rho_pos _ _ _),abs_of_pos (Real.exp_pos _)]
  have := rho_pos p q n
  exact (mul_le_mul_of_nonneg_left (hn j hj h t ht m hm) (by positivity)).trans_eq
    (by unfold profConst tailWeight;ring)

theorem tilt_bound {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ h : ℝ, 0 ≤ h → ∀ t ∈ Ioo (0:ℝ) (width n-1), t ≤ width n/2 →
      |Real.pi * bDens p q n t - tiltLow p q n h t| ≤
        profConst p * ∑ j ∈ Finset.range (size n), tailWeight p q n j h t := by
  filter_upwards [tilt_formula hp hq,term_bound hp hq] with n hf hb
  intro h hh t hx ht
  apply le_of_tendsto (hf h hh t hx).abs
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Finset.mul_sum]
  apply (abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun j hj => hb j (Finset.mem_range.mp hj) h t ht m (by exact_mod_cast hm)

end BetaSplit
end
end

-- BulkKernel
section
open Set Filter Topology
noncomputable section
namespace BetaSplit

def gridR (r : ℝ) (z : ℤ) : ℝ := 1 / |(z:ℝ)+1/2|^(1+r)
def gridRSum (r : ℝ) := ∑' z : ℤ, gridR r z

lemma gridR_summable {r : ℝ} (hr : 0 < r) : Summable (gridR r) :=
  (Real.summable_one_div_int_add_rpow _ _).mpr (by linarith)
lemma gridR_nn (r : ℝ) (z : ℤ) : 0 ≤ gridR r z := by unfold gridR; positivity
lemma gridRSum_nn (r : ℝ) : 0 ≤ gridRSum r := tsum_nonneg (gridR_nn _)

lemma gridR_bound {r : ℝ} (hr : 0 < r) (j : ℕ) (x : ℝ) :
    1 / (1+|x-j|)^(1+r) ≤ gridR r (⌊x⌋-(j:ℤ)) := by
  have h0 : (⌊x⌋ : ℝ) - j + 1/2 ≠ 0 := by
    intro he
    have h : (2:ℤ) * (⌊x⌋-(j:ℤ)) = -1 := by
      exact_mod_cast (show (2:ℝ)*((⌊x⌋:ℝ)-j) = -1 by linarith)
    omega
  unfold gridR
  rw [Int.cast_sub, Int.cast_natCast]
  apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (abs_pos.mpr h0) _)
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x,le_abs_self (x-j),neg_le_abs (x-j)]

lemma sum_gridR {r : ℝ} (hr : 0 < r) (N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range N, 1/(1+|x-(j:ℝ)|)^(1+r) ≤ gridRSum r := by
  let e (j : ℕ) := ⌊x⌋-(j:ℤ)
  have he : Function.Injective e := by
    intro a b h
    simp [e] at h
    exact h
  refine le_trans (Finset.sum_le_sum (s:=Finset.range N) (fun j _ => gridR_bound hr j x)) ?_
  rw [← Finset.sum_image (f:=gridR r) (g:=e) he.injOn]
  exact (gridR_summable hr).sum_le_tsum _ (fun z _ => gridR_nn _ z)

lemma bounded_envelope {a : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 ≤ u → (2+u)^a * Real.exp (-u) ≤ B := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 zero_lt_one)
  simp only [neg_one_mul] at he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨((max N 2)^a+1)*Real.exp 2,by positivity,?_⟩
  intro u hu
  rw [show -u = -(2+u)+2 by ring,Real.exp_add,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rcases le_total N (2+u) with h|h
  · exact (hN _ h).trans (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))).trans
    ((Real.rpow_le_rpow (by positivity) (h.trans (le_max_left _ _)) ha).trans
      (le_add_of_nonneg_right zero_le_one))

def tilt (r K t : ℝ) := 1/t + 4*r*Real.log K/K
lemma tilt_lower {r K t : ℝ} (hr : 0 < r) (hk : 1 ≤ K) : 1/t ≤ tilt r K t :=
  le_add_of_nonneg_right (by have := Real.log_nonneg hk;have := zero_lt_one.trans_le hk;positivity)

lemma tilt_exp {r K t : ℝ} (hr : 0 < r) (hk : 1 ≤ K)
    (ht : 1 ≤ t) (ht' : t ≤ K/2) :
    Real.exp (tilt r K t*t) ≤ Real.exp 1*3^(2*r)*t^(2*r) := by
  have h0 := zero_lt_one.trans_le hk
  have h1 := zero_lt_one.trans_le ht
  have hu : K^(2*t/K) ≤ 3*t := (power_linear hk (by positivity)
    (by linarith)).trans (by linarith)
  have he := Real.rpow_le_rpow (Real.rpow_nonneg h0.le _) hu (by positivity : 0 ≤ 2*r)
  rw [Real.mul_rpow (by norm_num) h1.le,←Real.rpow_mul h0.le,Real.rpow_def_of_pos h0] at he
  rw [tilt,add_mul,one_div,inv_mul_cancel₀ h1.ne',Real.exp_add,mul_assoc (Real.exp 1),
    show 4*r*Real.log K/K*t = Real.log K*(2*t/K*(2*r)) by ring]
  exact mul_le_mul_of_nonneg_left he (by positivity)

lemma tilt_coef {p q r K t : ℝ} (hq : 0 ≤ q) (hr : 4*r ≤ p)
    (hk : 1 ≤ K) {j : ℕ} (hj : (j:ℝ) ≤ K) :
    rhoK p q K^j * Real.exp (tilt r K t*(t-j)) ≤
      Real.exp |logRatio p q| * Real.exp (tilt r K t*t) * (1+(j:ℝ))^(p-4*r) * Real.exp (-(j:ℝ)/t) := by
  have h0 := zero_lt_one.trans_le hk
  have hj' : (j:ℝ)/K ≤ 1 := (div_le_one h0).mpr hj
  have hn : 0 ≤ (j:ℝ)/K := by positivity
  have h₁ := (mul_le_mul_of_nonneg_right (le_abs_self (logRatio p q)) hn).trans
    (mul_le_of_le_one_right (abs_nonneg _) hj')
  have h₂ := mul_nonneg (mul_nonneg hq (Real.log_nonneg hk)) hn
  have h := Real.rpow_le_rpow (Real.rpow_nonneg h0.le _)
    (power_linear hk (Nat.cast_nonneg j) hj) (sub_nonneg.mpr hr)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
    (Real.exp_pos _).le)
  rw [rhoK,← Real.exp_nat_mul,← Real.rpow_mul h0.le,Real.rpow_def_of_pos h0,
    ←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  unfold tilt
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end BetaSplit
end
end

-- BulkTail
section
open Set Filter Topology
noncomputable section
namespace BetaSplit

lemma tilted_power {p r t u B : ℝ} (hr : 0 < r) (hp : 4*r ≤ p) (ht : 1 ≤ t)
    (hu : 0 ≤ u) (hb : ∀ v : ℝ, 0 ≤ v → (2+v)^(p-3*r)*Real.exp (-v) ≤ B) :
    (1+u)^(p-4*r) * Real.exp (-u/t) * (1+|t-u|)^r ≤
      t^(p-3*r)*B := by
  have ht' := zero_lt_one.trans_le ht
  have he : t*(2+u/t) = 2*t+u := by field_simp
  have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ 1+u)
    (show 1+u ≤ t*(2+u/t) by linarith) (sub_nonneg.mpr hp)
  have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ 1+|t-u|)
    (show 1+|t-u| ≤ t*(2+u/t) by
      rw [he];linarith [abs_sub_le_iff.mpr (show t-u ≤ t+u ∧ u-t ≤ t+u by constructor <;> linarith)]) hr.le
  rw [mul_right_comm,neg_div]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
    (Real.exp_pos _).le).trans
  rw [←Real.rpow_add (by positivity),show p-4*r+r=p-3*r by ring,Real.mul_rpow ht'.le
    (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _ (by positivity)) (by positivity)

lemma tilted_weight {p q r : ℝ} (hr : 0 < r) (hp : 4*r ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ width n/2 → ∀ j ≤ size n,
      tailWeight p q n j (tilt r (width n) t) t ≤
        C*t^(p-r)*(1/(1+|t-(j:ℝ)|)^(1+r)) := by
  obtain ⟨B,hB,hb⟩ := bounded_envelope (by linarith : 0 ≤ p-3*r)
  refine ⟨Real.exp |logRatio p q| *(Real.exp 1*3^(2*r))*B,by positivity,?_⟩
  intro n t ht ht' j hj
  have ht0 := zero_lt_one.trans_le ht
  have hk := (width_gt n).le
  have hd : 0 < 1+|t-j| := by positivity
  have h := tilt_coef (r:=r) (p:=p) (t:=t) hq hp hk (j:=j) (Nat.cast_le.mpr hj)
  have hu := mul_le_mul (tilt_exp hr hk ht ht') (tilted_power hr hp ht (Nat.cast_nonneg j) hb)
    (by positivity) (by positivity)
  have hw := mul_le_mul_of_nonneg_left hu (Real.exp_pos |logRatio p q|).le
  rw [tailWeight,rho,Real.rpow_add hd,Real.rpow_one,
    show p-r=2*r+(p-3*r) by ring,Real.rpow_add ht0]
  apply (div_le_div_of_nonneg_right h hd.le).trans
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ hd (by positivity)]
  convert mul_le_mul_of_nonneg_right hw hd.le using 1 <;> ring

theorem bulk_tail {p q r : ℝ} (hr : 0 < r) (hp : 4*r ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) (width n-1), 1 ≤ t → t ≤ width n/2 →
      |Real.pi * bDens p q n t - tiltLow p q n (tilt r (width n) t) t| ≤ C*t^(p-r) := by
  obtain ⟨A,ha,hb⟩ := tilted_weight hr hp hq
  have hp' : 0 < p := by linarith
  have he : 0 < profConst p := by unfold profConst;positivity
  have hg := gridRSum_nn r
  refine ⟨profConst p*A*gridRSum r+1,by positivity,?_⟩
  filter_upwards [tilt_bound hp' hq] with n hn
  intro t hx ht ht'
  have ht0 := zero_lt_one.trans_le ht
  have hd := (show 0 ≤ 1/t by positivity).trans (tilt_lower hr (width_gt n).le)
  apply (hn _ hd t hx ht').trans
  have hh := Finset.sum_le_sum (s:=Finset.range (size n))
    (fun j hj => hb n t ht ht' j (Finset.mem_range.mp hj).le)
  rw [←Finset.mul_sum] at hh
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (sum_gridR hr _ _) (by positivity))) he.le).trans
  rw [add_mul]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

end BetaSplit
end
end

-- LapSector
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def tip (p q : ℝ) (n : ℕ) (z : ℂ) :=
  z^(-(p:ℂ)) * U p q (kC n*z) / z

def twoTips (p q : ℝ) (n : ℕ) (z : ℂ) :=
  tip p q n z + (rho p q n:ℂ)^size n * exp (-(kC n)*z) * tip q p n (-z)

lemma tip_diff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {n : ℕ} {z : ℂ}
    (hz : 1 < width n*‖z‖) (hi : z.im ≠ 0) : DifferentiableAt ℂ (tip p q n) z := by
  have hk : kC n = (↑(width n):ℂ) := by simp [kC,width]
  have hn : (kC n * z).im ≠ 0 := by
    simp only [hk,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]
    exact mul_ne_zero (wp n).ne' hi
  have hw : 1 < ‖kC n*z‖ := by
    rwa [norm_mul,hk,norm_real,Real.norm_eq_abs,abs_of_pos (wp n)]
  have hd := (U_diff hw hn hp hq).comp z ((differentiableAt_const (kC n)).mul differentiableAt_id)
  have hs : z ∈ slitPlane := Or.inr hi
  exact ((differentiableAt_id.cpow_const hs).mul hd).div differentiableAt_id (slitPlane_ne_zero hs)

lemma twoTips_out {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 3/4 < |z.im| → betaLap p q n z = twoTips p q n z := by
  filter_upwards [outer_exact hp hq] with n hn
  intro z hz
  have hk : size n ≠ 0 := by have := wp n;unfold width at this;exact_mod_cast this.ne'
  have he := factor_two_terms (even_size n) hk z (correction p q n z) p q
    (U p q (kC n*z)) (U q p (kC n*(-z))) (rho p q n)
  dsimp only at he
  rw [←hn _ hz]
  refine he.trans ?_
  rw [twoTips,tip,tip,neg_mul,←mul_neg]
  unfold kC
  ring

lemma twoTips_sector {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, 1/width n < z.re → 0 < z.im →
      betaLap p q n z = twoTips p q n z := by
  filter_upwards [twoTips_out hp hq] with n he
  let s := {z : ℂ | 1/width n < z.re} ∩ {z : ℂ | 0 < z.im}
  have hs : IsOpen s := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_const continuous_im)
  have ht : IsPreconnected s :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)).isPreconnected
  have hd : DifferentiableOn ℂ (twoTips p q n) s := by
    intro z hz
    have hw : 1 < width n*‖z‖ := by
      rw [mul_comm,←div_lt_iff₀ (wp n)]
      exact hz.1.trans_le (re_le_norm _)
    have hl := tip_diff hp hq hw hz.2.ne'
    have hr := (tip_diff hq hp (z:=-z) (by rwa [norm_neg])
      (by rw [neg_im];exact neg_ne_zero.mpr hz.2.ne')).comp z differentiableAt_id.neg
    exact (hl.add ((differentiableAt_const _ |>.mul
      (((differentiableAt_const _).mul differentiableAt_id).cexp)).mul hr)).differentiableWithinAt
  have hm : line 2 1 ∈ s := by
    change 1/width n < (line 2 1).re ∧ 0 < (line 2 1).im
    rw [line_re,im_line]
    exact ⟨(div_lt_one (wp n)).mpr (width_gt n),by norm_num⟩
  have ha : EqOn (betaLap p q n) (twoTips p q n) s :=
    ((betaLap_diff hp hq n).differentiableOn.analyticOnNhd hs).eqOn_of_preconnected_of_eventuallyEq
      (hd.analyticOnNhd hs) ht hm (by
        filter_upwards [continuous_im.abs.continuousAt.preimage_mem_nhds
          (lt_mem_nhds (show 3/4 < |(line 2 1).im| by simp;norm_num))] with w hw
        exact he _ hw)
  exact fun _ hx hy => ha ⟨hx,hy⟩

def tipC (p q : ℝ) := 1 + |∫ y in Ioi (0:ℝ), major p q y|
lemma tipC_pos (p q : ℝ) : 0 < tipC p q := by unfold tipC;positivity

lemma tip_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {n : ℕ} {z : ℂ}
    (hz : 1 < width n*‖z‖) : ‖tip p q n z‖ ≤ tipC p q * ‖z‖^(-p) / ‖z‖ := by
  have hw : 1 ≤ ‖kC n*z‖ := by
    rw [norm_mul,show kC n = (↑(width n):ℂ) by simp [kC,width],norm_real,Real.norm_eq_abs,
      abs_of_pos (wp n)]
    exact hz.le
  have hu : ‖U p q (kC n*z)‖ ≤ tipC p q := by
    apply (norm_integral_le_of_norm_le (major_int hp hq) _).trans
    · exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact kernel_major hp hq hy hw
  rw [tip,norm_div,norm_mul,←ofReal_neg,norm_cpow_real,mul_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) (norm_nonneg _)

end BetaSplit
end
end

-- ShortDisk
section
open MeasureTheory Complex Set Filter Topology Metric
open scoped ComplexConjugate
noncomputable section
namespace BetaSplit

lemma inside_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {z : ℕ → ℂ} {w : ℂ}
    (hz : Tendsto z atTop (𝓝 w)) (hb : ∀ n, |(z n).im| ≤ 1) :
    Tendsto (fun n => insideA p q (i n) (z n)) atTop (𝓝 (1+exp (-w))) := by
  have hm : |w.im| ≤ 1 :=
    le_of_tendsto ((continuous_im.tendsto _).comp hz).abs (Eventually.of_forall hb)
  have hk : Tendsto (fun n => (kC (i n))⁻¹) atTop (𝓝 0) := kC_inv.comp hi
  have hl := unscale (fun n => kC_ne (i n)) hk (T_strip hi hz (by linarith) p q)
  have hr := unscale (fun n => kC_ne (i n)) hk (T_strip hi hz.neg
    (by rw [neg_im,abs_neg];linarith) q p)
  have hh := hl.add ((((rho_complex p q).comp hi).mul hz.neg.cexp).mul hr)
  obtain ⟨C,_,hc⟩ := jump_data hp hq
  have hd : Tendsto (fun n => innerCorr p q (i n) (z n)) atTop (𝓝 0) := by
    have he := ((div_width C).comp hi).const_mul 4
    rw [mul_zero] at he
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hi.eventually hc] with m h
    exact inner_growth h (hb m)
  simpa only [one_mul,mul_one,exp_zero,insideA,Function.comp_def,Hsum] using hh.mul hd.cexp

lemma short_disk_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R → |z.im| ≤ 1 → 1/2 ≤ ‖insideA p q n z‖ := by
  by_contra! h
  have he (m : ℕ) : ∃ n : ℕ, ∃ z : ℂ, m ≤ n ∧ z ∈ closedBall (0:ℂ) R ∧ |z.im| ≤ 1 ∧
      ‖insideA p q n z‖ < 1/2 := by
    obtain ⟨n,hn,z,hz,hb,hl⟩ := frequently_atTop.mp h m
    exact ⟨n,z,hn,mem_closedBall_zero_iff.mpr hz,hb,hl⟩
  choose i z hi hz hb hl using he
  obtain ⟨w,_,g,hg,hw⟩ := (isCompact_closedBall (0:ℂ) R).tendsto_subseq hz
  have hm : |w.im| ≤ 1 := le_of_tendsto ((continuous_im.tendsto _).comp hw).abs
    (Eventually.of_forall fun n => hb _)
  have ht : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have h' : ‖1+exp (-w)‖ ≤ 1/2 :=
    le_of_tendsto (inside_limit hp hq (ht.comp hg.tendsto_atTop) hw (fun _ => hb _)).norm
      (Eventually.of_forall fun n => (hl _).le)
  have ha := (re_le_norm _).trans h'
  rw [add_re,one_re,exp_re] at ha
  have hu := mul_pos (Real.exp_pos (-w).re)
    (strip_cos (z:=-w) (by rw [neg_im,abs_neg];linarith))
  linarith

def shortMass (p q : ℝ) (n : ℕ) := (insideA p q n 0).re

lemma short_mass_est {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, insideA p q n 0 = (shortMass p q n:ℂ) ∧
      1 ≤ shortMass p q n ∧ shortMass p q n ≤ 3 := by
  have he : Tendsto (shortMass p q) atTop (𝓝 2) := by
    change Tendsto (fun n => (insideA p q n 0).re) atTop (𝓝 (2:ℝ))
    rw [show (2:ℝ)=1+1 by norm_num]
    simpa [Function.comp_def] using (continuous_re.tendsto _).comp
      (inside_limit hp hq tendsto_id (tendsto_const_nhds (x:=(0:ℂ))) (by simp))
  filter_upwards [inner_star hp hq,he.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)<2)
    (by norm_num : (2:ℝ)<3))] with n hs hn
  refine ⟨?_,hn⟩
  have h := hs 0 (by simp)
  rw [map_zero] at h
  exact (conj_eq_iff_re.mp h.symm).symm

lemma inv_disk_variation {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 2 → |z.im| ≤ 1 →
      ‖(insideA p q n z)⁻¹ - (insideA p q n 0)⁻¹‖ ≤ 4*‖z‖ := by
  obtain ⟨_,_,hh⟩ := jump_data hp hq
  filter_upwards [hh,short_disk_lower hp hq 2,inner_ne p q] with n hf hb hn
  let f := fun z => (insideA p q n z)⁻¹
  have h (z : ℂ) (hz : ‖z‖ ≤ 2) (hm : |z.im| ≤ 1) : ‖f z‖ ≤ 2 := by
    rw [show f z = _ from rfl,norm_inv,inv_le_comm₀ (by linarith [hb z hz hm]) (by norm_num)]
    simpa [one_div] using hb z hz hm
  have ha (z : ℂ) (hz : ‖z‖ ≤ 2) (hm : |z.im| ≤ 1) : dist (f z) (f 0) ≤ 4 := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [h z hz hm,h 0 (by simp) (by simp)])
  have hd : DifferentiableOn ℂ f (ball 0 1) := by
    intro z hz
    have hw := (abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
    exact ((inside_diff hf (by linarith : |z.im| < 5/4)).inv (hn _ (by linarith))).differentiableWithinAt
  have he : MapsTo f (ball 0 1) (closedBall (f 0) 4) := by
    intro z hz
    have hw := mem_ball_zero_iff.mp hz
    exact mem_closedBall.mpr (ha z (by linarith) ((abs_im_le_norm z).trans hw.le))
  intro z hz hm
  change ‖f z - f 0‖ ≤ _
  rw [←dist_eq_norm]
  rcases lt_or_ge ‖z‖ 1 with hv|hv
  · simpa using dist_le_div_mul_dist_of_mapsTo_ball hd he (mem_ball_zero_iff.mpr hv)
  exact (ha z hz hm).trans (by linarith)

end BetaSplit
end
end

-- LapMean
section
open MeasureTheory Complex Set Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace BetaSplit

lemma weight_cont {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (K : ℝ) :
    Continuous (betaWeight p q K) :=
  ((continuous_id.rpow_const (fun _ => Or.inr hp)).mul
    ((continuous_const.sub (continuous_id.div_const K)).rpow_const (fun _ => Or.inr hq))).div_const _

lemma lap_mean {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) (width n)) :
    Tendsto (cMean (fun u => betaLap p q n (zfreq u)) t) atTop
      (𝓝 (betaWeight p q (width n) t:ℂ)) := by
  let a := betaWeight p q (width n)
  have hc : Continuous a := weight_cont hp hq _
  have hi : IntegrableOn a (Ioo 0 (width n)) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ha : ∀ x ∈ Ioo 0 (width n), 0 ≤ a x := by
    intro x hx
    have hw : 0 < 1-x/width n := sub_pos.mpr ((div_lt_one (wp n)).mpr hx.2)
    have h := hx.1
    unfold a betaWeight;positivity
  have := ac_finite hi ha
  have he : (fun u => betaLap p q n (zfreq u)) = charFun (acMeasure (width n) a) := by
    funext u
    rw [betaLap_axis hp hq,ac_char hc.measurable hi ha]
  have hh : ContinuousAt ((Ioo 0 (width n)).indicator a) t :=
    hc.continuousAt.congr (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (indicator_of_mem hs _).symm)
  have hu := fejer_approx (hi.integrable_indicator measurableSet_Ioo) hh
  rw [indicator_of_mem ht] at hu
  rw [he]
  apply hu.ofReal.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [mean_charFun _ _ hm,acMeasure,integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo 0 (width n)
  · simp [hx,ENNReal.toReal_ofReal (ha x hx),mul_comm]
  simp [hx]

lemma lap_growth {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    RightGrowth (betaLap p q n) := by
  refine ⟨‖(weightMass p q (width n):ℂ)‖+1,by positivity,fun z hz => ?_⟩
  exact (lap_bound hp hq n hz).trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hz)))

lemma lap_decay {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, RightDecay (betaLap p q n) := by
  filter_upwards [outer_bounds hp hq,outer_exact hp hq] with n hn he
  obtain ⟨A,B,hA,hB,hb⟩ := hn
  refine ⟨A*B,by positivity,fun z hz hw => ?_⟩
  rw [←he z (by linarith),norm_mul,mul_div_assoc]
  exact mul_le_mul (hb _ hz hw).1 (hb _ hz hw).2 (norm_nonneg _) hA.le

lemma cut_split {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    (h t : ℝ) (m : ℕ) :
    halfCut (fun z => F ((h:ℂ)+z)) t 1 m =
      lowCut F h t m + profile F h t m := by
  have hc : Continuous (fun y => windowLine (fun z => F ((h:ℂ)+z)) t 1 m (line y 0)) := by
    have := hd.continuous
    unfold windowLine damp line;fun_prop
  rw [halfCut,one_mul,←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ 1) (hc.intervalIntegrable 1 _)]
  rfl

lemma lap_tilt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ h : ℝ, 0 ≤ h → ∀ t ∈ Ioo (0:ℝ) (width n),
      Tendsto (fun m => Real.exp (h*t)*(profile (betaLap p q n) h t m).re)
        atTop (𝓝 (Real.pi * betaWeight p q (width n) t -
          Real.exp (h*t)*(lowPiece (betaLap p q n) h t).re)) := by
  filter_upwards [lap_decay hp hq] with n hb
  intro h hh t ht
  have hd := betaLap_diff hp hq n
  have h1 := move_mean hd (lap_growth hp hq n) hb t hh
  have h2 := (lap_mean hp hq ht).sub h1
  simp only [sub_zero,sub_sub_cancel] at h2
  have hu := (((continuous_re.tendsto _).comp h2).const_mul Real.pi).sub
    (((continuous_re.tendsto _).comp (low_limit hd.continuous h t)).const_mul (Real.exp (h*t)))
  rw [ofReal_re] at hu
  apply hu.congr
  intro m
  dsimp only [Function.comp_apply]
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,moved_half hd (lap_star p q n),
    cut_split hd,mul_left_comm,mul_div_cancel₀ _ Real.pi_ne_zero,add_re,mul_add,add_sub_cancel_left]

end BetaSplit
end
end

-- LapProfiles
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def upperData (G : ℂ → ℂ) (C : ℝ) :=
  ∀ z : ℂ, 1 ≤ z.im → DifferentiableAt ℂ G z ∧ ‖G z‖ ≤ C

lemma tip_data {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    upperData (tip p q n) (tipC p q) ∧ upperData (fun z => tip p q n (-z)) (tipC p q) := by
  have hu (z : ℂ) (hz : 1 ≤ |z.im|) :
      DifferentiableAt ℂ (tip p q n) z ∧ ‖tip p q n z‖ ≤ tipC p q := by
    have he := hz.trans (abs_im_le_norm z)
    have hw := (width_gt n).trans_le (le_mul_of_one_le_right (wp n).le he)
    refine ⟨tip_diff hp hq hw (abs_pos.mp (one_pos.trans_le hz)),(tip_bound hp hq hw).trans ?_⟩
    have hc := tipC_pos p q
    exact (div_le_self (by positivity) he).trans (mul_le_of_le_one_right hc.le
      (Real.rpow_le_one_of_one_le_of_nonpos he (neg_nonpos.mpr hp)))
  refine ⟨fun z hz => hu z (hz.trans (le_abs_self _)),?_⟩
  intro z hz
  have he := hu (-z) (by rw [neg_im,abs_neg];exact hz.trans (le_abs_self _))
  exact ⟨he.1.comp z differentiableAt_id.neg,he.2⟩

lemma upperData.moved {G : ℂ → ℂ} {C : ℝ} (hg : upperData G C) (h : ℝ) :
    upperData (fun z => G ((h:ℂ)+z)) C := by
  intro z hz
  have hu := hg ((h:ℂ)+z) (by simpa)
  exact ⟨hu.1.comp z ((differentiableAt_const _).add differentiableAt_id),hu.2⟩

lemma upperData.int {G : ℂ → ℂ} {C : ℝ} (hg : upperData G C) (h s : ℝ)
    {m : ℕ} (hm : 1 ≤ (m:ℝ)) :
    IntervalIntegrable (fun y => windowLine (fun z => G ((h:ℂ)+z)) s 1 m (line y 0)) volume 1 m := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hm]
  have hc : ContinuousOn (fun y => G ((h:ℂ)+line y 0)) (Icc 1 (m:ℝ)) := by
    intro y hy
    exact ((hg.moved h _ (by rw [im_line];exact hy.1)).1.continuousAt.comp
      (show ContinuousAt (fun y => line y 0) y by unfold line;fun_prop)).continuousWithinAt
  have hl : Continuous (fun y => line y 0) := by unfold line;fun_prop
  have hw : Continuous (fun y => 1+(↑(1:ℝ):ℂ)*I*line y 0/m) := by unfold line;fun_prop
  have he : Continuous (fun y => exp (line y 0*s)) := by unfold line;fun_prop
  exact hw.continuousOn.mul (hc.mul he.continuousOn)

lemma upperData.profile_bound {G : ℂ → ℂ} {C : ℝ} (hg : upperData G C) (hc : 0 < C)
    (h : ℝ) {s : ℝ} (hs : 1 ≤ |s|) {m : ℕ} (hm : 1 ≤ (m:ℝ)) :
    ‖profile G h s m‖ ≤ 18*C/(1+|s|) := by
  have he := hg.moved h
  have hu := one_pos.trans_le hs
  apply (box_integral (G:=fun z => G ((h:ℂ)+z)) hm hc (fun z hz => (he z hz).1)
    (fun z hz => (he z hz).2) (abs_pos.mp hu)).trans
  rw [div_le_div_iff₀ hu (by positivity)]
  nlinarith

lemma lap_profile_sum {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ h t : ℝ, ∀ m : ℕ, 1 ≤ (m:ℝ) →
    profile (betaLap p q n) h t m = profile (tip p q n) h t m +
      (↑(rho p q n^size n * Real.exp (-h*width n)):ℂ) *
        profile (fun z => tip q p n (-z)) h (t-width n) m := by
  filter_upwards [twoTips_out hp hq] with n hn
  intro h t m hm
  have hi := (tip_data hp hq n).1.int h t hm
  have hj := (tip_data hq hp n).2.int h (t-width n) hm
  rw [profile,profile,profile,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add hi (hj.const_mul _)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hm] at hy
  have hz : 3/4 < |((h:ℂ)+line y 0).im| := by simp;linarith [hy.1,le_abs_self y]
  simp only [windowLine,damp,hn _ hz,twoTips,ofReal_mul,ofReal_exp,ofReal_pow,ofReal_neg,ofReal_sub]
  rw [show (↑(width n):ℂ) = kC n by simp [width,kC],
    show -(kC n)*((h:ℂ)+line y 0) = -(h:ℂ)*kC n+line y 0*(-kC n) by ring,exp_add,
    show line y 0*((t:ℂ)-kC n) = line y 0*(-kC n)+line y 0*t by ring,exp_add]
  ring

end BetaSplit
end
end

-- LapTail
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma lap_tail {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ h : ℝ, 0 ≤ h → ∀ t : ℝ, 1 ≤ t → t ≤ width n/2 →
      |Real.pi * betaWeight p q (width n) t - Real.exp (h*t)*(lowPiece (betaLap p q n) h t).re| ≤
        18*tipC p q*tailWeight p q n 0 h t + 18*tipC q p*tailWeight p q n (size n) h t := by
  filter_upwards [lap_tilt hp hq,lap_profile_sum hp hq] with n ht ha
  intro h hh t hx hx'
  apply le_of_tendsto (ht h hh t ⟨by linarith,by linarith⟩).abs
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_re_le_norm _) (Real.exp_pos _).le)
  rw [ha h t m hm']
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le)
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by have := rho_pos p q n;positivity :
    0 < rho p q n ^ size n * Real.exp (-h*width n)),mul_add]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left ((tip_data hp hq n).1.profile_bound
      (tipC_pos _ _) h (hx.trans (le_abs_self _)) hm') (Real.exp_pos _).le).trans_eq
    simp only [tailWeight,Nat.cast_zero,sub_zero,pow_zero,one_mul]
    ring
  have hs : 1 ≤ |t-width n| := by linarith [neg_le_abs (t-width n)]
  have hw := (tip_data hq hp n).2.profile_bound (tipC_pos _ _) h hs hm'
  have hr := rho_pos p q n
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity))
    (Real.exp_pos _).le).trans_eq
  rw [tailWeight,show (size n:ℝ) = width n from rfl,
    show h*(t-width n) = h*t + -h*width n by ring,Real.exp_add]
  ring

lemma bulk_lap_tail {p q r : ℝ} (hr : 0 < r) (hp : 4*r ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ t : ℝ, 1 ≤ t → t ≤ width n/2 →
      |Real.pi * betaWeight p q (width n) t -
        Real.exp (tilt r (width n) t*t)*(lowPiece (betaLap p q n) (tilt r (width n) t) t).re|
          ≤ C*t^(p-r) := by
  obtain ⟨A,ha,hb⟩ := tilted_weight hr hp hq
  have hl := tipC_pos p q
  have hw := tipC_pos q p
  refine ⟨18*tipC p q*A+18*tipC q p*A,by positivity,?_⟩
  filter_upwards [lap_tail (by linarith : 0 ≤ p) hq] with n hn
  intro t ht ht'
  have ht0 := zero_lt_one.trans_le ht
  have hd := (show 0 ≤ 1/t by positivity).trans (tilt_lower hr (width_gt n).le)
  have hu (j) (hj : j ≤ size n) : tailWeight p q n j (tilt r (width n) t) t ≤ A*t^(p-r) := by
    apply (hb n t ht ht' j hj).trans
    exact mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le one_pos
      (Real.one_le_rpow (by simp) (by positivity)) |>.trans_eq (by norm_num))
  apply (hn _ hd _ ht ht').trans
  rw [add_mul,mul_assoc _ A,mul_assoc _ A]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu _ (Nat.zero_le _)) (by positivity))
    (mul_le_mul_of_nonneg_left (hu _ le_rfl) (by positivity))

end BetaSplit
end
end

-- TiltLowBound
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma weight_shift {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 4*r ≤ p) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      rho p q n^size n * Real.exp (-width n*tilt r (width n) t) * width n^q ≤ D*t^(p-4*r) := by
  obtain ⟨B,hB,hb⟩ := bounded_envelope (sub_nonneg.mpr hr)
  have ha : 0 < Real.Gamma (1+q)/Real.Gamma (1+p) := by positivity
  refine ⟨Real.Gamma (1+q)/Real.Gamma (1+p)*B,by positivity,?_⟩
  intro n t ht
  have hw := wp n
  have he : -width n*tilt r (width n) t =
      Real.log (width n)*(-(4*r)) + -(width n/t) := by unfold tilt;field_simp;ring
  have hu : (width n/t)^(p-4*r)*Real.exp (-(width n/t)) ≤ B :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 2)) (sub_nonneg.mpr hr)) (Real.exp_pos _).le).trans
        (hb _ (by positivity))
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ha.le)
    (Real.rpow_nonneg ht.le (p-4*r))
  have ha' : rho p q n^size n = Real.Gamma (1+q)/Real.Gamma (1+p) * width n^(p-q) :=
    rho_pow hp hq hw
  rw [ha',he,Real.exp_add,
    ←Real.rpow_def_of_pos hw]
  apply le_trans _ hv
  rw [Real.div_rpow hw.le ht.le,Real.rpow_sub hw,Real.rpow_sub hw,Real.rpow_neg hw.le]
  have he' := Real.rpow_pos_of_pos hw q
  have h' := Real.rpow_pos_of_pos ht (p-4*r)
  exact le_of_eq (by field_simp)

lemma beta_sector_bound {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 4*r ≤ p) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ t : ℝ, 0 < t → ∀ z : ℂ,
      z.re = tilt r (width n) t → 1/width n < z.re → 0 < z.im →
      ‖betaLap p q n z‖ * ‖z‖ ≤ tipC p q * ‖z‖^(-p) + D*t^(p-4*r) := by
  obtain ⟨D,hD,hb⟩ := weight_shift hp hq hr
  have hc := tipC_pos q p
  refine ⟨D*tipC q p,by positivity,?_⟩
  filter_upwards [twoTips_sector hp hq] with n hn
  intro t ht z hz hx hy
  have hw := wp n
  have hu : 1 < width n*‖z‖ := by
    rw [mul_comm,←div_lt_iff₀ hw]
    exact hx.trans_le (re_le_norm _)
  have h0 : 0 < ‖z‖ := hy.trans_le (im_le_norm _)
  have hv : ‖z‖^(-q) ≤ width n^q := by
    rw [Real.rpow_neg h0.le,←Real.inv_rpow h0.le]
    exact Real.rpow_le_rpow (by positivity) (by rw [inv_le_comm₀ h0 hw,←one_div];exact hx.le.trans (re_le_norm _)) hq
  rw [hn z hx hy,twoTips]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) h0.le)
  rw [add_mul]
  apply add_le_add ((le_div_iff₀ h0).mp (tip_bound hp hq hu))
  have hh := tip_bound (n:=n) hq hp (z:=-z) (by rwa [norm_neg])
  rw [norm_neg] at hh
  have hg := ((le_div_iff₀ h0).mp hh).trans (mul_le_mul_of_nonneg_left hv hc.le)
  rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos _ _ _),
    norm_exp,show (-(kC n)*z).re = -width n*tilt r (width n) t by simp [kC,mul_re,hz,width],
    mul_assoc]
  have he := rho_pos p q n
  apply le_trans (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [mul_left_comm,mul_assoc D,mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hb n t ht) hc.le

lemma tilt_small (r : ℝ) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 2 ≤ t → tilt r (width n) t ≤ 1 := by
  have hl : Tendsto (fun n => Real.log (width n)/width n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp width_tendsto
  have he := hl.const_mul (4*r)
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  intro t ht
  rw [tilt,mul_div_assoc]
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) ht]

lemma beta_low_bound {p q r : ℝ} (hr : 0 < r) (hp : 4*r ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ t : ℝ, 2 ≤ t → t ≤ width n/2 →
      ∀ z : ℂ, z.re = tilt r (width n) t → 0 < z.im → z.im ≤ 1 →
      ‖betaLap p q n z‖ * ‖z‖ ≤ C*t^(p-4*r)*z.im^(-(4*r)) := by
  obtain ⟨D,hD,hd⟩ := beta_sector_bound (by linarith : 0 ≤ p) hq hp
  have hc := tipC_pos p q
  refine ⟨tipC p q+D,by positivity,?_⟩
  filter_upwards [hd] with n hn
  intro t ht ht' z hz hy hy'
  have ht0 : 0 < t := by linarith
  have hu := tilt_lower (t:=t) hr (width_gt n).le
  rw [←hz] at hu
  have hx := (one_div_lt_one_div_of_lt ht0 (show t < width n by linarith)).trans_le hu
  have h0 : 0 < ‖z‖ := hy.trans_le (im_le_norm _)
  have hv : ‖z‖^(-p) ≤ t^(p-4*r)*z.im^(-(4*r)) := by
    rw [show -p = -(p-4*r) + -(4*r) by ring,Real.rpow_add h0,Real.rpow_neg h0.le,←Real.inv_rpow h0.le]
    apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hy (im_le_norm z) (by linarith))
      (by positivity) (by positivity)
    exact Real.rpow_le_rpow (by positivity)
      (by rw [inv_le_comm₀ h0 ht0,←one_div];exact hu.trans (re_le_norm _)) (sub_nonneg.mpr hp)
  apply (hn t ht0 z hz hx hy).trans
  rw [add_mul,add_mul,mul_assoc (tipC p q)]
  apply add_le_add (mul_le_mul_of_nonneg_left hv hc.le)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    hy hy' (by linarith))

end BetaSplit
end
end

-- CompareLow
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma compare_disk {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 2 → |z.im| ≤ 1 →
      ‖(shortMass p q n:ℂ) * liftB p q n z - betaLap p q n z‖ ≤
        12*(‖betaLap p q n z‖ * ‖z‖) := by
  filter_upwards [inv_disk_variation hp hq,short_mass_est hp hq] with n hv hm
  intro z hz hi
  have h0 : (shortMass p q n:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hm.2.1])
  have he : (shortMass p q n:ℂ) * liftB p q n z - betaLap p q n z =
      (shortMass p q n:ℂ) * betaLap p q n z *
        ((insideA p q n z)⁻¹ - (insideA p q n 0)⁻¹) := by
    rw [liftB,if_neg hi.not_gt,hm.1,div_eq_mul_inv,mul_sub,mul_right_comm _ (betaLap p q n z) ((shortMass p q n:ℂ)⁻¹),mul_inv_cancel₀ h0]
    ring
  rw [he,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hm.2.1])]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hm.2.2 (norm_nonneg _)) (hv z hz hi)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma low_estimate {p q r : ℝ} (hr : 0 < r) (hp : 4*r ≤ p) (hq : 0 ≤ q) (hr' : 4*r < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ t : ℝ, 2 ≤ t → t ≤ width n/2 →
      let h := tilt r (width n) t
      ‖(shortMass p q n:ℂ)*lowPiece (liftB p q n) h t - lowPiece (betaLap p q n) h t‖ ≤
        A*t^(p-4*r) := by
  have hp' : 0 ≤ p := by linarith
  obtain ⟨C,hC,hb⟩ := beta_low_bound hr hp hq
  have hx : 0 < -(4*r)+1 := by linarith
  refine ⟨12*C/(-(4*r)+1),by positivity,?_⟩
  filter_upwards [hb,tilt_small r,compare_disk hp' hq,entire_factors hp' hq] with n h1 h2 h3 hd
  intro t ht ht' h
  have h0 : 0 < t := by linarith
  have hh : 0 < h := (show 0 < 1/t by positivity).trans_le (tilt_lower hr (width_gt n).le)
  have hu : h ≤ 1 := h2 t ht
  have hc (F : ℂ → ℂ) (hf : Differentiable ℂ F) :
      Continuous (fun y => damp (fun z => F ((h:ℂ)+z)) t (line y 0)) := by
    have := hf.continuous
    unfold damp line;fun_prop
  have hv := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1)
    (by linarith : -1 < -(4*r))).const_mul (12*C*t^(p-4*r))
  rw [lowPiece,lowPiece,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
    (((hc _ hd.2.1).intervalIntegrable _ _).const_mul _)
    ((hc _ (betaLap_diff hp' hq n)).intervalIntegrable _ _)]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ hv)
  · rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1 < -(4*r))),
      Real.one_rpow,Real.zero_rpow hx.ne',sub_zero]
    exact le_of_eq (by ring)
  apply Eventually.of_forall
  intro y hy
  let z := (h:ℂ)+line y 0
  have he : z.im = y := by simp [z]
  have hw : z.re = h := by simp [z]
  have ha : ‖z‖ ≤ 2 := (norm_le_abs_re_add_abs_im z).trans (by
    rw [hw,he,abs_of_pos hh,abs_of_pos hy.1];linarith [hy.2])
  have hB := h1 t ht ht' z hw (by rw [he];exact hy.1) (by rw [he];exact hy.2)
  rw [he] at hB
  simp only [damp,←mul_assoc,←sub_mul,norm_mul,norm_exp,mul_re,line_re,ofReal_im,mul_zero,
    zero_mul,sub_zero,Real.exp_zero,mul_one]
  exact (h3 z ha (by rw [he,abs_of_pos hy.1];exact hy.2)).trans
    ((mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 12)).trans_eq (by ring))

lemma low_difference {p q r : ℝ} (hr : 0 < r) (hp : 4*r ≤ p) (hq : 0 ≤ q) (hr' : 4*r < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ t : ℝ, 2 ≤ t → t ≤ width n/2 →
      let h := tilt r (width n) t
      |shortMass p q n * tiltLow p q n h t - Real.exp (h*t)*(lowPiece (betaLap p q n) h t).re|
        ≤ A*t^(p-r) := by
  obtain ⟨A,hA,hb⟩ := low_estimate hr hp hq hr'
  refine ⟨Real.exp 1*3^(2*r)*A,by positivity,?_⟩
  filter_upwards [hb] with n hn
  intro t ht ht' h
  have ht0 : 0 < t := by linarith
  have hu := (abs_re_le_norm _).trans (hn t ht ht')
  rw [sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hu
  rw [tiltLow,mul_left_comm,←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul (tilt_exp hr (width_gt n).le (by linarith) ht') hu (abs_nonneg _)
    (by positivity)).trans
  rw [mul_mul_mul_comm,←Real.rpow_add ht0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ t) (by linarith)) (by positivity)

end BetaSplit
end
end

-- BulkPositive
section
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace BetaSplit

theorem bulk_estimate {p q r : ℝ} (hr : 0 < r) (hp : 4*r ≤ p) (hq : 0 ≤ q) (hr' : 4*r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) (width n-1), 2 ≤ t → t ≤ width n/2 →
      Real.pi * betaWeight p q (width n) t - C*t^(p-r) ≤
        shortMass p q n * (Real.pi * bDens p q n t) := by
  obtain ⟨A,hA,ha⟩ := bulk_tail hr hp hq
  obtain ⟨B,hB,hb⟩ := bulk_lap_tail hr hp hq
  obtain ⟨D,hD,hd⟩ := low_difference hr hp hq hr'
  refine ⟨3*A+B+D,by positivity,?_⟩
  filter_upwards [ha,hb,hd,short_mass_est (by linarith : 0 ≤ p) hq] with n a b d hm
  intro t hx ht ht'
  have ht0 := hx.1
  have e := (abs_le.mp (a t hx (by linarith) ht')).1
  have f := (abs_le.mp (b t (by linarith) ht')).2
  have g := (abs_le.mp (d t ht ht')).1
  have u := mul_le_mul_of_nonneg_left e (by linarith [hm.2.1] : 0 ≤ shortMass p q n)
  have v := mul_le_mul_of_nonneg_right hm.2.2 (by positivity : 0 ≤ A*t^(p-r))
  linarith only [u,v,f,g]

theorem bulk_positive {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioo (0:ℝ) (width n-1), T ≤ t → t ≤ width n/2 →
      0 < bDens p q n t := by
  let r := min p 1/8
  have hr : 0 < r := by unfold r;positivity
  have hr' : 4*r < 1 := by unfold r;linarith [min_le_right p 1]
  have hp' : 4*r ≤ p := by unfold r;linarith [min_le_left p 1]
  obtain ⟨C,hC,hc⟩ := bulk_estimate hr hp' hq hr'
  let c := Real.pi*(1/2:ℝ)^q/Real.Gamma (1+p)
  have hc' : 0 < c := by unfold c;positivity
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hr).eventually
    (eventually_gt_atTop (C/c)))
  refine ⟨max 2 R,le_max_left _ _,?_⟩
  filter_upwards [hc,short_mass_est hp.le hq] with n hn hm
  intro t hx ht ht'
  have ht0 := hx.1
  have hw := wp n
  have hu : (1/2:ℝ) ≤ 1-t/width n := by
    have : t/width n ≤ 1/2 := (div_le_iff₀ hw).mpr (by linarith)
    linarith
  have he : c*t^p ≤ Real.pi*betaWeight p q (width n) t := by
    unfold betaWeight c
    rw [show Real.pi*(1/2:ℝ)^q/Real.Gamma (1+p)*t^p =
      Real.pi * (t^p*(1/2:ℝ)^q/Real.Gamma (1+p)) by ring]
    gcongr
  have hf : C*t^(p-r) < c*t^p := by
    have h := (div_lt_iff₀ hc').mp (hR t ((le_max_right _ _).trans ht))
    apply (mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos ht0 (p-r))).trans_eq
    rw [mul_right_comm,←Real.rpow_add ht0,show r+(p-r)=p by ring,mul_comm]
  have ha := (sub_pos.mpr (hf.trans_le he)).trans_le (hn t hx ((le_max_left _ _).trans ht) ht')
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ha (by linarith [hm.2.1])) Real.pi_pos.le

end BetaSplit
end
end

-- GammaWall
section
open MeasureTheory ProbabilityTheory Complex Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace BetaSplit

def Wline (v : ℝ) := line v 1
lemma Wre (v : ℝ) : (Wline v).re = 1 := by simp [Wline]
lemma Wim (v : ℝ) : (Wline v).im = v := by simp [Wline]
lemma Wnorm (v : ℝ) : 1 ≤ ‖Wline v‖ := (Wre _).symm.le.trans (re_le_norm _)
lemma Wne (v : ℝ) : Wline v ≠ 0 := norm_pos_iff.mp (one_pos.trans_le (Wnorm v))
lemma Wcont : Continuous Wline := by unfold Wline line;fun_prop

def core (p v : ℝ) := (Wline v)^(-(p:ℂ)) / Wline v
def pulse (p x v : ℝ) := core p v * exp (Wline v*x)

lemma core_gamma (p v : ℝ) : core p v = gammaSymbol (1+p) (-v) := by
  have he : 1+zfreq (-v) = Wline v := by simp [Wline,line,zfreq]
  rw [core,gammaSymbol,he,cpow_def_of_ne_zero (Wne _),ofReal_add,ofReal_one]
  nth_rw 2 [←exp_log (Wne v)]
  rw [←exp_sub]
  congr 1;ring

lemma core_cont (p : ℝ) : Continuous (core p) := by
  simp only [funext (core_gamma p)]
  exact (gamma_symbol_cont _).comp continuous_neg

lemma core_norm (p v : ℝ) : ‖core p v‖ = ‖Wline v‖^(-p-1) := by
  rw [core,norm_div,←ofReal_neg,norm_cpow_real,Real.rpow_sub_one (norm_ne_zero_iff.mpr (Wne v))]

lemma gamma_sym (s : ℝ) (hs : 0 < s) : SymFreq (gammaSymbol s) := by
  intro u
  rw [←gamma_char hs,←gamma_char hs,charFun_apply_real,charFun_apply_real,←integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [←exp_conj])

lemma gamma_abs {p : ℝ} (hp : 0 < p) : Integrable (gammaSymbol (1+p)) := by
  have hs := gamma_sym (1+p) (by linarith)
  apply integrable_sym (gamma_symbol_cont _) hs
  apply (integrableOn_Ioi_rpow_of_lt (by linarith : -p-1 < -1) one_pos).mono'
    (gamma_symbol_cont _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [←neg_neg v,hs,Complex.norm_conj,neg_neg,←core_gamma,core_norm]
  exact Real.rpow_le_rpow_of_nonpos (one_pos.trans hv)
    ((Wim v).symm.le.trans (im_le_norm _)) (by linarith)

lemma wall_abs {p : ℝ} (hp : 0 < p) : Integrable (fun v => ‖Wline v‖^(-p-1)) := by
  have hh := (gamma_abs hp).comp_neg.norm
  simpa only [←core_gamma,Function.comp_def,core_norm] using hh

lemma pulse_norm (p x v : ℝ) : ‖pulse p x v‖ = ‖core p v‖ * Real.exp x := by
  simp [pulse,norm_exp,mul_re,Wre]

lemma pulse_cont (p x : ℝ) : Continuous (pulse p x) :=
  (core_cont p).mul ((Wcont.mul continuous_const).cexp)

lemma pulse_int {p : ℝ} (hp : 0 < p) (x : ℝ) : Integrable (pulse p x) := by
  apply ((wall_abs hp).mul_const (Real.exp x)).mono' (pulse_cont p x).aestronglyMeasurable
  exact Eventually.of_forall fun v => by simp only [pulse_norm,core_norm,le_refl]

lemma gamma_cont_all {p : ℝ} (hp : 0 < p) (x : ℝ) :
    ContinuousAt (gammaPDFReal (1+p) 1) x := by
  have he : gammaPDFReal (1+p) 1 = fun y : ℝ =>
      1/Real.Gamma (1+p) * posPower p y * Real.exp (-y) := by
    funext y
    rcases le_or_gt 0 y with h|h
    · simp [gammaPDFReal,if_pos h,posPower,max_eq_left h]
    simp [gammaPDFReal,not_le.mpr h,posPower_zero hp y h.le]
  rw [he]
  exact ((continuous_const.mul (posPower_cont hp)).mul continuous_id.neg.rexp).continuousAt

lemma gamma_back {p : ℝ} (hp : 0 < p) (t : ℝ) :
    back (gammaSymbol (1+p)) t = (gammaPDFReal (1+p) 1 t:ℂ) := by
  have hs : 0 < 1+p := by linarith
  apply tendsto_nhds_unique (mean_back (gamma_abs hp) t)
  have := isProbabilityMeasure_gammaMeasure hs one_pos
  apply (fejer_approx (gamma_real_int hs) (gamma_cont_all hp t)).ofReal.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [←funext (gamma_char hs),mean_charFun _ _ hm]
  change _ = (↑(∫ x, (m:ℝ)*fejer (m*(t-x)) ∂volume.withDensity
    (fun x => ENNReal.ofReal (gammaPDFReal (1+p) 1 x))):ℂ)
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal (1+p) 1).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hs one_pos _),smul_eq_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

end BetaSplit
end
end

-- PulseMass
section
open MeasureTheory ProbabilityTheory Complex Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace BetaSplit

lemma pulse_mass {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (∫ v in Ioi (0:ℝ), pulse p x v).re = Real.pi/Real.Gamma (1+p)*posPower p x := by
  let f := fun u => gammaSymbol (1+p) u * wave (-x) u
  have hi := direct_int (gamma_abs hp) (-x)
  have hsym (v : ℝ) : f v = conj (f (-v)) := by
    simp [f,gamma_sym (1+p) (by linarith) v,wave,←exp_conj]
  have hd : direct (gammaSymbol (1+p)) (-x) =
      (∫ v in Ioi (0:ℝ), f (-v)) + conj (∫ v in Ioi (0:ℝ), f (-v)) := by
    rw [←integral_conj,integral_comp_neg_Ioi,neg_zero]
    simp only [←hsym]
    rw [←setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
      Iic_union_Ioi,Measure.restrict_univ]
    rfl
  have he : pulse p x = fun v => (Real.exp x:ℂ) * f (-v) := by
    funext v
    rw [pulse,core_gamma,Wline,line,ofReal_one,add_mul,one_mul,exp_add,ofReal_exp]
    simp only [f,wave,ofReal_mul,ofReal_neg,neg_mul_neg]
    rw [show (v:ℂ)*I*x = x*v*I by ring]
    ring
  have hs := congrArg Complex.re (gamma_back hp x)
  rw [back,hd,mul_re,ofReal_im,zero_mul,sub_zero,ofReal_re,add_re,conj_re,ofReal_re] at hs
  rw [he,integral_const_mul,mul_re,ofReal_im,zero_mul,sub_zero,ofReal_re]
  have hx : gammaPDFReal (1+p) 1 x = 1/Real.Gamma (1+p) * posPower p x * Real.exp (-x) := by
    rcases le_or_gt 0 x with h|h
    · simp [gammaPDFReal,if_pos h,posPower,max_eq_left h]
    simp [gammaPDFReal,not_le.mpr h,posPower_zero hp x h.le]
  rw [hx,Real.exp_neg] at hs
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < 1+p)
  field_simp at hs ⊢
  linarith only [hs]

def ratioV (v : ℝ) := -exp (-Wline v)
def packet (p x v : ℝ) := pulse p x v / (1-ratioV v)

lemma ratio_norm (v : ℝ) : ‖ratioV v‖ = Real.exp (-1) := by simp [ratioV,norm_exp,Wre]
lemma ratio_small : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
lemma ratio_ne (v : ℝ) : 1-ratioV v ≠ 0 := by
  intro h
  have he := ratio_norm v
  rw [←sub_eq_zero.mp h,norm_one] at he
  exact ratio_small.ne he.symm

lemma packet_cont (p x : ℝ) : Continuous (packet p x) :=
  (pulse_cont _ _).div (continuous_const.sub (Wcont.neg.cexp.neg)) ratio_ne

lemma packet_norm (p x v : ℝ) :
    ‖packet p x v‖ ≤ ‖core p v‖ * Real.exp x / (1-Real.exp (-1)) := by
  rw [packet,norm_div,pulse_norm]
  apply div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ratio_small)
  simpa only [norm_one,ratio_norm] using norm_sub_norm_le (1:ℂ) (ratioV v)

lemma core_int {p : ℝ} (hp : 0 < p) : Integrable (core p) := by
  simpa only [funext (core_gamma p)] using (gamma_abs hp).comp_neg

lemma packet_int {p : ℝ} (hp : 0 < p) (x : ℝ) : Integrable (packet p x) := by
  exact (((core_int hp).norm.mul_const (Real.exp x)).div_const _).mono'
    (packet_cont _ _).aestronglyMeasurable (Eventually.of_forall (packet_norm _ _))

def packetMass (p x : ℝ) := (∫ v in Ioi (0:ℝ), packet p x v).re

lemma packet_step {p : ℝ} (hp : 0 < p) (x : ℝ) :
    packetMass p x + packetMass p (x-1) = Real.pi/Real.Gamma (1+p)*posPower p x := by
  rw [packetMass,packetMass,←add_re,←integral_add (packet_int hp x).integrableOn
    (packet_int hp (x-1)).integrableOn,←pulse_mass hp]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  have he : pulse p (x-1) v = -ratioV v * pulse p x v := by
    rw [pulse,pulse,ofReal_sub,ofReal_one,mul_sub,mul_one,sub_eq_add_neg,exp_add,ratioV,neg_neg]
    ring
  dsimp only [packet]
  rw [he,←add_div,div_eq_iff (ratio_ne v)]
  ring

end BetaSplit
end
end

-- PacketPositive
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma packet_vanish {p x : ℝ} (hp : 0 < p) (hx : x ≤ 0) : packetMass p x = 0 := by
  have he (n : ℕ) : |packetMass p (x-n)| = |packetMass p x| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := packet_step hp (x-n)
      rw [posPower_zero hp _ (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]),mul_zero] at h
      rw [Nat.cast_succ,←sub_sub,eq_neg_of_add_eq_zero_right h,abs_neg,ih]
  let C := ∫ v in Ioi (0:ℝ), ‖core p v‖
  have h' : Tendsto (fun n : ℕ => x-(n:ℝ)) atTop atBot := by
    apply tendsto_atBot.mpr
    intro a
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (x-a))] with n hn
    linarith
  have ht := (Real.tendsto_exp_atBot.comp h').const_mul C
  have hu := ht.div_const (1-Real.exp (-1))
  rw [mul_zero,zero_div] at hu
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hu
  refine Eventually.of_forall fun n => ?_
  rw [←he n,packetMass]
  apply (abs_re_le_norm _).trans
  have hi : IntegrableOn (fun v => ‖core p v‖*Real.exp (x-n)/(1-Real.exp (-1))) (Ioi (0:ℝ)) :=
    (((core_int hp).norm.mul_const _).div_const _).integrableOn
  apply (norm_integral_le_of_norm_le hi (Eventually.of_forall (packet_norm p (x-n)))).trans_eq
  rw [integral_div,integral_mul_const]
  rfl

theorem packet_positive {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) : 0 < packetMass p x := by
  let c := Real.pi/Real.Gamma (1+p)
  have hc : 0 < c := by unfold c;positivity
  have hh := power_profile_pos hp (fun y => packetMass p y / c)
    (fun y hy => by rw [packet_vanish hp hy,zero_div])
    (fun y hy => by
      rw [←add_div,packet_step hp,posPower,max_eq_left hy.le]
      exact mul_div_cancel_left₀ _ hc.ne') x hx
  simpa only [div_mul_cancel₀ _ hc.ne'] using mul_pos hh hc

def termPulse (p x : ℝ) (j : ℕ) (v : ℝ) := (-1:ℂ)^j * pulse p (x-j) v

lemma pulse_series {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasSum (fun j : ℕ => ∫ v in Ioi (1:ℝ), termPulse p x j v)
      (∫ v in Ioi (1:ℝ), packet p x v) := by
  have he (j : ℕ) (v : ℝ) : termPulse p x j v = pulse p x v * ratioV v ^ j := by
    rw [termPulse,pulse,pulse,ratioV,ofReal_sub,ofReal_natCast,mul_sub,
      sub_eq_add_neg,exp_add,neg_eq_neg_one_mul (exp _),mul_pow,←exp_nat_mul,
      mul_neg,mul_comm (j:ℂ)]
    ring
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-1)).le ratio_small
  apply hasSum_integral_of_dominated_convergence
    (fun j : ℕ => fun v => ‖pulse p x v‖ * Real.exp (-1)^j)
  · intro j
    exact (continuous_const.mul (pulse_cont p (x-j))).aestronglyMeasurable
  · intro j
    exact Eventually.of_forall fun v => by rw [he,norm_mul,norm_pow,ratio_norm]
  · exact Eventually.of_forall fun v => hs.mul_left _
  · simp only [tsum_mul_left]
    exact ((pulse_int hp x).norm.mul_const _).integrableOn
  exact Eventually.of_forall fun v => by
    simp only [he,packet,div_eq_mul_inv]
    exact (hasSum_geometric_of_norm_lt_one ((ratio_norm v).trans_lt ratio_small)).mul_left _

end BetaSplit
end
end

-- ProfileChange
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def scaledSymbol (F : ℂ → ℂ) (h r v : ℝ) :=
  (↑(h^(r+1)):ℂ) * F ((h:ℂ)*Wline v)
def viewed (F : ℂ → ℂ) (h r s : ℝ) (m : ℕ) (v : ℝ) :=
  (↑(1-v/((m:ℝ)/h)):ℂ)*scaledSymbol F h r v*exp (Wline v * ↑(h*s))
def viewedCut (F : ℂ → ℂ) (h r s : ℝ) (m : ℕ) :=
  (Ioc (1/h) ((m:ℝ)/h)).indicator (viewed F h r s m)

lemma Wstretch (h v : ℝ) : (h:ℂ)*Wline v = (h:ℂ)+line (h*v) 0 := by
  simp [Wline,line,mul_assoc,mul_add]

lemma profile_change (F : ℂ → ℂ) {h : ℝ} (hh : 0 < h) (r s : ℝ) {m : ℕ} (hm : 1 ≤ (m:ℝ)) :
    (∫ v : ℝ, viewedCut F h r s m v) =
      (↑(h^r):ℂ)*(Real.exp (h*s):ℂ)*profile F h s m := by
  let f := fun y => windowLine (fun z => F ((h:ℂ)+z)) s 1 m (line y 0)
  have he := intervalIntegral.integral_comp_mul_left (a:=1/h) (b:=(m:ℝ)/h) f hh.ne'
  rw [mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne',real_smul,ofReal_inv] at he
  have hh' := ofReal_ne_zero.mpr hh.ne'
  have hh0 : profile F h s m = (h:ℂ) * ∫ v in (1/h)..((m:ℝ)/h), f (h*v) := by
    rw [he,mul_inv_cancel_left₀ hh'];rfl
  rw [viewedCut,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le
    (div_le_div_of_nonneg_right hm hh.le),hh0,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  have h1 : 1+(↑(1:ℝ):ℂ)*I*line (h*v) 0/m = ↑(1-v/((m:ℝ)/h)) := by
    simp only [line,ofReal_zero,zero_add,ofReal_mul,ofReal_one,one_mul,ofReal_sub,ofReal_div,
      ofReal_natCast,div_div_eq_mul_div]
    linear_combination ((h:ℂ)*v/m)*Complex.I_sq
  have h2 : Wline v*↑(h*s) = ↑(h*s)+line (h*v) 0*(s:ℂ) := by
    rw [ofReal_mul,←mul_assoc,mul_comm _ (h:ℂ),Wstretch,add_mul]
  simp only [viewed,f,windowLine,damp,scaledSymbol,Wstretch,h1,h2,exp_add,ofReal_exp,
    Real.rpow_add_one hh.ne']
  simp only [ofReal_mul]
  ring

lemma high_meas (p q : ℝ) (n j : ℕ) : Measurable (highTerm p q n j) := by
  have hc := corr_meas p q n
  have hl := Lroot_meas p q (size n)
  have hr := Lroot_meas q p (size n)
  unfold highTerm
  fun_prop

lemma viewed_meas {F : ℂ → ℂ} (hf : Measurable F) (h r s : ℝ) (m : ℕ) :
    AEStronglyMeasurable (viewedCut F h r s m) := by
  apply Measurable.aestronglyMeasurable
  apply Measurable.indicator _ measurableSet_Ioc
  have hw := Wcont.measurable
  unfold viewed scaledSymbol
  fun_prop

end BetaSplit
end
end

-- ProfileLimit
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

theorem profile_limit {F : ℕ → ℂ → ℂ} {h r s : ℕ → ℝ} {m : ℕ → ℕ} {p a x : ℝ}
    (hp : 0 < p) (_ha : 0 ≤ a)
    (hh : ∀ᶠ i in atTop, 0 < h i) (ha' : Tendsto (fun i => 1/h i) atTop (𝓝 a))
    (hm : ∀ᶠ i in atTop, 1 ≤ (m i:ℝ))
    (hm' : Tendsto (fun i => (m i:ℝ)/h i) atTop atTop)
    (hs : Tendsto (fun i => h i*s i) atTop (𝓝 x))
    (hf : ∀ i, Measurable (F i))
    (hb : ∀ᶠ i in atTop, ∀ v : ℝ, 1/h i < v →
      ‖scaledSymbol (F i) (h i) (r i) v‖ ≤ Real.exp 3 * ‖Wline v‖^(-(p/2)-1))
    (hl : ∀ v : ℝ, a < v → Tendsto (fun i => scaledSymbol (F i) (h i) (r i) v)
      atTop (𝓝 (core p v))) :
    Tendsto (fun i => (↑(h i^r i):ℂ)*(Real.exp (h i*s i):ℂ) * profile (F i) (h i) (s i) (m i))
      atTop (𝓝 (∫ v in Ioi a, pulse p x v)) := by
  let g := fun i => viewedCut (F i) (h i) (r i) (s i) (m i)
  have he : Tendsto (fun i => ∫ v : ℝ, g i v) atTop
      (𝓝 (∫ v : ℝ, (Ioi a).indicator (pulse p x) v)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun v => Real.exp 3 * ‖Wline v‖^(-(p/2)-1)*Real.exp (x+1))
      (Eventually.of_forall fun i => viewed_meas (hf i) _ _ _ _)
      _ (((wall_abs (by linarith : 0 < p/2)).const_mul _).mul_const _)
    swap
    · filter_upwards [hh,hb,hs.eventually (ge_mem_nhds (by linarith : x < x+1))] with i hi hB hS
      apply Eventually.of_forall
      intro v
      by_cases hv : v ∈ Ioc (1/h i) ((m i:ℝ)/h i)
      · have hv0 : 0 < v := (one_div_pos.mpr hi).trans hv.1
        have hw : |1-v/((m i:ℝ)/h i)| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one (hv0.trans_le hv.2)).mpr hv.2))]
          exact sub_le_self _ (by positivity)
        rw [viewedCut, indicator_of_mem hv,viewed,norm_mul,norm_mul,norm_real,
          Real.norm_eq_abs,norm_exp,mul_re,Wre,one_mul,ofReal_im,mul_zero,sub_zero,ofReal_re]
        exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (hB v hv.1))
          (Real.exp_le_exp.mpr hS) (by positivity) (by positivity)
      rw [viewedCut, indicator_of_notMem hv,norm_zero]
      positivity
    filter_upwards [volume.ae_ne a] with v hv
    rcases hv.lt_or_gt with hv|hv
    · rw [indicator_of_notMem (show v ∉ Ioi a from not_lt.mpr hv.le)]
      apply tendsto_const_nhds.congr'
      filter_upwards [ha'.eventually (lt_mem_nhds hv)] with i hi
      exact (indicator_of_notMem (show v ∉ Ioc (1/h i) ((m i:ℝ)/h i) from
        fun e => (show v < 1/h i from hi).not_ge e.1.le) _).symm
    rw [indicator_of_mem (show v ∈ Ioi a from hv),pulse]
    have hu := (tendsto_const_nhds (x:=v) |>.div_atTop hm').const_sub 1
    have ht := (hu.ofReal.mul (hl v hv)).mul (hs.ofReal.const_mul (Wline v)).cexp
    rw [sub_zero,ofReal_one,one_mul] at ht
    apply ht.congr'
    filter_upwards [ha'.eventually (gt_mem_nhds hv),hm'.eventually (eventually_ge_atTop v)]
      with i hi hi'
    rw [viewedCut,indicator_of_mem (show v ∈ Ioc (1/h i) ((m i:ℝ)/h i) from ⟨hi,hi'⟩)];rfl
  rw [integral_indicator measurableSet_Ioi] at he
  apply he.congr'
  filter_upwards [hh,hm] with i hi hm
  exact profile_change _ hi _ _ hm

end BetaSplit
end
end

-- ScaleLimit
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma lead_scaled_eq {p q h : ℝ} {n : ℕ} (hh : 0 < h) (v : ℝ)
    (hu : U p q (kC n*((h:ℂ)*Wline v)) ≠ 0) :
    scaledSymbol (highTerm p q n 0) h (edgeExponent p n) v =
    exp (-correction p q n ((h:ℂ)*Wline v)) / Wline v *
      exp ((1-(kC n)⁻¹)* (-(p:ℂ)*log (Wline v) +
        log (U p q (kC n*((h:ℂ)*Wline v))))) := by
  have hh' := ofReal_ne_zero.mpr hh.ne'
  have hk : 1 ≤ size n := by unfold size;omega
  have he : (↑(edgeExponent p n):ℂ) = (p:ℂ)*(1-(kC n)⁻¹) := by
    simp [edgeExponent,width,kC]
  rw [scaledSymbol,highTerm,pow_zero,one_mul,Nat.sub_zero,
    root_exp _ _ _ _ (mul_ne_zero hh' (Wne _)) hu,←exp_nat_mul,Nat.cast_sub hk,
    Nat.cast_one,rootArg,log_ofReal_mul hh (Wne _),
    Real.rpow_add_one hh.ne',Real.rpow_def_of_pos hh,ofReal_mul,ofReal_exp,
    ofReal_mul,he,ofReal_log hh.le]
  rw [show (size n:ℂ) = kC n from rfl]
  have ha (a b c : ℂ) :
      (kC n-1)*((-(p:ℂ)*(a+b)+c)*(kC n)⁻¹) =
        -(a*(p*(1-(kC n)⁻¹)))+(1-(kC n)⁻¹)*(-(p:ℂ)*b+c) := by
    have := kC_ne n
    field_simp;ring
  rw [ha,exp_add,exp_neg]
  have := Wne v
  field_simp
  rw [←exp_add,add_neg_cancel,exp_zero]

lemma lead_scaled_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {h : ℕ → ℝ} (hh : ∀ᶠ k in atTop, 1 ≤ h k) {v : ℝ} (hv : ∀ᶠ k in atTop, 1/h k < v) :
    Tendsto (fun k => scaledSymbol (highTerm p q (i k) 0) (h k) (edgeExponent p (i k)) v)
      atTop (𝓝 (core p v)) := by
  let z := fun k => (↑(h k):ℂ)*Wline v
  have hz : ∀ᶠ k in atTop, 1 < |(z k).im| := by
    filter_upwards [hh,hv] with k hk hv
    apply lt_of_lt_of_le _ (le_abs_self _)
    simp only [z,mul_im,ofReal_re,ofReal_im,Wim,zero_mul,add_zero]
    rw [mul_comm]
    exact (div_lt_iff₀ (one_pos.trans_le hk)).mp hv
  have hf : Tendsto (fun k => kC (i k)*z k) atTop (Bornology.cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop_mono' _ _ (width_tendsto.comp hi)
    filter_upwards [hz] with k hk
    rw [norm_mul,k_norm]
    exact le_mul_of_one_le_right (wp _).le (hk.le.trans (abs_im_le_norm _))
  obtain ⟨C,_,hc⟩ := jump_data hp hq
  have hd : Tendsto (fun k => correction p q (i k) (z k)) atTop (𝓝 0) := by
    have he := ((div_width C).comp hi).const_mul 4
    rw [mul_zero] at he
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hi.eventually hc,hz] with k h1 h2
    exact outer_growth h1 h2
  have hu := (U_limit hp hq).comp hf
  have h1 := (hd.neg.cexp.div_const (Wline v)).mul
    (((kC_inv.comp hi).const_sub 1).mul ((hu.clog one_mem_slitPlane).const_add
      (-(p:ℂ)*log (Wline v)))).cexp
  rw [neg_zero,exp_zero,log_one,add_zero,sub_zero,one_mul,one_div,inv_mul_eq_div,
    mul_comm (-(p:ℂ)),←cpow_def_of_ne_zero (Wne _)] at h1
  apply h1.congr'
  filter_upwards [hh,hu.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))] with k hk hu
  rw [mul_comm (log (Wline v)) (-(p:ℂ))]
  exact (lead_scaled_eq (one_pos.trans_le hk) v hu).symm

lemma fixed_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {v : ℝ} (hv : 1 < v) (j : ℕ) :
    Tendsto (fun n => highTerm p q n j (Wline v)) atTop (𝓝 (core p v)) := by
  have h0 : Tendsto (fun n => highTerm p q n 0 (Wline v)) atTop (𝓝 (core p v)) := by
    simpa only [scaledSymbol,id_eq,Real.one_rpow,ofReal_one,one_mul] using
      lead_scaled_limit hp hq tendsto_id (h:=fun _ => 1) (by simp) (v:=v) (by simp [hv])
  have hl := left_limit hp hq (Wne v)
  have hr := left_limit hq hp (neg_ne_zero.mpr (Wne v))
  have he := h0.mul ((hr.div hl one_ne_zero).pow j)
  rw [div_one,one_pow,mul_one] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop j,hl.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))]
    with n hn hu
  have hk : size n-1-j+j = size n-1 := by unfold size;omega
  simp only [Pi.div_apply]
  rw [highTerm,highTerm,pow_zero,one_mul,Nat.sub_zero,div_pow]
  conv_lhs => rw [←hk,pow_add]
  field_simp

end BetaSplit
end
end

-- TwoProfiles
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma decay_zero (p q : ℝ) (n : ℕ) : -decayIndex p q n 0 = edgeExponent p n := by
  have h : 1 ≤ size n := by unfold size; omega
  rw [decayIndex,edgeExponent,Nat.sub_zero,Nat.cast_sub h,Nat.cast_one,Nat.cast_zero,
    show (size n:ℝ) = width n from rfl]
  have := wp n
  field_simp;ring

lemma scaled_major {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ h : ℝ, 0 < h → ∀ v : ℝ, 1/h < v →
      ‖scaledSymbol (highTerm p q n j) h (-decayIndex p q n j) v‖ ≤
        Real.exp 3 * ‖Wline v‖^(-(p/2)-1) := by
  filter_upwards [high_bound hp.le hq,eventually_ge_atTop j] with n hb hn
  have hj : j < size n := by unfold size;omega
  have hw := wp n
  have he : decayIndex p q n j ≤ -(p/2) := by
    have hk : width n/2 ≤ ↑(size n-1-j) := by
      have h : size n ≤ 2*(size n-1-j) := by unfold size;omega
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
      unfold width;exact_mod_cast h
    rw [decayIndex]
    apply le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hq hw.le)) (by positivity)))
    rw [neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,le_div_iff₀ hw]
    nlinarith
  intro h hh v hv
  have hz : 1 ≤ |((h:ℂ)*Wline v).im| := by
    simp only [mul_im,Wim,ofReal_im,ofReal_re,zero_mul,add_zero]
    rw [mul_comm]
    exact ((div_lt_iff₀ hh).mp hv).le.trans (le_abs_self _)
  rw [scaledSymbol,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left (hb j hj _ hz) (by positivity)).trans
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hh,Real.mul_rpow hh.le (norm_nonneg _),
    mul_left_comm,←mul_assoc (h^(-decayIndex p q n j+1)),←Real.rpow_add hh,show -decayIndex p q n j+1+
      (decayIndex p q n j-1)=0 by ring,Real.rpow_zero,one_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Wnorm v)
    (by linarith)) (Real.exp_pos _).le

lemma edge_profile {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {i m : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {h t : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (ht : ∀ k, h k*t k = 1) (hm : ∀ᶠ k in atTop, 1 ≤ (m k:ℝ))
    (hv : Tendsto (fun k => (m k:ℝ)/h k) atTop atTop) :
    Tendsto (fun k => (↑(h k ^ edgeExponent p (i k)):ℂ) *
      tiltTerm p q (i k) 0 (h k) (t k) (m k))
      atTop (𝓝 (∫ v in Ioi (0:ℝ), pulse p 1 v)) := by
  have ha : Tendsto (fun k => 1/h k) atTop (𝓝 0) := by simp only [one_div];exact hh.inv_tendsto_atTop
  have he := profile_limit (r:=fun k => edgeExponent p (i k)) (s:=t) hp le_rfl
    (hh.eventually (eventually_gt_atTop 0)) ha hm hv
    (by simp only [ht];exact tendsto_const_nhds : Tendsto (fun k => h k*t k) atTop (𝓝 1))
    (fun k => high_meas p q (i k) 0)
    (by
      filter_upwards [hi.eventually (scaled_major hp hq 0),hh.eventually (eventually_gt_atTop 0)]
        with k hb hk
      rw [←decay_zero p q]
      exact hb _ hk)
    (fun v hv => lead_scaled_limit hp.le hq hi (hh.eventually (eventually_ge_atTop 1))
      (ha.eventually (gt_mem_nhds hv)))
  simpa only [tiltTerm,Nat.cast_zero,sub_zero,pow_zero,one_mul,mul_assoc] using he

lemma term_local {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {i m : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) (hm : Tendsto m atTop atTop) {t : ℕ → ℝ} {x : ℝ}
    (ht : Tendsto t atTop (𝓝 x)) (j : ℕ) :
    Tendsto (fun k => tiltTerm p q (i k) j 1 (t k) (m k)) atTop
      (𝓝 (∫ v in Ioi (1:ℝ), termPulse p x j v)) := by
  have hv : Tendsto (fun k => (m k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have he := profile_limit (h:=fun _ => 1) (r:=fun k => -decayIndex p q (i k) j)
    (s:=fun k => t k-j) (x:=x-j) (a:=1) (m:=m) hp zero_le_one
    (Eventually.of_forall fun _ => one_pos) (by simp) (hv.eventually (eventually_ge_atTop 1))
    (by simpa) (by simpa using ht.sub_const (j:ℝ)) (fun k => high_meas p q (i k) j)
    (by
      filter_upwards [hi.eventually (scaled_major hp hq j)] with k hk
      exact hk _ one_pos)
    (fun v hv => by simpa [scaledSymbol,Function.comp_def] using (fixed_limit hp.le hq hv j).comp hi)
  have hf := (((rho_complex p q).comp hi).neg.pow j).mul he
  simp only [termPulse,integral_const_mul,tiltTerm,ofReal_mul,ofReal_pow,ofReal_neg,mul_assoc,one_mul]
  simpa only [Function.comp_def,Real.one_rpow,ofReal_one,one_mul,mul_assoc] using hf

end BetaSplit
end
end

-- LocalHigh
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def geoFactor := Real.exp (-(1/4))
lemma geo_pos : 0 < geoFactor := Real.exp_pos _
lemma geo_sum : Summable (fun j : ℕ => geoFactor^j) :=
  summable_geometric_of_lt_one geo_pos.le (Real.exp_lt_one_iff.mpr (by norm_num))

lemma exp_weight {p q : ℝ} {n j : ℕ} (hr : rho p q n ≤ Real.exp (1/4))
    {h : ℝ} (hh : 1 ≤ h) (t : ℝ) :
    tailWeight p q n j h t ≤ Real.exp (h*t) * Real.exp (-(1/2)*h*j) * geoFactor^j := by
  have hu := rho_pos p q n
  apply (div_le_self (by positivity : 0 ≤ rho p q n^j*Real.exp (h*(t-j)))
    (by simp : 1 ≤ 1+|t-(j:ℝ)|)).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hr j) (Real.exp_pos _).le).trans
  rw [geoFactor,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,
    ←Real.exp_add,Real.exp_le_exp]
  nlinarith [(Nat.cast_nonneg (α:=ℝ) j)]

lemma high_local_limit {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {i m : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) (hm : Tendsto m atTop atTop) {t : ℕ → ℝ} {x : ℝ}
    (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun k => ∑ j ∈ Finset.range (size (i k)), tiltTerm p q (i k) j 1 (t k) (m k))
      atTop (𝓝 (∫ v in Ioi (1:ℝ), packet p x v)) := by
  let f (k j : ℕ) := if j < size (i k) then tiltTerm p q (i k) j 1 (t k) (m k) else 0
  have he (k : ℕ) : ∑' j, f k j =
      ∑ j ∈ Finset.range (size (i k)), tiltTerm p q (i k) j 1 (t k) (m k) := by
    rw [tsum_eq_sum (s:=Finset.range (size (i k))) (fun j hj => if_neg (by simpa using hj))]
    exact Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj))
  simp_rw [←he]
  rw [←(pulse_series hp x).tsum_eq]
  have hc : 0 < profConst p := by unfold profConst;positivity
  apply tendsto_tsum_of_dominated_convergence
    (geo_sum.mul_left (profConst p*Real.exp (x+1)))
  · intro j
    apply (term_local hp hq hi hm ht j).congr'
    filter_upwards [hi.eventually (eventually_ge_atTop j)] with k hk
    exact (if_pos (show j < size (i k) by unfold size;omega)).symm
  have hr := (rho_lim p q).eventually (ge_mem_nhds (Real.one_lt_exp_iff.mpr
    (by norm_num : (0:ℝ) < 1/4)))
  filter_upwards [hi.eventually (term_bound hp hq),hi.eventually hr,ht.eventually
    (ge_mem_nhds (by linarith : x < x+1)),(width_tendsto.comp hi).eventually
      (eventually_ge_atTop (2*(x+1))),hm.eventually (eventually_ge_atTop 1)] with k hb hr ht hw hm
  intro j
  have ha := geo_pos
  by_cases hj : j < size (i k)
  · rw [show f k j = _ from if_pos hj]
    apply (hb j hj _ _ (by change 2*(x+1) ≤ width (i k) at hw;linarith)
      _ (by exact_mod_cast hm)).trans
    rw [mul_assoc (profConst p)]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply (exp_weight (j:=j) hr le_rfl (t k)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  rw [show f k j = 0 from if_neg hj,norm_zero]
  positivity

def edgeTailC (p : ℝ) := profConst p * Real.exp 1 * ∑' j : ℕ, geoFactor^j

lemma high_edge_error {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ h t : ℝ, 1 ≤ h → h*t = 1 → t ≤ width n/2 → ∀ m : ℕ, 1 ≤ (m:ℝ) →
      ‖(∑ j ∈ Finset.range (size n), tiltTerm p q n j h t m) - tiltTerm p q n 0 h t m‖ ≤
        edgeTailC p * Real.exp (-(1/2)*h) := by
  filter_upwards [term_bound hp hq,(rho_lim p q).eventually
    (ge_mem_nhds (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1/4)))] with n hb hr
  intro h t hh ht ht' m hm
  have hc : 0 < profConst p := by unfold profConst;positivity
  have hg := geo_pos
  have hn : 0 ∈ Finset.range (size n) := by simp [size]
  rw [←Finset.sum_erase_eq_sub hn]
  apply (norm_sum_le _ _).trans
  have hu (j : ℕ) (hj : j ∈ (Finset.range (size n)).erase 0) :
      ‖tiltTerm p q n j h t m‖ ≤
        (profConst p*Real.exp 1*Real.exp (-(1/2)*h))*geoFactor^j := by
    obtain ⟨hj,hj'⟩ := Finset.mem_erase.mp hj
    have hj1 : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    apply (hb j (Finset.mem_range.mp hj') h t ht' m hm).trans
    rw [mul_assoc (profConst p*_),mul_assoc (profConst p),←mul_assoc (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply (exp_weight hr hh t).trans
    rw [ht]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    nlinarith
  apply (Finset.sum_le_sum hu).trans
  rw [←Finset.mul_sum,mul_right_comm,edgeTailC]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (geo_sum.sum_le_tsum _ fun _ _ => by positivity) (by positivity)) (by positivity)

end BetaSplit
end
end

-- LocalLow
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma Wadd (v : ℝ) : (↑(1:ℝ):ℂ)+line v 0 = Wline v := by simp [Wline,line]

lemma tip_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n => tip p q n z) atTop (𝓝 (z^(-(p:ℂ))/z)) := by
  have hu := ((U_scaled hp hq hz).const_mul (z^(-(p:ℂ)))).div_const z
  rw [mul_one] at hu
  exact hu

lemma receding_tip (p q v : ℝ) :
    Tendsto (fun n => (rho p q n:ℂ)^size n * exp (-(kC n)*Wline v)) atTop (𝓝 0) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (1/2)
    (by norm_num : (0:ℝ)<1/2)).comp width_tendsto
  simp only [Function.comp_def,Real.rpow_zero,one_mul] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [(rho_lim p q).eventually
    (ge_mem_nhds (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1/2)))] with n hn
  rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos _ _ _),
    norm_exp,show (-(kC n)*Wline v).re = -width n by simp [mul_re,kC,Wre,width]]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rho_pos _ _ _).le hn (size n))
    (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_nat_mul,←Real.exp_add,show (size n:ℝ) = width n from rfl]
  congr 1;ring

lemma lap_local {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun n => betaLap p q n (Wline v)) atTop (𝓝 (core p v)) := by
  have he := (tip_limit hp hq (Wne v)).add
    ((receding_tip p q v).mul (tip_limit hq hp (neg_ne_zero.mpr (Wne v))))
  rw [zero_mul,add_zero] at he
  apply he.congr'
  filter_upwards [twoTips_sector hp hq] with n hn
  exact (hn (Wline v) (by rw [Wre];exact (div_lt_one (wp n)).mpr (width_gt n))
    (by rwa [Wim])).symm

lemma B_local {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => liftB p q n (Wline v)) atTop (𝓝 (core p v / (1-ratioV v))) := by
  have h : |(Wline v).im| ≤ 1 := by rw [Wim,abs_of_pos hv.1];exact hv.2
  have ha : Tendsto (fun n => insideA p q n (Wline v)) atTop (𝓝 (1-ratioV v)) := by
    rw [ratioV,sub_neg_eq_add]
    exact inside_limit hp hq tendsto_id tendsto_const_nhds (fun _ => h)
  simp only [liftB,if_neg h.not_gt]
  exact (lap_local hp hq hv.1).div ha (ratio_ne _)

lemma B_local_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ v ∈ Ioc (0:ℝ) 1, ‖liftB p q n (Wline v)‖ ≤ C := by
  obtain ⟨D,hD,hd⟩ := beta_sector_bound hp hq (by linarith : 4*0 ≤ p)
  have hc := tipC_pos p q
  refine ⟨(tipC p q+D)/(1/2),by positivity,?_⟩
  filter_upwards [hd,short_disk_lower hp hq 2] with n hb ha
  intro v hv
  have h : |(Wline v).im| ≤ 1 := by rw [Wim,abs_of_pos hv.1];exact hv.2
  have hu := ha (Wline v) ((norm_le_abs_re_add_abs_im _).trans (by rw [Wre,abs_one];linarith)) h
  have he := hb 1 one_pos (Wline v) (by simp [tilt,Wre])
    (by rw [Wre];exact (div_lt_one (wp n)).mpr (width_gt n)) (by rw [Wim];exact hv.1)
  rw [Real.one_rpow,mul_one] at he
  rw [liftB,if_neg h.not_gt,norm_div]
  apply div_le_div₀ (by positivity) _ (by norm_num) hu
  exact (le_mul_of_one_le_right (norm_nonneg _) (Wnorm _)).trans
    (he.trans (add_le_add_left (mul_le_of_le_one_right hc.le
      (Real.rpow_le_one_of_one_le_of_nonpos (Wnorm _) (neg_nonpos.mpr hp))) _))

lemma low_local_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {t : ℕ → ℝ} {x : ℝ} (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun k => tiltLow p q (i k) 1 (t k)) atTop
      (𝓝 (∫ v in Ioc (0:ℝ) 1, packet p x v).re) := by
  obtain ⟨C,_,hc⟩ := B_local_bound hp hq
  let g (k : ℕ) (v : ℝ) := liftB p q (i k) (Wline v)*exp (Wline v*t k)
  have he : Tendsto (fun k => ∫ v in Ioc (0:ℝ) 1, g k v) atTop
      (𝓝 (∫ v in Ioc (0:ℝ) 1, packet p x v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C*Real.exp (x+1))
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hi.eventually (entire_factors hp hq)] with k hk
      exact ((hk.2.1.continuous.comp Wcont).mul
        ((Wcont.mul continuous_const).cexp)).aestronglyMeasurable
    · filter_upwards [hi.eventually hc,ht.eventually (ge_mem_nhds (by linarith : x < x+1))]
        with k hk hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      dsimp only [g]
      rw [norm_mul,norm_exp,mul_re,Wre,one_mul,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact mul_le_mul (hk _ hv) (Real.exp_le_exp.mpr hu) (by positivity)
        ((norm_nonneg _).trans (hk _ hv))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [packet,pulse,mul_div_right_comm]
    exact ((B_local hp hq hv).comp hi).mul (ht.ofReal.const_mul (Wline v)).cexp
  apply ((continuous_re.tendsto _).comp he).congr
  intro k
  have hu : (∫ v in Ioc (0:ℝ) 1, g k v) =
      (Real.exp (t k):ℂ)*lowPiece (liftB p q (i k)) 1 (t k) := by
    rw [lowPiece,intervalIntegral.integral_of_le zero_le_one,←integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [g,damp,←Wadd,add_mul,ofReal_one,one_mul,exp_add,ofReal_exp]
    ring
  simp only [Function.comp_apply,hu,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,tiltLow,one_mul]

end BetaSplit
end
end

-- LocalPositive
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def tiltedTotal (p q : ℝ) (n : ℕ) (h t : ℝ) (m : ℕ) :=
  tiltLow p q n h t + (∑ j ∈ Finset.range (size n), tiltTerm p q n j h t m).re

lemma total_tends {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∀ h : ℝ, 0 ≤ h → ∀ t ∈ Ioo (0:ℝ) (width n-1),
      Tendsto (tiltedTotal p q n h t) atTop (𝓝 (Real.pi*bDens p q n t)) := by
  filter_upwards [tilt_formula hp hq] with n hn
  intro h hh t ht
  have he := (hn h hh t ht).const_add (tiltLow p q n h t)
  rw [add_sub_cancel] at he
  exact he

lemma local_total {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {i m : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) (hm : Tendsto m atTop atTop) {t : ℕ → ℝ} {x : ℝ}
    (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun k => tiltedTotal p q (i k) 1 (t k) (m k)) atTop (𝓝 (packetMass p x)) := by
  have hd : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext; simp
  have hu : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := disjoint_left.mpr
    (fun v ha hb => (show 1 < v from hb).not_ge ha.2)
  rw [packetMass,←hd,setIntegral_union hu measurableSet_Ioi
    (packet_int hp x).integrableOn (packet_int hp x).integrableOn,add_re]
  exact (low_local_limit hp.le hq hi ht).add
    ((continuous_re.tendsto _).comp (high_local_limit hp hq hi hm ht))

lemma diagonal_nonnegative {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {t h : ℕ → ℝ}
    (ht : ∀ k, t k ∈ Ioo (0:ℝ) (width (i k)-1)) (hh : ∀ k, 0 < h k)
    (hb : ∀ k, bDens p q (i k) (t k) < 0)
    (hf : ∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      Tendsto (fun k => (m k:ℝ)/h k) atTop atTop →
      ∀ᶠ k in atTop, 0 < tiltedTotal p q (i k) (h k) (t k) (m k)) : False := by
  have he (k : ℕ) : ∃ m : ℕ, k ≤ m ∧ (k:ℝ) ≤ (m:ℝ)/h k ∧
      (Tendsto (tiltedTotal p q (i k) (h k) (t k)) atTop
        (𝓝 (Real.pi*bDens p q (i k) (t k))) → tiltedTotal p q (i k) (h k) (t k) m < 0) := by
    have hu : ∀ᶠ m : ℕ in atTop,
        Tendsto (tiltedTotal p q (i k) (h k) (t k)) atTop
          (𝓝 (Real.pi*bDens p q (i k) (t k))) → tiltedTotal p q (i k) (h k) (t k) m < 0 := by
      by_cases he : Tendsto (tiltedTotal p q (i k) (h k) (t k)) atTop
          (𝓝 (Real.pi*bDens p q (i k) (t k)))
      · exact (he.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg Real.pi_pos (hb k)))).mono
          fun _ hx _ => hx
      exact Eventually.of_forall fun _ h => (he h).elim
    apply Eventually.exists (f:=atTop)
    filter_upwards [eventually_ge_atTop k, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (k*h k)),hu] with m h1 h2 h3
    exact ⟨h1,(le_div_iff₀ (hh k)).mpr h2,h3⟩
  choose m hm hu hneg using he
  obtain ⟨k,hk,hk'⟩ := ((hf m (tendsto_atTop_mono hm tendsto_id)
    (tendsto_atTop_mono hu tendsto_natCast_atTop_atTop)).and
      (hi.eventually (total_tends hp hq))).exists
  exact hk.not_ge (hneg k (hk' _ (hh k).le _ (ht k))).le

theorem local_nonnegative {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {t : ℕ → ℝ} {x : ℝ} (hx : 0 < x) (ht : Tendsto t atTop (𝓝 x))
    (ht' : ∀ k, t k ∈ Ioo (0:ℝ) (width (i k)-1))
    (hb : ∀ k, bDens p q (i k) (t k) < 0) : False := by
  apply diagonal_nonnegative hp hq hi ht' (h:=fun _ => 1) (fun _ => one_pos) hb
  exact fun _ hm _ => (local_total hp hq hi hm ht).eventually (lt_mem_nhds (packet_positive hp hx))

end BetaSplit
end
end

-- InnerRefined
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

def ellC := 1+Real.log 3+Real.pi
lemma ellC_ge : 1 ≤ ellC := by
  unfold ellC;linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3),Real.pi_pos]

lemma t_refined {p q : ℝ} (hp : 0 ≤ p) {n : ℕ} (hn : p ≤ width n) (hu : rad p q n < 1/4)
    {z : ℂ} (hz : |z.im| ≤ 1) (h : 1 ≤ z.re) :
    ‖(Tmodel p q n (ell z))⁻¹‖ ≤ Real.exp 1*ellC*z.re^(p/width n) := by
  have hw := ell_lower (by linarith : |z.im| ≤ 5/4)
  have hx := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hw
  have hc := zero_lt_one.trans_le ellC_ge
  have h0 := zero_lt_one.trans_le h
  have hd : dBound p q n ≤ rad p q n := by
    rw [dBound,rad]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (wp n).le)
    linarith only [mul_nonneg (abs_nonneg p) Real.pi_pos.le]
  have ht := (abs_le.mp (t_real hw p q n)).1
  have he : ‖ell z‖ ≤ ellC*z.re := by
    unfold ellC
    nlinarith [ell_upper hz h0.le,mul_le_mul_of_nonneg_left h
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)),mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have ha := Real.log_le_log hx he
  rw [Real.log_mul hc.ne' h0.ne'] at ha
  have hb := mul_le_mul_of_nonneg_left ha (div_nonneg hp (wp n).le)
  have hl := mul_le_of_le_one_left (Real.log_nonneg ellC_ge) ((div_le_one (wp n)).mpr hn)
  change ‖(exp (modelArg p q n (ell z)))⁻¹‖ ≤ _
  rw [←exp_neg,norm_exp,neg_re,←Real.exp_log hc,Real.rpow_def_of_pos h0,
    ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith

lemma inner_refined {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℂ, |z.im| ≤ 1 → 1 ≤ z.re →
      ‖(insideA p q n z)⁻¹‖ ≤ C*z.re^(p/width n) := by
  have h0 : 0 < Real.cos (1/4) := Real.cos_pos_of_mem_Ioo
    (by constructor <;> linarith [Real.pi_gt_three])
  obtain ⟨D,_,hd⟩ := jump_data hp hq
  have he := (div_width D).const_mul 4
  rw [mul_zero] at he
  have hc := zero_lt_one.trans_le ellC_ge
  refine ⟨(Real.cos (1/4))⁻¹ * (Real.exp 1*ellC) * Real.exp 1,by positivity,?_⟩
  filter_upwards [(rad_lim p q).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (rad_lim q p).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    width_tendsto.eventually (eventually_ge_atTop p),hd,he.eventually (ge_mem_nhds zero_lt_one)]
    with n h1 h2 hn hd he
  intro z hz h
  have hz' : |(-z).im| ≤ 5/4 := by rw [neg_im,abs_neg];linarith
  have ha := (arg_est p q n (ell_lower (by linarith : |z.im| ≤ 5/4))).trans_lt h1
  have hb := (arg_est q p n (ell_lower hz')).trans_lt h2
  have hR := exp_pos_small (show |(-z+modelArg q p n (ell (-z))).im| < 3/2 by
    rw [add_im];exact (abs_add_le _ _).trans_lt (by linarith))
  have hL : Real.cos (1/4)*‖Tmodel p q n (ell z)‖ ≤ ‖Hsum p q n z‖ := by
    apply le_trans _ (re_le_norm _)
    change Real.cos (1/4)*‖exp (modelArg p q n (ell z))‖ ≤
      (exp (modelArg p q n (ell z)) + (rho p q n:ℂ)*exp (-z)*exp (modelArg q p n (ell (-z)))).re
    rw [norm_exp,add_re,mul_assoc,←exp_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_re]
    apply le_add_of_le_of_nonneg _ (mul_pos (rho_pos _ _ _) hR).le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simpa using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) ha.le
  have hu := one_div_le_one_div_of_le (mul_pos h0 (norm_pos_iff.mpr (T_not_zero p q n (ell z)))) hL
  simp only [one_div,mul_inv] at hu
  have hx : ‖(Hsum p q n z)⁻¹‖ ≤ (Real.cos (1/4))⁻¹ * (Real.exp 1*ellC*z.re^(p/width n)) := by
    rw [norm_inv]
    apply hu.trans
    rw [←norm_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left (t_refined hp hn h1 hz h) (inv_pos.mpr h0).le
  have hb : ‖-innerCorr p q n z‖ ≤ 1 := by rw [norm_neg];exact (inner_growth hd hz).trans he
  have := one_pos.trans_le h
  rw [insideA,mul_inv,←exp_neg,norm_mul]
  exact (mul_le_mul hx (exp_norm_le hb) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end BetaSplit
end
end

-- EdgeLow
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma edge_low_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ h : ℝ, 1 ≤ h → ∀ t : ℝ,
      ‖lowPiece (liftB p q n) h t‖ ≤ C*h^(-edgeExponent p n-1) := by
  obtain ⟨D,hD,hd⟩ := beta_sector_bound hp hq (by linarith : 4*0 ≤ p)
  obtain ⟨A,hA,ha⟩ := inner_refined hp hq
  have hc := tipC_pos p q
  refine ⟨(tipC p q + D)*A,by positivity,?_⟩
  filter_upwards [hd,ha] with n hn hh
  intro h hh' t
  have h0 := one_pos.trans_le hh'
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    (intervalIntegrable_const (c:=(tipC p q+D)*A*h^(-edgeExponent p n-1))))
  · rw [intervalIntegral.integral_const,sub_zero,one_smul]
  apply Eventually.of_forall
  intro v hv
  let z := (h:ℂ)+line v 0
  have hr : z.re = h := by simp [z]
  have hi : z.im = v := by simp [z]
  have hz : |z.im| ≤ 1 := by rw [hi,abs_of_pos hv.1];exact hv.2
  have hw : h ≤ ‖z‖ := hr.symm.le.trans (re_le_norm _)
  have he := hn (1/h) (by positivity) z (by simp [hr,tilt])
    (by rw [hr];exact ((div_lt_one (wp n)).mpr (width_gt n)).trans_le hh') (by rw [hi];exact hv.1)
  rw [mul_zero,sub_zero,one_div,Real.inv_rpow h0.le,←Real.rpow_neg h0.le] at he
  have hb : ‖betaLap p q n z‖ ≤ (tipC p q + D)*h^(-p)/h := by
    rw [le_div_iff₀ h0,add_mul]
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (he.trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos h0 hw (neg_nonpos.mpr hp)) hc.le) le_rfl))
  have hu := hh z hz (by rwa [hr])
  rw [hr] at hu
  change ‖liftB p q n z * exp (line v 0*t)‖ ≤ _
  rw [norm_mul,norm_exp,mul_re,line_re,ofReal_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,mul_one,
    liftB,if_neg hz.not_gt,div_eq_mul_inv,norm_mul]
  apply (mul_le_mul hb hu (norm_nonneg _) (by positivity)).trans_eq
  rw [show -edgeExponent p n-1 = -p-1 + p/width n by unfold edgeExponent;ring,
    Real.rpow_add h0,Real.rpow_sub_one h0.ne']
  ring

lemma edge_low_vanish {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {h t : ℕ → ℝ} (hh : Tendsto h atTop atTop) (ht : ∀ k, h k*t k = 1) :
    Tendsto (fun k => h k^edgeExponent p (i k) * tiltLow p q (i k) (h k) (t k)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := edge_low_bound hp hq
  have he := (tendsto_const_nhds (x:=C*Real.exp 1)).div_atTop hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hi.eventually hb,hh.eventually (eventually_ge_atTop 1)] with k hn hk
  have hk' := one_pos.trans_le hk
  rw [tiltLow,ht,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hk' _),
    abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((abs_re_le_norm _).trans (hn _ hk (t k))) (Real.exp_pos _).le) (by positivity)).trans_eq
  rw [Real.rpow_sub_one hk'.ne',Real.rpow_neg hk'.le]
  have hh' := Real.rpow_pos_of_pos hk' (edgeExponent p (i k))
  field_simp

end BetaSplit
end
end

-- EdgePositive
section
open MeasureTheory Complex Set Filter Topology
noncomputable section
namespace BetaSplit

lemma edge_other_terms {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {i m : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {h t : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (ht : ∀ k, h k*t k = 1) (hm : ∀ᶠ k in atTop, 1 ≤ (m k:ℝ)) (hu : ∀ k, t k ≤ width (i k)/2) :
    Tendsto (fun k => (↑(h k^edgeExponent p (i k)):ℂ) *
      ((∑ j ∈ Finset.range (size (i k)), tiltTerm p q (i k) j (h k) (t k) (m k)) -
      tiltTerm p q (i k) 0 (h k) (t k) (m k))) atTop (𝓝 0) := by
  have ht' := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1/2)
    (by norm_num : (0:ℝ) < 1/2)).comp hh).const_mul (edgeTailC p)
  rw [mul_zero] at ht'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hi.eventually (high_edge_error hp hq),hm,hh.eventually (eventually_ge_atTop 1)]
    with k hn hm hk
  have hw := wp (i k)
  have hh0 := one_pos.trans_le hk
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hh0 _)]
  have he := hn _ _ hk (ht k) (hu k) _ hm
  have hr : edgeExponent p (i k) ≤ p := mul_le_of_le_one_right hp.le
    (sub_le_self _ (by positivity))
  exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hk hr) he (norm_nonneg _)
    (by positivity)).trans_eq (mul_left_comm _ _ _)

lemma edge_total {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {i m : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {h t : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (ht : ∀ k, h k*t k = 1) (hm : ∀ᶠ k in atTop, 1 ≤ (m k:ℝ))
    (hv : Tendsto (fun k => (m k:ℝ)/h k) atTop atTop) (hu : ∀ k, t k ≤ width (i k)/2) :
    Tendsto (fun k => h k^edgeExponent p (i k)*tiltedTotal p q (i k) (h k) (t k) (m k)) atTop
      (𝓝 (Real.pi/Real.Gamma (1+p))) := by
  have he := (edge_profile hp hq hi hh ht hm hv).add (edge_other_terms hp hq hi hh ht hm hu)
  rw [add_zero] at he
  have hl := (edge_low_vanish hp.le hq hi hh ht).add ((continuous_re.tendsto _).comp he)
  rw [zero_add,pulse_mass hp,posPower,max_eq_left zero_le_one,Real.one_rpow,mul_one] at hl
  apply hl.congr
  intro k
  dsimp only [Function.comp_apply,tiltedTotal]
  rw [←mul_add,add_sub_cancel,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,mul_add]

theorem edge_nonnegative {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (ht' : ∀ k, t k ∈ Ioo (0:ℝ) (width (i k)-1)) (hu : ∀ k, t k ≤ width (i k)/2)
    (hb : ∀ k, bDens p q (i k) (t k) < 0) : False := by
  have hh : Tendsto (fun k => 1/t k) atTop atTop := by
    simp only [one_div]
    apply tendsto_inv_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall (fun k => (ht' k).1)⟩
  have he (k) : 1/t k*t k = 1 := one_div_mul_cancel (ht' k).1.ne'
  apply diagonal_nonnegative hp hq hi ht' (h:=fun k => 1/t k)
    (fun k => one_div_pos.mpr (ht' k).1) hb
  intro m hm hv
  have hl := edge_total hp hq hi hh he ((tendsto_natCast_atTop_atTop.comp hm).eventually
    (eventually_ge_atTop (1:ℝ))) hv hu
  filter_upwards [hl.eventually (lt_mem_nhds (by positivity : 0 < Real.pi/Real.Gamma (1+p)))]
    with k hk
  exact pos_of_mul_pos_right hk (Real.rpow_nonneg (one_div_pos.mpr (ht' k).1).le _)

end BetaSplit
end
end

-- Complete
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace BetaSplit

theorem regular_positive {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : LeftAE p q := by
  obtain ⟨T,hT,hb⟩ := bulk_positive hp hq
  have hl : ∀ᶠ n in atTop, ∀ x ∈ Ioo (0:ℝ) (width n-1), x ≤ width n/2 → x ≤ T →
      0 ≤ bDens p q n x := by
    by_contra! h
    have he (m : ℕ) : ∃ n : ℕ, ∃ x : ℝ, m ≤ n ∧ x ∈ Ioo (0:ℝ) (width n-1) ∧
        x ≤ width n/2 ∧ x ≤ T ∧ bDens p q n x < 0 := by
      obtain ⟨n,hn,x,hx,ht,ht',hu⟩ := frequently_atTop.mp h m
      exact ⟨n,x,hn,hx,ht,ht',hu⟩
    choose i t hi ht hu hv hn using he
    have hi' : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
    have hw (k) : t k ∈ Icc 0 T := ⟨(ht k).1.le,hv k⟩
    obtain ⟨x,hx,g,hg,hx'⟩ := isCompact_Icc.tendsto_subseq hw
    rcases hx.1.eq_or_lt with h0|h0
    · subst x
      exact edge_nonnegative hp hq (hi'.comp hg.tendsto_atTop) hx' (fun _ => ht _)
        (fun _ => hu _) (fun _ => hn _)
    exact local_nonnegative hp hq (hi'.comp hg.tendsto_atTop) h0 hx' (fun _ => ht _) (fun _ => hn _)
  filter_upwards [hl,hb] with n hl hb
  apply Eventually.of_forall
  intro x hx hu
  rcases le_total x T with h|h
  · exact hl x hx hu h
  exact (hb x hx h hu).le

theorem left_verified {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p+q) : LeftAE p q := by
  rcases hp.eq_or_lt with h|h
  · subst p
    exact zero_side_verified (by linarith)
  exact regular_positive h hq

theorem beta_decomposition :
    ∀ α β : ℝ, 1 ≤ α → 1 ≤ β →
      ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
        (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
        ν₁.conv ν₂ = betaMeasure α β := by
  intro α β ha hb
  change Decomposes α β
  by_cases h : 0 < α-1+(β-1)
  · have aux (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p+q) : LeftAE p q :=
      left_verified hp hq hs
    have hp := sub_nonneg.mpr ha
    have hq := sub_nonneg.mpr hb
    have ht := decompose_ae hp hq h (inversion_verified hp hq h) (remainder_verified hp hq)
      (aux _ _ hp hq h) (aux _ _ hq hp (by linarith))
    simpa only [add_sub_cancel] using ht
  · rw [show α = 1 by linarith, show β = 1 by linarith]
    exact uniform_decomposes

end BetaSplit

end
end

theorem OMA.solution : type_of% @OMA.S_mo_425917.main :=
  BetaSplit.beta_decomposition
