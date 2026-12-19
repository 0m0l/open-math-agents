import OMAStatements.S_arxiv_1905_06208

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology Pointwise

namespace Arxiv1905_06208Proof

/-! ## Section 1: 1D Exponential Densities, Convolution, and Translation-TP₂ -/

/-- One-sided exponential density with scale `c ≠ 0`:
for `c > 0`, `(1/c) exp(-t/c) 1_{t > 0}`;
for `c < 0`, `(1/(-c)) exp(t/(-c)) 1_{t < 0}` (the density of `c * E` with `E ~ Exp(1)`). -/
noncomputable def expDensity (c t : ℝ) : ℝ :=
  if 0 < c then
    if 0 < t then (1 / c) * Real.exp (-t / c) else 0
  else if c < 0 then
    if t < 0 then (1 / (-c)) * Real.exp (t / (-c)) else 0
  else 0

lemma expDensity_pos_eq {c t : ℝ} (hc : 0 < c) :
    expDensity c t = if 0 < t then (1 / c) * Real.exp (-t / c) else 0 := by
  simp [expDensity, hc]

lemma expDensity_neg_eq {c t : ℝ} (hc : c < 0) :
    expDensity c t = if t < 0 then (1 / (-c)) * Real.exp (t / (-c)) else 0 := by
  have hnot : ¬ (0 < c) := not_lt.mpr hc.le
  simp [expDensity, hnot, hc]

lemma expDensity_nonneg (c t : ℝ) : 0 ≤ expDensity c t := by
  unfold expDensity
  split_ifs with h1 h2 h3 h4
  · positivity
  · exact le_rfl
  · have : 0 < -c := neg_pos.mpr h3; positivity
  · exact le_rfl
  · exact le_rfl

lemma expDensity_measurable (c : ℝ) : Measurable (expDensity c) := by
  unfold expDensity
  split_ifs with h1 h2
  · exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  · exact measurable_const

lemma expDensity_neg_arg (c t : ℝ) : expDensity (-c) (-t) = expDensity c t := by
  unfold expDensity
  by_cases hc : 0 < c
  · have h1 : ¬ (0 < -c) := by linarith
    have h2 : -c < 0 := by linarith
    simp only [hc, h1, h2, ↓reduceIte, neg_neg]
    by_cases ht : 0 < t
    · have ht' : -t < 0 := by linarith
      simp [ht, ht', neg_div]
    · have ht' : ¬ (-t < 0) := by linarith
      simp [ht, ht']
  · by_cases hc2 : c < 0
    · have h1 : 0 < -c := by linarith
      simp only [hc, hc2, h1, ↓reduceIte]
      by_cases ht : t < 0
      · have ht' : 0 < -t := by linarith
        simp [ht, ht']
      · have ht' : ¬ (0 < -t) := by linarith
        simp [ht, ht']
    · have hc0 : c = 0 := by linarith
      simp [hc0]

lemma integral_exp_neg_Ioi (a : ℝ) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) = 1 / a := by
  have h := integral_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 0
  have heq : (fun t : ℝ => Real.exp (-(a * t))) = fun t : ℝ => Real.exp (-a * t) := by
    ext t; ring_nf
  rw [heq, h]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]

lemma integrableOn_exp_neg_Ioi (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t))) (Ioi (0 : ℝ)) volume := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 0
  have heq : (fun t : ℝ => Real.exp (-(a * t))) = fun t : ℝ => Real.exp (-a * t) := by
    ext t; ring_nf
  rwa [heq]

lemma expDensity_pos_eq_indicator {c : ℝ} (hc : 0 < c) :
    expDensity c = Set.indicator (Ioi (0 : ℝ))
      (fun t : ℝ => (1 / c) * Real.exp (-((1 / c) * t))) := by
  ext t
  rw [expDensity_pos_eq hc, Set.indicator]
  by_cases ht : 0 < t
  · simp only [Set.mem_Ioi, ht, ↓reduceIte]; congr 1; ring_nf
  · simp [Set.mem_Ioi, ht]

lemma expDensity_integrable {c : ℝ} (hc : c ≠ 0) :
    Integrable (expDensity c) volume := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hpos' : 0 < -c := neg_pos.mpr hneg
    have h_eq : expDensity c = fun t => expDensity (-c) (-t) := by
      ext t; exact (expDensity_neg_arg c t).symm
    rw [h_eq]
    have hint : Integrable (expDensity (-c)) volume := by
      rw [expDensity_pos_eq_indicator hpos', integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_exp_neg_Ioi (1 / (-c)) (by positivity)).const_mul _
    exact hint.comp_neg
  · rw [expDensity_pos_eq_indicator hpos, integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_neg_Ioi (1 / c) (by positivity)).const_mul _

lemma integral_comp_neg_real (f : ℝ → ℝ) :
    ∫ t : ℝ, f (-t) = ∫ t : ℝ, f t :=
  (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg ℝ).measurableEmbedding f

lemma expDensity_integral {c : ℝ} (hc : c ≠ 0) :
    ∫ t : ℝ, expDensity c t = 1 := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hpos' : 0 < -c := neg_pos.mpr hneg
    have h_eq : (fun t => expDensity c t) = fun t => expDensity (-c) (-t) := by
      ext t; exact (expDensity_neg_arg c t).symm
    rw [h_eq, integral_comp_neg_real (fun t => expDensity (-c) t),
      expDensity_pos_eq_indicator hpos', integral_indicator measurableSet_Ioi,
      integral_const_mul, integral_exp_neg_Ioi (1 / (-c)) (by positivity)]
    field_simp
  · rw [expDensity_pos_eq_indicator hpos, integral_indicator measurableSet_Ioi,
      integral_const_mul, integral_exp_neg_Ioi (1 / c) (by positivity)]
    field_simp

/-- Translation-TP₂ (log-concavity without logs):
for `x₁ ≤ x₂` and `y₁ ≤ y₂`, `f (x₁ - y₁) * f (x₂ - y₂) ≥ f (x₁ - y₂) * f (x₂ - y₁)`. -/
def IsTransTP2 (f : ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → y₁ ≤ y₂ →
    f (x₁ - y₂) * f (x₂ - y₁) ≤ f (x₁ - y₁) * f (x₂ - y₂)

lemma expDensity_isTransTP2 (c : ℝ) : IsTransTP2 (expDensity c) := by
  intro x₁ x₂ y₁ y₂ hx hy
  by_cases hc : 0 < c
  · simp only [expDensity_pos_eq hc]
    by_cases h12 : 0 < x₁ - y₂
    · have h11 : 0 < x₁ - y₁ := by linarith
      have h22 : 0 < x₂ - y₂ := by linarith
      have h21 : 0 < x₂ - y₁ := by linarith
      simp only [h12, h11, h22, h21, ↓reduceIte]
      have heq : (1 / c) * Real.exp (-(x₁ - y₂) / c) * ((1 / c) * Real.exp (-(x₂ - y₁) / c)) =
          (1 / c) * Real.exp (-(x₁ - y₁) / c) * ((1 / c) * Real.exp (-(x₂ - y₂) / c)) := by
        rw [show (1 / c) * Real.exp (-(x₁ - y₂) / c) * ((1 / c) * Real.exp (-(x₂ - y₁) / c)) =
            (1 / c) ^ 2 * (Real.exp (-(x₁ - y₂) / c) * Real.exp (-(x₂ - y₁) / c)) by ring,
          show (1 / c) * Real.exp (-(x₁ - y₁) / c) * ((1 / c) * Real.exp (-(x₂ - y₂) / c)) =
            (1 / c) ^ 2 * (Real.exp (-(x₁ - y₁) / c) * Real.exp (-(x₂ - y₂) / c)) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      exact heq.le
    · simp only [h12, ↓reduceIte, zero_mul]
      exact mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  · by_cases hc2 : c < 0
    · simp only [expDensity_neg_eq hc2]
      have hnc : 0 < -c := neg_pos.mpr hc2
      by_cases h21 : x₂ - y₁ < 0
      · have h11 : x₁ - y₁ < 0 := by linarith
        have h22 : x₂ - y₂ < 0 := by linarith
        have h12 : x₁ - y₂ < 0 := by linarith
        simp only [h12, h11, h22, h21, ↓reduceIte]
        have heq : (1 / (-c)) * Real.exp ((x₁ - y₂) / (-c)) * ((1 / (-c)) * Real.exp ((x₂ - y₁) / (-c))) =
            (1 / (-c)) * Real.exp ((x₁ - y₁) / (-c)) * ((1 / (-c)) * Real.exp ((x₂ - y₂) / (-c))) := by
          rw [show (1 / (-c)) * Real.exp ((x₁ - y₂) / (-c)) * ((1 / (-c)) * Real.exp ((x₂ - y₁) / (-c))) =
              (1 / (-c)) ^ 2 * (Real.exp ((x₁ - y₂) / (-c)) * Real.exp ((x₂ - y₁) / (-c))) by ring,
            show (1 / (-c)) * Real.exp ((x₁ - y₁) / (-c)) * ((1 / (-c)) * Real.exp ((x₂ - y₂) / (-c))) =
              (1 / (-c)) ^ 2 * (Real.exp ((x₁ - y₁) / (-c)) * Real.exp ((x₂ - y₂) / (-c))) by ring,
            ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
        exact heq.le
      · simp only [h21, ↓reduceIte, mul_zero]
        exact mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    · have hc0 : c = 0 := by linarith
      simp [expDensity, hc0]

/-- 1D convolution of real functions. -/
noncomputable def rconv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, f (x - y) * g y

lemma rconv_nonneg {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ rconv f g x :=
  integral_nonneg fun _ => mul_nonneg (hf _) (hg _)

lemma rconv_comm {f g : ℝ → ℝ} (x : ℝ) : rconv f g x = rconv g f x := by
  unfold rconv
  rw [← integral_sub_left_eq_self (fun y => f (x - y) * g y) volume x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [sub_sub_cancel, mul_comm]

def measurableEquiv_sub_prod : MeasurableEquiv (ℝ × ℝ) (ℝ × ℝ) :=
  { toFun := fun p => (p.1 - p.2, p.2)
    invFun := fun p => (p.1 + p.2, p.2)
    left_inv := fun p => by ext <;> simp
    right_inv := fun p => by ext <;> simp
    measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
    measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }

lemma measurePreserving_sub_prod_equiv :
    MeasurePreserving measurableEquiv_sub_prod (volume.prod volume) (volume.prod volume) :=
  MeasureTheory.measurePreserving_sub_prod volume volume

lemma integrable_prod_conv {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun p : ℝ × ℝ => f (p.1 - p.2) * g p.2) (volume.prod volume) := by
  have h1 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) (volume.prod volume) :=
    hf.mul_prod hg
  exact (measurePreserving_sub_prod_equiv.integrable_comp_emb
    measurableEquiv_sub_prod.measurableEmbedding).mpr h1

lemma rconv_measurable {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (rconv f g) := by
  unfold rconv
  have hsm : StronglyMeasurable (Function.uncurry fun x y : ℝ => f (x - y) * g y) :=
    ((hf.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).stronglyMeasurable
  exact hsm.integral_prod_right.measurable

lemma rconv_integrable {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (rconv f g) volume :=
  (integrable_prod_conv hf hg).integral_prod_left

lemma rconv_integral {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ x : ℝ, rconv f g x = (∫ x : ℝ, f x) * (∫ y : ℝ, g y) := by
  unfold rconv
  rw [integral_integral_swap (f := fun x y => f (x - y) * g y) (integrable_prod_conv hf hg)]
  simp_rw [integral_mul_const, integral_sub_right_eq_self, integral_const_mul]

lemma expDensity_bounded (c : ℝ) : ∃ M : ℝ, ∀ t : ℝ, expDensity c t ≤ M := by
  unfold expDensity
  by_cases hc : 0 < c
  · refine ⟨1 / c, fun t => ?_⟩
    simp only [hc, ↓reduceIte]
    split_ifs with ht
    · have hle : -t / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hc.le
      have : Real.exp (-t / c) ≤ 1 := Real.exp_le_one_iff.mpr hle
      nlinarith [div_pos one_pos hc]
    · positivity
  · by_cases hc2 : c < 0
    · have hnc : 0 < -c := neg_pos.mpr hc2
      refine ⟨1 / (-c), fun t => ?_⟩
      simp only [hc, hc2, ↓reduceIte]
      split_ifs with ht
      · have hle : t / (-c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.le hnc.le
        have : Real.exp (t / (-c)) ≤ 1 := Real.exp_le_one_iff.mpr hle
        nlinarith [div_pos one_pos hnc]
      · positivity
    · exact ⟨0, fun t => by simp [hc, hc2]⟩

lemma rconv_bounded {f g : ℝ → ℝ} {M : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hg0 : ∀ x, 0 ≤ g x) (hgI : Integrable g volume) :
    ∀ x, rconv f g x ≤ M * ∫ y, g y := by
  intro x
  unfold rconv
  calc ∫ y, f (x - y) * g y
      ≤ ∫ y, M * g y := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hf0 _) (hg0 _))
          (hgI.const_mul M) (ae_of_all _ fun y => mul_le_mul_of_nonneg_right (hfM _) (hg0 _))
    _ = M * ∫ y, g y := integral_const_mul M g

lemma rconv_slice_integrable_of_bounded {f g : ℝ → ℝ} {M : ℝ}
    (hf_m : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hg0 : ∀ x, 0 ≤ g x) (hgI : Integrable g volume) (x : ℝ) :
    Integrable (fun y => f (x - y) * g y) volume := by
  refine (hgI.const_mul M).mono'
    ((hf_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hgI.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf0 _) (hg0 _))]
  exact mul_le_mul_of_nonneg_right (hfM _) (hg0 _)

lemma rconv_assoc {f g h : ℝ → ℝ} {Mf : ℝ}
    (hf_m : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ Mf)
    (hg0 : ∀ x, 0 ≤ g x) (hgI : Integrable g volume)
    (hh0 : ∀ x, 0 ≤ h x) (hhI : Integrable h volume) (x : ℝ) :
    rconv (rconv f g) h x = rconv f (rconv g h) x := by
  have hgh : Integrable (fun p : ℝ × ℝ => g p.2 * h p.1) (volume.prod volume) :=
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding).mpr (hgI.mul_prod hhI)
  have hprod : Integrable (fun p : ℝ × ℝ => f (x - p.1 - p.2) * (g p.2 * h p.1))
      (volume.prod volume) := by
    refine (hgh.const_mul Mf).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hf_m.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).aestronglyMeasurable).mul
        hgh.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hf0 _) (mul_nonneg (hg0 _) (hh0 _)))]
      exact mul_le_mul_of_nonneg_right (hfM _) (mul_nonneg (hg0 _) (hh0 _))
  have hL : rconv (rconv f g) h x = ∫ u, ∫ v, f (x - u - v) * (g v * h u) := by
    unfold rconv
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    ring
  have hR : rconv f (rconv g h) x = ∫ w, ∫ u, f (x - w) * (g (w - u) * h u) := by
    unfold rconv
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
  rw [hL, hR]
  have hprod2 : Integrable (Function.uncurry fun w u : ℝ => f (x - w) * (g (w - u) * h u))
      (volume.prod volume) := by
    let e : MeasurableEquiv (ℝ × ℝ) (ℝ × ℝ) :=
      measurableEquiv_sub_prod.trans MeasurableEquiv.prodComm
    have hmeas : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
        measurePreserving_sub_prod_equiv
    have hcomp := (hmeas.integrable_comp_emb e.measurableEmbedding).mpr hprod
    refine hcomp.congr (ae_of_all _ fun p => ?_)
    change f (x - p.2 - (p.1 - p.2)) * (g (p.1 - p.2) * h p.2) =
      f (x - p.1) * (g (p.1 - p.2) * h p.2)
    have hx : x - p.2 - (p.1 - p.2) = x - p.1 := by ring
    rw [hx]
  rw [integral_integral_swap hprod2]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [← integral_add_left_eq_self (fun v => f (x - v) * (g (v - u) * h u)) u]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  have h1 : u + v - u = v := by ring
  have h2 : x - (u + v) = x - u - v := by ring
  rw [h1, h2]

/-- Fundamental 2×2 Fubini symmetrization lemma:
`(∫ a1 * b1) * (∫ a2 * b2) ≥ (∫ a1 * b2) * (∫ a2 * b1)`
whenever `a1(u) a2(v) ≥ a1(v) a2(u)` and `b1(u) b2(v) ≥ b1(v) b2(u)` for all `u ≤ v`. -/
lemma tp2_integral_det {a1 a2 b1 b2 : ℝ → ℝ}
    (h11 : Integrable (fun u => a1 u * b1 u) volume)
    (h22 : Integrable (fun u => a2 u * b2 u) volume)
    (h12 : Integrable (fun u => a1 u * b2 u) volume)
    (h21 : Integrable (fun u => a2 u * b1 u) volume)
    (ha : ∀ u v : ℝ, u ≤ v → a1 v * a2 u ≤ a1 u * a2 v)
    (hb : ∀ u v : ℝ, u ≤ v → b1 v * b2 u ≤ b1 u * b2 v) :
    (∫ u, a1 u * b2 u) * (∫ v, a2 v * b1 v) ≤
      (∫ u, a1 u * b1 u) * (∫ v, a2 v * b2 v) := by
  set F : ℝ × ℝ → ℝ := fun p =>
    (a1 p.1 * b1 p.1) * (a2 p.2 * b2 p.2) - (a1 p.1 * b2 p.1) * (a2 p.2 * b1 p.2)
  have hF : Integrable F (volume.prod volume) :=
    (h11.mul_prod h22).sub (h12.mul_prod h21)
  have hF_swap : Integrable (fun p : ℝ × ℝ => F p.swap) (volume.prod volume) :=
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding).mpr hF
  have hI_eq : ∫ p, F p ∂(volume.prod volume) =
      (∫ u, a1 u * b1 u) * (∫ v, a2 v * b2 v) -
      (∫ u, a1 u * b2 u) * (∫ v, a2 v * b1 v) := by
    rw [integral_sub (h11.mul_prod h22) (h12.mul_prod h21),
      integral_prod_mul (f := fun u => a1 u * b1 u) (g := fun v => a2 v * b2 v),
      integral_prod_mul (f := fun u => a1 u * b2 u) (g := fun v => a2 v * b1 v)]
  have hswap_eq : ∫ p, F p.swap ∂(volume.prod volume) = ∫ p, F p ∂(volume.prod volume) :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integral_comp
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding F
  have hsum_nonneg : 0 ≤ ∫ p, (F p + F p.swap) ∂(volume.prod volume) := by
    refine integral_nonneg fun p => ?_
    rcases p with ⟨u, v⟩
    have hfactor : F (u, v) + F (u, v).swap =
        (a1 u * a2 v - a1 v * a2 u) * (b1 u * b2 v - b1 v * b2 u) := by
      simp only [F, Prod.swap]; ring
    rw [hfactor]
    rcases le_total u v with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr (ha u v hle)) (sub_nonneg.mpr (hb u v hle))
    · have h1 : a1 u * a2 v - a1 v * a2 u ≤ 0 := sub_nonpos.mpr (ha v u hle)
      have h2 : b1 u * b2 v - b1 v * b2 u ≤ 0 := sub_nonpos.mpr (hb v u hle)
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  rw [integral_add hF hF_swap, hswap_eq, hI_eq] at hsum_nonneg
  linarith

/-- Convolution preserves `IsTransTP2`. -/
lemma rconv_isTransTP2 {f g : ℝ → ℝ} {Mf : ℝ}
    (hf_m : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ Mf) (hfTP : IsTransTP2 f)
    (hg0 : ∀ x, 0 ≤ g x) (hgI : Integrable g volume) (hgTP : IsTransTP2 g) :
    IsTransTP2 (rconv f g) := by
  intro x₁ x₂ y₁ y₂ hx hy
  have hint : ∀ x y, Integrable (fun u => f (x - u) * g (u - y)) volume := fun x y => by
    have hg_shift : Integrable (fun u => g (u - y)) volume := hgI.comp_sub_right y
    exact rconv_slice_integrable_of_bounded hf_m hf0 hfM (fun u => hg0 (u - y)) hg_shift x
  have hshift : ∀ x y, rconv f g (x - y) = ∫ u, f (x - u) * g (u - y) := by
    intro x y
    unfold rconv
    rw [← integral_add_right_eq_self (fun u => f (x - u) * g (u - y)) y]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have h1 : x - (u + y) = x - y - u := by ring
    have h2 : u + y - y = u := by ring
    rw [h1, h2]
  rw [hshift x₁ y₂, hshift x₂ y₁, hshift x₁ y₁, hshift x₂ y₂]
  exact tp2_integral_det (hint x₁ y₁) (hint x₂ y₂) (hint x₁ y₂) (hint x₂ y₁)
    (fun u v huv => by simpa [mul_comm] using hfTP x₁ x₂ u v hx huv)
    (fun u v huv => by simpa [mul_comm] using hgTP u v y₁ y₂ huv hy)

/-- Density of `∑_{c ∈ cs} c * E_i` for a nonempty list of nonzero reals `cs`. -/
noncomputable def expSumDensity : List ℝ → ℝ → ℝ
  | [] => fun _ => 0
  | [c] => expDensity c
  | c :: cs => rconv (expDensity c) (expSumDensity cs)

lemma expSumDensity_cons {c : ℝ} {cs : List ℝ} (hcs : cs ≠ []) :
    expSumDensity (c :: cs) = rconv (expDensity c) (expSumDensity cs) := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons d rest => rfl

lemma expSumDensity_props : ∀ cs : List ℝ, cs ≠ [] → (∀ c ∈ cs, c ≠ 0) →
    Measurable (expSumDensity cs) ∧
    (∀ t, 0 ≤ expSumDensity cs t) ∧
    (∃ M, ∀ t, expSumDensity cs t ≤ M) ∧
    Integrable (expSumDensity cs) volume ∧
    (∫ t, expSumDensity cs t = 1) ∧
    IsTransTP2 (expSumDensity cs)
  | [], hne, _ => absurd rfl hne
  | [c], _, hnz => by
    have hc : c ≠ 0 := hnz c (by simp)
    exact ⟨expDensity_measurable c, expDensity_nonneg c, expDensity_bounded c,
      expDensity_integrable hc, expDensity_integral hc, expDensity_isTransTP2 c⟩
  | c :: d :: rest, _, hnz => by
    have hc : c ≠ 0 := hnz c (by simp)
    have hrest := expSumDensity_props (d :: rest) (List.cons_ne_nil _ _)
      (fun x hx => hnz x (List.mem_cons_of_mem c hx))
    rcases hrest with ⟨hm, h0, _, hI, hInt, hTP⟩
    rcases expDensity_bounded c with ⟨M1, hM1⟩
    rw [expSumDensity_cons (List.cons_ne_nil d rest)]
    refine ⟨rconv_measurable (expDensity_measurable c) hm,
      rconv_nonneg (expDensity_nonneg c) h0,
      ⟨M1 * ∫ y, expSumDensity (d :: rest) y,
        rconv_bounded (expDensity_nonneg c) hM1 h0 hI⟩,
      rconv_integrable (expDensity_integrable hc) hI,
      by rw [rconv_integral (expDensity_integrable hc) hI, expDensity_integral hc, hInt, mul_one],
      rconv_isTransTP2 (expDensity_measurable c) (expDensity_nonneg c) hM1
        (expDensity_isTransTP2 c) h0 hI hTP⟩

lemma expSumDensity_perm {cs₁ cs₂ : List ℝ} (hperm : cs₁.Perm cs₂)
    (hne : cs₁ ≠ []) (hnz : ∀ c ∈ cs₁, c ≠ 0) :
    expSumDensity cs₁ = expSumDensity cs₂ := by
  induction hperm with
  | nil => rfl
  | @cons x l₁ l₂ hp ih =>
    by_cases h1 : l₁ = []
    · subst h1
      have h2 : l₂ = [] := hp.nil_eq.symm
      subst h2; rfl
    · have h2 : l₂ ≠ [] := fun h => h1 ((h ▸ hp.symm).nil_eq.symm)
      rw [expSumDensity_cons h1, expSumDensity_cons h2,
        ih h1 (fun c hc => hnz c (List.mem_cons_of_mem x hc))]
  | @swap y x l =>
    have hx : x ≠ 0 := hnz x (by simp)
    have hy : y ≠ 0 := hnz y (by simp)
    by_cases hl : l = []
    · subst hl
      ext t
      exact rconv_comm t
    · rw [expSumDensity_cons (List.cons_ne_nil x l), expSumDensity_cons hl,
        expSumDensity_cons (List.cons_ne_nil y l), expSumDensity_cons hl]
      rcases expDensity_bounded x with ⟨Mx, hMx⟩
      rcases expDensity_bounded y with ⟨My, hMy⟩
      have hp := expSumDensity_props l hl (fun c hc => hnz c (by simp [hc]))
      ext t
      rw [← rconv_assoc (expDensity_measurable y) (expDensity_nonneg y) hMy
            (expDensity_nonneg x) (expDensity_integrable hx) hp.2.1 hp.2.2.2.1 t,
          ← rconv_assoc (expDensity_measurable x) (expDensity_nonneg x) hMx
            (expDensity_nonneg y) (expDensity_integrable hy) hp.2.1 hp.2.2.2.1 t]
      congr 1
      ext s
      exact rconv_comm s
  | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
    have hne₂ : l₂ ≠ [] := fun h => hne ((h ▸ hp₁.symm).nil_eq.symm)
    have hnz₂ : ∀ c ∈ l₂, c ≠ 0 := fun c hc => hnz c (hp₁.mem_iff.mpr hc)
    exact (ih₁ hne hnz).trans (ih₂ hne₂ hnz₂)

/-- Exact two-positive-exponential convolution identity:
`(b₁ - b₂) * (expDensity b₁ ⋆ expDensity b₂)(t) = b₁ * expDensity b₁ t - b₂ * expDensity b₂ t`. -/
lemma rconv_expDensity_pos_pos {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (t : ℝ) :
    (b₁ - b₂) * rconv (expDensity b₁) (expDensity b₂) t =
      b₁ * expDensity b₁ t - b₂ * expDensity b₂ t := by
  by_cases heq : b₁ = b₂
  · subst heq; simp
  · unfold rconv
    by_cases ht : 0 < t
    · simp only [expDensity_pos_eq hb₁, expDensity_pos_eq hb₂, ht, ↓reduceIte]
      have h_eq : (fun y : ℝ =>
          (if 0 < t - y then 1 / b₁ * Real.exp (-(t - y) / b₁) else 0) *
          (if 0 < y then 1 / b₂ * Real.exp (-y / b₂) else 0)) =
          Set.indicator (Ioo (0 : ℝ) t)
            (fun y => (1 / (b₁ * b₂)) * Real.exp (-t / b₁) *
              Real.exp ((1 / b₁ - 1 / b₂) * y)) := by
        ext y
        rw [Set.indicator]
        by_cases h1 : 0 < y ∧ y < t
        · have hy : 0 < y := h1.1
          have hty : 0 < t - y := sub_pos.mpr h1.2
          simp only [Set.mem_Ioo, h1, and_self, ↓reduceIte, hty]
          rw [show (1 / b₁) * Real.exp (-(t - y) / b₁) * ((1 / b₂) * Real.exp (-y / b₂)) =
              (1 / (b₁ * b₂)) * (Real.exp (-(t - y) / b₁) * Real.exp (-y / b₂)) by ring,
            ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
        · have hnot : ¬ (0 < t - y ∧ 0 < y) := fun ⟨a, b⟩ => h1 ⟨b, by linarith⟩
          simp only [Set.mem_Ioo, h1, ↓reduceIte]
          by_cases hy : 0 < y
          · have hty : ¬ (0 < t - y) := fun h => hnot ⟨h, hy⟩
            simp [hy, hty]
          · simp [hy]
      rw [h_eq, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_const_mul]
      set r : ℝ := 1 / b₁ - 1 / b₂
      have hr : r ≠ 0 := by
        intro h
        have h1 : 1 / b₁ = 1 / b₂ := sub_eq_zero.mp h
        have h2 : b₁ = b₂ := by field_simp at h1; linarith
        exact heq h2
      have hprim : ∀ y ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun z => Real.exp (r * z) / r) (Real.exp (r * y)) y := by
        intro y _
        have h1 : HasDerivAt (fun z => r * z) r y := by
          simpa using (hasDerivAt_id y).const_mul r
        have h2 := (Real.hasDerivAt_exp (r * y)).comp y h1
        simpa [hr] using h2.div_const r
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
          ((by fun_prop : Continuous (fun z => Real.exp (r * z))).intervalIntegrable 0 t)]
      simp only [mul_zero, Real.exp_zero]
      have hmul : Real.exp (-t / b₁) * Real.exp (r * t) = Real.exp (-t / b₂) := by
        rw [← Real.exp_add]; congr 1; simp only [r]; field_simp; ring
      have hfact : (b₁ - b₂) * (1 / (b₁ * b₂)) / r = -1 := by
        simp only [r]; field_simp; ring
      calc (b₁ - b₂) * (1 / (b₁ * b₂) * Real.exp (-t / b₁) * (Real.exp (r * t) / r - 1 / r))
          = ((b₁ - b₂) * (1 / (b₁ * b₂)) / r) *
              (Real.exp (-t / b₁) * Real.exp (r * t) - Real.exp (-t / b₁)) := by ring
        _ = (-1) * (Real.exp (-t / b₂) - Real.exp (-t / b₁)) := by rw [hfact, hmul]
        _ = b₁ * (1 / b₁ * Real.exp (-t / b₁)) - b₂ * (1 / b₂ * Real.exp (-t / b₂)) := by
            field_simp; ring
    · simp only [expDensity_pos_eq hb₁, expDensity_pos_eq hb₂, ht, ↓reduceIte, mul_zero, sub_self]
      have hzero : (fun y : ℝ =>
          (if 0 < t - y then 1 / b₁ * Real.exp (-(t - y) / b₁) else 0) *
          (if 0 < y then 1 / b₂ * Real.exp (-y / b₂) else 0)) = fun _ => 0 := by
        ext y
        by_cases hy : 0 < y
        · have hty : ¬ (0 < t - y) := by linarith
          simp [hy, hty]
        · simp [hy]
      rw [hzero, integral_zero, mul_zero]

/-- Exact two-negative-exponential convolution identity:
`(a₁ - a₂) * (expDensity (-a₁) ⋆ expDensity (-a₂))(t) = a₁ * expDensity (-a₁) t - a₂ * expDensity (-a₂) t`. -/
lemma rconv_expDensity_neg_neg {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (t : ℝ) :
    (a₁ - a₂) * rconv (expDensity (-a₁)) (expDensity (-a₂)) t =
      a₁ * expDensity (-a₁) t - a₂ * expDensity (-a₂) t := by
  have hconv : rconv (expDensity (-a₁)) (expDensity (-a₂)) t =
      rconv (expDensity a₁) (expDensity a₂) (-t) := by
    unfold rconv
    rw [← integral_comp_neg_real (fun y => expDensity (-a₁) (t - y) * expDensity (-a₂) y)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have h1 : t - -y = -(-t - y) := by ring
    rw [h1, expDensity_neg_arg a₁ (-t - y), expDensity_neg_arg a₂ y]
  rw [hconv, rconv_expDensity_pos_pos ha₁ ha₂ (-t),
    ← expDensity_neg_arg a₁ (-t), ← expDensity_neg_arg a₂ (-t), neg_neg]

/-- Exact asymmetric Laplace (positive + negative exponential) convolution identity for `t ≠ 0`:
`(b + a) * (expDensity b ⋆ expDensity (-a))(t) = b * expDensity b t + a * expDensity (-a) t`. -/
lemma rconv_expDensity_pos_neg {b a : ℝ} (hb : 0 < b) (ha : 0 < a) {t : ℝ} (ht0 : t ≠ 0) :
    (b + a) * rconv (expDensity b) (expDensity (-a)) t =
      b * expDensity b t + a * expDensity (-a) t := by
  unfold rconv
  have hna : -a < 0 := neg_lt_zero.mpr ha
  simp only [expDensity_pos_eq hb, expDensity_neg_eq hna, neg_neg]
  rw [← integral_comp_neg_real
    (fun y => (if 0 < t - y then 1 / b * Real.exp (-(t - y) / b) else 0) *
              (if y < 0 then 1 / a * Real.exp (y / a) else 0))]
  have hr : 0 < 1 / b + 1 / a := by positivity
  rcases lt_or_gt_of_ne ht0 with ht2 | ht
  · have hnt : ¬ (0 < t) := not_lt.mpr ht2.le
    simp only [hnt, ht2, ↓reduceIte, mul_zero, zero_add]
    have h_eq : (fun y : ℝ =>
        (if 0 < t - -y then 1 / b * Real.exp (-(t - -y) / b) else 0) *
        (if -y < 0 then 1 / a * Real.exp (-y / a) else 0)) =
        Set.indicator (Ioi (-t))
          (fun y => (1 / (b * a)) * Real.exp (-t / b) * Real.exp (-((1 / b + 1 / a) * y))) := by
      ext y; rw [Set.indicator]
      by_cases hy : -t < y
      · have h1 : 0 < t - -y := by linarith
        have h2 : -y < 0 := by linarith
        simp only [Set.mem_Ioi, hy, h1, h2, ↓reduceIte]
        rw [show (1 / b) * Real.exp (-(t - -y) / b) * ((1 / a) * Real.exp (-y / a)) =
            (1 / (b * a)) * (Real.exp (-(t - -y) / b) * Real.exp (-y / a)) by ring,
          ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
      · have h1 : ¬ (0 < t - -y) := by linarith
        simp only [Set.mem_Ioi, hy, h1, ↓reduceIte, zero_mul]
    rw [h_eq, ← integral_add_right_eq_self (fun y => Set.indicator (Ioi (-t))
        (fun z => (1 / (b * a)) * Real.exp (-t / b) * Real.exp (-((1 / b + 1 / a) * z))) y) (-t)]
    have h_shift : (fun y : ℝ => Set.indicator (Ioi (-t))
        (fun z => (1 / (b * a)) * Real.exp (-t / b) * Real.exp (-((1 / b + 1 / a) * z)))
        (y + (-t))) =
        Set.indicator (Ioi (0 : ℝ))
          (fun y => (1 / (b * a)) * Real.exp (t / a) * Real.exp (-((1 / b + 1 / a) * y))) := by
      ext y; simp only [Set.indicator, Set.mem_Ioi]
      by_cases hy : 0 < y
      · have hy' : -t < y + -t := by linarith
        simp only [hy, hy', ↓reduceIte]
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
      · have hy' : ¬ (-t < y + -t) := by linarith
        simp [hy, hy']
    rw [h_shift, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_neg_Ioi (1 / b + 1 / a) hr]
    field_simp; ring
  · have hnt : ¬ (t < 0) := not_lt.mpr ht.le
    simp only [ht, hnt, ↓reduceIte, mul_zero, add_zero]
    have h_eq : (fun y : ℝ =>
        (if 0 < t - -y then 1 / b * Real.exp (-(t - -y) / b) else 0) *
        (if -y < 0 then 1 / a * Real.exp (-y / a) else 0)) =
        Set.indicator (Ioi (0 : ℝ))
          (fun y => (1 / (b * a)) * Real.exp (-t / b) * Real.exp (-((1 / b + 1 / a) * y))) := by
      ext y; rw [Set.indicator]
      by_cases hy : 0 < y
      · have h1 : 0 < t - -y := by linarith
        have h2 : -y < 0 := by linarith
        simp only [Set.mem_Ioi, hy, h1, h2, ↓reduceIte]
        rw [show (1 / b) * Real.exp (-(t - -y) / b) * ((1 / a) * Real.exp (-y / a)) =
            (1 / (b * a)) * (Real.exp (-(t - -y) / b) * Real.exp (-y / a)) by ring,
          ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
      · have h2 : ¬ (-y < 0) := by linarith
        simp only [Set.mem_Ioi, hy, h2, ↓reduceIte, mul_zero]
    rw [h_eq, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_neg_Ioi (1 / b + 1 / a) hr]
    field_simp; ring

lemma rconv_expDensity_pos_neg_ae {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    ∀ᵐ t ∂volume, (b + a) * rconv (expDensity b) (expDensity (-a)) t =
      b * expDensity b t + a * expDensity (-a) t := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]; simp
  exact hne.mono fun t ht => rconv_expDensity_pos_neg hb ha ht

/-! ## Section 2: `Klist`, `Ilist`, Exponential Stein Identities, and Core TP₂ Determinant -/

/-- `fK t = exp(-max t 0) = P(t ≤ E₀)` for `E₀ ~ Exp(1)`. -/
noncomputable def fK (t : ℝ) : ℝ := Real.exp (-max t 0)

/-- `fI t = 1_{t > 0} exp(-t) = P(0 < t ≤ E₀)` for `E₀ ~ Exp(1)`. -/
noncomputable def fI (t : ℝ) : ℝ := if 0 < t then Real.exp (-t) else 0

lemma fK_nonneg (t : ℝ) : 0 ≤ fK t := Real.exp_nonneg _

lemma fK_le_one (t : ℝ) : fK t ≤ 1 := by
  unfold fK; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right t 0))

lemma fK_measurable : Measurable fK := by unfold fK; fun_prop

lemma fI_nonneg (t : ℝ) : 0 ≤ fI t := by
  unfold fI; split_ifs <;> positivity

lemma fI_le_one (t : ℝ) : fI t ≤ 1 := by
  unfold fI
  split_ifs with ht
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact zero_le_one

lemma fI_measurable : Measurable fI :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- `Klist cs = E[fK (∑ c_i E_i)]` for a list of nonzero coefficients `cs`. -/
noncomputable def Klist : List ℝ → ℝ
  | [] => 1
  | cs => ∫ t : ℝ, fK t * expSumDensity cs t

/-- `Ilist cs = E[fI (∑ c_i E_i)]` for a list of nonzero coefficients `cs`. -/
noncomputable def Ilist : List ℝ → ℝ
  | [] => 0
  | cs => ∫ t : ℝ, fI t * expSumDensity cs t

lemma Klist_eq_integral {cs : List ℝ} (hcs : cs ≠ []) :
    Klist cs = ∫ t : ℝ, fK t * expSumDensity cs t := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons c rest => rfl

lemma Ilist_eq_integral {cs : List ℝ} (hcs : cs ≠ []) :
    Ilist cs = ∫ t : ℝ, fI t * expSumDensity cs t := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons c rest => rfl

lemma integrable_bounded_mul {h f : ℝ → ℝ}
    (hm : Measurable h) (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1)
    (hf0 : ∀ t, 0 ≤ f t) (hfI : Integrable f volume) :
    Integrable (fun t => h t * f t) volume := by
  refine hfI.mono' (hm.aestronglyMeasurable.mul hfI.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (h0 t) (hf0 t))]
  exact mul_le_of_le_one_left (hf0 t) (h1 t)

lemma integral_rconv_eq {h g f : ℝ → ℝ}
    (hm : Measurable h) (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1)
    (hg0 : ∀ t, 0 ≤ g t) (hgI : Integrable g volume)
    (hf0 : ∀ t, 0 ≤ f t) (hfI : Integrable f volume) :
    ∫ t : ℝ, h t * rconv g f t =
      ∫ s : ℝ, (∫ y : ℝ, h (s + y) * g y) * f s := by
  have hprod : Integrable (Function.uncurry fun s y : ℝ => h (s + y) * (g y * f s))
      (volume.prod volume) := by
    have hgf : Integrable (fun p : ℝ × ℝ => g p.2 * f p.1) (volume.prod volume) :=
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
        (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding).mpr (hgI.mul_prod hfI)
    refine hgf.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hm.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable).mul
        hgf.aestronglyMeasurable
    · dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (h0 _) (mul_nonneg (hg0 _) (hf0 _)))]
      exact mul_le_of_le_one_left (mul_nonneg (hg0 _) (hf0 _)) (h1 _)
  have hL : ∫ t : ℝ, h t * rconv g f t =
      ∫ t : ℝ, ∫ s : ℝ, h t * (g (t - s) * f s) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only; unfold rconv; rw [← integral_const_mul]
  have hR : ∫ s : ℝ, (∫ y : ℝ, h (s + y) * g y) * f s =
      ∫ s : ℝ, ∫ y : ℝ, h (s + y) * (g y * f s) := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only; rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => ?_); ring
  rw [hL, hR]
  have hprod2 : Integrable (Function.uncurry fun t s : ℝ => h t * (g (t - s) * f s))
      (volume.prod volume) := by
    let e : MeasurableEquiv (ℝ × ℝ) (ℝ × ℝ) :=
      measurableEquiv_sub_prod.trans MeasurableEquiv.prodComm
    have hmeas : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
        measurePreserving_sub_prod_equiv
    have hcomp := (hmeas.integrable_comp_emb e.measurableEmbedding).mpr hprod
    refine hcomp.congr (ae_of_all _ fun p => ?_)
    change h (p.2 + (p.1 - p.2)) * (g (p.1 - p.2) * f p.2) =
      h p.1 * (g (p.1 - p.2) * f p.2)
    have hadd : p.2 + (p.1 - p.2) = p.1 := by ring
    rw [hadd]
  rw [integral_integral_swap hprod2]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [← integral_add_left_eq_self (fun t => h t * (g (t - s) * f s)) s]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have hsub : s + y - s = y := by ring
  rw [hsub]

lemma Klist_perm {cs₁ cs₂ : List ℝ} (hp : cs₁.Perm cs₂) (hnz : ∀ c ∈ cs₁, c ≠ 0) :
    Klist cs₁ = Klist cs₂ := by
  by_cases h1 : cs₁ = []
  · subst h1; rw [hp.nil_eq.symm]
  · have h2 : cs₂ ≠ [] := fun h => h1 ((h ▸ hp.symm).nil_eq.symm)
    rw [Klist_eq_integral h1, Klist_eq_integral h2, expSumDensity_perm hp h1 hnz]

lemma Ilist_perm {cs₁ cs₂ : List ℝ} (hp : cs₁.Perm cs₂) (hnz : ∀ c ∈ cs₁, c ≠ 0) :
    Ilist cs₁ = Ilist cs₂ := by
  by_cases h1 : cs₁ = []
  · subst h1; rw [hp.nil_eq.symm]
  · have h2 : cs₂ ≠ [] := fun h => h1 ((h ▸ hp.symm).nil_eq.symm)
    rw [Ilist_eq_integral h1, Ilist_eq_integral h2, expSumDensity_perm hp h1 hnz]

/-- Pointwise 1D Stein identity for negative exponential shift (`α > 0`):
`∫ fK(s + y) expDensity(-α)(y) dy - fK(s) = α * ∫ fI(s + y) expDensity(-α)(y) dy`. -/
lemma pointwise_stein_neg {α : ℝ} (hα : 0 < α) (s : ℝ) :
    (∫ y : ℝ, fK (s + y) * expDensity (-α) y) - fK s =
      α * ∫ y : ℝ, fI (s + y) * expDensity (-α) y := by
  have hna : -α < 0 := neg_lt_zero.mpr hα
  rw [← integral_comp_neg_real (fun y => fK (s + y) * expDensity (-α) y),
      ← integral_comp_neg_real (fun y => fI (s + y) * expDensity (-α) y)]
  simp only [expDensity_neg_arg α]
  by_cases hs : 0 < s
  · have hK_s : fK s = Real.exp (-s) := by
      unfold fK; rw [max_eq_left hs.le]
    rw [hK_s]
    -- Split fK(s - u) * expDensity α u into Ioo 0 s (where s - u > 0) and Ioi s (where s - u < 0)!
    have hI_eq : (fun u : ℝ => fI (s + -u) * expDensity α u) =
        Set.indicator (Ioo (0 : ℝ) s)
          (fun u => (1 / α) * Real.exp (-s + (1 - 1 / α) * u)) := by
      ext u; rw [Set.indicator, expDensity_pos_eq hα, fI]
      by_cases hu : 0 < u ∧ u < s
      · have hsu : 0 < s + -u := by linarith
        simp only [Set.mem_Ioo, hu, and_self, ↓reduceIte, hsu]
        rw [show Real.exp (-(s + -u)) * (1 / α * Real.exp (-u / α)) =
            (1 / α) * (Real.exp (-(s + -u)) * Real.exp (-u / α)) by ring,
          ← Real.exp_add]
        congr 2; ring
      · have hnot : ¬ (0 < s + -u ∧ 0 < u) := fun ⟨a, b⟩ => hu ⟨b, by linarith⟩
        simp only [Set.mem_Ioo, hu, ↓reduceIte]
        by_cases h1 : 0 < u
        · have h2 : ¬ (0 < s + -u) := fun h => hnot ⟨h, h1⟩
          simp [h1, h2]
        · simp [h1]
    have hK_split : ∀ᵐ u ∂volume,
        fK (s + -u) * expDensity α u =
          Set.indicator (Ioo (0 : ℝ) s)
            (fun u => (1 / α) * Real.exp (-s + (1 - 1 / α) * u)) u +
          Set.indicator (Ioi s)
            (fun u => (1 / α) * Real.exp (-((1 / α) * u))) u := by
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ s := by rw [ae_iff]; simp
      refine hne.mono fun u hus => ?_
      simp only [Set.indicator, Set.mem_Ioo, Set.mem_Ioi, expDensity_pos_eq hα, fK]
      by_cases hu0 : 0 < u
      · rcases lt_or_gt_of_ne hus with hlt | hgt
        · have hsu : 0 ≤ s + -u := by linarith
          have hn1 : ¬ (s < u) := not_lt.mpr hlt.le
          simp only [hu0, hlt, and_self, ↓reduceIte, hn1, add_zero, max_eq_left hsu]
          rw [show Real.exp (-(s + -u)) * (1 / α * Real.exp (-u / α)) =
              (1 / α) * (Real.exp (-(s + -u)) * Real.exp (-u / α)) by ring,
            ← Real.exp_add]
          congr 2; ring
        · have hsu : s + -u ≤ 0 := by linarith
          have hns : ¬ (u < s) := not_lt.mpr hgt.le
          simp only [hu0, hgt, hns, and_false, ↓reduceIte, zero_add, max_eq_right hsu, neg_zero,
            Real.exp_zero, one_mul]
          congr 1; ring_nf
      · have hn2 : ¬ (s < u) := by linarith
        simp [hu0, hn2]
    have hint1 : Integrable (Set.indicator (Ioo (0 : ℝ) s)
        (fun u => (1 / α) * Real.exp (-s + (1 - 1 / α) * u))) volume := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint2 : Integrable (Set.indicator (Ioi s)
        (fun u => (1 / α) * Real.exp (-((1 / α) * u)))) volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      have hna_neg : -(1 / α) < 0 := by
        have : 0 < 1 / α := by positivity
        linarith
      have h0 := (integrableOn_exp_mul_Ioi (a := -(1 / α)) hna_neg s).const_mul (1 / α)
      exact h0.congr (ae_of_all _ fun u => by ring_nf)
    rw [integral_congr_ae hK_split, integral_add hint1 hint2, hI_eq]
    have htail : ∫ u, Set.indicator (Ioi s)
        (fun u => (1 / α) * Real.exp (-((1 / α) * u))) u = Real.exp (-s / α) := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul]
      have h1 := integral_exp_mul_Ioi (a := -(1 / α)) (by
        have : 0 < 1 / α := by positivity
        linarith) s
      have heq : (fun u : ℝ => Real.exp (-((1 / α) * u))) =
          fun u : ℝ => Real.exp (-(1 / α) * u) := by ext u; ring_nf
      rw [heq, h1]
      have heq2 : -(1 / α) * s = -s / α := by ring
      rw [heq2]; field_simp
    rw [htail]
    set J : ℝ := ∫ u in (0 : ℝ)..s, Real.exp (-s + (1 - 1 / α) * u)
    have hftc : Real.exp (-s / α) - Real.exp (-s) = (1 - 1 / α) * J := by
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun z => Real.exp (-s + (1 - 1 / α) * z))
            ((1 - 1 / α) * Real.exp (-s + (1 - 1 / α) * u)) u := by
        intro u _
        have h1 : HasDerivAt (fun z => -s + (1 - 1 / α) * z) (1 - 1 / α) u := by
          simpa using ((hasDerivAt_id u).const_mul (1 - 1 / α)).const_add (-s)
        simpa [mul_comm] using h1.exp
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable 0 s)
      rw [intervalIntegral.integral_const_mul] at h
      have htop : -s + (1 - 1 / α) * s = -s / α := by ring
      have hbot : -s + (1 - 1 / α) * 0 = -s := by ring
      rw [htop, hbot] at h
      exact h.symm
    have hIoo : ∫ u, Set.indicator (Ioo (0 : ℝ) s)
        (fun u => (1 / α) * Real.exp (-s + (1 - 1 / α) * u)) u = (1 / α) * J := by
      rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul]
    rw [hIoo]
    have hmul : α * ((1 / α) * J) = J := by field_simp
    linarith
  · -- s ≤ 0: for all u > 0, s - u < 0 so fK(s - u) = 1, fI(s - u) = 0!
    have hsle : s ≤ 0 := not_lt.mp hs
    have hKs : fK s = 1 := by unfold fK; rw [max_eq_right hsle]; simp
    have hK_eq : (fun u : ℝ => fK (s + -u) * expDensity α u) = expDensity α := by
      ext u
      by_cases hu : 0 < u
      · have hsu : s + -u ≤ 0 := by linarith
        simp [fK, max_eq_right hsu]
      · simp [expDensity_pos_eq hα, hu]
    have hI_eq : (fun u : ℝ => fI (s + -u) * expDensity α u) = fun _ => 0 := by
      ext u
      by_cases hu : 0 < u
      · have hsu : ¬ (0 < s + -u) := by linarith
        simp [fI, hsu]
      · simp [expDensity_pos_eq hα, hu]
    rw [hKs, hK_eq, hI_eq, expDensity_integral hα.ne', integral_zero, sub_self, mul_zero]

/-- Explicit closed form of `ψ_β(s) = ∫ fI(s + y) expDensity β y dy` for `β > 0`. -/
lemma integral_fI_expDensity_pos {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    ∫ y : ℝ, fI (s + y) * expDensity β y =
      if 0 ≤ s then Real.exp (-s) / (β + 1) else Real.exp (s / β) / (β + 1) := by
  have hr : 0 < 1 + 1 / β := by positivity
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte]
    have h_eq : (fun y : ℝ => fI (s + y) * expDensity β y) =
        Set.indicator (Ioi (0 : ℝ))
          (fun y => (1 / β) * Real.exp (-s) * Real.exp (-((1 + 1 / β) * y))) := by
      ext y; rw [Set.indicator, expDensity_pos_eq hβ, fI]
      by_cases hy : 0 < y
      · have hsy : 0 < s + y := by linarith
        simp only [Set.mem_Ioi, hy, hsy, ↓reduceIte]
        rw [show Real.exp (-(s + y)) * (1 / β * Real.exp (-y / β)) =
            (1 / β) * (Real.exp (-(s + y)) * Real.exp (-y / β)) by ring,
          ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
      · simp [Set.mem_Ioi, hy]
    rw [h_eq, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_neg_Ioi (1 + 1 / β) hr]
    field_simp
  · simp only [hs, ↓reduceIte]
    have hsneg : s < 0 := not_le.mp hs
    have h_eq : (fun y : ℝ => fI (s + y) * expDensity β y) =
        Set.indicator (Ioi (-s))
          (fun y => (1 / β) * Real.exp (-s) * Real.exp (-((1 + 1 / β) * y))) := by
      ext y; rw [Set.indicator, expDensity_pos_eq hβ, fI]
      by_cases hy : -s < y
      · have hy0 : 0 < y := by linarith
        have hsy : 0 < s + y := by linarith
        simp only [Set.mem_Ioi, hy, hy0, hsy, ↓reduceIte]
        rw [show Real.exp (-(s + y)) * (1 / β * Real.exp (-y / β)) =
            (1 / β) * (Real.exp (-(s + y)) * Real.exp (-y / β)) by ring,
          ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
      · have hsy : ¬ (0 < s + y) := by linarith
        simp only [Set.mem_Ioi, hy, hsy, ↓reduceIte, zero_mul]
    rw [h_eq, ← integral_add_right_eq_self (fun y => Set.indicator (Ioi (-s))
        (fun z => (1 / β) * Real.exp (-s) * Real.exp (-((1 + 1 / β) * z))) y) (-s)]
    have h_shift : (fun y : ℝ => Set.indicator (Ioi (-s))
        (fun z => (1 / β) * Real.exp (-s) * Real.exp (-((1 + 1 / β) * z))) (y + -s)) =
        Set.indicator (Ioi (0 : ℝ))
          (fun y => (1 / β) * Real.exp (s / β) * Real.exp (-((1 + 1 / β) * y))) := by
      ext y; simp only [Set.indicator, Set.mem_Ioi]
      by_cases hy : 0 < y
      · have hy' : -s < y + -s := by linarith
        simp only [hy, hy', ↓reduceIte]
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
      · have hy' : ¬ (-s < y + -s) := by linarith
        simp [hy, hy']
    rw [h_shift, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_neg_Ioi (1 + 1 / β) hr]
    field_simp

/-- Pointwise 1D Stein identity for positive exponential shift (`β > 0`):
`fK(s) - ∫ fK(s + y) expDensity β y dy = β * ∫ fI(s + y) expDensity β y dy`. -/
lemma pointwise_stein_pos {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    fK s - (∫ y : ℝ, fK (s + y) * expDensity β y) =
      β * ∫ y : ℝ, fI (s + y) * expDensity β y := by
  rw [integral_fI_expDensity_pos hβ s]
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte]
    have hKs : fK s = Real.exp (-s) := by unfold fK; rw [max_eq_left hs]
    have h_eq : (fun y : ℝ => fK (s + y) * expDensity β y) =
        fun y : ℝ => fI (s + y) * expDensity β y := by
      ext y
      by_cases hy : 0 < y
      · have hsy : 0 < s + y := by linarith
        simp [fK, fI, hsy, max_eq_left hsy.le]
      · simp [expDensity_pos_eq hβ, hy]
    rw [hKs, h_eq, integral_fI_expDensity_pos hβ s]
    simp only [hs, ↓reduceIte]
    field_simp; ring
  · simp only [hs, ↓reduceIte]
    have hsneg : s < 0 := not_le.mp hs
    have hKs : fK s = 1 := by unfold fK; rw [max_eq_right hsneg.le]; simp
    rw [hKs]
    have hsplit : ∀ᵐ y ∂volume,
        fK (s + y) * expDensity β y =
          Set.indicator (Ioo (0 : ℝ) (-s)) (expDensity β) y +
          fI (s + y) * expDensity β y := by
      have hne : ∀ᵐ y : ℝ ∂volume, y ≠ -s := by rw [ae_iff]; simp
      refine hne.mono fun y hys => ?_
      simp only [Set.indicator, Set.mem_Ioo, expDensity_pos_eq hβ, fK, fI]
      by_cases hy0 : 0 < y
      · rcases lt_or_gt_of_ne hys with hlt | hgt
        · have hsy : s + y ≤ 0 := by linarith
          have hn : ¬ (0 < s + y) := by linarith
          simp [hy0, hlt, hn, max_eq_right hsy]
        · have hsy : 0 < s + y := by linarith
          have hns : ¬ (y < -s) := not_lt.mpr hgt.le
          simp [hy0, hns, hsy, max_eq_left hsy.le]
      · simp [hy0]
    have hint1 : Integrable (Set.indicator (Ioo (0 : ℝ) (-s)) (expDensity β)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact (expDensity_integrable hβ.ne').integrableOn
    have hint2 : Integrable (fun y => fI (s + y) * expDensity β y) volume :=
      integrable_bounded_mul (fI_measurable.comp (measurable_const.add measurable_id))
        (fun y => fI_nonneg _) (fun y => fI_le_one _) (expDensity_nonneg β)
        (expDensity_integrable hβ.ne')
    rw [integral_congr_ae hsplit, integral_add hint1 hint2, integral_fI_expDensity_pos hβ s]
    simp only [hs, ↓reduceIte]
    have hmid : ∫ y, Set.indicator (Ioo (0 : ℝ) (-s)) (expDensity β) y = 1 - Real.exp (s / β) := by
      rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ -s)]
      have hcongr : ∀ y ∈ Ioc (0 : ℝ) (-s),
          expDensity β y = (1 / β) * Real.exp (-y / β) := fun y hy => by
        simp [expDensity_pos_eq hβ, hy.1]
      rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ -s),
        setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ -s)]
      have hderiv : ∀ y ∈ uIcc (0 : ℝ) (-s),
          HasDerivAt (fun z => -Real.exp (-z / β)) ((1 / β) * Real.exp (-y / β)) y := by
        intro y _
        have h1 : HasDerivAt (fun z => -z / β) (-(1 / β)) y := by
          simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id y).neg.div_const β
        have h2 : HasDerivAt (fun z => -Real.exp (-z / β)) (-(Real.exp (-y / β) * -(1 / β))) y :=
          h1.exp.neg
        exact h2.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable 0 (-s))]
      simp only [neg_neg, neg_zero, zero_div, Real.exp_zero]
      ring
    rw [hmid]
    field_simp; ring

/-- Stein identity lifted to `Klist` and `Ilist` (negative shift `-α`, `α > 0`). -/
lemma Klist_stein_neg {α : ℝ} (hα : 0 < α) {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    Klist ((-α) :: cs) - Klist cs = α * Ilist ((-α) :: cs) := by
  have hna : (-α) ≠ 0 := by linarith
  by_cases hcs : cs = []
  · subst hcs
    rw [Klist_eq_integral (List.cons_ne_nil _ _), Ilist_eq_integral (List.cons_ne_nil _ _)]
    change (∫ y, fK y * expDensity (-α) y) - 1 = α * ∫ y, fI y * expDensity (-α) y
    have h0 := pointwise_stein_neg hα 0
    have hK0 : fK 0 = 1 := by simp [fK]
    simpa [hK0] using h0
  · have hp := expSumDensity_props cs hcs hnz
    rw [Klist_eq_integral (List.cons_ne_nil _ _), Klist_eq_integral hcs,
      Ilist_eq_integral (List.cons_ne_nil _ _), expSumDensity_cons hcs,
      integral_rconv_eq fK_measurable fK_nonneg fK_le_one
        (expDensity_nonneg (-α)) (expDensity_integrable hna) hp.2.1 hp.2.2.2.1,
      integral_rconv_eq fI_measurable fI_nonneg fI_le_one
        (expDensity_nonneg (-α)) (expDensity_integrable hna) hp.2.1 hp.2.2.2.1]
    have h1 : Integrable (fun s => (∫ y, fK (s + y) * expDensity (-α) y) * expSumDensity cs s) volume := by
      refine hp.2.2.2.1.mono' ?_ (ae_of_all _ fun s => ?_)
      · have hsm : StronglyMeasurable (Function.uncurry fun s y => fK (s + y) * expDensity (-α) y) :=
          ((fK_measurable.comp (measurable_fst.add measurable_snd)).mul
            ((expDensity_measurable (-α)).comp measurable_snd)).stronglyMeasurable
        exact hsm.integral_prod_right.aestronglyMeasurable.mul hp.1.aestronglyMeasurable
      · have hnn : 0 ≤ ∫ y, fK (s + y) * expDensity (-α) y :=
          integral_nonneg fun y => mul_nonneg (fK_nonneg _) (expDensity_nonneg _ _)
        have hle1 : ∫ y, fK (s + y) * expDensity (-α) y ≤ 1 := by
          calc ∫ y, fK (s + y) * expDensity (-α) y
              ≤ ∫ y, expDensity (-α) y := integral_mono
                (integrable_bounded_mul (fK_measurable.comp (measurable_const.add measurable_id))
                  (fun _ => fK_nonneg _) (fun _ => fK_le_one _)
                  (expDensity_nonneg (-α)) (expDensity_integrable hna))
                (expDensity_integrable hna)
                (fun y => mul_le_of_le_one_left (expDensity_nonneg _ _) (fK_le_one _))
            _ = 1 := expDensity_integral hna
        rw [Real.norm_of_nonneg (mul_nonneg hnn (hp.2.1 s))]
        exact mul_le_of_le_one_left (hp.2.1 s) hle1
    have h2 : Integrable (fun s => fK s * expSumDensity cs s) volume :=
      integrable_bounded_mul fK_measurable fK_nonneg fK_le_one hp.2.1 hp.2.2.2.1
    rw [← integral_sub h1 h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have hpt := pointwise_stein_neg hα s
    calc (∫ y, fK (s + y) * expDensity (-α) y) * expSumDensity cs s - fK s * expSumDensity cs s
        = ((∫ y, fK (s + y) * expDensity (-α) y) - fK s) * expSumDensity cs s := by ring
      _ = (α * ∫ y, fI (s + y) * expDensity (-α) y) * expSumDensity cs s := by rw [hpt]
      _ = α * ((∫ y, fI (s + y) * expDensity (-α) y) * expSumDensity cs s) := by ring

/-- Stein identity lifted to `Klist` and `Ilist` (positive shift `+β`, `β > 0`). -/
lemma Klist_stein_pos {β : ℝ} (hβ : 0 < β) {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    Klist cs - Klist (β :: cs) = β * Ilist (β :: cs) := by
  by_cases hcs : cs = []
  · subst hcs
    rw [Klist_eq_integral (List.cons_ne_nil _ _), Ilist_eq_integral (List.cons_ne_nil _ _)]
    change 1 - (∫ y, fK y * expDensity β y) = β * ∫ y, fI y * expDensity β y
    have h0 := pointwise_stein_pos hβ 0
    have hK0 : fK 0 = 1 := by simp [fK]
    simpa [hK0] using h0
  · have hp := expSumDensity_props cs hcs hnz
    rw [Klist_eq_integral hcs, Klist_eq_integral (List.cons_ne_nil _ _),
      Ilist_eq_integral (List.cons_ne_nil _ _), expSumDensity_cons hcs,
      integral_rconv_eq fK_measurable fK_nonneg fK_le_one
        (expDensity_nonneg β) (expDensity_integrable hβ.ne') hp.2.1 hp.2.2.2.1,
      integral_rconv_eq fI_measurable fI_nonneg fI_le_one
        (expDensity_nonneg β) (expDensity_integrable hβ.ne') hp.2.1 hp.2.2.2.1]
    have h1 : Integrable (fun s => fK s * expSumDensity cs s) volume :=
      integrable_bounded_mul fK_measurable fK_nonneg fK_le_one hp.2.1 hp.2.2.2.1
    have h2 : Integrable (fun s => (∫ y, fK (s + y) * expDensity β y) * expSumDensity cs s) volume := by
      refine hp.2.2.2.1.mono' ?_ (ae_of_all _ fun s => ?_)
      · have hsm : StronglyMeasurable (Function.uncurry fun s y => fK (s + y) * expDensity β y) :=
          ((fK_measurable.comp (measurable_fst.add measurable_snd)).mul
            ((expDensity_measurable β).comp measurable_snd)).stronglyMeasurable
        exact hsm.integral_prod_right.aestronglyMeasurable.mul hp.1.aestronglyMeasurable
      · have hnn : 0 ≤ ∫ y, fK (s + y) * expDensity β y :=
          integral_nonneg fun y => mul_nonneg (fK_nonneg _) (expDensity_nonneg _ _)
        have hle1 : ∫ y, fK (s + y) * expDensity β y ≤ 1 := by
          calc ∫ y, fK (s + y) * expDensity β y
              ≤ ∫ y, expDensity β y := integral_mono
                (integrable_bounded_mul (fK_measurable.comp (measurable_const.add measurable_id))
                  (fun _ => fK_nonneg _) (fun _ => fK_le_one _)
                  (expDensity_nonneg β) (expDensity_integrable hβ.ne'))
                (expDensity_integrable hβ.ne')
                (fun y => mul_le_of_le_one_left (expDensity_nonneg _ _) (fK_le_one _))
            _ = 1 := expDensity_integral hβ.ne'
        rw [Real.norm_of_nonneg (mul_nonneg hnn (hp.2.1 s))]
        exact mul_le_of_le_one_left (hp.2.1 s) hle1
    rw [← integral_sub h1 h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have hpt := pointwise_stein_pos hβ s
    calc fK s * expSumDensity cs s - (∫ y, fK (s + y) * expDensity β y) * expSumDensity cs s
        = (fK s - ∫ y, fK (s + y) * expDensity β y) * expSumDensity cs s := by ring
      _ = (β * ∫ y, fI (s + y) * expDensity β y) * expSumDensity cs s := by rw [hpt]
      _ = β * ((∫ y, fI (s + y) * expDensity β y) * expSumDensity cs s) := by ring

lemma Ilist_nonneg (cs : List ℝ) (hnz : ∀ c ∈ cs, c ≠ 0) : 0 ≤ Ilist cs := by
  by_cases hcs : cs = []
  · subst hcs; simp [Ilist]
  · rw [Ilist_eq_integral hcs]
    exact integral_nonneg fun t => mul_nonneg (fI_nonneg t) ((expSumDensity_props cs hcs hnz).2.1 t)

lemma Klist_nonneg (cs : List ℝ) (hnz : ∀ c ∈ cs, c ≠ 0) : 0 ≤ Klist cs := by
  by_cases hcs : cs = []
  · subst hcs; simp [Klist]
  · rw [Klist_eq_integral hcs]
    exact integral_nonneg fun t => mul_nonneg (fK_nonneg t) ((expSumDensity_props cs hcs hnz).2.1 t)

lemma Klist_le_one (cs : List ℝ) (hnz : ∀ c ∈ cs, c ≠ 0) : Klist cs ≤ 1 := by
  by_cases hcs : cs = []
  · subst hcs; simp [Klist]
  · have hp := expSumDensity_props cs hcs hnz
    rw [Klist_eq_integral hcs, ← hp.2.2.2.2.1]
    exact integral_mono (integrable_bounded_mul fK_measurable fK_nonneg fK_le_one hp.2.1 hp.2.2.2.1)
      hp.2.2.2.1 (fun t => mul_le_of_le_one_left (hp.2.1 t) (fK_le_one t))

/-- Strictly positive `Ilist (β :: cs)` whenever `β > 0`. -/
lemma Ilist_pos_of_pos {β : ℝ} (hβ : 0 < β) {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    0 < Ilist (β :: cs) := by
  by_cases hcs : cs = []
  · subst hcs
    rw [Ilist_eq_integral (List.cons_ne_nil _ _)]
    change 0 < ∫ y, fI y * expDensity β y
    have h0 := integral_fI_expDensity_pos hβ 0
    simp only [zero_add, le_refl, ↓reduceIte, neg_zero, Real.exp_zero] at h0
    rw [h0]; positivity
  · have hp := expSumDensity_props cs hcs hnz
    rw [Ilist_eq_integral (List.cons_ne_nil _ _), expSumDensity_cons hcs,
      integral_rconv_eq fI_measurable fI_nonneg fI_le_one
        (expDensity_nonneg β) (expDensity_integrable hβ.ne') hp.2.1 hp.2.2.2.1]
    have hpsi_pos : ∀ s : ℝ, 0 < ∫ y, fI (s + y) * expDensity β y := by
      intro s; rw [integral_fI_expDensity_pos hβ s]; split_ifs <;> positivity
    -- Since ∫ expSumDensity cs = 1 > 0 and ψ_β > 0 everywhere, the integral is strictly > 0!
    by_contra hle
    push Not at hle
    have hnn : ∀ s, 0 ≤ (∫ y, fI (s + y) * expDensity β y) * expSumDensity cs s :=
      fun s => mul_nonneg (hpsi_pos s).le (hp.2.1 s)
    have hint : Integrable (fun s => (∫ y, fI (s + y) * expDensity β y) * expSumDensity cs s) volume := by
      refine hp.2.2.2.1.mono' ?_ (ae_of_all _ fun s => ?_)
      · have hsm : StronglyMeasurable (Function.uncurry fun s y => fI (s + y) * expDensity β y) :=
          ((fI_measurable.comp (measurable_fst.add measurable_snd)).mul
            ((expDensity_measurable β).comp measurable_snd)).stronglyMeasurable
        exact hsm.integral_prod_right.aestronglyMeasurable.mul hp.1.aestronglyMeasurable
      · have hle1 : ∫ y, fI (s + y) * expDensity β y ≤ 1 := by
          rw [integral_fI_expDensity_pos hβ s]
          split_ifs with hs
          · have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            exact (div_le_one (by linarith)).mpr (by linarith)
          · have h1 : Real.exp (s / β) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (not_le.mp hs).le hβ.le)
            exact (div_le_one (by linarith)).mpr (by linarith)
        rw [Real.norm_of_nonneg (hnn s)]
        exact mul_le_of_le_one_left (hp.2.1 s) hle1
    have hzero : ∫ s, (∫ y, fI (s + y) * expDensity β y) * expSumDensity cs s = 0 :=
      le_antisymm hle (integral_nonneg hnn)
    have hae : (fun s => (∫ y, fI (s + y) * expDensity β y) * expSumDensity cs s) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero
    have hae_f : expSumDensity cs =ᵐ[volume] 0 := by
      refine hae.mono fun s hs => ?_
      have hprod0 : (∫ y, fI (s + y) * expDensity β y) * expSumDensity cs s = 0 := hs
      exact (mul_eq_zero.mp hprod0).resolve_left (hpsi_pos s).ne'
    have h1 : ∫ s, expSumDensity cs s = 0 := by
      rw [integral_congr_ae hae_f]; simp
    linarith [hp.2.2.2.2.1]

/-- When all entries of `cs` are negative, `expSumDensity cs t = 0` for `t ≥ 0`. -/
lemma expSumDensity_eq_zero_of_all_neg : ∀ cs : List ℝ, cs ≠ [] → (∀ c ∈ cs, c < 0) →
    ∀ t : ℝ, 0 ≤ t → expSumDensity cs t = 0
  | [], hne, _, _, _ => absurd rfl hne
  | [c], _, hneg, t, ht => by
    have hc : c < 0 := hneg c (by simp)
    simp [expSumDensity, expDensity_neg_eq hc, not_lt.mpr ht]
  | c :: d :: rest, _, hneg, t, ht => by
    rw [expSumDensity_cons (List.cons_ne_nil d rest)]
    unfold rconv
    have hc : c < 0 := hneg c (by simp)
    have hih := expSumDensity_eq_zero_of_all_neg (d :: rest) (List.cons_ne_nil _ _)
      (fun x hx => hneg x (List.mem_cons_of_mem c hx))
    have hzero : (fun y : ℝ => expDensity c (t - y) * expSumDensity (d :: rest) y) = fun _ => 0 := by
      ext y
      by_cases hy : 0 ≤ y
      · rw [hih y hy, mul_zero]
      · have hty : ¬ (t - y < 0) := by linarith
        simp [expDensity_neg_eq hc, hty]
    rw [hzero, integral_zero]

lemma Ilist_eq_zero_of_all_neg {cs : List ℝ} (hneg : ∀ c ∈ cs, c < 0) : Ilist cs = 0 := by
  by_cases hcs : cs = []
  · subst hcs; rfl
  · rw [Ilist_eq_integral hcs]
    have hzero : (fun t => fI t * expSumDensity cs t) = fun _ => 0 := by
      ext t
      by_cases ht : 0 < t
      · rw [expSumDensity_eq_zero_of_all_neg cs hcs hneg t ht.le, mul_zero]
      · simp [fI, ht]
    rw [hzero, integral_zero]

lemma Klist_eq_one_of_all_neg {cs : List ℝ} (hneg : ∀ c ∈ cs, c < 0) : Klist cs = 1 := by
  by_cases hcs : cs = []
  · subst hcs; rfl
  · have hnz : ∀ c ∈ cs, c ≠ 0 := fun c hc => (hneg c hc).ne
    have hp := expSumDensity_props cs hcs hnz
    rw [Klist_eq_integral hcs, ← hp.2.2.2.2.1]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    by_cases ht : 0 ≤ t
    · rw [expSumDensity_eq_zero_of_all_neg cs hcs hneg t ht, mul_zero]
    · have htle : t ≤ 0 := (not_le.mp ht).le
      simp [fK, max_eq_right htle]

/-- For all-positive `cs`, `Klist cs = ∏_{c ∈ cs} 1 / (c + 1)`. -/
lemma expSumDensity_eq_zero_of_all_pos : ∀ cs : List ℝ, cs ≠ [] → (∀ c ∈ cs, 0 < c) →
    ∀ t : ℝ, t ≤ 0 → expSumDensity cs t = 0
  | [], hne, _, _, _ => absurd rfl hne
  | [c], _, hpos, t, ht => by
    have hc : 0 < c := hpos c (by simp)
    simp [expSumDensity, expDensity_pos_eq hc, not_lt.mpr ht]
  | c :: d :: rest, _, hpos, t, ht => by
    rw [expSumDensity_cons (List.cons_ne_nil d rest)]
    unfold rconv
    have hc : 0 < c := hpos c (by simp)
    have hih := expSumDensity_eq_zero_of_all_pos (d :: rest) (List.cons_ne_nil _ _)
      (fun x hx => hpos x (List.mem_cons_of_mem c hx))
    have hzero : (fun y : ℝ => expDensity c (t - y) * expSumDensity (d :: rest) y) = fun _ => 0 := by
      ext y
      by_cases hy : y ≤ 0
      · rw [hih y hy, mul_zero]
      · have hty : ¬ (0 < t - y) := by linarith
        simp [expDensity_pos_eq hc, hty]
    rw [hzero, integral_zero]

lemma Klist_cons_pos_of_all_pos {β : ℝ} (hβ : 0 < β) {cs : List ℝ} (hpos : ∀ c ∈ cs, 0 < c) :
    Klist (β :: cs) = Klist cs / (β + 1) := by
  have hnz : ∀ c ∈ cs, c ≠ 0 := fun c hc => (hpos c hc).ne'
  by_cases hcs : cs = []
  · subst hcs
    have hst := Klist_stein_pos hβ hnz
    have hI : Ilist [β] = 1 / (β + 1) := by
      rw [Ilist_eq_integral (List.cons_ne_nil _ _)]
      change ∫ y, fI y * expDensity β y = 1 / (β + 1)
      have h0 := integral_fI_expDensity_pos hβ 0
      simpa using h0
    simp only [Klist] at hst ⊢
    change (∫ t, fK t * expDensity β t) = 1 / (β + 1)
    rw [hI] at hst
    have : 1 - (∫ t, fK t * expDensity β t) = β * (1 / (β + 1)) := hst
    field_simp at this ⊢; linarith
  · have hp := expSumDensity_props cs hcs hnz
    have hst := Klist_stein_pos hβ hnz
    -- Since expSumDensity cs vanishes on t ≤ 0, for t > 0 we have fK t = exp(-t) and ψ_β(t) = exp(-t)/(β+1)!
    have hI_eq : Ilist (β :: cs) = Klist cs / (β + 1) := by
      rw [Ilist_eq_integral (List.cons_ne_nil _ _), expSumDensity_cons hcs,
        integral_rconv_eq fI_measurable fI_nonneg fI_le_one
          (expDensity_nonneg β) (expDensity_integrable hβ.ne') hp.2.1 hp.2.2.2.1,
        Klist_eq_integral hcs, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      by_cases hs : 0 ≤ s
      · rw [integral_fI_expDensity_pos hβ s]
        simp only [hs, ↓reduceIte, fK, max_eq_left hs]
        ring
      · rw [expSumDensity_eq_zero_of_all_pos cs hcs hpos s (not_le.mp hs).le]
        simp
    rw [hI_eq] at hst
    field_simp at hst ⊢; linarith

/-- Helper to lift an a.e. linear identity `a₁ g₁ = a₂ g₂ + a₃ g₃` to `Ilist` convolved with `cs`. -/
lemma integral_fI_rconv_linear {g₁ g₂ g₃ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) (hg₃ : Integrable g₃ volume)
    (h0₁ : ∀ t, 0 ≤ g₁ t) (h0₂ : ∀ t, 0 ≤ g₂ t) (h0₃ : ∀ t, 0 ≤ g₃ t)
    (hlin : ∀ᵐ t ∂volume, a₁ * g₁ t = a₂ * g₂ t + a₃ * g₃ t)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    a₁ * (if cs = [] then ∫ t, fI t * g₁ t else ∫ t, fI t * rconv g₁ (expSumDensity cs) t) =
      a₂ * (if cs = [] then ∫ t, fI t * g₂ t else ∫ t, fI t * rconv g₂ (expSumDensity cs) t) +
      a₃ * (if cs = [] then ∫ t, fI t * g₃ t else ∫ t, fI t * rconv g₃ (expSumDensity cs) t) := by
  by_cases hcs : cs = []
  · simp only [hcs, ↓reduceIte]
    have i1 := integrable_bounded_mul fI_measurable fI_nonneg fI_le_one h0₁ hg₁
    have i2 := integrable_bounded_mul fI_measurable fI_nonneg fI_le_one h0₂ hg₂
    have i3 := integrable_bounded_mul fI_measurable fI_nonneg fI_le_one h0₃ hg₃
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i2.const_mul a₂) (i3.const_mul a₃)]
    refine integral_congr_ae (hlin.mono fun t ht => ?_)
    calc a₁ * (fI t * g₁ t) = fI t * (a₁ * g₁ t) := by ring
      _ = fI t * (a₂ * g₂ t + a₃ * g₃ t) := by rw [ht]
      _ = a₂ * (fI t * g₂ t) + a₃ * (fI t * g₃ t) := by ring
  · simp only [hcs, ↓reduceIte]
    have hp := expSumDensity_props cs hcs hnz
    rcases hp.2.2.1 with ⟨M, hM⟩
    have i1 := integrable_bounded_mul fI_measurable fI_nonneg fI_le_one
      (rconv_nonneg h0₁ hp.2.1) (rconv_integrable hg₁ hp.2.2.2.1)
    have i2 := integrable_bounded_mul fI_measurable fI_nonneg fI_le_one
      (rconv_nonneg h0₂ hp.2.1) (rconv_integrable hg₂ hp.2.2.2.1)
    have i3 := integrable_bounded_mul fI_measurable fI_nonneg fI_le_one
      (rconv_nonneg h0₃ hp.2.1) (rconv_integrable hg₃ hp.2.2.2.1)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i2.const_mul a₂) (i3.const_mul a₃)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hpt : a₁ * rconv g₁ (expSumDensity cs) t =
        a₂ * rconv g₂ (expSumDensity cs) t + a₃ * rconv g₃ (expSumDensity cs) t := by
      rw [rconv_comm (f := g₁), rconv_comm (f := g₂), rconv_comm (f := g₃)]
      unfold rconv
      have s1 := rconv_slice_integrable_of_bounded hp.1 hp.2.1 hM h0₁ hg₁ t
      have s2 := rconv_slice_integrable_of_bounded hp.1 hp.2.1 hM h0₂ hg₂ t
      have s3 := rconv_slice_integrable_of_bounded hp.1 hp.2.1 hM h0₃ hg₃ t
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (s2.const_mul a₂) (s3.const_mul a₃)]
      refine integral_congr_ae (hlin.mono fun y hy => ?_)
      calc a₁ * (expSumDensity cs (t - y) * g₁ y) = expSumDensity cs (t - y) * (a₁ * g₁ y) := by ring
        _ = expSumDensity cs (t - y) * (a₂ * g₂ y + a₃ * g₃ y) := by rw [hy]
        _ = a₂ * (expSumDensity cs (t - y) * g₂ y) + a₃ * (expSumDensity cs (t - y) * g₃ y) := by ring
    calc a₁ * (fI t * rconv g₁ (expSumDensity cs) t)
        = fI t * (a₁ * rconv g₁ (expSumDensity cs) t) := by ring
      _ = fI t * (a₂ * rconv g₂ (expSumDensity cs) t + a₃ * rconv g₃ (expSumDensity cs) t) := by rw [hpt]
      _ = a₂ * (fI t * rconv g₂ (expSumDensity cs) t) + a₃ * (fI t * rconv g₃ (expSumDensity cs) t) := by ring

lemma expSumDensity_two_cons {c₁ c₂ : ℝ} (_hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    expSumDensity (c₁ :: c₂ :: cs) =
      if cs = [] then rconv (expDensity c₁) (expDensity c₂)
      else rconv (rconv (expDensity c₁) (expDensity c₂)) (expSumDensity cs) := by
  by_cases hcs : cs = []
  · subst hcs; simp [expSumDensity]
  · simp only [hcs, ↓reduceIte]
    rw [expSumDensity_cons (List.cons_ne_nil c₂ cs), expSumDensity_cons hcs]
    rcases expDensity_bounded c₁ with ⟨M₁, hM₁⟩
    have hp := expSumDensity_props cs hcs hnz
    ext t
    exact (rconv_assoc (expDensity_measurable c₁) (expDensity_nonneg c₁) hM₁
      (expDensity_nonneg c₂) (expDensity_integrable hc₂) hp.2.1 hp.2.2.2.1 t).symm

/-- Lifted identity for two positive exponentials:
`(b₁ - b₂) * Ilist (b₁ :: b₂ :: cs) = b₁ * Ilist (b₁ :: cs) - b₂ * Ilist (b₂ :: cs)`. -/
lemma Ilist_pos_pos {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    (b₁ - b₂) * Ilist (b₁ :: b₂ :: cs) = b₁ * Ilist (b₁ :: cs) - b₂ * Ilist (b₂ :: cs) := by
  have h1 := integral_fI_rconv_linear (a₁ := b₁ - b₂) (a₂ := b₁) (a₃ := -b₂)
    (rconv_integrable (expDensity_integrable hb₁.ne') (expDensity_integrable hb₂.ne'))
    (expDensity_integrable hb₁.ne') (expDensity_integrable hb₂.ne')
    (rconv_nonneg (expDensity_nonneg b₁) (expDensity_nonneg b₂))
    (expDensity_nonneg b₁) (expDensity_nonneg b₂)
    (ae_of_all _ fun t => by
      have := rconv_expDensity_pos_pos hb₁ hb₂ t; linarith) hnz
  by_cases hcs : cs = []
  · subst hcs
    simp only [↓reduceIte, Ilist_eq_integral (List.cons_ne_nil _ _)] at h1 ⊢
    rw [expSumDensity_two_cons hb₁.ne' hb₂.ne' hnz]
    simp only [↓reduceIte, expSumDensity] at h1 ⊢
    linarith
  · simp only [hcs, ↓reduceIte, Ilist_eq_integral (List.cons_ne_nil _ _)] at h1 ⊢
    rw [expSumDensity_two_cons hb₁.ne' hb₂.ne' hnz, expSumDensity_cons hcs, expSumDensity_cons hcs]
    simp only [hcs, ↓reduceIte]
    linarith

/-- Lifted identity for two negative exponentials:
`(a₁ - a₂) * Ilist ((-a₁) :: (-a₂) :: cs) = a₁ * Ilist ((-a₁) :: cs) - a₂ * Ilist ((-a₂) :: cs)`. -/
lemma Ilist_neg_neg {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    (a₁ - a₂) * Ilist ((-a₁) :: (-a₂) :: cs) =
      a₁ * Ilist ((-a₁) :: cs) - a₂ * Ilist ((-a₂) :: cs) := by
  have hna₁ : (-a₁) ≠ 0 := by linarith
  have hna₂ : (-a₂) ≠ 0 := by linarith
  have h1 := integral_fI_rconv_linear (a₁ := a₁ - a₂) (a₂ := a₁) (a₃ := -a₂)
    (rconv_integrable (expDensity_integrable hna₁) (expDensity_integrable hna₂))
    (expDensity_integrable hna₁) (expDensity_integrable hna₂)
    (rconv_nonneg (expDensity_nonneg (-a₁)) (expDensity_nonneg (-a₂)))
    (expDensity_nonneg (-a₁)) (expDensity_nonneg (-a₂))
    (ae_of_all _ fun t => by
      have := rconv_expDensity_neg_neg ha₁ ha₂ t; linarith) hnz
  by_cases hcs : cs = []
  · subst hcs
    simp only [↓reduceIte, Ilist_eq_integral (List.cons_ne_nil _ _)] at h1 ⊢
    rw [expSumDensity_two_cons hna₁ hna₂ hnz]
    simp only [↓reduceIte, expSumDensity] at h1 ⊢
    linarith
  · simp only [hcs, ↓reduceIte, Ilist_eq_integral (List.cons_ne_nil _ _)] at h1 ⊢
    rw [expSumDensity_two_cons hna₁ hna₂ hnz, expSumDensity_cons hcs, expSumDensity_cons hcs]
    simp only [hcs, ↓reduceIte]
    linarith

/-- Lifted identity for one positive and one negative exponential:
`(b + a) * Ilist (b :: (-a) :: cs) = b * Ilist (b :: cs) + a * Ilist ((-a) :: cs)`. -/
lemma Ilist_pos_neg {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    (b + a) * Ilist (b :: (-a) :: cs) =
      b * Ilist (b :: cs) + a * Ilist ((-a) :: cs) := by
  have hna : (-a) ≠ 0 := by linarith
  have h1 := integral_fI_rconv_linear (a₁ := b + a) (a₂ := b) (a₃ := a)
    (rconv_integrable (expDensity_integrable hb.ne') (expDensity_integrable hna))
    (expDensity_integrable hb.ne') (expDensity_integrable hna)
    (rconv_nonneg (expDensity_nonneg b) (expDensity_nonneg (-a)))
    (expDensity_nonneg b) (expDensity_nonneg (-a))
    (rconv_expDensity_pos_neg_ae hb ha) hnz
  by_cases hcs : cs = []
  · subst hcs
    simp only [↓reduceIte, Ilist_eq_integral (List.cons_ne_nil _ _)] at h1 ⊢
    rw [expSumDensity_two_cons hb.ne' hna hnz]
    simp only [↓reduceIte, expSumDensity] at h1 ⊢
    linarith
  · simp only [hcs, ↓reduceIte, Ilist_eq_integral (List.cons_ne_nil _ _)] at h1 ⊢
    rw [expSumDensity_two_cons hb.ne' hna hnz, expSumDensity_cons hcs, expSumDensity_cons hcs]
    simp only [hcs, ↓reduceIte]
    linarith

/-- `phiAlpha α s = ∫ fI(s + y) expDensity (-α) y dy`. -/
noncomputable def phiAlpha (α s : ℝ) : ℝ :=
  ∫ y : ℝ, fI (s + y) * expDensity (-α) y

/-- `psiBeta β s = ∫ fI(s + y) expDensity β y dy`. -/
noncomputable def psiBeta (β s : ℝ) : ℝ :=
  ∫ y : ℝ, fI (s + y) * expDensity β y

lemma phiAlpha_nonneg (α s : ℝ) : 0 ≤ phiAlpha α s :=
  integral_nonneg fun _ => mul_nonneg (fI_nonneg _) (expDensity_nonneg _ _)

lemma phiAlpha_le_one {α : ℝ} (hα : 0 < α) (s : ℝ) : phiAlpha α s ≤ 1 := by
  have hna : (-α) ≠ 0 := by linarith
  calc phiAlpha α s
      ≤ ∫ y, expDensity (-α) y := integral_mono
        (integrable_bounded_mul (fI_measurable.comp (measurable_const.add measurable_id))
          (fun _ => fI_nonneg _) (fun _ => fI_le_one _)
          (expDensity_nonneg (-α)) (expDensity_integrable hna))
        (expDensity_integrable hna)
        (fun y => mul_le_of_le_one_left (expDensity_nonneg _ _) (fI_le_one _))
    _ = 1 := expDensity_integral hna

lemma psiBeta_nonneg (β s : ℝ) : 0 ≤ psiBeta β s :=
  integral_nonneg fun _ => mul_nonneg (fI_nonneg _) (expDensity_nonneg _ _)

lemma psiBeta_le_one {β : ℝ} (hβ : 0 < β) (s : ℝ) : psiBeta β s ≤ 1 := by
  calc psiBeta β s
      ≤ ∫ y, expDensity β y := integral_mono
        (integrable_bounded_mul (fI_measurable.comp (measurable_const.add measurable_id))
          (fun _ => fI_nonneg _) (fun _ => fI_le_one _)
          (expDensity_nonneg β) (expDensity_integrable hβ.ne'))
        (expDensity_integrable hβ.ne')
        (fun y => mul_le_of_le_one_left (expDensity_nonneg _ _) (fI_le_one _))
    _ = 1 := expDensity_integral hβ.ne'

lemma phiAlpha_measurable (α : ℝ) : Measurable (phiAlpha α) := by
  unfold phiAlpha
  have hsm : StronglyMeasurable (Function.uncurry fun s y : ℝ => fI (s + y) * expDensity (-α) y) :=
    ((fI_measurable.comp (measurable_fst.add measurable_snd)).mul
      ((expDensity_measurable (-α)).comp measurable_snd)).stronglyMeasurable
  exact hsm.integral_prod_right.measurable

lemma psiBeta_measurable (β : ℝ) : Measurable (psiBeta β) := by
  unfold psiBeta
  have hsm : StronglyMeasurable (Function.uncurry fun s y : ℝ => fI (s + y) * expDensity β y) :=
    ((fI_measurable.comp (measurable_fst.add measurable_snd)).mul
      ((expDensity_measurable β).comp measurable_snd)).stronglyMeasurable
  exact hsm.integral_prod_right.measurable

lemma phiAlpha_eq_zero_of_nonpos {α s : ℝ} (hα : 0 < α) (hs : s ≤ 0) :
    phiAlpha α s = 0 := by
  unfold phiAlpha
  rw [← integral_comp_neg_real (fun y => fI (s + y) * expDensity (-α) y)]
  simp only [expDensity_neg_arg α]
  have hzero : (fun u : ℝ => fI (s + -u) * expDensity α u) = fun _ => 0 := by
    ext u
    by_cases hu : 0 < u
    · have hsu : ¬ (0 < s + -u) := by linarith
      simp [fI, hsu]
    · simp [expDensity_pos_eq hα, hu]
  rw [hzero, integral_zero]

lemma phiAlpha_pos_formula {α s : ℝ} (hα : 0 < α) (_hs : 0 < s) :
    phiAlpha α s =
      (1 / α) * Real.exp (-s) * ∫ u in Ioo (0 : ℝ) s, Real.exp ((1 - 1 / α) * u) := by
  unfold phiAlpha
  rw [← integral_comp_neg_real (fun y => fI (s + y) * expDensity (-α) y)]
  simp only [expDensity_neg_arg α]
  have h_eq : (fun u : ℝ => fI (s + -u) * expDensity α u) =
      Set.indicator (Ioo (0 : ℝ) s)
        (fun u => (1 / α) * Real.exp (-s) * Real.exp ((1 - 1 / α) * u)) := by
    ext u; rw [Set.indicator, expDensity_pos_eq hα, fI]
    by_cases hu : 0 < u ∧ u < s
    · have hsu : 0 < s + -u := by linarith
      simp only [Set.mem_Ioo, hu, and_self, ↓reduceIte, hsu]
      rw [show Real.exp (-(s + -u)) * (1 / α * Real.exp (-u / α)) =
          (1 / α) * (Real.exp (-(s + -u)) * Real.exp (-u / α)) by ring,
        ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; ring
    · have hnot : ¬ (0 < s + -u ∧ 0 < u) := fun ⟨a, b⟩ => hu ⟨b, by linarith⟩
      simp only [Set.mem_Ioo, hu, ↓reduceIte]
      by_cases h1 : 0 < u
      · have h2 : ¬ (0 < s + -u) := fun h => hnot ⟨h, h1⟩
        simp [h1, h2]
      · simp [h1]
  rw [h_eq, integral_indicator measurableSet_Ioo, integral_const_mul]

/-- The pair `(psiBeta β, phiAlpha α)` is TP₂: for `s₁ ≤ s₂`,
`psiBeta β s₂ * phiAlpha α s₁ ≤ psiBeta β s₁ * phiAlpha α s₂`. -/
lemma psiBeta_phiAlpha_tp2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    psiBeta β s₂ * phiAlpha α s₁ ≤ psiBeta β s₁ * phiAlpha α s₂ := by
  by_cases h1 : s₁ ≤ 0
  · rw [phiAlpha_eq_zero_of_nonpos hα h1, mul_zero]
    exact mul_nonneg (psiBeta_nonneg β s₁) (phiAlpha_nonneg α s₂)
  · have hs1 : 0 < s₁ := not_le.mp h1
    have hs2 : 0 < s₂ := lt_of_lt_of_le hs1 hs
    rw [phiAlpha_pos_formula hα hs1, phiAlpha_pos_formula hα hs2]
    have hp1 : psiBeta β s₁ = Real.exp (-s₁) / (β + 1) := by
      unfold psiBeta; rw [integral_fI_expDensity_pos hβ s₁]; simp [hs1.le]
    have hp2 : psiBeta β s₂ = Real.exp (-s₂) / (β + 1) := by
      unfold psiBeta; rw [integral_fI_expDensity_pos hβ s₂]; simp [hs2.le]
    rw [hp1, hp2]
    have hmono : (∫ u in Ioo (0 : ℝ) s₁, Real.exp ((1 - 1 / α) * u)) ≤
        ∫ u in Ioo (0 : ℝ) s₂, Real.exp ((1 - 1 / α) * u) := by
      refine setIntegral_mono_set
        ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_of_all _ fun u => Real.exp_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo_right hs))
    have hcoeff : 0 ≤ (1 / α) * (Real.exp (-s₁) * Real.exp (-s₂)) / (β + 1) := by positivity
    have hL : Real.exp (-s₂) / (β + 1) *
        (1 / α * Real.exp (-s₁) * ∫ u in Ioo (0 : ℝ) s₁, Real.exp ((1 - 1 / α) * u)) =
        ((1 / α) * (Real.exp (-s₁) * Real.exp (-s₂)) / (β + 1)) *
          ∫ u in Ioo (0 : ℝ) s₁, Real.exp ((1 - 1 / α) * u) := by ring
    have hR : Real.exp (-s₁) / (β + 1) *
        (1 / α * Real.exp (-s₂) * ∫ u in Ioo (0 : ℝ) s₂, Real.exp ((1 - 1 / α) * u)) =
        ((1 / α) * (Real.exp (-s₁) * Real.exp (-s₂)) / (β + 1)) *
          ∫ u in Ioo (0 : ℝ) s₂, Real.exp ((1 - 1 / α) * u) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hmono hcoeff

/-- Core 2×2 TP₂ determinant inequality:
for any `α, β, α_r, β_r > 0` and any list `cs` of nonzero reals,
`Ilist ((-α) :: (-α_r) :: cs) * Ilist (β :: β_r :: cs) ≤ Ilist ((-α) :: β_r :: cs) * Ilist (β :: (-α_r) :: cs)`. -/
lemma det_nonneg {α β α_r β_r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαr : 0 < α_r) (hβr : 0 < β_r)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    Ilist ((-α) :: (-α_r) :: cs) * Ilist (β :: β_r :: cs) ≤
      Ilist ((-α) :: β_r :: cs) * Ilist (β :: (-α_r) :: cs) := by
  have hna : (-α) ≠ 0 := by linarith
  have hnar : (-α_r) ≠ 0 := by linarith
  have hnz0 : ∀ c ∈ (-α_r) :: cs, c ≠ 0 := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [hnar, hnz c h]
  have hnz1 : ∀ c ∈ β_r :: cs, c ≠ 0 := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [hβr.ne', hnz c h]
  have hp0 := expSumDensity_props ((-α_r) :: cs) (List.cons_ne_nil _ _) hnz0
  have hp1 := expSumDensity_props (β_r :: cs) (List.cons_ne_nil _ _) hnz1
  -- Express all four Ilist values as integrals against f₀ = expSumDensity ((-α_r) :: cs) and f₁ = expSumDensity (β_r :: cs)
  have hPhi0 : Ilist ((-α) :: (-α_r) :: cs) = ∫ s, phiAlpha α s * expSumDensity ((-α_r) :: cs) s := by
    rw [Ilist_eq_integral (List.cons_ne_nil _ _), expSumDensity_cons (List.cons_ne_nil _ _),
      integral_rconv_eq fI_measurable fI_nonneg fI_le_one
        (expDensity_nonneg (-α)) (expDensity_integrable hna) hp0.2.1 hp0.2.2.2.1]
    rfl
  have hPhi1 : Ilist ((-α) :: β_r :: cs) = ∫ s, phiAlpha α s * expSumDensity (β_r :: cs) s := by
    rw [Ilist_eq_integral (List.cons_ne_nil _ _), expSumDensity_cons (List.cons_ne_nil _ _),
      integral_rconv_eq fI_measurable fI_nonneg fI_le_one
        (expDensity_nonneg (-α)) (expDensity_integrable hna) hp1.2.1 hp1.2.2.2.1]
    rfl
  have hPsi0 : Ilist (β :: (-α_r) :: cs) = ∫ s, psiBeta β s * expSumDensity ((-α_r) :: cs) s := by
    rw [Ilist_eq_integral (List.cons_ne_nil _ _), expSumDensity_cons (List.cons_ne_nil _ _),
      integral_rconv_eq fI_measurable fI_nonneg fI_le_one
        (expDensity_nonneg β) (expDensity_integrable hβ.ne') hp0.2.1 hp0.2.2.2.1]
    rfl
  have hPsi1 : Ilist (β :: β_r :: cs) = ∫ s, psiBeta β s * expSumDensity (β_r :: cs) s := by
    rw [Ilist_eq_integral (List.cons_ne_nil _ _), expSumDensity_cons (List.cons_ne_nil _ _),
      integral_rconv_eq fI_measurable fI_nonneg fI_le_one
        (expDensity_nonneg β) (expDensity_integrable hβ.ne') hp1.2.1 hp1.2.2.2.1]
    rfl
  -- Step A: (expDensity (-α_r), expDensity β_r) is TP₂ because their supports are disjoint (< 0 vs > 0)
  have hstepA : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      expDensity (-α_r) t₂ * expDensity β_r t₁ ≤ expDensity (-α_r) t₁ * expDensity β_r t₂ := by
    intro t₁ t₂ ht
    have hzero : expDensity (-α_r) t₂ * expDensity β_r t₁ = 0 := by
      simp only [expDensity_neg_eq (neg_lt_zero.mpr hαr), expDensity_pos_eq hβr]
      by_cases h1 : 0 < t₁
      · have h2 : ¬ (t₂ < 0) := by linarith
        simp [h1, h2]
      · simp [h1]
    rw [hzero]
    exact mul_nonneg (expDensity_nonneg _ _) (expDensity_nonneg _ _)
  -- Step B: (expSumDensity ((-α_r) :: cs), expSumDensity (β_r :: cs)) is TP₂
  have hstepB : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
      expSumDensity ((-α_r) :: cs) s₂ * expSumDensity (β_r :: cs) s₁ ≤
        expSumDensity ((-α_r) :: cs) s₁ * expSumDensity (β_r :: cs) s₂ := by
    intro s₁ s₂ hs
    by_cases hcs : cs = []
    · subst hcs; exact hstepA s₁ s₂ hs
    · have hR := expSumDensity_props cs hcs hnz
      rcases hR.2.2.1 with ⟨MR, hMR⟩
      rw [expSumDensity_cons hcs, expSumDensity_cons hcs,
        rconv_comm (f := expDensity (-α_r)), rconv_comm (f := expDensity (-α_r)),
        rconv_comm (f := expDensity β_r), rconv_comm (f := expDensity β_r)]
      unfold rconv
      have i01 := rconv_slice_integrable_of_bounded hR.1 hR.2.1 hMR
        (expDensity_nonneg (-α_r)) (expDensity_integrable hnar) s₁
      have i02 := rconv_slice_integrable_of_bounded hR.1 hR.2.1 hMR
        (expDensity_nonneg (-α_r)) (expDensity_integrable hnar) s₂
      have i11 := rconv_slice_integrable_of_bounded hR.1 hR.2.1 hMR
        (expDensity_nonneg β_r) (expDensity_integrable hβr.ne') s₁
      have i12 := rconv_slice_integrable_of_bounded hR.1 hR.2.1 hMR
        (expDensity_nonneg β_r) (expDensity_integrable hβr.ne') s₂
      have hdet := tp2_integral_det i01 i12 i11 i02
        (fun u v huv => by simpa [mul_comm] using hR.2.2.2.2.2 s₁ s₂ u v hs huv)
        (fun u v huv => hstepA u v huv)
      simpa [mul_comm] using hdet
  -- Step C: pair (f₀, f₁) against (psiBeta β, phiAlpha α) via tp2_integral_det
  rw [hPhi0, hPhi1, hPsi0, hPsi1]
  have j00 := integrable_bounded_mul (psiBeta_measurable β) (psiBeta_nonneg β)
    (psiBeta_le_one hβ) hp0.2.1 hp0.2.2.2.1
  have j11 := integrable_bounded_mul (phiAlpha_measurable α) (phiAlpha_nonneg α)
    (phiAlpha_le_one hα) hp1.2.1 hp1.2.2.2.1
  have j01 := integrable_bounded_mul (phiAlpha_measurable α) (phiAlpha_nonneg α)
    (phiAlpha_le_one hα) hp0.2.1 hp0.2.2.2.1
  have j10 := integrable_bounded_mul (psiBeta_measurable β) (psiBeta_nonneg β)
    (psiBeta_le_one hβ) hp1.2.1 hp1.2.2.2.1
  have hfinal := tp2_integral_det
    (a1 := expSumDensity ((-α_r) :: cs)) (a2 := expSumDensity (β_r :: cs))
    (b1 := psiBeta β) (b2 := phiAlpha α)
    (by simpa [mul_comm] using j00) (by simpa [mul_comm] using j11)
    (by simpa [mul_comm] using j01) (by simpa [mul_comm] using j10)
    (fun u v huv => hstepB u v huv)
    (fun u v huv => psiBeta_phiAlpha_tp2 hα hβ huv)
  have hrew : ∀ (p q : ℝ → ℝ), (∫ s, p s * q s) = ∫ s, q s * p s := fun p q =>
    integral_congr_ae (ae_of_all _ fun s => mul_comm _ _)
  rw [hrew (phiAlpha α), hrew (psiBeta β), hrew (phiAlpha α), hrew (psiBeta β)]
  linarith

/-! ## Section 3: Local Insertion Lemma and Two-Point Gaffke Bound -/

/-- Exact ratio `θ(cs, α, β) = (K(cs) - K(β :: cs)) / (K((-α) :: cs) - K(β :: cs))`. -/
noncomputable def thetaRatio (α β : ℝ) (cs : List ℝ) : ℝ :=
  (Klist cs - Klist (β :: cs)) / (Klist ((-α) :: cs) - Klist (β :: cs))

lemma Klist_sub_pos_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    0 < Klist ((-α) :: cs) - Klist (β :: cs) := by
  have h1 := Klist_stein_neg hα hnz
  have h2 := Klist_stein_pos hβ hnz
  have hi1 : 0 ≤ Ilist ((-α) :: cs) := Ilist_nonneg _ (by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith, hnz c h])
  have hi2 : 0 < Ilist (β :: cs) := Ilist_pos_of_pos hβ hnz
  nlinarith

lemma thetaRatio_mem_Icc {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    0 ≤ thetaRatio α β cs ∧ thetaRatio α β cs ≤ 1 := by
  unfold thetaRatio
  have hden := Klist_sub_pos_pos hα hβ hnz
  have h1 := Klist_stein_neg hα hnz
  have h2 := Klist_stein_pos hβ hnz
  have hi1 : 0 ≤ Ilist ((-α) :: cs) := Ilist_nonneg _ (by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith, hnz c h])
  have hi2 : 0 < Ilist (β :: cs) := Ilist_pos_of_pos hβ hnz
  constructor
  · exact div_nonneg (by nlinarith) hden.le
  · rw [div_le_one hden]; nlinarith

lemma thetaRatio_all_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {cs : List ℝ} (hneg : ∀ c ∈ cs, c < 0) :
    thetaRatio α β cs = 1 := by
  unfold thetaRatio
  have hnz : ∀ c ∈ cs, c ≠ 0 := fun c hc => (hneg c hc).ne
  have hden := Klist_sub_pos_pos hα hβ hnz
  have hk1 : Klist cs = 1 := Klist_eq_one_of_all_neg hneg
  have hk0 : Klist ((-α) :: cs) = 1 := Klist_eq_one_of_all_neg (by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith, hneg c h])
  rw [hk1, hk0, div_self (by rw [hk0] at hden; exact hden.ne')]

/-- Inequality 1: `θ` is antitone when flipping one coordinate from `-α_r` to `+β_r`. -/
lemma thetaRatio_step_antitone {α β α_r β_r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαr : 0 < α_r) (hβr : 0 < β_r)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    thetaRatio α β (β_r :: cs) ≤ thetaRatio α β ((-α_r) :: cs) := by
  have hnz0 : ∀ c ∈ (-α_r) :: cs, c ≠ 0 := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith, hnz c h]
  have hnz1 : ∀ c ∈ β_r :: cs, c ≠ 0 := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [hβr.ne', hnz c h]
  unfold thetaRatio
  have hd0 := Klist_sub_pos_pos hα hβ hnz0
  have hd1 := Klist_sub_pos_pos hα hβ hnz1
  rw [div_le_div_iff₀ hd1 hd0]
  have hs0n := Klist_stein_neg hα hnz0
  have hs0p := Klist_stein_pos hβ hnz0
  have hs1n := Klist_stein_neg hα hnz1
  have hs1p := Klist_stein_pos hβ hnz1
  have hdet := det_nonneg hα hβ hαr hβr hnz
  have hdiff :
      (Klist ((-α_r) :: cs) - Klist (β :: (-α_r) :: cs)) *
          (Klist ((-α) :: β_r :: cs) - Klist (β :: β_r :: cs)) -
      (Klist (β_r :: cs) - Klist (β :: β_r :: cs)) *
          (Klist ((-α) :: (-α_r) :: cs) - Klist (β :: (-α_r) :: cs)) =
      α * β * (Ilist ((-α) :: β_r :: cs) * Ilist (β :: (-α_r) :: cs) -
               Ilist ((-α) :: (-α_r) :: cs) * Ilist (β :: β_r :: cs)) := by
    have ha0 : Klist ((-α) :: (-α_r) :: cs) - Klist (β :: (-α_r) :: cs) =
        α * Ilist ((-α) :: (-α_r) :: cs) + β * Ilist (β :: (-α_r) :: cs) := by linarith
    have ha1 : Klist ((-α) :: β_r :: cs) - Klist (β :: β_r :: cs) =
        α * Ilist ((-α) :: β_r :: cs) + β * Ilist (β :: β_r :: cs) := by linarith
    rw [hs0p, hs1p, ha0, ha1]; ring
  nlinarith [mul_pos hα hβ]

/-- Inequality 2 (exact algebraic reduction to `det_nonneg` when `α ≤ α_r`):
`(1 - θ(β_r :: cs)) * (K(β :: (-α_r) :: cs) - K(β :: β_r :: cs)) ≥ (α / (α + β)) * (K((-α_r) :: cs) - K(β_r :: cs))`. -/
lemma local_step_nonneg {α β α_r β_r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαr : 0 < α_r) (hβr : 0 < β_r) (hord : α ≤ α_r)
    {cs : List ℝ} (hnz : ∀ c ∈ cs, c ≠ 0) :
    (α / (α + β)) * (Klist ((-α_r) :: cs) - Klist (β_r :: cs)) ≤
      (1 - thetaRatio α β (β_r :: cs)) *
        (Klist (β :: (-α_r) :: cs) - Klist (β :: β_r :: cs)) := by
  have hnz0 : ∀ c ∈ (-α_r) :: cs, c ≠ 0 := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith, hnz c h]
  have hnz1 : ∀ c ∈ β_r :: cs, c ≠ 0 := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [hβr.ne', hnz c h]
  have hnzb : ∀ c ∈ β :: cs, c ≠ 0 := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [hβ.ne', hnz c h]
  have hd1 := Klist_sub_pos_pos hα hβ hnz1
  have hab : 0 < α + β := by linarith
  have h1m : 1 - thetaRatio α β (β_r :: cs) =
      (Klist ((-α) :: β_r :: cs) - Klist (β_r :: cs)) /
        (Klist ((-α) :: β_r :: cs) - Klist (β :: β_r :: cs)) := by
    unfold thetaRatio; field_simp [hd1.ne']; ring
  rw [h1m]
  -- Rewrite all K-differences in terms of Ilist!
  have hs1n := Klist_stein_neg hα hnz1
  have hs1p := Klist_stein_pos hβ hnz1
  have hKdiff : Klist ((-α_r) :: cs) - Klist (β_r :: cs) =
      α_r * Ilist ((-α_r) :: cs) + β_r * Ilist (β_r :: cs) := by
    have h1 := Klist_stein_neg hαr hnz
    have h2 := Klist_stein_pos hβr hnz
    linarith
  have hK1diff : Klist (β :: (-α_r) :: cs) - Klist (β :: β_r :: cs) =
      α_r * Ilist (β :: (-α_r) :: cs) + β_r * Ilist (β :: β_r :: cs) := by
    have hp1 : Klist (β :: (-α_r) :: cs) = Klist ((-α_r) :: β :: cs) :=
      Klist_perm (List.Perm.swap (-α_r) β cs) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [hβ.ne', hnz0 c h])
    have hp2 : Klist (β :: β_r :: cs) = Klist (β_r :: β :: cs) :=
      Klist_perm (List.Perm.swap β_r β cs) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [hβ.ne', hnz1 c h])
    have hp3 : Ilist ((-α_r) :: β :: cs) = Ilist (β :: (-α_r) :: cs) :=
      Ilist_perm (List.Perm.swap β (-α_r) cs) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith, hnzb c h])
    have hp4 : Ilist (β_r :: β :: cs) = Ilist (β :: β_r :: cs) :=
      Ilist_perm (List.Perm.swap β β_r cs) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [hβr.ne', hnzb c h])
    have h1 := Klist_stein_neg hαr hnzb
    have h2 := Klist_stein_pos hβr hnzb
    rw [hp1, hp2, ← hp3, ← hp4]; linarith
  -- Name the Ilist quantities
  set A := Ilist (β_r :: cs)
  set B := Ilist (β :: cs)
  set C := Ilist (β :: β_r :: cs)
  set D := Ilist ((-α_r) :: cs)
  set F := Ilist ((-α) :: cs)
  set G := Ilist ((-α) :: (-α_r) :: cs)
  set Phi1 := Ilist ((-α) :: β_r :: cs)
  set Psi0 := Ilist (β :: (-α_r) :: cs)
  -- The 4 lifted two-exponential identities!
  have id_pos : (β_r - β) * C = β_r * A - β * B := by
    have hp : Ilist (β_r :: β :: cs) = C :=
      Ilist_perm (List.Perm.swap β β_r cs) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [hβr.ne', hnzb c h])
    rw [← hp]; exact Ilist_pos_pos hβr hβ hnz
  have id_neg : (α_r - α) * G = α_r * D - α * F := by
    have hp : Ilist ((-α_r) :: (-α) :: cs) = G :=
      Ilist_perm (List.Perm.swap (-α) (-α_r) cs) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h
        · linarith
        · rcases List.mem_cons.mp h with rfl | h'; exacts [by linarith, hnz c h'])
    rw [← hp]; exact Ilist_neg_neg hαr hα hnz
  have id_phi1 : (β_r + α) * Phi1 = β_r * A + α * F := by
    have hp : Ilist (β_r :: (-α) :: cs) = Phi1 :=
      Ilist_perm (List.Perm.swap (-α) β_r cs) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h
        · exact hβr.ne'
        · rcases List.mem_cons.mp h with rfl | h'; exacts [by linarith, hnz c h'])
    rw [← hp]; exact Ilist_pos_neg hβr hα hnz
  have id_psi0 : (β + α_r) * Psi0 = β * B + α_r * D :=
    Ilist_pos_neg hβ hαr hnz
  have hdet : G * C ≤ Phi1 * Psi0 := det_nonneg hα hβ hαr hβr hnz
  -- Clear denominators (α + β) > 0 and (Klist ((-α) :: β_r :: cs) - Klist (β :: β_r :: cs)) > 0!
  have hden_eq : Klist ((-α) :: β_r :: cs) - Klist (β :: β_r :: cs) = α * Phi1 + β * C := by linarith
  have hden_pos : 0 < α * Phi1 + β * C := by linarith
  rw [hs1n, hden_eq, hKdiff, hK1diff, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ hab hden_pos]
  -- Multiply by (β_r + α) * (β + α_r) > 0 and apply the exact polynomial identity!
  have hpos_scale : 0 < (β_r + α) * (β + α_r) := by positivity
  suffices hscaled :
      0 ≤ (β_r + α) * (β + α_r) *
        (α * Phi1 * (α_r * Psi0 + β_r * C) * (α + β) -
         α * (α_r * D + β_r * A) * (α * Phi1 + β * C)) by
    nlinarith
  have hkey :
      (β_r + α) * (β + α_r) *
        (Phi1 * (α_r * Psi0 + β_r * C) * (α + β) -
         (α_r * D + β_r * A) * (α * Phi1 + β * C)) =
      β * (α_r - α) * ((β_r + α) * Phi1 * ((β + α_r) * Psi0) - (β_r + α) * (β + α_r) * G * C) := by
    -- Substitute (β_r + α) * Phi1 = β_r * A + α * F and (β + α_r) * Psi0 = β * B + α_r * D
    -- and β * B = β_r * A - (β_r - β) * C and (α_r - α) * G = α_r * D - α * F!
    have hL1 : (β_r + α) * (β + α_r) * (Phi1 * (α_r * Psi0 + β_r * C) * (α + β) -
        (α_r * D + β_r * A) * (α * Phi1 + β * C)) =
        ((β_r + α) * Phi1) * (α_r * ((β + α_r) * Psi0) + β_r * (β + α_r) * C) * (α + β) -
        (α_r * D + β_r * A) * (α * ((β_r + α) * Phi1) * (β + α_r) + β * (β_r + α) * (β + α_r) * C) := by
      ring
    rw [hL1, id_phi1, id_psi0]
    have hB : β * B = β_r * A - (β_r - β) * C := by linarith
    have hG : (α_r - α) * G = α_r * D - α * F := id_neg
    calc (β_r * A + α * F) * (α_r * (β * B + α_r * D) + β_r * (β + α_r) * C) * (α + β) -
          (α_r * D + β_r * A) * (α * (β_r * A + α * F) * (β + α_r) + β * (β_r + α) * (β + α_r) * C)
        = (β_r * A + α * F) * (α_r * (β_r * A - (β_r - β) * C + α_r * D) + β_r * (β + α_r) * C) * (α + β) -
          (α_r * D + β_r * A) * (α * (β_r * A + α * F) * (β + α_r) + β * (β_r + α) * (β + α_r) * C) := by
            rw [hB]
      _ = β * (α_r - α) * ((β_r * A + α * F) * (β_r * A - (β_r - β) * C + α_r * D)) -
          β * (β_r + α) * (β + α_r) * C * (α_r * D - α * F) := by ring
      _ = β * (α_r - α) * ((β_r * A + α * F) * (β * B + α_r * D)) -
          β * (β_r + α) * (β + α_r) * C * ((α_r - α) * G) := by rw [← hB, ← hG]
      _ = β * (α_r - α) * ((β_r * A + α * F) * (β * B + α_r * D) - (β_r + α) * (β + α_r) * G * C) := by
            ring
  have hfact :
      (β_r + α) * (β + α_r) *
        (α * Phi1 * (α_r * Psi0 + β_r * C) * (α + β) -
         α * (α_r * D + β_r * A) * (α * Phi1 + β * C)) =
      α * (β * (α_r - α) * ((β_r + α) * (β + α_r) * (Phi1 * Psi0 - G * C))) := by
    have h1 : (β_r + α) * (β + α_r) *
        (α * Phi1 * (α_r * Psi0 + β_r * C) * (α + β) -
         α * (α_r * D + β_r * A) * (α * Phi1 + β * C)) =
        α * ((β_r + α) * (β + α_r) *
          (Phi1 * (α_r * Psi0 + β_r * C) * (α + β) -
           (α_r * D + β_r * A) * (α * Phi1 + β * C))) := by ring
    rw [h1, hkey]; ring
  rw [hfact]
  have h1 : 0 ≤ α_r - α := sub_nonneg.mpr hord
  have h2 : 0 ≤ Phi1 * Psi0 - G * C := sub_nonneg.mpr hdet
  positivity

/-- Coefficient list for a Boolean assignment `s : Fin m → Bool` of two-point values `(a, b)`. -/
def stateCoeffs {m : ℕ} (a b : Fin m → ℝ) (s : Fin m → Bool) : List ℝ :=
  List.ofFn fun i : Fin m => if s i then b i - 1 else a i - 1

/-- Gaffke functional `K` evaluated on a two-point Boolean assignment `s : Fin m → Bool`. -/
noncomputable def Kstate {m : ℕ} (a b : Fin m → ℝ) (s : Fin m → Bool) : ℝ :=
  Klist (stateCoeffs a b s)

lemma stateCoeffs_ne_zero {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, a i < 1) (hb : ∀ i, 1 < b i) (s : Fin m → Bool) :
    ∀ c ∈ stateCoeffs a b s, c ≠ 0 := by
  intro c hc
  rw [stateCoeffs, List.mem_ofFn] at hc
  rcases hc with ⟨i, rfl⟩
  cases s i
  · simp; linarith [ha i]
  · simp; linarith [hb i]

/-- Splitting out a single coordinate `r : Fin m` from `stateCoeffs` as a permutation. -/
def restCoeffs {m : ℕ} (a b : Fin m → ℝ) (s : Fin m → Bool) (r : Fin m) : List ℝ :=
  ((List.finRange m).filter (· ≠ r)).map fun i => if s i then b i - 1 else a i - 1

lemma restCoeffs_ne_zero {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, a i < 1) (hb : ∀ i, 1 < b i) (s : Fin m → Bool) (r : Fin m) :
    ∀ c ∈ restCoeffs a b s r, c ≠ 0 := by
  intro c hc
  rw [restCoeffs, List.mem_map] at hc
  rcases hc with ⟨i, _, rfl⟩
  cases s i
  · simp; linarith [ha i]
  · simp; linarith [hb i]

lemma stateCoeffs_perm_cons {m : ℕ} (a b : Fin m → ℝ) (s : Fin m → Bool) (r : Fin m) :
    (stateCoeffs a b s).Perm
      ((if s r then b r - 1 else a r - 1) :: restCoeffs a b s r) := by
  have hof : stateCoeffs a b s =
      (List.finRange m).map (fun i => if s i then b i - 1 else a i - 1) := by
    simp [stateCoeffs, List.ofFn_eq_map]
  rw [hof, restCoeffs]
  have hr_mem : r ∈ List.finRange m := List.mem_finRange r
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  have hperm_fin : (List.finRange m).Perm (r :: (List.finRange m).filter (· ≠ r)) := by
    rw [List.perm_ext_iff_of_nodup hnd]
    · intro x
      by_cases hx : x = r
      · subst hx; simp
      · simp [hx]
    · rw [List.nodup_cons]
      exact ⟨by simp, hnd.filter _⟩
  exact hperm_fin.map _

lemma restCoeffs_update_self {m : ℕ} (a b : Fin m → ℝ) (s : Fin m → Bool) (r : Fin m) (v : Bool) :
    restCoeffs a b (Function.update s r v) r = restCoeffs a b s r := by
  unfold restCoeffs
  refine List.map_congr_left fun i hi => ?_
  have hne : i ≠ r := by simpa using (List.mem_filter.mp hi).2
  simp [Function.update_of_ne hne]

lemma stateCoeffs_snoc {m : ℕ} (a b : Fin (m + 1) → ℝ) (s : Fin m → Bool) (c : Bool) :
    (stateCoeffs a b (Fin.snoc s c)).Perm
      ((if c then b (Fin.last m) - 1 else a (Fin.last m) - 1) ::
        stateCoeffs (fun i : Fin m => a i.castSucc) (fun i : Fin m => b i.castSucc) s) := by
  unfold stateCoeffs
  rw [List.ofFn_succ', List.concat_eq_append]
  have hsnoc : (fun i : Fin m =>
      if Fin.snoc (α := fun _ => Bool) s c i.castSucc then b i.castSucc - 1 else a i.castSucc - 1) =
      fun i : Fin m => if s i then b i.castSucc - 1 else a i.castSucc - 1 := by
    ext i; simp [Fin.snoc_castSucc]
  rw [hsnoc, Fin.snoc_last]
  exact List.perm_append_singleton _ _

/-- `j`-th state along the maximal chain determined by `σ : Equiv.Perm (Fin m)`. -/
def chainState {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin (m + 1)) : Fin m → Bool :=
  fun i => decide ((σ.symm i).val < j.val)

lemma chainState_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    chainState σ 0 = fun _ => false := by
  ext i; simp [chainState]

lemma chainState_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    chainState σ (Fin.last m) = fun _ => true := by
  ext i; simp [chainState, (σ.symm i).isLt]

lemma chainState_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    chainState σ j.succ = Function.update (chainState σ j.castSucc) (σ j) true := by
  ext i
  by_cases hi : i = σ j
  · subst hi; simp [chainState]
  · rw [Function.update_of_ne hi]
    have hne : σ.symm i ≠ j := fun h => hi (by rw [← h, σ.apply_symm_apply])
    have hval : (σ.symm i).val ≠ j.val := fun h => hne (Fin.ext h)
    simp only [chainState, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
    by_cases hlt : (σ.symm i).val < j.val
    · simp [hlt, hlt.le]
    · have hgt : j.val < (σ.symm i).val := lt_of_le_of_ne (not_lt.mp hlt) hval.symm
      simp [hlt, not_le.mpr hgt]

lemma chainState_castSucc_apply_self {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    chainState σ j.castSucc (σ j) = false := by
  simp [chainState]

/-- Chain expectation `E_{ν_σ}[g]` for a maximal chain `σ : Equiv.Perm (Fin m)`. -/
noncomputable def chainExpect {m : ℕ} (a b : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (g : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ j : Fin m, (Kstate a b (chainState σ j.castSucc) - Kstate a b (chainState σ j.succ)) *
      g (chainState σ j.castSucc)) +
    Kstate a b (chainState σ (Fin.last m)) * g (chainState σ (Fin.last m))

lemma Kstate_zero {m : ℕ} {a b : Fin m → ℝ} (ha : ∀ i, a i < 1) (σ : Equiv.Perm (Fin m)) :
    Kstate a b (chainState σ 0) = 1 := by
  unfold Kstate
  apply Klist_eq_one_of_all_neg
  intro c hc
  rw [chainState_zero, stateCoeffs, List.mem_ofFn] at hc
  rcases hc with ⟨i, rfl⟩
  simp; linarith [ha i]

lemma Kstate_chain_antitone {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, a i < 1) (hb : ∀ i, 1 < b i) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    Kstate a b (chainState σ j.succ) ≤ Kstate a b (chainState σ j.castSucc) := by
  set r := σ j
  set s := chainState σ j.castSucc
  have hsr : s r = false := chainState_castSucc_apply_self σ j
  have hs' : chainState σ j.succ = Function.update s r true := chainState_succ σ j
  have hnzR := restCoeffs_ne_zero ha hb s r
  have hK0 : Kstate a b s = Klist ((-(1 - a r)) :: restCoeffs a b s r) := by
    unfold Kstate
    have hp := stateCoeffs_perm_cons a b s r
    rw [hsr] at hp
    have heq : a r - 1 = -(1 - a r) := by ring
    rw [heq] at hp
    exact Klist_perm hp (stateCoeffs_ne_zero ha hb s)
  have hK1 : Kstate a b (chainState σ j.succ) = Klist ((b r - 1) :: restCoeffs a b s r) := by
    unfold Kstate
    rw [hs']
    have hp := stateCoeffs_perm_cons a b (Function.update s r true) r
    rw [Function.update_self, restCoeffs_update_self] at hp
    exact Klist_perm hp (stateCoeffs_ne_zero ha hb _)
  rw [hK0, hK1]
  have h1 := Klist_stein_neg (by linarith [ha r] : 0 < 1 - a r) hnzR
  have h2 := Klist_stein_pos (by linarith [hb r] : 0 < b r - 1) hnzR
  have hi1 : 0 ≤ Ilist ((-(1 - a r)) :: restCoeffs a b s r) := Ilist_nonneg _ (by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith [ha r], hnzR c h])
  have hi2 : 0 ≤ Ilist ((b r - 1) :: restCoeffs a b s r) := Ilist_nonneg _ (by
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith [hb r], hnzR c h])
  nlinarith [ha r, hb r]

lemma Kstate_chain_anti {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, a i < 1) (hb : ∀ i, 1 < b i) (σ : Equiv.Perm (Fin m)) :
    Antitone (fun j : Fin (m + 1) => Kstate a b (chainState σ j)) := by
  intro i j hij
  induction j using Fin.inductionOn with
  | zero =>
    have hi : i = 0 := Fin.ext (Nat.le_zero.mp hij)
    subst hi; exact le_rfl
  | succ k ih =>
    by_cases heq : i = k.succ
    · subst heq; exact le_rfl
    · have hle : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hij heq)
      exact (Kstate_chain_antitone ha hb σ k).trans (ih hle)

/-- Telescoping sum `∑ j : Fin m, (f j.castSucc - f j.succ) = f 0 - f (Fin.last m)`. -/
lemma sum_fin_sub_desc {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (f j.castSucc - f j.succ) = f 0 - f (Fin.last m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun j : Fin (n + 1) => f j.castSucc)
    simp only [Fin.castSucc_zero] at h
    have heq : (∑ i : Fin n, (f i.castSucc.castSucc - f i.castSucc.succ)) =
        f 0 - f (Fin.last n).castSucc := by
      convert h using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rfl
    rw [heq]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hlast]; ring

/-- Tail telescoping sum for `u ≤ m`:
`∑ j : Fin m, (if u ≤ j.val then f j.castSucc - f j.succ else 0) + f (Fin.last m) = f ⟨u, _⟩`. -/
lemma sum_fin_tail_desc {m : ℕ} (f : Fin (m + 1) → ℝ) (u : ℕ) (hu : u ≤ m) :
    (∑ j : Fin m, (if u ≤ j.val then f j.castSucc - f j.succ else 0)) + f (Fin.last m) =
      f ⟨u, Nat.lt_succ_of_le hu⟩ := by
  induction m with
  | zero =>
    have hu0 : u = 0 := Nat.le_zero.mp hu
    subst hu0; simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hun : u ≤ n
    · have hih := ih (fun j : Fin (n + 1) => f j.castSucc) hun
      have h1 : (∑ i : Fin n, if u ≤ i.castSucc.val then f i.castSucc.castSucc - f i.castSucc.succ else 0) +
          f (Fin.last n).castSucc = f ⟨u, Nat.lt_succ_of_le (Nat.le_succ_of_le hun)⟩ := by
        have hsum : (∑ i : Fin n, if u ≤ i.castSucc.val then f i.castSucc.castSucc - f i.castSucc.succ else 0) =
            ∑ i : Fin n, if u ≤ i.val then f i.castSucc.castSucc - f i.succ.castSucc else 0 := by
          refine Finset.sum_congr rfl fun i _ => rfl
        rw [hsum, hih]; rfl
      have hlast_le : u ≤ (Fin.last n).val := hun
      simp only [hlast_le, ↓reduceIte]
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hlast]; linarith
    · have hu_eq : u = n + 1 := by omega
      subst hu_eq
      have hzero : ∀ i : Fin n, ¬ (n + 1 ≤ i.castSucc.val) := fun i => by omega
      have hzero2 : ¬ (n + 1 ≤ (Fin.last n).val) := by simp
      simp only [hzero, hzero2, ↓reduceIte, Finset.sum_const_zero, zero_add]
      rfl

lemma chainExpect_const {m : ℕ} {a b : Fin m → ℝ} (ha : ∀ i, a i < 1)
    (σ : Equiv.Perm (Fin m)) (c : ℝ) :
    chainExpect a b σ (fun _ => c) = c := by
  unfold chainExpect
  rw [← Finset.sum_mul, sum_fin_sub_desc (fun j : Fin (m + 1) => Kstate a b (chainState σ j)),
    Kstate_zero ha σ]
  ring

lemma chainExpect_add {m : ℕ} (a b : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (g₁ g₂ : (Fin m → Bool) → ℝ) :
    chainExpect a b σ (fun s => g₁ s + g₂ s) = chainExpect a b σ g₁ + chainExpect a b σ g₂ := by
  unfold chainExpect
  simp only [mul_add, Finset.sum_add_distrib]
  ring

lemma chainExpect_const_mul {m : ℕ} (a b : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (c : ℝ) (g : (Fin m → Bool) → ℝ) :
    chainExpect a b σ (fun s => c * g s) = c * chainExpect a b σ g := by
  unfold chainExpect
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- On any chain `σ`, the chain expectation of `1_{K ≤ α}` is at most `α` (for `0 ≤ α`). -/
lemma chainExpect_levelSet_le {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, a i < 1) (hb : ∀ i, 1 < b i) (σ : Equiv.Perm (Fin m))
    {α : ℝ} (hα : 0 ≤ α) :
    chainExpect a b σ (fun s => if Kstate a b s ≤ α then (1 : ℝ) else 0) ≤ α := by
  set K : Fin (m + 1) → ℝ := fun j => Kstate a b (chainState σ j)
  have hanti : Antitone K := Kstate_chain_anti ha hb σ
  by_cases hex : ∃ j : Fin (m + 1), K j ≤ α
  · -- Pick the least index u ≤ m with K u ≤ α
    have hexN : ∃ k : ℕ, ∃ hk : k ≤ m, K ⟨k, Nat.lt_succ_of_le hk⟩ ≤ α := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j.val, Nat.lt_succ_iff.mp j.isLt, by simpa using hj⟩
    classical
    let u := Nat.find hexN
    have hu_spec := Nat.find_spec hexN
    rcases hu_spec with ⟨hu_le, huK⟩
    have hge : ∀ j : Fin (m + 1), K j ≤ α ↔ u ≤ j.val := by
      intro j
      constructor
      · intro hj
        exact Nat.find_min' hexN ⟨Nat.lt_succ_iff.mp j.isLt, by simpa using hj⟩
      · intro huj
        exact (hanti (show (⟨u, Nat.lt_succ_of_le hu_le⟩ : Fin (m + 1)) ≤ j from huj)).trans huK
    have hlast_le : K (Fin.last m) ≤ α := (hge (Fin.last m)).mpr hu_le
    unfold chainExpect
    have hsum : (∑ j : Fin m, (K j.castSucc - K j.succ) *
        (if K j.castSucc ≤ α then (1 : ℝ) else 0)) + K (Fin.last m) *
        (if K (Fin.last m) ≤ α then (1 : ℝ) else 0) = K ⟨u, Nat.lt_succ_of_le hu_le⟩ := by
      rw [if_pos hlast_le, mul_one, ← sum_fin_tail_desc K u hu_le]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : u ≤ j.val
      · have hK : K j.castSucc ≤ α := (hge j.castSucc).mpr hj
        simp [hj, hK]
      · have hK : ¬ (K j.castSucc ≤ α) := fun h => hj ((hge j.castSucc).mp h)
        simp [hj, hK]
    change (∑ j : Fin m, (K j.castSucc - K j.succ) *
        (if K j.castSucc ≤ α then (1 : ℝ) else 0)) + K (Fin.last m) *
        (if K (Fin.last m) ≤ α then (1 : ℝ) else 0) ≤ α
    rw [hsum]
    exact huK
  · push Not at hex
    have hzero : chainExpect a b σ (fun s => if Kstate a b s ≤ α then (1 : ℝ) else 0) = 0 := by
      unfold chainExpect
      have h1 : ∀ j : Fin m, ¬ (Kstate a b (chainState σ j.castSucc) ≤ α) :=
        fun j => not_le.mpr (hex j.castSucc)
      have h2 : ¬ (Kstate a b (chainState σ (Fin.last m)) ≤ α) :=
        not_le.mpr (hex (Fin.last m))
      simp [h1, h2]
    rw [hzero]; exact hα

/-- Insert `Fin.last m` at position `r : Fin (m + 1)` of a permutation `σ : Equiv.Perm (Fin m)`. -/
def insertPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.succAboveCases r (Fin.last m) (fun j => (σ j).castSucc)
  invFun := Fin.lastCases r (fun i => r.succAbove (σ.symm i))
  left_inv := fun k => by
    refine Fin.succAboveCases r ?_ (fun j => ?_) k
    · simp
    · simp
  right_inv := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp
    · simp

lemma insertPerm_symm_last {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin (m + 1)) :
    (insertPerm σ r).symm (Fin.last m) = r := by
  simp [insertPerm]

lemma insertPerm_symm_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin (m + 1)) (i : Fin m) :
    (insertPerm σ r).symm i.castSucc = r.succAbove (σ.symm i) := by
  simp [insertPerm]

lemma chainState_insertPerm_le {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin (m + 1))
    (j : Fin (m + 1)) (hjr : j.val ≤ r.val) :
    chainState (insertPerm σ r) j.castSucc = Fin.snoc (chainState σ j) false := by
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [chainState, insertPerm_symm_last, not_lt.mpr hjr]
  · simp only [Fin.snoc_castSucc, chainState, insertPerm_symm_castSucc, Fin.val_castSucc]
    congr 1
    apply propext
    by_cases hlt : (σ.symm i).castSucc < r
    · rw [Fin.succAbove_of_castSucc_lt r (σ.symm i) hlt]; simp
    · rw [Fin.succAbove_of_le_castSucc r (σ.symm i) (not_lt.mp hlt)]
      have hrle : r.val ≤ (σ.symm i).val := not_lt.mp hlt
      simp only [Fin.val_succ]
      constructor <;> intro h <;> omega

lemma chainState_insertPerm_gt {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin (m + 1))
    (j : Fin (m + 1)) (hrj : r.val ≤ j.val) :
    chainState (insertPerm σ r) j.succ = Fin.snoc (chainState σ j) true := by
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Fin.snoc_last, chainState, insertPerm_symm_last, Fin.val_succ, decide_eq_true_eq]
    omega
  · simp only [Fin.snoc_castSucc, chainState, insertPerm_symm_castSucc, Fin.val_succ]
    congr 1
    apply propext
    by_cases hlt : (σ.symm i).castSucc < r
    · rw [Fin.succAbove_of_castSucc_lt r (σ.symm i) hlt]
      have h1 : (σ.symm i).val < r.val := hlt
      simp only [Fin.val_castSucc]
      constructor <;> intro h <;> omega
    · rw [Fin.succAbove_of_le_castSucc r (σ.symm i) (not_lt.mp hlt)]
      simp only [Fin.val_succ]
      omega

/-- Hybrid expectation of `g : (Fin (m + 1) → Bool) → ℝ` under `ν_σ ⊗ Bernoulli(p)`. -/
noncomputable def hybridExpect {m : ℕ} (a b : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (p : ℝ)
    (g : (Fin (m + 1) → Bool) → ℝ) : ℝ :=
  chainExpect a b σ (fun s => (1 - p) * g (Fin.snoc s false) + p * g (Fin.snoc s true))

lemma hybridExpect_const {m : ℕ} {a b : Fin m → ℝ} (ha : ∀ i, a i < 1)
    (σ : Equiv.Perm (Fin m)) (p c : ℝ) :
    hybridExpect a b σ p (fun _ => c) = c := by
  unfold hybridExpect
  have h : (fun _ : Fin m → Bool => (1 - p) * c + p * c) = fun _ => c := by ext _; ring
  rw [h, chainExpect_const ha σ c]

lemma hybridExpect_add {m : ℕ} (a b : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (p : ℝ)
    (g₁ g₂ : (Fin (m + 1) → Bool) → ℝ) :
    hybridExpect a b σ p (fun s => g₁ s + g₂ s) =
      hybridExpect a b σ p g₁ + hybridExpect a b σ p g₂ := by
  unfold hybridExpect
  have h : (fun s => (1 - p) * (g₁ (Fin.snoc s false) + g₂ (Fin.snoc s false)) +
      p * (g₁ (Fin.snoc s true) + g₂ (Fin.snoc s true))) =
      fun s => ((1 - p) * g₁ (Fin.snoc s false) + p * g₁ (Fin.snoc s true)) +
               ((1 - p) * g₂ (Fin.snoc s false) + p * g₂ (Fin.snoc s true)) := by
    ext s; ring
  rw [h, chainExpect_add]

lemma hybridExpect_const_mul {m : ℕ} (a b : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (p c : ℝ)
    (g : (Fin (m + 1) → Bool) → ℝ) :
    hybridExpect a b σ p (fun s => c * g s) = c * hybridExpect a b σ p g := by
  unfold hybridExpect
  have h : (fun s => (1 - p) * (c * g (Fin.snoc s false)) + p * (c * g (Fin.snoc s true))) =
      fun s => c * ((1 - p) * g (Fin.snoc s false) + p * g (Fin.snoc s true)) := by
    ext s; ring
  rw [h, chainExpect_const_mul]

/-- Local Insertion Lemma (on a single upset `U_{u, v}` of the `(m+1) × 2` grid):
given `a, b : Fin (m + 1) → ℝ` with `0 ≤ a_i < 1 < b_i` and `a_i ≤ a_m` for all `i < m`,
there exist convex weights `λ : Fin (m + 1) → ℝ` (`λ_r ≥ 0`, `∑ λ_r = 1`) such that for EVERY
monotone function `g : (Fin (m + 1) → Bool) → ℝ`,
`hybridExpect a' b' σ p_m g ≤ ∑ r, λ r * chainExpect a b (insertPerm σ r) g`. -/
lemma local_insertion_lemma {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i < 1) (hb1 : ∀ i, 1 < b i)
    (hord : ∀ i : Fin m, a i.castSucc ≤ a (Fin.last m))
    (σ : Equiv.Perm (Fin m)) :
    ∃ lam : Fin (m + 1) → ℝ, (∀ r, 0 ≤ lam r) ∧ (∑ r : Fin (m + 1), lam r = 1) ∧
      ∀ g : (Fin (m + 1) → Bool) → ℝ,
        (∀ s₁ s₂, (∀ i, s₁ i ≤ s₂ i) → g s₁ ≤ g s₂) →
        hybridExpect (fun i : Fin m => a i.castSucc) (fun i : Fin m => b i.castSucc) σ
          ((1 - a (Fin.last m)) / (b (Fin.last m) - a (Fin.last m))) g ≤
          ∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) g := by
  set a' : Fin m → ℝ := fun i => a i.castSucc
  set b' : Fin m → ℝ := fun i => b i.castSucc
  set α : ℝ := 1 - a (Fin.last m)
  set β : ℝ := b (Fin.last m) - 1
  have hα : 0 < α := by linarith [ha1 (Fin.last m)]
  have hβ : 0 < β := by linarith [hb1 (Fin.last m)]
  have hα_le1 : α ≤ 1 := by linarith [ha0 (Fin.last m)]
  set p : ℝ := (1 - a (Fin.last m)) / (b (Fin.last m) - a (Fin.last m))
  have hp_eq : p = α / (α + β) := by
    simp only [p, α, β]; congr 1; ring
  have ha'1 : ∀ i : Fin m, a' i < 1 := fun i => ha1 i.castSucc
  have hb'1 : ∀ i : Fin m, 1 < b' i := fun i => hb1 i.castSucc
  -- Extended arrays of length m + 2 (index m + 1 is the sentinel 0!)
  let K : Fin (m + 2) → ℝ := Fin.lastCases 0 (fun j => Kstate a' b' (chainState σ j))
  let K0 : Fin (m + 2) → ℝ := Fin.lastCases 0 (fun j => Kstate a b (Fin.snoc (chainState σ j) false))
  let K1 : Fin (m + 2) → ℝ := Fin.lastCases 0 (fun j => Kstate a b (Fin.snoc (chainState σ j) true))
  let θ : Fin (m + 2) → ℝ := Fin.lastCases 0 (fun j => thetaRatio α β (stateCoeffs a' b' (chainState σ j)))
  -- Key properties of K, K0, K1, θ
  have hK0_eq : ∀ j : Fin (m + 1),
      K0 j.castSucc = Klist ((-α) :: stateCoeffs a' b' (chainState σ j)) := by
    intro j
    simp only [K0, Fin.lastCases_castSucc, Kstate]
    have hp := stateCoeffs_snoc a b (chainState σ j) false
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    have heq : a (Fin.last m) - 1 = -α := by simp only [α]; ring
    rw [heq] at hp
    exact Klist_perm hp (stateCoeffs_ne_zero ha1 hb1 _)
  have hK1_eq : ∀ j : Fin (m + 1),
      K1 j.castSucc = Klist (β :: stateCoeffs a' b' (chainState σ j)) := by
    intro j
    simp only [K1, Fin.lastCases_castSucc, Kstate]
    have hp := stateCoeffs_snoc a b (chainState σ j) true
    simp only [↓reduceIte] at hp
    exact Klist_perm hp (stateCoeffs_ne_zero ha1 hb1 _)
  have hθ0 : θ 0 = 1 := by
    have h0eq : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [h0eq]
    simp only [θ, Fin.lastCases_castSucc]
    apply thetaRatio_all_neg hα hβ
    intro c hc
    rw [chainState_zero, stateCoeffs, List.mem_ofFn] at hc
    rcases hc with ⟨i, rfl⟩
    simp; linarith [ha'1 i]
  have hθ_last : θ (Fin.last (m + 1)) = 0 := by simp [θ]
  have hθ_anti : ∀ r : Fin (m + 1), θ r.succ ≤ θ r.castSucc := by
    intro r
    refine Fin.lastCases ?_ (fun j => ?_) r
    · simp only [θ, Fin.lastCases_castSucc]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hlast, Fin.lastCases_last]
      exact (thetaRatio_mem_Icc hα hβ (stateCoeffs_ne_zero ha'1 hb'1 _)).1
    · -- Flip coordinate i₀ = σ j from false to true
      have h1 : j.castSucc.succ = j.succ.castSucc := rfl
      rw [h1]
      simp only [θ, Fin.lastCases_castSucc]
      set i₀ := σ j
      set s := chainState σ j.castSucc
      have hsr : s i₀ = false := chainState_castSucc_apply_self σ j
      have hs' : chainState σ j.succ = Function.update s i₀ true := chainState_succ σ j
      have hnzR := restCoeffs_ne_zero ha'1 hb'1 s i₀
      have hp0 : (stateCoeffs a' b' s).Perm ((-(1 - a' i₀)) :: restCoeffs a' b' s i₀) := by
        have hp := stateCoeffs_perm_cons a' b' s i₀
        rw [hsr] at hp
        have heq : a' i₀ - 1 = -(1 - a' i₀) := by ring
        rw [heq] at hp; exact hp
      have hp1 : (stateCoeffs a' b' (chainState σ j.succ)).Perm
          ((b' i₀ - 1) :: restCoeffs a' b' s i₀) := by
        rw [hs']
        have hp := stateCoeffs_perm_cons a' b' (Function.update s i₀ true) i₀
        rw [Function.update_self, restCoeffs_update_self] at hp
        exact hp
      have hth0 : thetaRatio α β (stateCoeffs a' b' s) =
          thetaRatio α β ((-(1 - a' i₀)) :: restCoeffs a' b' s i₀) := by
        unfold thetaRatio
        rw [Klist_perm hp0 (stateCoeffs_ne_zero ha'1 hb'1 s),
          Klist_perm (hp0.cons (-α)) (by
            intro c hc; rcases List.mem_cons.mp hc with rfl | h
            exacts [by linarith, stateCoeffs_ne_zero ha'1 hb'1 s c h]),
          Klist_perm (hp0.cons β) (by
            intro c hc; rcases List.mem_cons.mp hc with rfl | h
            exacts [hβ.ne', stateCoeffs_ne_zero ha'1 hb'1 s c h])]
      have hth1 : thetaRatio α β (stateCoeffs a' b' (chainState σ j.succ)) =
          thetaRatio α β ((b' i₀ - 1) :: restCoeffs a' b' s i₀) := by
        unfold thetaRatio
        rw [Klist_perm hp1 (stateCoeffs_ne_zero ha'1 hb'1 _),
          Klist_perm (hp1.cons (-α)) (by
            intro c hc; rcases List.mem_cons.mp hc with rfl | h
            exacts [by linarith, stateCoeffs_ne_zero ha'1 hb'1 _ c h]),
          Klist_perm (hp1.cons β) (by
            intro c hc; rcases List.mem_cons.mp hc with rfl | h
            exacts [hβ.ne', stateCoeffs_ne_zero ha'1 hb'1 _ c h])]
      rw [hth0, hth1]
      exact thetaRatio_step_antitone hα hβ (by linarith [ha'1 i₀]) (by linarith [hb'1 i₀]) hnzR
  -- Define weights lam r = θ r.castSucc - θ r.succ
  let lam : Fin (m + 1) → ℝ := fun r => θ r.castSucc - θ r.succ
  have hlam_nn : ∀ r, 0 ≤ lam r := fun r => sub_nonneg.mpr (hθ_anti r)
  have hlam_sum : ∑ r : Fin (m + 1), lam r = 1 := by
    rw [sum_fin_sub_desc θ, hθ0, hθ_last, sub_zero]
  -- Exact identity θ v * K0 v + (1 - θ v) * K1 v = K v for ALL v : Fin (m + 2)!
  have hθ_id : ∀ v : Fin (m + 2), θ v * K0 v + (1 - θ v) * K1 v = K v := by
    intro v
    refine Fin.lastCases ?_ (fun j => ?_) v
    · simp [K, K0, K1, θ]
    · simp only [K, θ, Fin.lastCases_castSucc]
      rw [hK0_eq j, hK1_eq j]
      have hnz := stateCoeffs_ne_zero ha'1 hb'1 (chainState σ j)
      have hd := Klist_sub_pos_pos hα hβ hnz
      unfold thetaRatio Kstate
      field_simp [hd.ne']; ring
  -- Step inequality for every j : Fin (m + 1):
  -- (1 - θ j.succ) * (K1 j.castSucc - K1 j.succ) ≥ p * (K j.castSucc - K j.succ)!
  have hstep_ge : ∀ j : Fin (m + 1),
      p * (K j.castSucc - K j.succ) ≤ (1 - θ j.succ) * (K1 j.castSucc - K1 j.succ) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · -- Top step j = Fin.last m: θ (last (m+1)) = 0, K (last (m+1)) = 0, K1 (last (m+1)) = 0!
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hlast]
      simp only [K, K1, θ, Fin.lastCases_last, Fin.lastCases_castSucc, sub_zero, one_mul]
      have hK1_last : Kstate a b (Fin.snoc (chainState σ (Fin.last m)) true) =
          Kstate a' b' (chainState σ (Fin.last m)) / (β + 1) := by
        have hpos : ∀ c ∈ stateCoeffs a' b' (chainState σ (Fin.last m)), 0 < c := by
          intro c hc
          rw [chainState_last, stateCoeffs, List.mem_ofFn] at hc
          rcases hc with ⟨k, rfl⟩
          simp; linarith [hb'1 k]
        have h1 : Kstate a b (Fin.snoc (chainState σ (Fin.last m)) true) =
            Klist (β :: stateCoeffs a' b' (chainState σ (Fin.last m))) := by
          have := hK1_eq (Fin.last m)
          simpa [K1] using this
        rw [h1, Klist_cons_pos_of_all_pos hβ hpos]; rfl
      rw [hK1_last, hp_eq]
      have hKnn : 0 ≤ Kstate a' b' (chainState σ (Fin.last m)) :=
        Klist_nonneg _ (stateCoeffs_ne_zero ha'1 hb'1 _)
      have hp_le : α / (α + β) ≤ 1 / (β + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hα_le1, hβ]
      calc α / (α + β) * Kstate a' b' (chainState σ (Fin.last m))
          ≤ 1 / (β + 1) * Kstate a' b' (chainState σ (Fin.last m)) :=
            mul_le_mul_of_nonneg_right hp_le hKnn
        _ = Kstate a' b' (chainState σ (Fin.last m)) / (β + 1) := by ring
    · -- Interior step j = i.castSucc (i : Fin m)
      have hsucc : i.castSucc.succ = i.succ.castSucc := rfl
      rw [hsucc]
      simp only [K, θ, Fin.lastCases_castSucc]
      rw [hK1_eq i.castSucc, hK1_eq i.succ]
      set i₀ := σ i
      set s := chainState σ i.castSucc
      have hsr : s i₀ = false := chainState_castSucc_apply_self σ i
      have hs' : chainState σ i.succ = Function.update s i₀ true := chainState_succ σ i
      have hnzR := restCoeffs_ne_zero ha'1 hb'1 s i₀
      have hp0 : (stateCoeffs a' b' s).Perm ((-(1 - a' i₀)) :: restCoeffs a' b' s i₀) := by
        have hp := stateCoeffs_perm_cons a' b' s i₀
        rw [hsr] at hp
        have heq : a' i₀ - 1 = -(1 - a' i₀) := by ring
        rw [heq] at hp; exact hp
      have hp1 : (stateCoeffs a' b' (chainState σ i.succ)).Perm
          ((b' i₀ - 1) :: restCoeffs a' b' s i₀) := by
        rw [hs']
        have hp := stateCoeffs_perm_cons a' b' (Function.update s i₀ true) i₀
        rw [Function.update_self, restCoeffs_update_self] at hp
        exact hp
      have hK_0 : Kstate a' b' s = Klist ((-(1 - a' i₀)) :: restCoeffs a' b' s i₀) :=
        Klist_perm hp0 (stateCoeffs_ne_zero ha'1 hb'1 s)
      have hK_1 : Kstate a' b' (chainState σ i.succ) =
          Klist ((b' i₀ - 1) :: restCoeffs a' b' s i₀) :=
        Klist_perm hp1 (stateCoeffs_ne_zero ha'1 hb'1 _)
      have hK1_0 : Klist (β :: stateCoeffs a' b' s) =
          Klist (β :: (-(1 - a' i₀)) :: restCoeffs a' b' s i₀) :=
        Klist_perm (hp0.cons β) (by
          intro c hc; rcases List.mem_cons.mp hc with rfl | h
          exacts [hβ.ne', stateCoeffs_ne_zero ha'1 hb'1 s c h])
      have hK1_1 : Klist (β :: stateCoeffs a' b' (chainState σ i.succ)) =
          Klist (β :: (b' i₀ - 1) :: restCoeffs a' b' s i₀) :=
        Klist_perm (hp1.cons β) (by
          intro c hc; rcases List.mem_cons.mp hc with rfl | h
          exacts [hβ.ne', stateCoeffs_ne_zero ha'1 hb'1 _ c h])
      have hth1 : thetaRatio α β (stateCoeffs a' b' (chainState σ i.succ)) =
          thetaRatio α β ((b' i₀ - 1) :: restCoeffs a' b' s i₀) := by
        unfold thetaRatio
        rw [Klist_perm hp1 (stateCoeffs_ne_zero ha'1 hb'1 _),
          Klist_perm (hp1.cons (-α)) (by
            intro c hc; rcases List.mem_cons.mp hc with rfl | h
            exacts [by linarith, stateCoeffs_ne_zero ha'1 hb'1 _ c h]),
          Klist_perm (hp1.cons β) (by
            intro c hc; rcases List.mem_cons.mp hc with rfl | h
            exacts [hβ.ne', stateCoeffs_ne_zero ha'1 hb'1 _ c h])]
      rw [hp_eq, hK_0, hK_1, hK1_0, hK1_1, hth1]
      exact local_step_nonneg hα hβ (by linarith [ha'1 i₀]) (by linarith [hb'1 i₀])
        (by linarith [hord i₀]) hnzR
  -- Now compute chainExpect on any upset indicator U_{u, v} (0 ≤ u ≤ v ≤ m + 1)!
  -- For a grid indicator g_uv(Fin.snoc (chainState σ j) c) = if (if c then u ≤ j else v ≤ j) then 1 else 0:
  have h_upset : ∀ (u v : Fin (m + 2)), u ≤ v →
      ∀ g : (Fin (m + 1) → Bool) → ℝ,
        (∀ j : Fin (m + 1), g (Fin.snoc (chainState σ j) false) = if v.val ≤ j.val then 1 else 0) →
        (∀ j : Fin (m + 1), g (Fin.snoc (chainState σ j) true) = if u.val ≤ j.val then 1 else 0) →
        hybridExpect a' b' σ p g ≤ ∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) g := by
    intro u v huv g hg0 hg1
    -- First compute hybridExpect a' b' σ p g = (1 - p) * K v + p * K u!
    have hhyb : hybridExpect a' b' σ p g = (1 - p) * K v + p * K u := by
      unfold hybridExpect
      have hrew : (fun s => (1 - p) * g (Fin.snoc s false) + p * g (Fin.snoc s true)) =
          fun s => (1 - p) * g (Fin.snoc s false) + p * g (Fin.snoc s true) := rfl
      rw [chainExpect_add, chainExpect_const_mul, chainExpect_const_mul]
      have hterm : ∀ (w : Fin (m + 2)) (f : (Fin m → Bool) → ℝ),
          (∀ j : Fin (m + 1), f (chainState σ j) = if w.val ≤ j.val then 1 else 0) →
          chainExpect a' b' σ f = K w := by
        intro w f hf
        unfold chainExpect
        induction w using Fin.lastCases with
        | last =>
          have hzero_m : ∀ j : Fin m, ¬ ((Fin.last (m + 1)).val ≤ j.castSucc.val) := fun j =>
            Nat.not_le.mpr (lt_trans j.isLt (Nat.lt_succ_self m))
          have hzero_l : ¬ ((Fin.last (m + 1)).val ≤ (Fin.last m).val) := by
            simp only [Fin.val_last]; omega
          simp only [hf, hzero_m, hzero_l, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, K,
            Fin.lastCases_last]
        | cast w' =>
          have htail := sum_fin_tail_desc (fun j : Fin (m + 1) => Kstate a' b' (chainState σ j))
            w'.val (Nat.lt_succ_iff.mp w'.isLt)
          have hlast_le : w'.castSucc.val ≤ (Fin.last m).val := Nat.lt_succ_iff.mp w'.isLt
          simp only [hf, hlast_le, ↓reduceIte, mul_one]
          have hsum_eq : (∑ j : Fin m, (Kstate a' b' (chainState σ j.castSucc) -
              Kstate a' b' (chainState σ j.succ)) * (if w'.castSucc.val ≤ j.castSucc.val then (1 : ℝ) else 0)) +
              Kstate a' b' (chainState σ (Fin.last m)) =
              Kstate a' b' (chainState σ w') := by
            convert htail using 2
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Fin.val_castSucc]
            split_ifs <;> ring
          rw [hsum_eq]
          simp [K]
      rw [hterm v (fun s => g (Fin.snoc s false)) hg0,
          hterm u (fun s => g (Fin.snoc s true)) hg1]
    -- Next compute chainExpect a b (insertPerm σ r) g for each r : Fin (m + 1)!
    -- Along insertPerm σ r:
    --   states j ≤ r have c = false and chainState σ j (value 1 iff v ≤ j, i.e., v ≤ j ≤ r)
    --   states j > r have c = true and chainState σ (j - 1) (value 1 iff u ≤ j - 1, i.e., max(u, r) ≤ j - 1)
    -- So the first state along insertPerm σ r with value 1 is:
    --   - if v ≤ r: position v (state (v, false)) -> tail mass is K0 v!
    --   - if r < v and u ≤ r: position r + 1 (state (r, true)) -> tail mass is K1 r!
    --   - if r < u: position u + 1 (state (u, true)) -> tail mass is K1 u!
    have hch : ∀ r : Fin (m + 1),
        chainExpect a b (insertPerm σ r) g =
          if v.val ≤ r.val then K0 v
          else if u.val ≤ r.val then K1 r.castSucc
          else K1 u := by
      intro r
      -- Let K_r(t) = Kstate a b (chainState (insertPerm σ r) t) for t : Fin (m + 2).
      set Kr : Fin (m + 2) → ℝ := fun t => Kstate a b (chainState (insertPerm σ r) t)
      -- First find the threshold index w_r ∈ {0, ..., m + 1} where g(chainState (insertPerm σ r) t) = 1 iff w_r ≤ t!
      by_cases hvr : v.val ≤ r.val
      · simp only [hvr, ↓reduceIte]
        have hv_lt : v.val < m + 1 := lt_of_le_of_lt hvr r.isLt
        let v' : Fin (m + 1) := ⟨v.val, hv_lt⟩
        have hv_eq : v = v'.castSucc := Fin.ext rfl
        have hg_iff : ∀ t : Fin (m + 2),
            g (chainState (insertPerm σ r) t) = if v.val ≤ t.val then 1 else 0 := by
          intro t
          by_cases htr : t.val ≤ r.val
          · have ht_lt : t.val < m + 1 := lt_of_le_of_lt htr r.isLt
            let t' : Fin (m + 1) := ⟨t.val, ht_lt⟩
            have ht_eq : t = t'.castSucc := Fin.ext rfl
            rw [ht_eq, chainState_insertPerm_le σ r t' htr, hg0 t']; rfl
          · have hrt : r.val < t.val := not_le.mp htr
            let t' : Fin (m + 1) := ⟨t.val - 1, by omega⟩
            have ht_eq : t = t'.succ := Fin.ext (by simp [t']; omega)
            have hrt' : r.val ≤ t'.val := by simp [t']; omega
            have huv' : u.val ≤ t'.val := by
              have : u.val ≤ v.val := huv; omega
            have hvt' : v.val ≤ t'.succ.val := by simp [t']; omega
            rw [ht_eq, chainState_insertPerm_gt σ r t' hrt', hg1 t']
            simp only [huv', hvt', ↓reduceIte]
        unfold chainExpect
        have htail := sum_fin_tail_desc Kr v.val (Nat.lt_succ_iff.mp v.isLt)
        have hlast_le : v.val ≤ (Fin.last (m + 1)).val := Nat.lt_succ_iff.mp v.isLt
        have hsum_eq : (∑ t : Fin (m + 1), (Kr t.castSucc - Kr t.succ) *
            g (chainState (insertPerm σ r) t.castSucc)) +
            Kr (Fin.last (m + 1)) * g (chainState (insertPerm σ r) (Fin.last (m + 1))) =
            Kr v := by
          simp only [hg_iff, hlast_le, ↓reduceIte, mul_one]
          have hfin : Kr v = Kr ⟨v.val, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp v.isLt)⟩ := rfl
          rw [hfin, ← htail]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [Fin.val_castSucc]; split_ifs <;> ring
        change (∑ t : Fin (m + 1), (Kr t.castSucc - Kr t.succ) *
            g (chainState (insertPerm σ r) t.castSucc)) +
            Kr (Fin.last (m + 1)) * g (chainState (insertPerm σ r) (Fin.last (m + 1))) = K0 v
        rw [hsum_eq]
        simp only [Kr, hv_eq, chainState_insertPerm_le σ r v' hvr, K0, Fin.lastCases_castSucc]
      · simp only [hvr, ↓reduceIte]
        have hrv : r.val < v.val := not_le.mp hvr
        by_cases hur : u.val ≤ r.val
        · simp only [hur, ↓reduceIte]
          have hg_iff : ∀ t : Fin (m + 2),
              g (chainState (insertPerm σ r) t) = if r.val + 1 ≤ t.val then 1 else 0 := by
            intro t
            by_cases htr : t.val ≤ r.val
            · have ht_lt : t.val < m + 1 := lt_of_le_of_lt htr r.isLt
              let t' : Fin (m + 1) := ⟨t.val, ht_lt⟩
              have ht_eq : t = t'.castSucc := Fin.ext rfl
              have hnv : ¬ (v.val ≤ t'.val) := by simp [t']; omega
              have hnr : ¬ (r.val + 1 ≤ t'.castSucc.val) := by simp [t']; omega
              rw [ht_eq, chainState_insertPerm_le σ r t' htr, hg0 t']
              simp only [hnv, hnr, ↓reduceIte]
            · have hrt : r.val < t.val := not_le.mp htr
              let t' : Fin (m + 1) := ⟨t.val - 1, by omega⟩
              have ht_eq : t = t'.succ := Fin.ext (by simp [t']; omega)
              have hrt' : r.val ≤ t'.val := by simp [t']; omega
              have hut' : u.val ≤ t'.val := by omega
              have hr1 : r.val + 1 ≤ t'.succ.val := by simp [t']; omega
              rw [ht_eq, chainState_insertPerm_gt σ r t' hrt', hg1 t']
              simp only [hut', hr1, ↓reduceIte]
          unfold chainExpect
          have htail := sum_fin_tail_desc Kr (r.val + 1) r.isLt
          have hlast_le : r.val + 1 ≤ (Fin.last (m + 1)).val := r.isLt
          have hsum_eq : (∑ t : Fin (m + 1), (Kr t.castSucc - Kr t.succ) *
              g (chainState (insertPerm σ r) t.castSucc)) +
              Kr (Fin.last (m + 1)) * g (chainState (insertPerm σ r) (Fin.last (m + 1))) =
              Kr r.succ := by
            simp only [hg_iff, hlast_le, ↓reduceIte, mul_one]
            have hfin : Kr r.succ = Kr ⟨r.val + 1, Nat.lt_succ_of_le r.isLt⟩ := rfl
            rw [hfin, ← htail]
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [Fin.val_castSucc]; split_ifs <;> ring
          change (∑ t : Fin (m + 1), (Kr t.castSucc - Kr t.succ) *
              g (chainState (insertPerm σ r) t.castSucc)) +
              Kr (Fin.last (m + 1)) * g (chainState (insertPerm σ r) (Fin.last (m + 1))) =
              K1 r.castSucc
          rw [hsum_eq]
          simp only [Kr, chainState_insertPerm_gt σ r r le_rfl, K1, Fin.lastCases_castSucc]
        · simp only [hur, ↓reduceIte]
          have hru : r.val < u.val := not_le.mp hur
          by_cases hu_last : u = Fin.last (m + 1)
          · subst hu_last
            have hg0_all : ∀ t : Fin (m + 2), g (chainState (insertPerm σ r) t) = 0 := by
              intro t
              by_cases htr : t.val ≤ r.val
              · let t' : Fin (m + 1) := ⟨t.val, lt_of_le_of_lt htr r.isLt⟩
                have ht_eq : t = t'.castSucc := Fin.ext rfl
                rw [ht_eq, chainState_insertPerm_le σ r t' htr, hg0 t']
                have hnv : ¬ (v.val ≤ t'.val) := by simp [t']; omega
                simp only [hnv, ↓reduceIte]
              · let t' : Fin (m + 1) := ⟨t.val - 1, by omega⟩
                have ht_eq : t = t'.succ := Fin.ext (by simp [t']; omega)
                rw [ht_eq, chainState_insertPerm_gt σ r t' (by simp [t']; omega), hg1 t']
                have hnl : ¬ ((Fin.last (m + 1)).val ≤ t'.val) := by
                  simp only [Fin.val_last]; omega
                simp only [hnl, ↓reduceIte]
            unfold chainExpect
            simp [hg0_all, K1]
          · have hu_lt : u.val < m + 1 := by
              have : u.val ≠ m + 1 := fun h => hu_last (Fin.ext h)
              omega
            let u' : Fin (m + 1) := ⟨u.val, hu_lt⟩
            have hu_eq : u = u'.castSucc := Fin.ext rfl
            have hru' : r.val < u'.val := hru
            have hg_iff : ∀ t : Fin (m + 2),
                g (chainState (insertPerm σ r) t) = if u'.val + 1 ≤ t.val then 1 else 0 := by
              intro t
              by_cases htr : t.val ≤ r.val
              · let t' : Fin (m + 1) := ⟨t.val, lt_of_le_of_lt htr r.isLt⟩
                have ht_eq : t = t'.castSucc := Fin.ext rfl
                have hnv : ¬ (v.val ≤ t'.val) := by simp [t']; omega
                have hnu : ¬ (u'.val + 1 ≤ t'.castSucc.val) := by simp [u', t']; omega
                rw [ht_eq, chainState_insertPerm_le σ r t' htr, hg0 t']
                simp only [hnv, hnu, ↓reduceIte]
              · let t' : Fin (m + 1) := ⟨t.val - 1, by omega⟩
                have ht_eq : t = t'.succ := Fin.ext (by simp [t']; omega)
                rw [ht_eq, chainState_insertPerm_gt σ r t' (by simp [t']; omega), hg1 t']
                have heq : (u.val ≤ t'.val) ↔ (u'.val + 1 ≤ t'.succ.val) := by
                  simp only [Fin.val_succ, u', t']; omega
                by_cases hc : u'.val + 1 ≤ t'.succ.val
                · simp only [hc, heq.mpr hc, ↓reduceIte]
                · simp only [hc, show ¬ (u.val ≤ t'.val) from fun h => hc (heq.mp h), ↓reduceIte]
            unfold chainExpect
            have htail := sum_fin_tail_desc Kr (u'.val + 1) u'.isLt
            have hlast_le : u'.val + 1 ≤ (Fin.last (m + 1)).val := u'.isLt
            have hsum_eq : (∑ t : Fin (m + 1), (Kr t.castSucc - Kr t.succ) *
                g (chainState (insertPerm σ r) t.castSucc)) +
                Kr (Fin.last (m + 1)) * g (chainState (insertPerm σ r) (Fin.last (m + 1))) =
                Kr u'.succ := by
              simp only [hg_iff, hlast_le, ↓reduceIte, mul_one]
              have hfin : Kr u'.succ = Kr ⟨u'.val + 1, Nat.lt_succ_of_le u'.isLt⟩ := rfl
              rw [hfin, ← htail]
              congr 1
              refine Finset.sum_congr rfl fun t _ => ?_
              simp only [Fin.val_castSucc]; split_ifs <;> ring
            change (∑ t : Fin (m + 1), (Kr t.castSucc - Kr t.succ) *
                g (chainState (insertPerm σ r) t.castSucc)) +
                Kr (Fin.last (m + 1)) * g (chainState (insertPerm σ r) (Fin.last (m + 1))) =
                K1 u
            rw [hsum_eq, hu_eq]
            simp only [Kr, chainState_insertPerm_gt σ r u' hru'.le, K1, Fin.lastCases_castSucc]
    -- Now combine hhyb and hch via exact summation by parts on u ≤ v!
    rw [hhyb]
    simp_rw [hch]
    -- Prove exact telescoping identity:
    -- ∑ r, lam r * (if v ≤ r then K0 v else if u ≤ r then K1 r else K1 u)
    -- = θ v * K0 v + (1 - θ u) * K1 u + ∑_{u ≤ r < v} (θ r - θ (r+1)) * K1 r
    -- = (θ v * K0 v + (1 - θ v) * K1 v) + ∑_{u ≤ j < v} (1 - θ (j+1)) * (K1 j - K1 (j+1))!
    have hsum_split :
        (∑ r : Fin (m + 1), lam r *
          (if v.val ≤ r.val then K0 v else if u.val ≤ r.val then K1 r.castSucc else K1 u)) =
        (θ v * K0 v + (1 - θ v) * K1 v) +
        ∑ j : Fin (m + 1),
          if u.val ≤ j.val ∧ j.val < v.val then
            (1 - θ j.succ) * (K1 j.castSucc - K1 j.succ)
          else 0 := by
      -- Prove the identity directly by summing the algebraic identity over r : Fin (m + 1):
      -- For each r with u ≤ r < v:
      --   (θ r - θ (r+1)) * K1 r - (1 - θ (r+1)) * (K1 r - K1 (r+1))
      --   = (1 - θ (r+1)) * K1 (r+1) - (1 - θ r) * K1 r !!
      have htele_K1 :
          (∑ j : Fin (m + 1), if u.val ≤ j.val ∧ j.val < v.val then
            (lam j * K1 j.castSucc - (1 - θ j.succ) * (K1 j.castSucc - K1 j.succ)) else 0) =
          (1 - θ v) * K1 v - (1 - θ u) * K1 u := by
        have hstep_alg : ∀ j : Fin (m + 1),
            lam j * K1 j.castSucc - (1 - θ j.succ) * (K1 j.castSucc - K1 j.succ) =
            (1 - θ j.succ) * K1 j.succ - (1 - θ j.castSucc) * K1 j.castSucc := fun j => by
          simp only [lam]; ring
        simp_rw [hstep_alg]
        -- Telescope ∑_{u ≤ j < v} (F (j+1) - F j) = F v - F u!
        set F : Fin (m + 2) → ℝ := fun j => (1 - θ j) * K1 j
        have htu := sum_fin_tail_desc (fun j => -F j) u.val (Nat.lt_succ_iff.mp u.isLt)
        have htv := sum_fin_tail_desc (fun j => -F j) v.val (Nat.lt_succ_iff.mp v.isLt)
        have hdiff : (∑ j : Fin (m + 1), if u.val ≤ j.val ∧ j.val < v.val then
            (F j.succ - F j.castSucc) else 0) =
            (∑ j : Fin (m + 1), if u.val ≤ j.val then (-F j.castSucc - -F j.succ) else 0) -
            (∑ j : Fin (m + 1), if v.val ≤ j.val then (-F j.castSucc - -F j.succ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : u.val ≤ j.val
          · by_cases h2 : v.val ≤ j.val
            · have h3 : ¬ (j.val < v.val) := not_lt.mpr h2
              simp [h1, h2, h3]
            · have h3 : j.val < v.val := not_le.mp h2
              simp [h1, h2, h3]; ring
          · have h2 : ¬ (v.val ≤ j.val) := fun h => h1 (le_trans huv h)
            simp [h1, h2]
        rw [hdiff]
        linarith
      have hlam_ge_v : (∑ r : Fin (m + 1), if v.val ≤ r.val then lam r else 0) = θ v := by
        have h := sum_fin_tail_desc θ v.val (Nat.lt_succ_iff.mp v.isLt)
        rw [hθ_last, add_zero] at h
        exact h
      have hlam_lt_u : (∑ r : Fin (m + 1), if r.val < u.val then lam r else 0) = 1 - θ u := by
        have hu_ge : (∑ r : Fin (m + 1), if u.val ≤ r.val then lam r else 0) = θ u := by
          have h := sum_fin_tail_desc θ u.val (Nat.lt_succ_iff.mp u.isLt)
          rw [hθ_last, add_zero] at h
          exact h
        have hadd : (∑ r : Fin (m + 1), if r.val < u.val then lam r else 0) +
            (∑ r : Fin (m + 1), if u.val ≤ r.val then lam r else 0) = ∑ r : Fin (m + 1), lam r := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h : r.val < u.val
          · simp [h, not_le.mpr h]
          · simp [h, not_lt.mp h]
        linarith
      have hdecomp :
          (∑ r : Fin (m + 1), lam r *
            (if v.val ≤ r.val then K0 v else if u.val ≤ r.val then K1 r.castSucc else K1 u)) =
          (∑ r : Fin (m + 1), if v.val ≤ r.val then lam r else 0) * K0 v +
          (∑ r : Fin (m + 1), if r.val < u.val then lam r else 0) * K1 u +
          (∑ r : Fin (m + 1), if u.val ≤ r.val ∧ r.val < v.val then lam r * K1 r.castSucc else 0) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h1 : v.val ≤ r.val
        · have h2 : ¬ (r.val < u.val) := by
            have : u.val ≤ v.val := huv; omega
          have h3 : ¬ (r.val < v.val) := not_lt.mpr h1
          simp [h1, h2, h3]
        · have hltv : r.val < v.val := not_le.mp h1
          by_cases h2 : u.val ≤ r.val
          · have hnu : ¬ (r.val < u.val) := not_lt.mpr h2
            simp [h1, h2, hltv, hnu]
          · have hltu : r.val < u.val := not_le.mp h2
            simp [h1, h2, hltu]
      rw [hdecomp, hlam_ge_v, hlam_lt_u]
      have hsplit_mid :
          (∑ j : Fin (m + 1), if u.val ≤ j.val ∧ j.val < v.val then lam j * K1 j.castSucc else 0) -
          (∑ j : Fin (m + 1), if u.val ≤ j.val ∧ j.val < v.val then
            (1 - θ j.succ) * (K1 j.castSucc - K1 j.succ) else 0) =
          (1 - θ v) * K1 v - (1 - θ u) * K1 u := by
        rw [← Finset.sum_sub_distrib, ← htele_K1]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      linarith
    rw [hsum_split, hθ_id v]
    -- Also write p * (K u - K v) = ∑_{u ≤ j < v} p * (K j - K (j+1))!
    have hK_tele : p * (K u - K v) =
        ∑ j : Fin (m + 1), if u.val ≤ j.val ∧ j.val < v.val then
          p * (K j.castSucc - K j.succ) else 0 := by
      have htu := sum_fin_tail_desc K u.val (Nat.lt_succ_iff.mp u.isLt)
      have htv := sum_fin_tail_desc K v.val (Nat.lt_succ_iff.mp v.isLt)
      have hK_last : K (Fin.last (m + 1)) = 0 := by simp [K]
      rw [hK_last, add_zero] at htu htv
      have hdiff : K u - K v = ∑ j : Fin (m + 1), if u.val ≤ j.val ∧ j.val < v.val then
          (K j.castSucc - K j.succ) else 0 := by
        rw [← htu, ← htv, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : u.val ≤ j.val
        · by_cases h2 : v.val ≤ j.val
          · simp [h1, h2, not_lt.mpr h2]
          · simp [h1, h2, not_le.mp h2]
        · have h2 : ¬ (v.val ≤ j.val) := fun h => h1 (le_trans huv h)
          simp [h1, h2]
      rw [hdiff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hRHS_eq : (1 - p) * K v + p * K u = K v + p * (K u - K v) := by ring
    rw [hRHS_eq, hK_tele]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · exact hstep_ge j
    · exact le_rfl
  -- Finally extend from upsets U_{u, v} to EVERY monotone g : (Fin (m + 1) → Bool) → ℝ
  -- by strong induction on the number of distinct values of g on the 2(m+1) grid points!
  refine ⟨lam, hlam_nn, hlam_sum, fun g hg_mono => ?_⟩
  -- Define grid restriction G : Fin (m + 1) × Bool → ℝ
  let gridVal (f : (Fin (m + 1) → Bool) → ℝ) : Fin (m + 1) × Bool → ℝ :=
    fun q => f (Fin.snoc (chainState σ q.1) q.2)
  -- Notice both hybridExpect and ∑ lam r * chainExpect (insertPerm σ r) only depend on gridVal!
  have hgrid_eq : ∀ f₁ f₂ : (Fin (m + 1) → Bool) → ℝ,
      (∀ j c, f₁ (Fin.snoc (chainState σ j) c) = f₂ (Fin.snoc (chainState σ j) c)) →
      hybridExpect a' b' σ p f₁ = hybridExpect a' b' σ p f₂ ∧
      (∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) f₁) =
        ∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) f₂ := by
    intro f₁ f₂ heq
    constructor
    · unfold hybridExpect chainExpect
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only; rw [heq j.castSucc false, heq j.castSucc true]
      · dsimp only; rw [heq (Fin.last m) false, heq (Fin.last m) true]
    · refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      unfold chainExpect
      have hstate : ∀ t : Fin (m + 2), f₁ (chainState (insertPerm σ r) t) =
          f₂ (chainState (insertPerm σ r) t) := by
        intro t
        by_cases htr : t.val ≤ r.val
        · let t' : Fin (m + 1) := ⟨t.val, lt_of_le_of_lt htr r.isLt⟩
          have ht_eq : t = t'.castSucc := Fin.ext rfl
          rw [ht_eq, chainState_insertPerm_le σ r t' htr, heq t' false]
        · let t' : Fin (m + 1) := ⟨t.val - 1, by omega⟩
          have ht_eq : t = t'.succ := Fin.ext (by simp [t']; omega)
          rw [ht_eq, chainState_insertPerm_gt σ r t' (by simp [t']; omega), heq t' true]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => by rw [hstate t.castSucc]
      · rw [hstate (Fin.last (m + 1))]
  -- Prove by strong induction on N = (Finset.univ.image (gridVal f)).card
  have hmain : ∀ N : ℕ, ∀ f : (Fin (m + 1) → Bool) → ℝ,
      (∀ s₁ s₂, (∀ i, s₁ i ≤ s₂ i) → f s₁ ≤ f s₂) →
      (Finset.univ.image (gridVal f)).card ≤ N →
      hybridExpect a' b' σ p f ≤ ∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) f := by
    intro N
    induction N with
    | zero =>
      intro f _ hcard
      have hne : (Finset.univ.image (gridVal f)).Nonempty :=
        ⟨gridVal f (0, false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact absurd (Nat.le_zero.mp hcard) hne.card_pos.ne'
    | succ N ih =>
      intro f hf_mono hcard
      classical
      set S := Finset.univ.image (gridVal f)
      have hSne : S.Nonempty := ⟨gridVal f (0, false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      set M := S.max' hSne
      set S' := S.erase M
      by_cases hS' : S'.Nonempty
      · set M' := S'.max' hS'
        have hM'_lt : M' < M := by
          have hmem : M' ∈ S' := Finset.max'_mem S' hS'
          exact lt_of_le_of_ne (Finset.le_max' S M' (Finset.mem_of_mem_erase hmem))
            (Finset.ne_of_mem_erase hmem)
        have hM_top : ∀ q, gridVal f q ≤ M := fun q =>
          Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        have hM'_gap : ∀ q, gridVal f q < M → gridVal f q ≤ M' := fun q hlt =>
          Finset.le_max' S' _ (Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩)
        -- Split f into f_lo = min f M' and (M - M') * ind_{M ≤ f}!
        let f_lo : (Fin (m + 1) → Bool) → ℝ := fun s => min (f s) M'
        let f_hi : (Fin (m + 1) → Bool) → ℝ := fun s => if M ≤ f s then (1 : ℝ) else 0
        have hf_decomp : ∀ j c, f (Fin.snoc (chainState σ j) c) =
            f_lo (Fin.snoc (chainState σ j) c) + (M - M') * f_hi (Fin.snoc (chainState σ j) c) := by
          intro j c
          have hle : gridVal f (j, c) ≤ M := hM_top (j, c)
          by_cases heq : gridVal f (j, c) = M
          · simp only [f_lo, f_hi]
            change gridVal f (j, c) = min (gridVal f (j, c)) M' + (M - M') * (if M ≤ gridVal f (j, c) then 1 else 0)
            rw [heq, min_eq_right hM'_lt.le, if_pos le_rfl]; ring
          · have hlt : gridVal f (j, c) < M := lt_of_le_of_ne hle heq
            have hle' : gridVal f (j, c) ≤ M' := hM'_gap (j, c) hlt
            simp only [f_lo, f_hi]
            change gridVal f (j, c) = min (gridVal f (j, c)) M' + (M - M') * (if M ≤ gridVal f (j, c) then 1 else 0)
            rw [min_eq_left hle', if_neg (not_le.mpr hlt)]; ring
        have hlo_mono : ∀ s₁ s₂, (∀ i, s₁ i ≤ s₂ i) → f_lo s₁ ≤ f_lo s₂ := fun s₁ s₂ h =>
          min_le_min_right M' (hf_mono s₁ s₂ h)
        have hlo_card : (Finset.univ.image (gridVal f_lo)).card ≤ N := by
          have hsub : Finset.univ.image (gridVal f_lo) ⊆ S' := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
            by_cases heq : gridVal f q = M
            · have : gridVal f_lo q = M' := by
                change min (gridVal f q) M' = M'
                rw [heq, min_eq_right hM'_lt.le]
              rw [this]; exact Finset.max'_mem S' hS'
            · have hlt : gridVal f q < M := lt_of_le_of_ne (hM_top q) heq
              have hle' : gridVal f q ≤ M' := hM'_gap q hlt
              have : gridVal f_lo q = gridVal f q := min_eq_left hle'
              rw [this]; exact Finset.mem_erase.mpr ⟨heq, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩
          have hcardS' : S'.card = S.card - 1 := Finset.card_erase_of_mem (Finset.max'_mem S hSne)
          have hle1 : (Finset.univ.image (gridVal f_lo)).card ≤ S'.card := Finset.card_le_card hsub
          omega
        have hlo_ih := ih f_lo hlo_mono hlo_card
        -- For f_hi, it is an upset indicator U_{u, v}!
        have hgrid_mono_j : ∀ c (j₁ j₂ : Fin (m + 1)), j₁ ≤ j₂ →
            gridVal f (j₁, c) ≤ gridVal f (j₂, c) := by
          intro c j₁ j₂ hj
          refine hf_mono _ _ (fun k => ?_)
          refine Fin.lastCases (by simp) (fun i => ?_) k
          simp only [Fin.snoc_castSucc, chainState]
          by_cases h1 : (σ.symm i).val < j₁.val
          · have h2 : (σ.symm i).val < j₂.val := lt_of_lt_of_le h1 hj
            simp [h1, h2]
          · simp [h1]
        have hgrid_mono_c : ∀ j : Fin (m + 1), gridVal f (j, false) ≤ gridVal f (j, true) := by
          intro j
          refine hf_mono _ _ (fun k => ?_)
          refine Fin.lastCases (by simp) (fun i => by simp) k
        let Pt : ℕ → Prop := fun k => ∃ hk : k < m + 1, M ≤ gridVal f (⟨k, hk⟩, true)
        let Pf : ℕ → Prop := fun k => ∃ hk : k < m + 1, M ≤ gridVal f (⟨k, hk⟩, false)
        let u_val : ℕ := if h : ∃ k, Pt k then Nat.find h else m + 1
        let v_val : ℕ := if h : ∃ k, Pf k then Nat.find h else m + 1
        have hu_lt : u_val < m + 2 := by
          dsimp only [u_val]; split_ifs with h
          · exact lt_trans (Nat.find_spec h).1 (Nat.lt_succ_self _)
          · exact Nat.lt_succ_self _
        have hv_lt : v_val < m + 2 := by
          dsimp only [v_val]; split_ifs with h
          · exact lt_trans (Nat.find_spec h).1 (Nat.lt_succ_self _)
          · exact Nat.lt_succ_self _
        let u : Fin (m + 2) := ⟨u_val, hu_lt⟩
        let v : Fin (m + 2) := ⟨v_val, hv_lt⟩
        have hhi_true : ∀ j : Fin (m + 1), f_hi (Fin.snoc (chainState σ j) true) =
            if u.val ≤ j.val then 1 else 0 := by
          intro j
          change (if M ≤ gridVal f (j, true) then (1 : ℝ) else 0) = if u_val ≤ j.val then 1 else 0
          dsimp only [u_val]
          by_cases hex : ∃ k, Pt k
          · simp only [hex, ↓reduceDIte]
            by_cases h1 : M ≤ gridVal f (j, true)
            · have hle : Nat.find hex ≤ j.val := Nat.find_min' hex ⟨j.isLt, by simpa using h1⟩
              simp [h1, hle]
            · have hgt : ¬ (Nat.find hex ≤ j.val) := by
                intro hle
                have hspec := Nat.find_spec hex
                exact h1 (hspec.2.trans (hgrid_mono_j true ⟨Nat.find hex, hspec.1⟩ j hle))
              simp [h1, hgt]
          · simp only [hex, ↓reduceDIte]
            have h1 : ¬ (M ≤ gridVal f (j, true)) := fun h => hex ⟨j.val, j.isLt, by simpa using h⟩
            have h2 : ¬ (m + 1 ≤ j.val) := by omega
            simp [h1, h2]
        have hhi_false : ∀ j : Fin (m + 1), f_hi (Fin.snoc (chainState σ j) false) =
            if v.val ≤ j.val then 1 else 0 := by
          intro j
          change (if M ≤ gridVal f (j, false) then (1 : ℝ) else 0) = if v_val ≤ j.val then 1 else 0
          dsimp only [v_val]
          by_cases hex : ∃ k, Pf k
          · simp only [hex, ↓reduceDIte]
            by_cases h1 : M ≤ gridVal f (j, false)
            · have hle : Nat.find hex ≤ j.val := Nat.find_min' hex ⟨j.isLt, by simpa using h1⟩
              simp [h1, hle]
            · have hgt : ¬ (Nat.find hex ≤ j.val) := by
                intro hle
                have hspec := Nat.find_spec hex
                exact h1 (hspec.2.trans (hgrid_mono_j false ⟨Nat.find hex, hspec.1⟩ j hle))
              simp [h1, hgt]
          · simp only [hex, ↓reduceDIte]
            have h1 : ¬ (M ≤ gridVal f (j, false)) := fun h => hex ⟨j.val, j.isLt, by simpa using h⟩
            have h2 : ¬ (m + 1 ≤ j.val) := by omega
            simp [h1, h2]
        have huv : u ≤ v := by
          change u_val ≤ v_val
          dsimp only [u_val, v_val]
          by_cases hu : ∃ k, Pt k
          · simp only [hu, ↓reduceDIte]
            by_cases hv : ∃ k, Pf k
            · simp only [hv, ↓reduceDIte]
              have hspec := Nat.find_spec hv
              exact Nat.find_min' hu ⟨hspec.1, hspec.2.trans (hgrid_mono_c ⟨Nat.find hv, hspec.1⟩)⟩
            · simp only [hv, ↓reduceDIte]
              exact Nat.le_of_lt (Nat.find_spec hu).1
          · simp only [hu, ↓reduceDIte]
            have hnv : ¬ ∃ k, Pf k := fun ⟨k, hk, hM⟩ =>
              hu ⟨k, hk, hM.trans (hgrid_mono_c ⟨k, hk⟩)⟩
            simp [hnv]
        have hhi_le := h_upset u v huv f_hi hhi_false hhi_true
        have hgr := hgrid_eq f (fun s => f_lo s + (M - M') * f_hi s) hf_decomp
        rw [hgr.1, hgr.2, hybridExpect_add, hybridExpect_const_mul]
        have hsum_rhs :
            (∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r)
              (fun s => f_lo s + (M - M') * f_hi s)) =
            (∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) f_lo) +
            (M - M') * (∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) f_hi) := by
          simp_rw [chainExpect_add, chainExpect_const_mul, mul_add, Finset.sum_add_distrib,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsum_rhs]
        exact add_le_add hlo_ih (mul_le_mul_of_nonneg_left hhi_le (sub_nonneg.mpr hM'_lt.le))
      · -- S' is empty, so gridVal f is constant = M!
        have hconst : ∀ j c, f (Fin.snoc (chainState σ j) c) = M := by
          intro j c
          by_contra hne
          exact hS' ⟨gridVal f (j, c), Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ (j, c))⟩⟩
        have hgr := hgrid_eq f (fun _ => M) hconst
        rw [hgr.1, hgr.2, hybridExpect_const ha'1 σ p M]
        simp_rw [chainExpect_const ha1]
        rw [← Finset.sum_mul, hlam_sum, one_mul]
  exact hmain (Finset.univ.image (gridVal g)).card g hg_mono le_rfl

/-- Product probability weight of a Boolean assignment `s : Fin m → Bool` for mean-one two-point variables. -/
noncomputable def twoPointProb {m : ℕ} (a b : Fin m → ℝ) (s : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if s i then (1 - a i) / (b i - a i) else (b i - 1) / (b i - a i)

/-- Expected value of `g : (Fin m → Bool) → ℝ` under the independent two-point product law. -/
noncomputable def twoPointExpect {m : ℕ} (a b : Fin m → ℝ) (g : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ s : Fin m → Bool, twoPointProb a b s * g s

/-- Inductive domination by a single maximal chain for any sorted two-point system `a₀ ≤ ... ≤ a_{m-1}`
and any monotone function `g : (Fin m → Bool) → ℝ`. -/
lemma exists_dominating_chain_sorted : ∀ (m : ℕ) (a b : Fin m → ℝ),
    (∀ i, 0 ≤ a i) → (∀ i, a i < 1) → (∀ i, 1 < b i) → Monotone a →
    ∀ g : (Fin m → Bool) → ℝ, (∀ s₁ s₂, (∀ i, s₁ i ≤ s₂ i) → g s₁ ≤ g s₂) →
      ∃ σ : Equiv.Perm (Fin m), twoPointExpect a b g ≤ chainExpect a b σ g
  | 0, a, b, _, _, _, _, g, _ => by
    refine ⟨Equiv.refl _, ?_⟩
    unfold twoPointExpect chainExpect twoPointProb
    have huniq : ∀ s : Fin 0 → Bool, s = chainState (Equiv.refl (Fin 0)) (Fin.last 0) :=
      fun s => Subsingleton.elim _ _
    have hK : Kstate a b (chainState (Equiv.refl (Fin 0)) (Fin.last 0)) = 1 := by
      unfold Kstate stateCoeffs; simp [Klist]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.prod_empty, Fintype.sum_empty,
      one_mul, zero_add, hK]
    exact le_of_eq (congrArg g (Subsingleton.elim _ _))
  | m + 1, a, b, ha0, ha1, hb1, hmono, g, hg_mono => by
    set a' : Fin m → ℝ := fun i => a i.castSucc
    set b' : Fin m → ℝ := fun i => b i.castSucc
    set p : ℝ := (1 - a (Fin.last m)) / (b (Fin.last m) - a (Fin.last m))
    have h1mp : 1 - p = (b (Fin.last m) - 1) / (b (Fin.last m) - a (Fin.last m)) := by
      have hne : b (Fin.last m) - a (Fin.last m) ≠ 0 := by linarith [ha1 (Fin.last m), hb1 (Fin.last m)]
      simp only [p]; field_simp [hne]; ring
    have hp0 : 0 ≤ p := div_nonneg (by linarith [ha1 (Fin.last m)]) (by linarith [ha1 (Fin.last m), hb1 (Fin.last m)])
    have h1mp0 : 0 ≤ 1 - p := by
      rw [h1mp]; exact div_nonneg (by linarith [hb1 (Fin.last m)]) (by linarith [ha1 (Fin.last m), hb1 (Fin.last m)])
    let g_marg : (Fin m → Bool) → ℝ := fun s =>
      (1 - p) * g (Fin.snoc s false) + p * g (Fin.snoc s true)
    have hg_marg_mono : ∀ s₁ s₂, (∀ i, s₁ i ≤ s₂ i) → g_marg s₁ ≤ g_marg s₂ := by
      intro s₁ s₂ h
      have hF : g (Fin.snoc s₁ false) ≤ g (Fin.snoc s₂ false) :=
        hg_mono _ _ (fun k => Fin.lastCases (by simp) (fun i => by simpa using h i) k)
      have hT : g (Fin.snoc s₁ true) ≤ g (Fin.snoc s₂ true) :=
        hg_mono _ _ (fun k => Fin.lastCases (by simp) (fun i => by simpa using h i) k)
      exact add_le_add (mul_le_mul_of_nonneg_left hF h1mp0) (mul_le_mul_of_nonneg_left hT hp0)
    -- Step 1: twoPointExpect a b g = twoPointExpect a' b' g_marg
    have hsplit : twoPointExpect a b g = twoPointExpect a' b' g_marg := by
      unfold twoPointExpect
      let e : ((Fin m → Bool) × Bool) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun q => Fin.snoc q.1 q.2
          invFun := fun s => (Fin.init s, s (Fin.last m))
          left_inv := fun ⟨s, c⟩ => by ext i <;> simp [Fin.init]
          right_inv := fun s => by
            ext k; refine Fin.lastCases (by simp) (fun i => by simp [Fin.init]) k }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, g_marg, mul_add]
      have hprob : ∀ c : Bool, twoPointProb a b (Fin.snoc s c) =
          twoPointProb a' b' s * (if c then p else 1 - p) := by
        intro c
        unfold twoPointProb
        rw [Fin.prod_univ_castSucc, Fin.snoc_last]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => by simp [a', b', Fin.snoc_castSucc]
        · cases c <;> simp [h1mp, p]
      rw [hprob true, hprob false]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    -- Step 2: induction hypothesis gives a chain σ on Fin m
    have hmono' : Monotone a' := fun i j hij => hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
    rcases exists_dominating_chain_sorted m a' b' (fun i => ha0 i.castSucc)
      (fun i => ha1 i.castSucc) (fun i => hb1 i.castSucc) hmono' g_marg hg_marg_mono with ⟨σ, hσ⟩
    -- Step 3: Local Insertion Lemma gives convex combination of insertPerm σ r
    rcases local_insertion_lemma ha0 ha1 hb1 (fun i => hmono (Fin.le_last i.castSucc)) σ with
      ⟨lam, hlam_nn, hlam_sum, hloc⟩
    have hcomb : twoPointExpect a b g ≤
        ∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) g := by
      calc twoPointExpect a b g
          = twoPointExpect a' b' g_marg := hsplit
        _ ≤ chainExpect a' b' σ g_marg := hσ
        _ = hybridExpect a' b' σ p g := rfl
        _ ≤ ∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) g := hloc g hg_mono
    -- Step 4: pigeonhole over r : Fin (m + 1)
    by_contra hno
    push Not at hno
    have hlt : ∑ r : Fin (m + 1), lam r * chainExpect a b (insertPerm σ r) g <
        ∑ r : Fin (m + 1), lam r * twoPointExpect a b g := by
      have hpos_r : ∃ r : Fin (m + 1), 0 < lam r := by
        by_contra hall
        push Not at hall
        have hzero : ∑ r : Fin (m + 1), lam r = 0 :=
          Finset.sum_eq_zero fun r _ => le_antisymm (hall r) (hlam_nn r)
        linarith
      rcases hpos_r with ⟨r₀, hr₀⟩
      refine Finset.sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left (hno (insertPerm σ r)).le (hlam_nn r))
        ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left (hno (insertPerm σ r₀)) hr₀⟩
    rw [← Finset.sum_mul, hlam_sum, one_mul] at hlt
    linarith

/-- Full two-point Gaffke inequality (for ANY unsorted `a, b : Fin m → ℝ` with `0 ≤ a_i < 1 < b_i`
and any `α ≥ 0`). -/
lemma twoPoint_gaffke {m : ℕ} (a b : Fin m → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i < 1) (hb1 : ∀ i, 1 < b i)
    {α : ℝ} (hα : 0 ≤ α) :
    twoPointExpect a b (fun s => if Kstate a b s ≤ α then (1 : ℝ) else 0) ≤ α := by
  -- Sort Fin m by a via Tuple.sort a
  let τ : Equiv.Perm (Fin m) := Tuple.sort a
  let aS : Fin m → ℝ := a ∘ τ
  let bS : Fin m → ℝ := b ∘ τ
  have hmono : Monotone aS := Tuple.monotone_sort a
  -- Reindex twoPointExpect along τ
  have hK_perm : ∀ s : Fin m → Bool, Kstate a b (s ∘ τ.symm) = Kstate aS bS s := by
    intro s
    unfold Kstate
    have hperm : (stateCoeffs a b (s ∘ τ.symm)).Perm (stateCoeffs aS bS s) := by
      have h1 : stateCoeffs a b (s ∘ τ.symm) =
          (List.finRange m).map (fun i => if s (τ.symm i) then b i - 1 else a i - 1) := by
        simp [stateCoeffs, List.ofFn_eq_map]
      have h2 : stateCoeffs aS bS s =
          (List.finRange m).map (fun j => if s j then b (τ j) - 1 else a (τ j) - 1) := by
        simp [stateCoeffs, List.ofFn_eq_map, aS, bS]
      rw [h1, h2]
      have hfin : (List.finRange m).Perm ((List.finRange m).map τ) := by
        rw [List.perm_ext_iff_of_nodup (List.nodup_finRange m)
            ((List.nodup_finRange m).map τ.injective)]
        intro x
        simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
        exact ⟨τ.symm x, τ.apply_symm_apply x⟩
      have hmap := hfin.map (fun i => if s (τ.symm i) then b i - 1 else a i - 1)
      rw [List.map_map] at hmap
      refine hmap.trans (List.Perm.of_eq ?_)
      refine List.map_congr_left fun j _ => by simp
    exact Klist_perm hperm (stateCoeffs_ne_zero ha1 hb1 _)
  have hprob_perm : ∀ s : Fin m → Bool, twoPointProb a b (s ∘ τ.symm) = twoPointProb aS bS s := by
    intro s
    unfold twoPointProb
    rw [← Equiv.prod_comp τ]
    refine Finset.prod_congr rfl fun j _ => by simp [aS, bS]
  have hexp_eq :
      twoPointExpect a b (fun s => if Kstate a b s ≤ α then (1 : ℝ) else 0) =
      twoPointExpect aS bS (fun s => if Kstate aS bS s ≤ α then (1 : ℝ) else 0) := by
    unfold twoPointExpect
    let e : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.arrowCongr τ (Equiv.refl Bool)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s _ => ?_
    have he : e s = s ∘ τ.symm := rfl
    dsimp only; rw [he, hprob_perm s, hK_perm s]
  rw [hexp_eq]
  have haS1 : ∀ i : Fin m, aS i < 1 := fun i => ha1 (τ i)
  have hbS1 : ∀ i : Fin m, 1 < bS i := fun i => hb1 (τ i)
  -- Kstate aS bS is antitone in s, so `1_{Kstate ≤ α}` is monotone in s!
  have hK_anti : ∀ s₁ s₂ : Fin m → Bool, (∀ i, s₁ i ≤ s₂ i) → Kstate aS bS s₂ ≤ Kstate aS bS s₁ := by
    intro s₁ s₂ hle
    have hflip : ∀ (t : Fin m → Bool) (r : Fin m), t r = false →
        Kstate aS bS (Function.update t r true) ≤ Kstate aS bS t := by
      intro t r htr
      have hnzR := restCoeffs_ne_zero haS1 hbS1 t r
      have h0 : Kstate aS bS t = Klist ((-(1 - aS r)) :: restCoeffs aS bS t r) := by
        have hp := stateCoeffs_perm_cons aS bS t r
        rw [htr] at hp
        have heq : aS r - 1 = -(1 - aS r) := by ring
        rw [heq] at hp
        exact Klist_perm hp (stateCoeffs_ne_zero haS1 hbS1 t)
      have h1 : Kstate aS bS (Function.update t r true) =
          Klist ((bS r - 1) :: restCoeffs aS bS t r) := by
        have hp := stateCoeffs_perm_cons aS bS (Function.update t r true) r
        rw [Function.update_self, restCoeffs_update_self] at hp
        exact Klist_perm hp (stateCoeffs_ne_zero haS1 hbS1 _)
      rw [h0, h1]
      have hs1 := Klist_stein_neg (by linarith [haS1 r] : 0 < 1 - aS r) hnzR
      have hs2 := Klist_stein_pos (by linarith [hbS1 r] : 0 < bS r - 1) hnzR
      have hi1 := Ilist_nonneg ((-(1 - aS r)) :: restCoeffs aS bS t r) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith [haS1 r], hnzR c h])
      have hi2 := Ilist_nonneg ((bS r - 1) :: restCoeffs aS bS t r) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h; exacts [by linarith [hbS1 r], hnzR c h])
      nlinarith [haS1 r, hbS1 r]
    suffices hdiff : ∀ k : ℕ, ∀ s₁ s₂ : Fin m → Bool, (∀ i, s₁ i ≤ s₂ i) →
        (Finset.univ.filter fun i => s₁ i ≠ s₂ i).card = k → Kstate aS bS s₂ ≤ Kstate aS bS s₁ from
      hdiff _ s₁ s₂ hle rfl
    intro k
    induction k with
    | zero =>
      intro s₁ s₂ _ hcard
      have heq : s₁ = s₂ := by
        ext i; by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun i => s₁ i ≠ s₂ i) := by simp [hne]
        exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
      rw [heq]
    | succ k ih =>
      intro s₁ s₂ hle hcard
      have hne : (Finset.univ.filter fun i => s₁ i ≠ s₂ i).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne with ⟨r, hr⟩
      have hne_r : s₁ r ≠ s₂ r := (Finset.mem_filter.mp hr).2
      have hr_f : s₁ r = false := by
        cases h1 : s₁ r <;> cases h2 : s₂ r
        · exact absurd (h1.trans h2.symm) hne_r
        · rfl
        · exfalso; have hlt := hle r; rw [h1, h2] at hlt; exact absurd hlt (by decide)
        · exact absurd (h1.trans h2.symm) hne_r
      have hr_t : s₂ r = true := by
        cases h2 : s₂ r
        · exact absurd (hr_f.trans h2.symm) hne_r
        · rfl
      set s₁' := Function.update s₁ r true
      have hle' : ∀ i, s₁' i ≤ s₂ i := by
        intro i
        by_cases hi : i = r
        · subst hi; simp [s₁', hr_t]
        · simp [s₁', Function.update_of_ne hi, hle i]
      have hfilt : (Finset.univ.filter fun i => s₁' i ≠ s₂ i) =
          (Finset.univ.filter fun i => s₁ i ≠ s₂ i).erase r := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hi : i = r
        · subst hi; simp [s₁', hr_t]
        · simp [s₁', hi]
      have hcard' : (Finset.univ.filter fun i => s₁' i ≠ s₂ i).card = k := by
        rw [hfilt, Finset.card_erase_of_mem hr, hcard]; omega
      exact (ih s₁' s₂ hle' hcard').trans (hflip s₁ r hr_f)
  have hg_mono : ∀ s₁ s₂ : Fin m → Bool, (∀ i, s₁ i ≤ s₂ i) →
      (if Kstate aS bS s₁ ≤ α then (1 : ℝ) else 0) ≤
        if Kstate aS bS s₂ ≤ α then (1 : ℝ) else 0 := by
    intro s₁ s₂ hle
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ((hK_anti s₁ s₂ hle).trans h1) h2
    · exact zero_le_one
    · exact le_rfl
  rcases exists_dominating_chain_sorted m aS bS (fun i => ha0 (τ i))
    (fun i => ha1 (τ i)) (fun i => hb1 (τ i)) hmono _ hg_mono with ⟨σ, hσ⟩
  exact hσ.trans (chainExpect_levelSet_le (fun i => ha1 (τ i)) (fun i => hb1 (τ i)) σ hα)

/-! ## Section 4: Exponential Representation, Cone Scaling, and Uniform Spacing Identity -/

/-- `Kvec w` evaluates `Klist` on the nonzero entries of `(w i - 1)`. -/
noncomputable def Kvec {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  Klist ((List.ofFn fun i => w i - 1).filter (· ≠ 0))

/-- Standard `Exp(1)` probability measure on `ℝ`, with density `expDensity 1`. -/
noncomputable def expProb : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (expDensity 1 t))

instance expProb_isProbabilityMeasure : IsProbabilityMeasure expProb := by
  refine ⟨?_⟩
  rw [expProb, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (expDensity_integrable (by norm_num))
      (ae_of_all _ fun t => expDensity_nonneg 1 t),
    expDensity_integral (by norm_num), ENNReal.ofReal_one]

lemma integral_expProb_eq (g : ℝ → ℝ) :
    ∫ e, g e ∂expProb = ∫ e, expDensity 1 e * g e := by
  rw [expProb, integral_withDensity_eq_integral_toReal_smul
    ((expDensity_measurable 1).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  simp [ENNReal.toReal_ofReal (expDensity_nonneg 1 e)]

lemma expDensity_mul_scale {c : ℝ} (hc : c ≠ 0) (e : ℝ) :
    expDensity 1 e = |c| * expDensity c (c * e) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have habs : |c| = -c := abs_of_neg hneg
    have hnc : 0 < -c := neg_pos.mpr hneg
    rw [habs, expDensity_pos_eq one_pos, expDensity_neg_eq hneg]
    by_cases he : 0 < e
    · have hce : c * e < 0 := mul_neg_of_neg_of_pos hneg he
      simp only [he, hce, ↓reduceIte, div_one, one_mul]
      have harg : c * e / -c = -e := by field_simp [hnc.ne']
      rw [harg]; field_simp [hnc.ne']
    · have hce : ¬ (c * e < 0) := by
        have he' : e ≤ 0 := not_lt.mp he
        exact not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hneg.le he')
      simp [he, hce]
  · have habs : |c| = c := abs_of_pos hpos
    rw [habs, expDensity_pos_eq one_pos, expDensity_pos_eq hpos]
    by_cases he : 0 < e
    · have hce : 0 < c * e := mul_pos hpos he
      simp only [he, hce, ↓reduceIte, div_one, one_mul]
      have harg : -(c * e) / c = -e := by field_simp [hpos.ne']
      rw [harg]; field_simp [hpos.ne']
    · have hce : ¬ (0 < c * e) := by
        have he' : e ≤ 0 := not_lt.mp he
        exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hpos.le he')
      simp [he, hce]

lemma integral_expProb_comp_mul {c : ℝ} (hc : c ≠ 0) (g : ℝ → ℝ) :
    ∫ e, g (c * e) ∂expProb = ∫ t, g t * expDensity c t := by
  rw [integral_expProb_eq]
  have h1 : (fun e => expDensity 1 e * g (c * e)) =
      fun e => |c| * (g (c * e) * expDensity c (c * e)) := by
    ext e; rw [expDensity_mul_scale hc e]; ring
  rw [h1, integral_const_mul, Measure.integral_comp_mul_left (fun t => g t * expDensity c t) c,
    smul_eq_mul, ← mul_assoc, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]

/-- Shifted `Klist` functional: `KlistShift cs s = E[fK (s + ∑ c_i E_i)]`. -/
noncomputable def KlistShift : List ℝ → ℝ → ℝ
  | [], s => fK s
  | cs, s => ∫ t : ℝ, fK (s + t) * expSumDensity cs t

lemma KlistShift_zero (cs : List ℝ) : KlistShift cs 0 = Klist cs := by
  cases cs with
  | nil => simp [KlistShift, Klist, fK]
  | cons c rest => simp [KlistShift, Klist]

lemma KlistShift_step_zero (cs : List ℝ) (s : ℝ) :
    ∫ e, KlistShift cs (s + 0 * e) ∂expProb = KlistShift cs s := by
  simp [Measure.real]

lemma KlistShift_step_ne_zero {c : ℝ} (hc : c ≠ 0) {cs : List ℝ} (hnz : ∀ x ∈ cs, x ≠ 0) (s : ℝ) :
    ∫ e, KlistShift cs (s + c * e) ∂expProb = KlistShift (c :: cs) s := by
  rw [integral_expProb_comp_mul hc (fun t => KlistShift cs (s + t))]
  cases cs with
  | nil =>
    simp [KlistShift, expSumDensity]
  | cons d rest =>
    have hcs : d :: rest ≠ [] := List.cons_ne_nil d rest
    have hp := expSumDensity_props (d :: rest) hcs hnz
    change ∫ t, (∫ y, fK (s + t + y) * expSumDensity (d :: rest) y) * expDensity c t =
      ∫ u, fK (s + u) * expSumDensity (c :: d :: rest) u
    rw [expSumDensity_cons hcs]
    have hconv := integral_rconv_eq (h := fun u => fK (s + u))
      (fK_measurable.comp (measurable_const.add measurable_id))
      (fun _ => fK_nonneg _) (fun _ => fK_le_one _)
      hp.2.1 hp.2.2.2.1 (expDensity_nonneg c) (expDensity_integrable hc)
    have hrconv_comm : rconv (expDensity c) (expSumDensity (d :: rest)) =
        rconv (expSumDensity (d :: rest)) (expDensity c) := by
      ext u; exact rconv_comm u
    rw [hrconv_comm, hconv]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact congrArg (· * expDensity c t) (integral_congr_ae (ae_of_all _ fun y => by
      dsimp only; rw [add_assoc]))

lemma Kexp_shift_eq : ∀ (n : ℕ) (c : Fin n → ℝ) (s : ℝ),
    ∫ e, fK (s + ∑ i : Fin n, c i * e i) ∂(Measure.pi fun _ : Fin n => expProb) =
      KlistShift ((List.ofFn c).filter (· ≠ 0)) s
  | 0, c, s => by
    have h0 : (fun e : Fin 0 → ℝ => fK (s + ∑ i : Fin 0, c i * e i)) = fun _ => fK s :=
      funext fun _ => by simp
    rw [h0, integral_const]
    simp [Measure.real, KlistShift]
  | n + 1, c, s => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expProb) (0 : Fin (n + 1))
    have hsplit : ∫ e, fK (s + ∑ i : Fin (n + 1), c i * e i) ∂(Measure.pi fun _ : Fin (n + 1) => expProb) =
        ∫ p : ℝ × (Fin n → ℝ), fK (s + c 0 * p.1 + ∑ j : Fin n, c j.succ * p.2 j)
          ∂(expProb.prod (Measure.pi fun _ : Fin n => expProb)) := by
      rw [← hmp.symm.integral_comp (MeasurableEquiv.piFinSuccAbove _ (0 : Fin (n + 1))).symm.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.sum_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq, add_assoc]
    rw [hsplit]
    have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        fK (s + c 0 * p.1 + ∑ j : Fin n, c j.succ * p.2 j))
        (expProb.prod (Measure.pi fun _ : Fin n => expProb)) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun _ => ?_)
      · exact (fK_measurable.comp ((measurable_const.add (measurable_const.mul measurable_fst)).add
          (Finset.measurable_sum _ fun j _ =>
            measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (fK_nonneg _)]; exact fK_le_one _
    rw [integral_prod _ hprod_int]
    have hinner : ∀ x : ℝ,
        ∫ e' : Fin n → ℝ, fK (s + c 0 * x + ∑ j : Fin n, c j.succ * e' j)
          ∂(Measure.pi fun _ : Fin n => expProb) =
        KlistShift ((List.ofFn fun j : Fin n => c j.succ).filter (· ≠ 0)) (s + c 0 * x) :=
      fun x => Kexp_shift_eq n (fun j => c j.succ) (s + c 0 * x)
    simp_rw [hinner]
    rw [List.ofFn_succ, List.filter_cons]
    by_cases hc0 : c 0 = 0
    · simp only [hc0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact KlistShift_step_zero _ s
    · simp only [hc0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact KlistShift_step_ne_zero hc0
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) s

lemma Kvec_eq_integral {n : ℕ} (w : Fin n → ℝ) :
    Kvec w = ∫ e, fK (∑ i : Fin n, (w i - 1) * e i) ∂(Measure.pi fun _ : Fin n => expProb) := by
  have h := Kexp_shift_eq n (fun i => w i - 1) 0
  simp only [zero_add, KlistShift_zero] at h
  exact h.symm

lemma Kvec_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ Kvec w :=
  Klist_nonneg _ (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2)

lemma Kvec_le_one {n : ℕ} (w : Fin n → ℝ) : Kvec w ≤ 1 :=
  Klist_le_one _ (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2)

lemma Kvec_measurable (n : ℕ) : Measurable (Kvec (n := n)) := by
  have heq : (Kvec (n := n)) = fun w =>
      ∫ e, fK (∑ i : Fin n, (w i - 1) * e i) ∂(Measure.pi fun _ : Fin n => expProb) := by
    ext w; exact Kvec_eq_integral w
  rw [heq]
  have hsm : StronglyMeasurable (Function.uncurry fun (w e : Fin n → ℝ) =>
      fK (∑ i : Fin n, (w i - 1) * e i)) := by
    refine (fK_measurable.comp (Finset.measurable_sum _ fun i _ => ?_)).stronglyMeasurable
    exact (((measurable_pi_apply i).comp measurable_fst).sub measurable_const).mul
      ((measurable_pi_apply i).comp measurable_snd)
  exact hsm.integral_prod_right.measurable

lemma Kvec_insertNth_one {n : ℕ} (i₀ : Fin (n + 1)) (w' : Fin n → ℝ) :
    Kvec (Fin.insertNth (α := fun _ => ℝ) i₀ 1 w') = Kvec w' := by
  rw [Kvec_eq_integral, Kvec_eq_integral]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expProb) i₀
  rw [← hmp.symm.integral_comp (MeasurableEquiv.piFinSuccAbove _ i₀).symm.measurableEmbedding]
  have hrew : ∀ p : ℝ × (Fin n → ℝ),
      fK (∑ i : Fin (n + 1), (Fin.insertNth (α := fun _ => ℝ) i₀ 1 w' i - 1) *
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm p i) =
      fK (∑ j : Fin n, (w' j - 1) * p.2 j) := by
    intro p
    congr 1
    rw [Fin.sum_univ_succAbove _ i₀]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same, sub_self, zero_mul, zero_add, Fin.insertNth_apply_succAbove]
  simp_rw [hrew]
  have hmeas : Measurable (fun e' : Fin n → ℝ => fK (∑ j : Fin n, (w' j - 1) * e' j)) :=
    fK_measurable.comp (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_pi_apply j))
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) => fK (∑ j : Fin n, (w' j - 1) * p.2 j))
      (expProb.prod (Measure.pi fun _ : Fin n => expProb)) := by
    refine Integrable.of_bound (hmeas.comp measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun _ => ?_)
    rw [Real.norm_of_nonneg (fK_nonneg _)]; exact fK_le_one _
  rw [integral_prod _ hint]
  simp [Measure.real]

/-- Positive orthant `(0, ∞)^n` in `Fin n → ℝ`. -/
def posBox (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Ioi (0 : ℝ)

/-- Open unit simplex `{s ∈ (0, ∞)^n | ∑ s_i < 1}`. -/
def openSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {s : Fin n → ℝ | (∀ i, 0 < s i) ∧ ∑ i : Fin n, s i < 1}

lemma posBox_measurableSet (n : ℕ) : MeasurableSet (posBox n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

lemma openSimplex_measurableSet (n : ℕ) : MeasurableSet (openSimplex n) := by
  have heq : openSimplex n = posBox n ∩ {s : Fin n → ℝ | ∑ i : Fin n, s i < 1} := by
    ext s; simp [openSimplex, posBox]
  rw [heq]
  exact (posBox_measurableSet n).inter
    (measurableSet_lt (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)

lemma lintegral_pi_expProb : ∀ (n : ℕ) (F : (Fin n → ℝ) → ℝ≥0∞), Measurable F →
    ∫⁻ e, F e ∂(Measure.pi fun _ : Fin n => expProb) =
      ∫⁻ e in posBox n, ENNReal.ofReal (Real.exp (-∑ i : Fin n, e i)) * F e ∂volume
  | 0, F, _ => by
    have hpos : posBox 0 = Set.univ := by ext e; simp [posBox]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ : Fin 0 => Set.univ := by ext; simp
      rw [this]
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) _ = 1
      rw [Measure.pi_pi]; simp
    have hpi : (Measure.pi fun _ : Fin 0 => expProb) Set.univ = 1 := measure_univ
    rw [hpos, Measure.restrict_univ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
      one_mul]
    have hconst : ∀ e : Fin 0 → ℝ, F e = F default := fun e => congrArg F (Subsingleton.elim e default)
    simp_rw [hconst, lintegral_const, hvol, hpi]
  | n + 1, F, hF => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expProb) (0 : Fin (n + 1))
    have hmpV := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) (0 : Fin (n + 1))
    rw [← hmp.symm.lintegral_comp hF]
    rw [lintegral_prod (f := fun p : ℝ × (Fin n → ℝ) =>
        F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm p))
      (hF.comp (MeasurableEquiv.piFinSuccAbove _ (0 : Fin (n + 1))).symm.measurable).aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ e', F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm (x, e'))
          ∂(Measure.pi fun _ : Fin n => expProb) =
        ∫⁻ e' in posBox n, ENNReal.ofReal (Real.exp (-∑ j : Fin n, e' j)) *
          F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm (x, e')) ∂volume := by
      intro x
      exact lintegral_pi_expProb n _ (hF.comp ((MeasurableEquiv.piFinSuccAbove _ (0 : Fin (n + 1))).symm.measurable.comp
        (measurable_const.prodMk measurable_id)))
    simp_rw [hinner]
    have houter : ∀ G : ℝ → ℝ≥0∞, Measurable G →
        ∫⁻ x, G x ∂expProb = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) * G x ∂volume := by
      intro G hG
      rw [expProb, lintegral_withDensity_eq_lintegral_mul _ ((expDensity_measurable 1).ennreal_ofReal) hG,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x => ?_
      by_cases hx : 0 < x
      · simp [expDensity_pos_eq one_pos, hx]
      · simp [expDensity_pos_eq one_pos, hx]
    have hGm : Measurable (fun x : ℝ => ∫⁻ e' in posBox n, ENNReal.ofReal (Real.exp (-∑ j : Fin n, e' j)) *
        F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm (x, e')) ∂volume) := by
      refine Measurable.lintegral_prod_right' (ν := volume.restrict (posBox n))
        (f := fun p : ℝ × (Fin n → ℝ) => ENNReal.ofReal (Real.exp (-∑ j : Fin n, p.2 j)) *
          F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm p)) ?_
      exact (Measurable.ennreal_ofReal (Real.measurable_exp.comp
        ((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd).neg))).mul
        (hF.comp (MeasurableEquiv.piFinSuccAbove _ (0 : Fin (n + 1))).symm.measurable)
    rw [houter _ hGm]
    -- Rewrite RHS via hmpV
    have hmeas_ind : Measurable (Set.indicator (posBox (n + 1))
        (fun e : Fin (n + 1) → ℝ => ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1), e i)) * F e)) :=
      ((Measurable.ennreal_ofReal (Real.measurable_exp.comp
        ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).neg))).mul hF).indicator
          (posBox_measurableSet (n + 1))
    have hmeasR : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        Set.indicator (posBox (n + 1)) (fun e => ENNReal.ofReal (Real.exp (-∑ i, e i)) * F e)
          ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm p)) :=
      hmeas_ind.comp (MeasurableEquiv.piFinSuccAbove _ (0 : Fin (n + 1))).symm.measurable
    rw [← lintegral_indicator (posBox_measurableSet (n + 1)),
      show (volume : Measure (Fin (n + 1) → ℝ)) = Measure.pi fun _ : Fin (n + 1) => volume from rfl,
      ← hmpV.symm.lintegral_comp hmeas_ind]
    change ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) *
        (∫⁻ e' in posBox n, ENNReal.ofReal (Real.exp (-∑ j : Fin n, e' j)) *
          F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm (x, e')) ∂volume) ∂volume =
      ∫⁻ p : ℝ × (Fin n → ℝ), Set.indicator (posBox (n + 1))
        (fun e => ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1), e i)) * F e)
        ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm p)
        ∂(volume.prod (Measure.pi fun _ : Fin n => volume))
    rw [lintegral_prod _ hmeasR.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 < x
    · have hm_e' : Measurable (Set.indicator (posBox n)
          (fun e' : Fin n → ℝ => ENNReal.ofReal (Real.exp (-∑ j : Fin n, e' j)) *
            F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm (x, e')))) :=
        ((Measurable.ennreal_ofReal (Real.measurable_exp.comp
          ((Finset.measurable_sum _ fun j _ => measurable_pi_apply j).neg))).mul
          (hF.comp ((MeasurableEquiv.piFinSuccAbove _ (0 : Fin (n + 1))).symm.measurable.comp
            (measurable_const.prodMk measurable_id)))).indicator (posBox_measurableSet n)
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ← lintegral_indicator (posBox_measurableSet n),
        ← lintegral_const_mul _ hm_e']
      refine lintegral_congr fun e' => ?_
      have hmem : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm (x, e') ∈ posBox (n + 1) ↔
          e' ∈ posBox n := by
        simp only [posBox, Set.mem_univ_pi, Set.mem_Ioi, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply]
        constructor
        · intro h j; simpa [Fin.insertNth_zero] using h j.succ
        · intro h i; refine Fin.cases (by simpa [Fin.insertNth_zero] using hx)
            (fun j => by simpa [Fin.insertNth_zero] using h j) i
      by_cases he' : e' ∈ posBox n
      · rw [Set.indicator_of_mem he', Set.indicator_of_mem (hmem.mpr he')]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.sum_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq,
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 3; ring
      · rw [Set.indicator_of_notMem he', Set.indicator_of_notMem (fun h => he' (hmem.mp h)), mul_zero]
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
      symm
      refine lintegral_eq_zero_iff (hmeasR.comp (measurable_const.prodMk measurable_id)) |>.mpr
        (ae_of_all _ fun e' => ?_)
      have hnot : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm (x, e') ∉ posBox (n + 1) := by
        intro hmem
        have h0 := hmem 0 (Set.mem_univ 0)
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_zero, Fin.cons_zero, Set.mem_Ioi] at h0
        exact hx h0
      dsimp only [Function.comp_apply, id_eq, Pi.zero_apply]
      exact Set.indicator_of_notMem hnot _

lemma ofReal_fK_eq_lintegral (x : ℝ) :
    ENNReal.ofReal (fK x) =
      ∫⁻ t in Ioi (0 : ℝ), Set.indicator {t : ℝ | x ≤ t} (fun t => ENNReal.ofReal (Real.exp (-t))) t ∂volume := by
  by_cases hx : 0 ≤ x
  · have hfk : fK x = Real.exp (-x) := by unfold fK; rw [max_eq_left hx]
    rw [hfk, ← lintegral_indicator measurableSet_Ioi]
    have hset : Set.indicator (Ioi (0 : ℝ)) (Set.indicator {t : ℝ | x ≤ t} (fun t => ENNReal.ofReal (Real.exp (-t)))) =
        Set.indicator (Ioi (0 : ℝ) ∩ Ici x) (fun t => ENNReal.ofReal (Real.exp (-t))) := by
      ext t; simp only [Set.indicator, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ici,
        Set.mem_ofPred_eq]; split_ifs <;> tauto
    rw [hset, lintegral_indicator (measurableSet_Ioi.inter measurableSet_Ici)]
    have hae : (volume.restrict (Ioi (0 : ℝ) ∩ Ici x)) = volume.restrict (Ioi x) := by
      refine Measure.restrict_congr_set ?_
      have hsub : Ioi x ⊆ Ioi (0 : ℝ) ∩ Ici x := fun t ht =>
        ⟨lt_of_le_of_lt hx (Set.mem_Ioi.mp ht), le_of_lt (Set.mem_Ioi.mp ht)⟩
      have hdiff : (Ioi (0 : ℝ) ∩ Ici x) \ Ioi x ⊆ {x} := fun t ⟨⟨_, h1⟩, h2⟩ =>
        Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp h2) h1)
      exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub],
        measure_mono_null hdiff (by simp)⟩)
    rw [hae, ← ofReal_integral_eq_lintegral_ofReal
      (by
        have h1 := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) x
        exact h1.congr (ae_of_all _ fun t => by ring_nf))
      (ae_of_all _ fun _ => Real.exp_nonneg _)]
    have hval := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) x
    have heq : (fun t : ℝ => Real.exp (-t)) = fun t => Real.exp (-1 * t) := by ext t; ring_nf
    rw [heq, hval]; simp
  · have hx' : x < 0 := lt_of_not_ge hx
    have hfk : fK x = 1 := by unfold fK; rw [max_eq_right hx'.le]; simp
    rw [hfk]
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        Set.indicator {t : ℝ | x ≤ t} (fun t => ENNReal.ofReal (Real.exp (-t))) t =
          ENNReal.ofReal (Real.exp (-t)) := by
      intro t ht; simp [Set.indicator, (lt_trans hx' ht).le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_neg_Ioi 1 one_pos).congr (ae_of_all _ fun t => by ring_nf))
        (ae_of_all _ fun _ => Real.exp_nonneg _)]
    have heq : (fun t : ℝ => Real.exp (-t)) = fun t => Real.exp (-(1 * t)) := by ext t; ring_nf
    rw [heq, integral_exp_neg_Ioi 1 one_pos]; simp

lemma lintegral_exp_mul_pow_Ioi (n : ℕ) :
    ∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-T) * T ^ n) ∂volume = (n.factorial : ℝ≥0∞) := by
  have hgam := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial n] at hgam
  have heq : ∀ T ∈ Ioi (0 : ℝ), Real.exp (-T) * T ^ ((n : ℝ) + 1 - 1) = Real.exp (-T) * T ^ n := by
    intro T _; simp [Real.rpow_natCast]
  have hint : IntegrableOn (fun T : ℝ => Real.exp (-T) * T ^ n) (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun T : ℝ => Real.exp (-T) * T ^ (((n : ℝ) + 1) - 1)) (Ioi (0 : ℝ)) volume :=
      Real.GammaIntegral_convergent (by positivity)
    exact h1.congr_fun heq measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun T hT =>
      mul_nonneg (Real.exp_nonneg _) (pow_nonneg hT.le n)))]
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← hgam]
  simp

/-- **Cone-Scaling Identity:** `Kvec w = n! * vol_n {s ∈ openSimplex n | ∑ s_i w_i ≤ 1}`. -/
lemma ofReal_Kvec_eq_factorial_mul_simplex {n : ℕ} (w : Fin n → ℝ) :
    ENNReal.ofReal (Kvec w) =
      (n.factorial : ℝ≥0∞) * volume (openSimplex n ∩ {s : Fin n → ℝ | ∑ i : Fin n, s i * w i ≤ 1}) := by
  rw [Kvec_eq_integral]
  have hmeas_fK : Measurable (fun e : Fin n → ℝ => fK (∑ i : Fin n, (w i - 1) * e i)) :=
    fK_measurable.comp (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i))
  have hint_fK : Integrable (fun e : Fin n → ℝ => fK (∑ i : Fin n, (w i - 1) * e i))
      (Measure.pi fun _ : Fin n => expProb) := by
    refine Integrable.of_bound hmeas_fK.aestronglyMeasurable 1 (ae_of_all _ fun _ => ?_)
    rw [Real.norm_of_nonneg (fK_nonneg _)]; exact fK_le_one _
  rw [ofReal_integral_eq_lintegral_ofReal hint_fK (ae_of_all _ fun _ => fK_nonneg _),
    lintegral_pi_expProb n _ hmeas_fK.ennreal_ofReal]
  -- Expand ENNReal.ofReal (fK ...) using ofReal_fK_eq_lintegral and shear t ↦ T = t + ∑ e_i!
  set A : Set ((Fin n → ℝ) × ℝ) :=
    {p | p.1 ∈ posBox n ∧ 0 < p.2 ∧ ∑ i : Fin n, p.1 i < p.2 ∧ ∑ i : Fin n, p.1 i * w i ≤ p.2}
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.1 ∈ posBox n} :=
      (posBox_measurableSet n).preimage measurable_fst
    have h2 : MeasurableSet {p : (Fin n → ℝ) × ℝ | 0 < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h3 : MeasurableSet {p : (Fin n → ℝ) × ℝ | ∑ i : Fin n, p.1 i < p.2} :=
      measurableSet_lt (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_fst)
        measurable_snd
    have h4 : MeasurableSet {p : (Fin n → ℝ) × ℝ | ∑ i : Fin n, p.1 i * w i ≤ p.2} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).mul measurable_const) measurable_snd
    have hA_eq : A = {p : (Fin n → ℝ) × ℝ | p.1 ∈ posBox n} ∩
        ({p : (Fin n → ℝ) × ℝ | 0 < p.2} ∩
          ({p : (Fin n → ℝ) × ℝ | ∑ i : Fin n, p.1 i < p.2} ∩
            {p : (Fin n → ℝ) × ℝ | ∑ i : Fin n, p.1 i * w i ≤ p.2})) := by
      ext p; simp [A]
    rw [hA_eq]
    exact h1.inter (h2.inter (h3.inter h4))
  have hF_meas : Measurable (Set.indicator A (fun p : (Fin n → ℝ) × ℝ => ENNReal.ofReal (Real.exp (-p.2)))) :=
    (Measurable.ennreal_ofReal (Real.measurable_exp.comp measurable_snd.neg)).indicator hA_meas
  have hinner : ∀ e : Fin n → ℝ,
      Set.indicator (posBox n)
        (fun e => ENNReal.ofReal (Real.exp (-∑ i : Fin n, e i)) *
          ENNReal.ofReal (fK (∑ i : Fin n, (w i - 1) * e i))) e =
      ∫⁻ T : ℝ, Set.indicator A (fun p => ENNReal.ofReal (Real.exp (-p.2))) (e, T) ∂volume := by
    intro e
    by_cases he : e ∈ posBox n
    · simp only [Set.indicator, he, ↓reduceIte]
      have hm_ind : Measurable (Set.indicator (Ioi (0 : ℝ))
          (Set.indicator {t : ℝ | ∑ i : Fin n, (w i - 1) * e i ≤ t}
            (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))))) :=
        ((Measurable.ennreal_ofReal (Real.measurable_exp.comp measurable_neg)).indicator
          (measurableSet_le measurable_const measurable_id)).indicator measurableSet_Ioi
      rw [ofReal_fK_eq_lintegral, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_const_mul _ hm_ind,
        ← lintegral_sub_right_eq_self _ (∑ i : Fin n, e i)]
      refine lintegral_congr fun T => ?_
      have hsum_nn : 0 ≤ ∑ i : Fin n, e i := Finset.sum_nonneg fun i _ => (he i (Set.mem_univ i)).le
      have hsum_eq : ∑ i : Fin n, (w i - 1) * e i + ∑ i : Fin n, e i = ∑ i : Fin n, e i * w i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hiff : (0 < T - ∑ i : Fin n, e i ∧ ∑ i : Fin n, (w i - 1) * e i ≤ T - ∑ i : Fin n, e i) ↔
          (e, T) ∈ A := by
        simp only [A, Set.mem_ofPred_eq, he, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith, by linarith⟩
        · rintro ⟨_, h2, h3⟩
          exact ⟨by linarith, by linarith⟩
      by_cases hcond : (e, T) ∈ A
      · have ⟨h1, h2⟩ := hiff.mpr hcond
        simp only [Set.indicator, Set.mem_Ioi, Set.mem_ofPred_eq, h1, h2, hcond, ↓reduceIte,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2; ring
      · have hnot : ¬ (0 < T - ∑ i : Fin n, e i ∧ ∑ i : Fin n, (w i - 1) * e i ≤ T - ∑ i : Fin n, e i) :=
          fun h => hcond (hiff.mp h)
        simp only [Set.indicator, Set.mem_Ioi, Set.mem_ofPred_eq, hcond, ↓reduceIte]
        by_cases h1 : 0 < T - ∑ i : Fin n, e i
        · have h2 : ¬ (∑ i : Fin n, (w i - 1) * e i ≤ T - ∑ i : Fin n, e i) := fun h => hnot ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
    · simp only [Set.indicator, he, ↓reduceIte]
      symm
      refine lintegral_eq_zero_iff (hF_meas.comp (measurable_const.prodMk measurable_id)) |>.mpr
        (ae_of_all _ fun T => ?_)
      have hnot : (e, T) ∉ A := fun h => he h.1
      simp [Set.indicator, hnot]
  rw [← lintegral_indicator (posBox_measurableSet n)]
  simp_rw [hinner]
  have hF_uncurry : AEMeasurable
      (Function.uncurry fun (e : Fin n → ℝ) (T : ℝ) =>
        Set.indicator A (fun p => ENNReal.ofReal (Real.exp (-p.2))) (e, T))
      (volume.prod volume) := hF_meas.aemeasurable
  rw [lintegral_lintegral_swap hF_uncurry]
  set S : Set (Fin n → ℝ) := openSimplex n ∩ {s : Fin n → ℝ | ∑ i : Fin n, s i * w i ≤ 1}
  have hS_meas : MeasurableSet S :=
    (openSimplex_measurableSet n).inter
      (measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const)
        measurable_const)
  have hT_slice : ∀ T : ℝ,
      ∫⁻ e : Fin n → ℝ, Set.indicator A (fun p => ENNReal.ofReal (Real.exp (-p.2))) (e, T) ∂volume =
      Set.indicator (Ioi (0 : ℝ)) (fun T => ENNReal.ofReal (Real.exp (-T) * T ^ n) * volume S) T := by
    intro T
    by_cases hT : 0 < T
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hT)]
      have hslice_eq : (fun e : Fin n → ℝ => Set.indicator A (fun p => ENNReal.ofReal (Real.exp (-p.2))) (e, T)) =
          Set.indicator (T • S) (fun _ => ENNReal.ofReal (Real.exp (-T))) := by
        ext e
        have hmem : (e, T) ∈ A ↔ e ∈ T • S := by
          simp only [A, Set.mem_ofPred_eq, hT, true_and, Set.mem_smul_set]
          constructor
          · rintro ⟨he, hsum, hw⟩
            refine ⟨T⁻¹ • e, ⟨⟨fun i => by
              simp only [Pi.smul_apply, smul_eq_mul]
              exact mul_pos (inv_pos.mpr hT) (he i (Set.mem_univ i)), ?_⟩, ?_⟩, ?_⟩
            · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              rw [inv_mul_lt_iff₀ hT, mul_one]; exact hsum
            · change ∑ i : Fin n, (T⁻¹ • e) i * w i ≤ 1
              simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
              rw [inv_mul_le_iff₀ hT, mul_one]; exact hw
            · ext i; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hT.ne']
          · rintro ⟨s, ⟨⟨hs0, hssum⟩, hsw⟩, rfl⟩
            have hsw' : ∑ i : Fin n, s i * w i ≤ 1 := hsw
            refine ⟨fun i _ => mul_pos hT (hs0 i), ?_, ?_⟩
            · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              nlinarith
            · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
              nlinarith
        by_cases h : (e, T) ∈ A
        · simp [Set.indicator, h, hmem.mp h]
        · simp [Set.indicator, h, show e ∉ T • S from fun h' => h (hmem.mpr h')]
      rw [hslice_eq, lintegral_indicator (hS_meas.const_smul_of_ne_zero hT.ne'),
        setLIntegral_const, Measure.addHaar_smul volume T S,
        Module.finrank_fin_fun ℝ, abs_of_pos (pow_pos hT n), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · rw [Set.indicator_of_notMem (show T ∉ Ioi (0 : ℝ) from hT)]
      refine lintegral_eq_zero_iff (hF_meas.comp (measurable_id.prodMk measurable_const)) |>.mpr
        (ae_of_all _ fun e => ?_)
      have hnot : (e, T) ∉ A := fun h => hT h.2.1
      simp [Set.indicator, hnot]
  simp_rw [hT_slice]
  have hmT : Measurable (fun T : ℝ => ENNReal.ofReal (Real.exp (-T) * T ^ n)) := by fun_prop
  rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ hmT, lintegral_exp_mul_pow_Ioi n]

/-- Volume of any proper affine hyperplane `{s | ∑ s i * v i = c}` (`v ≠ 0`) is `0`. -/
lemma volume_hyperplane_eq_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) (c : ℝ) :
    (volume : Measure (Fin n → ℝ)) {s : Fin n → ℝ | ∑ i : Fin n, s i * v i = c} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun s => ∑ i : Fin n, s i * v i
      map_add' := fun s t => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r s => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hex : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hker_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i₀ (1 : ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at hmem
    have hval : L (Pi.single i₀ (1 : ℝ)) = v i₀ := by
      simp [L, Pi.single_apply]
    exact hi₀ (hval.symm.trans hmem)
  let x₀ : Fin n → ℝ := Pi.single i₀ (c / v i₀)
  have hx₀ : L x₀ = c := by
    change ∑ i : Fin n, (Pi.single i₀ (c / v i₀) : Fin n → ℝ) i * v i = c
    simp [Pi.single_apply, div_mul_cancel₀ c hi₀]
  have hker_meas : MeasurableSet (LinearMap.ker L : Set (Fin n → ℝ)) := by
    have heq : (LinearMap.ker L : Set (Fin n → ℝ)) = {s : Fin n → ℝ | ∑ i : Fin n, s i * v i = 0} := by
      ext s; rfl
    rw [heq]
    exact measurableSet_eq_fun (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).mul measurable_const) measurable_const
  have hset : {s : Fin n → ℝ | ∑ i : Fin n, s i * v i = c} =
      (fun s => s + (-x₀)) ⁻¹' (LinearMap.ker L : Set (Fin n → ℝ)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add,
      map_neg, hx₀]
    change L s = c ↔ L s + -c = 0
    constructor <;> intro h <;> linarith
  rw [hset, (measurePreserving_add_right volume (-x₀)).measure_preimage
    hker_meas.nullMeasurableSet]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne

/-- `volume` of the open unit simplex is `1 / n!` (i.e., `n! * volume (openSimplex n) = 1`). -/
lemma factorial_mul_volume_openSimplex (n : ℕ) :
    (n.factorial : ℝ≥0∞) * volume (openSimplex n) = 1 := by
  have h := ofReal_Kvec_eq_factorial_mul_simplex (fun _ : Fin n => (0 : ℝ))
  have hset : openSimplex n ∩ {s : Fin n → ℝ | ∑ i : Fin n, s i * (0 : ℝ) ≤ 1} = openSimplex n := by
    ext s; simp
  rw [hset] at h
  have hK : Kvec (fun _ : Fin n => (0 : ℝ)) = 1 := by
    unfold Kvec
    apply Klist_eq_one_of_all_neg
    intro c hc
    have hmem := (List.mem_filter.mp hc).1
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨_, rfl⟩
    norm_num
  rw [hK, ENNReal.ofReal_one] at h
  exact h.symm

lemma ordered_perm (n : ℕ) (x : Fin n → ℝ) :
    (OMA.S_arxiv_1905_06208.ordered n x).Perm (List.ofFn x) := by
  unfold OMA.S_arxiv_1905_06208.ordered
  exact List.mergeSort_perm _ _

lemma ordered_length (n : ℕ) (x : Fin n → ℝ) :
    (OMA.S_arxiv_1905_06208.ordered n x).length = n :=
  (ordered_perm n x).length_eq.trans List.length_ofFn

lemma ordered_pairwise (n : ℕ) (x : Fin n → ℝ) :
    (OMA.S_arxiv_1905_06208.ordered n x).Pairwise (· ≤ ·) := by
  unfold OMA.S_arxiv_1905_06208.ordered
  classical
  have hpw := List.pairwise_mergeSort
    (le := fun a b : ℝ => decide (a ≤ b))
    (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
    (fun a b => by
      rcases le_total a b with h | h <;> simp [h])
    (List.ofFn x)
  exact hpw.imp (fun h => of_decide_eq_true h)

lemma list_ofFn_perm_comp {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (x ∘ σ)).Perm (List.ofFn x) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  have hfin : ((List.finRange n).map σ).Perm (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n)]
    intro i; simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm i, σ.apply_symm_apply i⟩
  simpa [List.map_map] using hfin.map x

lemma list_ofFn_pairwise_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) :
    (List.ofFn x).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  exact hx (Fin.mk_le_mk.mpr hij.le)

lemma ordered_eq_ofFn_sort (n : ℕ) (x : Fin n → ℝ) :
    OMA.S_arxiv_1905_06208.ordered n x = List.ofFn (x ∘ Tuple.sort x) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (ordered_pairwise n x)
    (list_ofFn_pairwise_of_monotone (Tuple.monotone_sort x))
    ((ordered_perm n x).trans (list_ofFn_perm_comp x (Tuple.sort x)).symm)

lemma ordered_eq_ofFn_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) :
    OMA.S_arxiv_1905_06208.ordered n x = List.ofFn x := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (ordered_pairwise n x)
    (list_ofFn_pairwise_of_monotone hx)
    (ordered_perm n x)

lemma ordered_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    OMA.S_arxiv_1905_06208.ordered n (x ∘ σ) = OMA.S_arxiv_1905_06208.ordered n x := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (ordered_pairwise n (x ∘ σ))
    (ordered_pairwise n x)
    (((ordered_perm n (x ∘ σ)).trans (list_ofFn_perm_comp x σ)).trans (ordered_perm n x).symm)

lemma inducedMean_comp_perm {n : ℕ} (x u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    OMA.S_arxiv_1905_06208.inducedMean n x (u ∘ σ) = OMA.S_arxiv_1905_06208.inducedMean n x u := by
  unfold OMA.S_arxiv_1905_06208.inducedMean
  rw [ordered_comp_perm u σ]

/-- Partial-sum linear map `(psumLinear n s) i = ∑ j ≤ i, s j`. -/
def psumLinear (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun s i := ∑ j : Fin n, if j ≤ i then s j else 0
  map_add' s t := by
    ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  map_smul' r s := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma psumLinear_det (n : ℕ) : LinearMap.det (psumLinear n) = 1 := by
  let b := Pi.basisFun ℝ (Fin n)
  rw [← LinearMap.det_toMatrix b (psumLinear n)]
  have hentry : ∀ i j : Fin n,
      (LinearMap.toMatrix b b (psumLinear n)) i j = if j ≤ i then (1 : ℝ) else 0 := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, Pi.basisFun_apply, Pi.basisFun_repr, psumLinear, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hsum : (∑ k : Fin n, if k ≤ i then Pi.single j (1 : ℝ) k else 0) =
        ∑ k : Fin n, if k = j then (if j ≤ i then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hlt : (LinearMap.toMatrix b b (psumLinear n)).IsLowerTriangular := by
    intro i j hij
    rw [hentry i j]
    have : ¬ (j ≤ i) := not_le.mpr hij
    simp [this]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [hentry i i]; simp

lemma psumLinear_volume_image {n : ℕ} (S : Set (Fin n → ℝ)) :
    volume (psumLinear n '' S) = volume S := by
  rw [Measure.addHaar_image_linearMap volume (psumLinear n) S, psumLinear_det n, abs_one,
    ENNReal.ofReal_one, one_mul]

/-- Left inverse of `psumLinear`: consecutive spacings `u i - u (i - 1)`. -/
def spacingMap (n : ℕ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  u i - if h : 0 < i.val then u ⟨i.val - 1, by omega⟩ else 0

lemma spacingMap_psumLinear {n : ℕ} (s : Fin n → ℝ) :
    spacingMap n (psumLinear n s) = s := by
  ext i
  simp only [spacingMap, psumLinear, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n,
        (if j ≤ i then s j else 0) - (if j ≤ ⟨i.val - 1, by omega⟩ then s j else 0) =
        if j = i then s i else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hnot : ¬ (j ≤ ⟨j.val - 1, by omega⟩) := by
          simp only [Fin.le_iff_val_le_val]; omega
        simp [hnot]
      · have hiff : j ≤ i ↔ j ≤ ⟨i.val - 1, by omega⟩ := by
          simp only [Fin.le_iff_val_le_val]
          have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          omega
        by_cases hle : j ≤ i
        · simp [hle, hiff.mp hle, hji]
        · simp [hle, show ¬ (j ≤ ⟨i.val - 1, by omega⟩) from fun h => hle (hiff.mpr h), hji]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  · have hi0 : i.val = 0 := by omega
    simp only [hi, ↓reduceDIte, sub_zero]
    have hterm : ∀ j : Fin n, (if j ≤ i then s j else 0) = if j = i then s i else 0 := by
      intro j
      have hiff : j ≤ i ↔ j = i := by
        constructor
        · intro h; apply Fin.ext; have : j.val ≤ i.val := h; omega
        · rintro rfl; exact le_rfl
      by_cases h : j = i
      · subst h; simp
      · simp [h, show ¬ (j ≤ i) from fun hle => h (hiff.mp hle)]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp

lemma psumLinear_spacingMap {n : ℕ} (u : Fin n → ℝ) :
    psumLinear n (spacingMap n u) = u := by
  ext i
  simp only [psumLinear, LinearMap.coe_mk, AddHom.coe_mk]
  suffices h : ∀ k : ℕ, (hk : k < n) →
      (∑ j : Fin n, if j ≤ ⟨k, hk⟩ then spacingMap n u j else 0) = u ⟨k, hk⟩ from
    h i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    have hterm : ∀ j : Fin n,
        (if j ≤ ⟨0, hk⟩ then spacingMap n u j else 0) =
        if j = ⟨0, hk⟩ then u ⟨0, hk⟩ else 0 := by
      intro j
      by_cases hj : j = ⟨0, hk⟩
      · subst hj; simp [spacingMap]
      · have hnot : ¬ (j ≤ ⟨0, hk⟩) := by
          intro hle; apply hj; apply Fin.ext
          have : j.val ≤ 0 := Fin.le_def.mp hle
          dsimp only; omega
        simp [hj, hnot]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  | succ k ih =>
    intro hk
    have hk' : k < n := by omega
    have hsplit : (∑ j : Fin n, if j ≤ ⟨k + 1, hk⟩ then spacingMap n u j else 0) =
        (∑ j : Fin n, if j ≤ ⟨k, hk'⟩ then spacingMap n u j else 0) +
        spacingMap n u ⟨k + 1, hk⟩ := by
      have hsing : spacingMap n u ⟨k + 1, hk⟩ =
          ∑ j : Fin n, if j = ⟨k + 1, hk⟩ then spacingMap n u j else 0 := by simp
      rw [hsing, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjeq : j = ⟨k + 1, hk⟩
      · subst hjeq
        have hnot : ¬ ((⟨k + 1, hk⟩ : Fin n) ≤ ⟨k, hk'⟩) := by
          simp only [Fin.le_iff_val_le_val]; omega
        simp [hnot]
      · have hiff : j ≤ ⟨k + 1, hk⟩ ↔ j ≤ ⟨k, hk'⟩ := by
          simp only [Fin.le_iff_val_le_val]
          have hne : j.val ≠ k + 1 := fun h => hjeq (Fin.ext h)
          omega
        by_cases hle : j ≤ ⟨k, hk'⟩
        · simp [hjeq, hle, hiff.mpr hle]
        · simp [hjeq, hle, show ¬ (j ≤ ⟨k + 1, hk⟩) from fun h => hle (hiff.mp h)]
    rw [hsplit, ih hk']
    simp [spacingMap]

lemma psumLinear_injective (n : ℕ) : Function.Injective (psumLinear n) :=
  Function.LeftInverse.injective (g := spacingMap n) (fun s => spacingMap_psumLinear s)

/-- Principal chamber `{u ∈ (0, 1)^n | StrictMono u}`. -/
def principalChamber (n : ℕ) : Set (Fin n → ℝ) :=
  {u : Fin n → ℝ | (∀ i, u i ∈ Ioo (0 : ℝ) 1) ∧ StrictMono u}

/-- Chamber indexed by permutation `σ : Equiv.Perm (Fin n)`. -/
def chamber (n : ℕ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  (fun u => u ∘ σ) ⁻¹' principalChamber n

lemma principalChamber_measurableSet (n : ℕ) : MeasurableSet (principalChamber n) := by
  have heq : principalChamber n =
      (Set.univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1) ∩
      ⋂ (i : Fin n), ⋂ (j : Fin n), ⋂ (_ : i < j), {u : Fin n → ℝ | u i < u j} := by
    ext u
    simp only [principalChamber, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi,
      Set.mem_iInter, StrictMono]
  rw [heq]
  refine (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

lemma chamber_measurableSet (n : ℕ) (σ : Equiv.Perm (Fin n)) : MeasurableSet (chamber n σ) :=
  (principalChamber_measurableSet n).preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (σ i))

lemma psumLinear_image_openSimplex {n : ℕ} :
    psumLinear n '' openSimplex n = principalChamber n := by
  ext u
  constructor
  · rintro ⟨s, ⟨hs0, hssum⟩, rfl⟩
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · simp only [psumLinear, LinearMap.coe_mk, AddHom.coe_mk]
      have hle : s i ≤ ∑ j : Fin n, if j ≤ i then s j else 0 := by
        have hsingle : (if i ≤ i then s i else 0) ≤ ∑ j : Fin n, if j ≤ i then s j else 0 :=
          Finset.single_le_sum (f := fun j => if j ≤ i then s j else 0)
            (fun j _ => by split_ifs; exacts [(hs0 j).le, le_rfl]) (Finset.mem_univ i)
        simpa using hsingle
      exact lt_of_lt_of_le (hs0 i) hle
    · simp only [psumLinear, LinearMap.coe_mk, AddHom.coe_mk]
      have hle : (∑ j : Fin n, if j ≤ i then s j else 0) ≤ ∑ j : Fin n, s j :=
        Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, (hs0 j).le]
      exact lt_of_le_of_lt hle hssum
    · intro i j hij
      simp only [psumLinear, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.trans hij.le) h2
        · exact (hs0 k).le
        · exact le_rfl
      · have hnot : ¬ (j ≤ i) := not_le.mpr hij
        simp [hnot, hs0 j]
  · rintro ⟨hu, hmono⟩
    refine ⟨spacingMap n u, ⟨?_, ?_⟩, psumLinear_spacingMap u⟩
    · intro i
      simp only [spacingMap]
      by_cases hi : 0 < i.val
      · simp only [hi, ↓reduceDIte]
        have hlt : (⟨i.val - 1, by omega⟩ : Fin n) < i := by
          simp only [Fin.lt_def]; omega
        linarith [hmono hlt]
      · simp only [hi, ↓reduceDIte, sub_zero]
        exact (hu i).1
    · by_cases hn : n = 0
      · subst hn; simp
      · have hlast : ∑ j : Fin n, spacingMap n u j = u ⟨n - 1, by omega⟩ := by
          have h := congrFun (psumLinear_spacingMap u) ⟨n - 1, by omega⟩
          simp only [psumLinear, LinearMap.coe_mk, AddHom.coe_mk] at h
          have hall : ∀ j : Fin n, j ≤ ⟨n - 1, by omega⟩ := fun j => by
            simp only [Fin.le_iff_val_le_val]; omega
          simp only [hall, ↓reduceIte] at h
          exact h
        rw [hlast]
        exact (hu ⟨n - 1, by omega⟩).2

/-- Abel summation on the principal chamber:
for `s ∈ openSimplex n` and `u = psumLinear n s`,
`1 - inducedMean n x u = ∑ j, s j * (1 - x (Tuple.sort x j))`. -/
lemma one_sub_inducedMean_psumLinear {n : ℕ} (x : Fin n → ℝ) {s : Fin n → ℝ}
    (hs : s ∈ openSimplex n) :
    1 - OMA.S_arxiv_1905_06208.inducedMean n x (psumLinear n s) =
      ∑ j : Fin n, s j * (1 - x (Tuple.sort x j)) := by
  have hu_ch : psumLinear n s ∈ principalChamber n := by
    rw [← psumLinear_image_openSimplex]; exact ⟨s, hs, rfl⟩
  have hu_mono : Monotone (psumLinear n s) := hu_ch.2.monotone
  unfold OMA.S_arxiv_1905_06208.inducedMean
  rw [sub_sub_cancel, ordered_eq_ofFn_of_monotone hu_mono, ordered_eq_ofFn_sort n x]
  let z : Fin (n + 1) → ℝ := fun k =>
    if h : k.val < n then x (Tuple.sort x ⟨k.val, h⟩) else 1
  have hz_get : ∀ i : Fin n,
      (List.ofFn (x ∘ Tuple.sort x))[i.val]?.getD 0 = z i.castSucc := by
    intro i
    simp [z, i.isLt]
  have hz_get_succ : ∀ i : Fin n,
      (List.ofFn (x ∘ Tuple.sort x))[i.val + 1]?.getD 1 = z i.succ := by
    intro i
    by_cases h : i.val + 1 < n
    · simp [z, h]
    · have hge : (List.ofFn (x ∘ Tuple.sort x)).length ≤ i.val + 1 := by
        rw [List.length_ofFn]; omega
      rw [List.getElem?_eq_none hge]
      simp [z, h]
  have hv_get : ∀ i : Fin n,
      (List.ofFn (psumLinear n s))[i.val]?.getD 0 = ∑ j : Fin n, if j ≤ i then s j else 0 := by
    intro i; simp [psumLinear]
  simp_rw [hv_get, hz_get, hz_get_succ]
  calc ∑ i : Fin n, (∑ j : Fin n, if j ≤ i then s j else 0) * (z i.succ - z i.castSucc)
      = ∑ i : Fin n, ∑ j : Fin n, (if j ≤ i then s j else 0) * (z i.succ - z i.castSucc) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    _ = ∑ j : Fin n, ∑ i : Fin n, (if j ≤ i then s j else 0) * (z i.succ - z i.castSucc) :=
        Finset.sum_comm
    _ = ∑ j : Fin n, s j * (∑ i : Fin n, if j ≤ i then z i.succ - z i.castSucc else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    _ = ∑ j : Fin n, s j * (1 - x (Tuple.sort x j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have htail := sum_fin_tail_desc (fun k : Fin (n + 1) => -z k) j.val (Nat.lt_succ_iff.mp (Nat.lt_succ_of_lt j.isLt))
        have hz_last : z (Fin.last n) = 1 := by simp [z]
        have hz_j : z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = x (Tuple.sort x j) := by
          simp [z, j.isLt]
        have hsum_eq : (∑ i : Fin n, if j ≤ i then z i.succ - z i.castSucc else 0) =
            ∑ i : Fin n, if j.val ≤ i.val then (-z i.castSucc) - (-z i.succ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : j ≤ i ↔ j.val ≤ i.val := Fin.le_iff_val_le_val
          by_cases h : j ≤ i
          · simp only [h, hiff.mp h, ↓reduceIte]; ring
          · simp [h, show ¬ (j.val ≤ i.val) from fun h' => h (hiff.mpr h')]
        rw [hsum_eq]
        have hfin : (⟨j.val, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (Nat.lt_succ_of_lt j.isLt))⟩ : Fin (n + 1)) =
            ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := rfl
        rw [hfin] at htail
        linarith [htail, hz_last, hz_j]

lemma chamber_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Equiv.Perm (Fin n))) (chamber n) := by
  intro σ₁ _ σ₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro u hu₁ hu₂
  have h1 : OMA.S_arxiv_1905_06208.ordered n u = List.ofFn (u ∘ σ₁) := by
    rw [← ordered_comp_perm u σ₁, ordered_eq_ofFn_of_monotone hu₁.2.monotone]
  have h2 : OMA.S_arxiv_1905_06208.ordered n u = List.ofFn (u ∘ σ₂) := by
    rw [← ordered_comp_perm u σ₂, ordered_eq_ofFn_of_monotone hu₂.2.monotone]
  have hlist : List.ofFn (u ∘ σ₁) = List.ofFn (u ∘ σ₂) := h1.symm.trans h2
  have hu_inj : Function.Injective u := by
    have hcomp : Function.Injective (u ∘ σ₁) := hu₁.2.injective
    intro a b hab
    have h := hcomp (show (u ∘ σ₁) (σ₁.symm a) = (u ∘ σ₁) (σ₁.symm b) by simp [hab])
    exact σ₁.symm.injective h
  apply hne
  refine Equiv.ext fun i => ?_
  have hget := congrArg (fun l : List ℝ => l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Function.comp_apply, Option.some.injEq] at hget
  exact hu_inj hget

lemma volume_unitCube_diff_chambers_eq_zero (n : ℕ) :
    (volume : Measure (Fin n → ℝ))
      ((Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) \ ⋃ σ : Equiv.Perm (Fin n), chamber n σ) = 0 := by
  have hsub : (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) \ ⋃ σ : Equiv.Perm (Fin n), chamber n σ ⊆
      (⋃ i : Fin n, {u : Fin n → ℝ | u i = 0}) ∪
      (⋃ i : Fin n, {u : Fin n → ℝ | u i = 1}) ∪
      (⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {u : Fin n → ℝ | u i = u j}) := by
    intro u ⟨hu_cube, hu_not⟩
    by_contra hnotin
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnotin
    rcases hnotin with ⟨⟨h0, h1⟩, hneq⟩
    have hu_ioo : ∀ i : Fin n, u i ∈ Ioo (0 : ℝ) 1 := by
      intro i
      have hcc := hu_cube i (Set.mem_univ i)
      exact ⟨lt_of_le_of_ne hcc.1 (Ne.symm (h0 i)), lt_of_le_of_ne hcc.2 (h1 i)⟩
    have hu_inj : Function.Injective u := by
      intro i j hij
      by_contra hne
      exact hneq i j hne hij
    let σ : Equiv.Perm (Fin n) := Tuple.sort u
    have hmono : StrictMono (u ∘ σ) :=
      (Tuple.monotone_sort u).strictMono_of_injective (hu_inj.comp σ.injective)
    exact hu_not (Set.mem_iUnion.mpr ⟨σ, fun i => hu_ioo (σ i), hmono⟩)
  refine measure_mono_null hsub ?_
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · refine measure_iUnion_null fun i => ?_
    have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
      intro h; have := congrFun h i; simp at this
    have heq : {u : Fin n → ℝ | u i = 0} =
        {u : Fin n → ℝ | ∑ k : Fin n, u k * ((Pi.single i (1 : ℝ) : Fin n → ℝ) k) = 0} := by
      ext u; simp [Pi.single_apply]
    rw [heq]; exact volume_hyperplane_eq_zero hne 0
  · refine measure_iUnion_null fun i => ?_
    have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
      intro h; have := congrFun h i; simp at this
    have heq : {u : Fin n → ℝ | u i = 1} =
        {u : Fin n → ℝ | ∑ k : Fin n, u k * ((Pi.single i (1 : ℝ) : Fin n → ℝ) k) = 1} := by
      ext u; simp [Pi.single_apply]
    rw [heq]; exact volume_hyperplane_eq_zero hne 1
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    let v : Fin n → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
    have hne : v ≠ 0 := by
      intro h; have := congrFun h i
      simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
    have heq : {u : Fin n → ℝ | u i = u j} =
        {u : Fin n → ℝ | ∑ k : Fin n, u k * v k = 0} := by
      ext u
      simp only [Set.mem_ofPred_eq, v, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, sub_eq_zero]
    rw [heq]; exact volume_hyperplane_eq_zero hne 0

/-- **Exact Uniform-Law Evaluation of `inducedMean`:**
For any `x : Fin n → ℝ` and any `μ < 1`, setting `w i = (1 - x i) / (1 - μ)`,
`(Measure.pi uniformLaw) {u | inducedMean n x u ≤ μ} = ENNReal.ofReal (1 - Kvec w)`. -/
lemma uniformLaw_inducedMean_le_eq {n : ℕ} (x : Fin n → ℝ) {μ : ℝ} (hμ : μ < 1) :
    (Measure.pi fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)
      {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ μ} =
    ENNReal.ofReal (1 - Kvec (fun i => (1 - x i) / (1 - μ))) := by
  set w : Fin n → ℝ := fun i => (1 - x i) / (1 - μ)
  set Q : Set (Fin n → ℝ) := {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ μ}
  set cube : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1
  have hpi_eq : (Measure.pi fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw) =
      (volume : Measure (Fin n → ℝ)).restrict cube := by
    unfold OMA.S_arxiv_1905_06208.uniformLaw
    exact (Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ))
      (fun _ : Fin n => Set.Icc (0 : ℝ) 1)).symm
  rw [hpi_eq, Measure.restrict_apply']
  swap
  · exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  -- Split Q ∩ cube along the n! pairwise-disjoint chambers up to null set!
  have himg : Q ∩ principalChamber n =
      psumLinear n '' (openSimplex n ∩ {s : Fin n → ℝ | 1 ≤ ∑ j : Fin n, s j * w (Tuple.sort x j)}) := by
    ext u
    constructor
    · rintro ⟨huQ, huC⟩
      rw [← psumLinear_image_openSimplex] at huC
      rcases huC with ⟨s, hs, rfl⟩
      refine ⟨s, ⟨hs, ?_⟩, rfl⟩
      have h1 := one_sub_inducedMean_psumLinear x hs
      have hpos : 0 < 1 - μ := by linarith
      have hle : 1 - μ ≤ ∑ j : Fin n, s j * (1 - x (Tuple.sort x j)) := by
        have : OMA.S_arxiv_1905_06208.inducedMean n x (psumLinear n s) ≤ μ := huQ
        linarith
      have hdiv : ∑ j : Fin n, s j * w (Tuple.sort x j) =
          (∑ j : Fin n, s j * (1 - x (Tuple.sort x j))) / (1 - μ) := by
        simp only [w, mul_div_assoc, Finset.sum_div]
      change 1 ≤ ∑ j : Fin n, s j * w (Tuple.sort x j)
      rw [hdiv, one_le_div hpos]
      exact hle
    · rintro ⟨s, ⟨hs, hge⟩, rfl⟩
      have huC : psumLinear n s ∈ principalChamber n := by
        rw [← psumLinear_image_openSimplex]; exact ⟨s, hs, rfl⟩
      refine ⟨?_, huC⟩
      have h1 := one_sub_inducedMean_psumLinear x hs
      have hpos : 0 < 1 - μ := by linarith
      have hdiv : ∑ j : Fin n, s j * w (Tuple.sort x j) =
          (∑ j : Fin n, s j * (1 - x (Tuple.sort x j))) / (1 - μ) := by
        simp only [w, mul_div_assoc, Finset.sum_div]
      have hge' : 1 ≤ ∑ j : Fin n, s j * w (Tuple.sort x j) := hge
      rw [hdiv, one_le_div hpos] at hge'
      change OMA.S_arxiv_1905_06208.inducedMean n x (psumLinear n s) ≤ μ
      linarith
  have hQ_meas : MeasurableSet (Q ∩ principalChamber n) := by
    have hpre : Q ∩ principalChamber n =
        (spacingMap n) ⁻¹' (openSimplex n ∩ {s : Fin n → ℝ | 1 ≤ ∑ j : Fin n, s j * w (Tuple.sort x j)}) := by
      rw [himg]
      ext u
      constructor
      · rintro ⟨s, hs, rfl⟩; simpa [spacingMap_psumLinear] using hs
      · intro hu; exact ⟨spacingMap n u, hu, psumLinear_spacingMap u⟩
    rw [hpre]
    have hsp_meas : Measurable (spacingMap n) := by
      refine measurable_pi_lambda _ fun i => ?_
      unfold spacingMap
      by_cases hi : 0 < i.val
      · simp only [hi, ↓reduceDIte]
        exact (measurable_pi_apply i).sub (measurable_pi_apply (⟨i.val - 1, by omega⟩ : Fin n))
      · simp only [hi, ↓reduceDIte, sub_zero]
        exact measurable_pi_apply i
    exact ((openSimplex_measurableSet n).inter
      (measurableSet_le measurable_const
        (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const))).preimage hsp_meas
  have hQ_chamber : ∀ σ : Equiv.Perm (Fin n),
      Q ∩ chamber n σ = (fun u => u ∘ σ) ⁻¹' (Q ∩ principalChamber n) := by
    intro σ; ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Q, Set.mem_ofPred_eq, chamber,
      inducedMean_comp_perm]
  have hch_sub : ∀ σ : Equiv.Perm (Fin n), chamber n σ ⊆ cube := by
    intro σ u hu i _
    have hioo := hu.1 (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hioo
    exact Ioo_subset_Icc_self hioo
  have hvol_ch : ∀ σ : Equiv.Perm (Fin n),
      volume (Q ∩ chamber n σ) = volume (Q ∩ principalChamber n) := by
    intro σ
    rw [hQ_chamber σ]
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    have hpre_eq : (fun u : Fin n → ℝ => u ∘ σ) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm) := by
      ext u i
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hpre_eq]
    exact hmp.measure_preimage hQ_meas.nullMeasurableSet
  have hU_sub : (⋃ σ : Equiv.Perm (Fin n), Q ∩ chamber n σ) ⊆ Q ∩ cube := by
    intro u hu
    rcases Set.mem_iUnion.mp hu with ⟨σ, huQ, huC⟩
    exact ⟨huQ, hch_sub σ huC⟩
  have hdiff_null : volume ((Q ∩ cube) \ ⋃ σ : Equiv.Perm (Fin n), Q ∩ chamber n σ) = 0 := by
    refine measure_mono_null ?_ (volume_unitCube_diff_chambers_eq_zero n)
    intro u ⟨⟨huQ, huCube⟩, huNot⟩
    refine ⟨huCube, fun huU => huNot ?_⟩
    rcases Set.mem_iUnion.mp huU with ⟨σ, huC⟩
    exact Set.mem_iUnion.mpr ⟨σ, huQ, huC⟩
  have hmeas_eq : volume (Q ∩ cube) = volume (⋃ σ : Equiv.Perm (Fin n), Q ∩ chamber n σ) := by
    have h1 := measure_mono hU_sub (μ := volume)
    have h2 : volume (Q ∩ cube) ≤ volume (⋃ σ : Equiv.Perm (Fin n), Q ∩ chamber n σ) +
        volume ((Q ∩ cube) \ ⋃ σ : Equiv.Perm (Fin n), Q ∩ chamber n σ) := by
      calc volume (Q ∩ cube)
          ≤ volume ((⋃ σ : Equiv.Perm (Fin n), Q ∩ chamber n σ) ∪
              ((Q ∩ cube) \ ⋃ σ : Equiv.Perm (Fin n), Q ∩ chamber n σ)) :=
            measure_mono (fun u hu => by by_cases h : u ∈ ⋃ σ, Q ∩ chamber n σ; exacts [Or.inl h, Or.inr ⟨hu, h⟩])
        _ ≤ _ := measure_union_le _ _
    rw [hdiff_null, add_zero] at h2
    exact le_antisymm h2 h1
  rw [hmeas_eq, measure_iUnion]
  · simp_rw [hvol_ch, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    rw [himg, psumLinear_volume_image]
    -- Unsort `Tuple.sort x` via volume_measurePreserving_piCongrLeft!
    let τ : Equiv.Perm (Fin n) := Tuple.sort x
    have hunsort : volume (openSimplex n ∩ {s : Fin n → ℝ | 1 ≤ ∑ j : Fin n, s j * w (τ j)}) =
        volume (openSimplex n ∩ {s : Fin n → ℝ | 1 ≤ ∑ j : Fin n, s j * w j}) := by
      have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) τ
      have hset : openSimplex n ∩ {s : Fin n → ℝ | 1 ≤ ∑ j : Fin n, s j * w (τ j)} =
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ) ⁻¹'
            (openSimplex n ∩ {s : Fin n → ℝ | 1 ≤ ∑ j : Fin n, s j * w j}) := by
        ext s
        have happ : ∀ i : Fin n, MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ s i = s (τ.symm i) := by
          intro i
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
        simp only [Set.mem_inter_iff, Set.mem_preimage, openSimplex, Set.mem_ofPred_eq, happ]
        have hpos_iff : (∀ i : Fin n, 0 < s i) ↔ (∀ i : Fin n, 0 < s (τ.symm i)) :=
          ⟨fun h i => h (τ.symm i), fun h i => by simpa using h (τ i)⟩
        have hsum_eq : (∑ i : Fin n, s (τ.symm i)) = ∑ j : Fin n, s j :=
          Equiv.sum_comp τ.symm s
        have hw_eq : (∑ i : Fin n, s (τ.symm i) * w i) = ∑ j : Fin n, s j * w (τ j) := by
          rw [← Equiv.sum_comp τ (fun i => s (τ.symm i) * w i)]
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [hpos_iff, hsum_eq, hw_eq]
      rw [hset]
      exact hmp.measure_preimage (((openSimplex_measurableSet n).inter
        (measurableSet_le measurable_const
          (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const))).nullMeasurableSet)
    rw [hunsort]
    -- Now use openSimplex n = {≤ 1} ∪ {≥ 1} with null hyperplane intersection {= 1}!
    set S_le : Set (Fin n → ℝ) := openSimplex n ∩ {s : Fin n → ℝ | ∑ j : Fin n, s j * w j ≤ 1}
    set S_ge : Set (Fin n → ℝ) := openSimplex n ∩ {s : Fin n → ℝ | 1 ≤ ∑ j : Fin n, s j * w j}
    have hS_le_m : MeasurableSet S_le :=
      (openSimplex_measurableSet n).inter
        (measurableSet_le (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const)
          measurable_const)
    have hS_ge_m : MeasurableSet S_ge :=
      (openSimplex_measurableSet n).inter
        (measurableSet_le measurable_const
          (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const))
    have hunion : S_le ∪ S_ge = openSimplex n := by
      ext s; simp only [S_le, S_ge, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_total (∑ j : Fin n, s j * w j) 1 with h1 | h2
        exacts [Or.inl ⟨h, h1⟩, Or.inr ⟨h, h2⟩]
    have hinter_null : volume (S_le ∩ S_ge) = 0 := by
      have hsub : S_le ∩ S_ge ⊆ {s : Fin n → ℝ | ∑ j : Fin n, s j * w j = 1} := fun s ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ =>
        le_antisymm h1 h2
      by_cases hw0 : w = 0
      · have hemp : {s : Fin n → ℝ | ∑ j : Fin n, s j * w j = 1} = ∅ := by
          ext s; simp [hw0]
        rw [hemp] at hsub
        exact measure_mono_null hsub (by simp)
      · exact measure_mono_null hsub (volume_hyperplane_eq_zero hw0 1)
    have hadd : volume S_le + volume S_ge = volume (openSimplex n) := by
      have h := measure_union_add_inter (μ := volume) S_le hS_ge_m
      rw [hunion, hinter_null, add_zero] at h
      exact h.symm
    have hmul_add : (n.factorial : ℝ≥0∞) * volume S_le + (n.factorial : ℝ≥0∞) * volume S_ge = 1 := by
      rw [← mul_add, hadd, factorial_mul_volume_openSimplex n]
    rw [← ofReal_Kvec_eq_factorial_mul_simplex w] at hmul_add
    have hfin_K : ENNReal.ofReal (Kvec w) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsub_eq : (n.factorial : ℝ≥0∞) * volume S_ge = 1 - ENNReal.ofReal (Kvec w) := by
      calc (n.factorial : ℝ≥0∞) * volume S_ge
          = ENNReal.ofReal (Kvec w) + (n.factorial : ℝ≥0∞) * volume S_ge - ENNReal.ofReal (Kvec w) :=
            (ENNReal.add_sub_cancel_left hfin_K).symm
        _ = 1 - ENNReal.ofReal (Kvec w) := by rw [hmul_add]
    rw [hsub_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Kvec_nonneg w)]
  · intro σ₁ σ₂ hne
    exact ((chamber_pairwiseDisjoint n (Set.mem_univ σ₁) (Set.mem_univ σ₂) hne).mono
      Set.inter_subset_right Set.inter_subset_right)
  · intro σ
    rw [hQ_chamber σ]
    exact hQ_meas.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (σ i))

/-! ## Section 5: Explicit Two-Point Mixture Decomposition (`general_gaffke`) -/

/-- Mean-1 two-point measure supported on `{a, b}` (`0 ≤ a < 1 < b`). -/
noncomputable def twoPt (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b - 1) / (b - a)) • Measure.dirac a +
  ENNReal.ofReal ((1 - a) / (b - a)) • Measure.dirac b

lemma twoPt_isProbabilityMeasure {a b : ℝ} (ha1 : a < 1) (hb1 : 1 < b) :
    IsProbabilityMeasure (twoPt a b) := by
  refine ⟨?_⟩
  have hba : 0 < b - a := by linarith
  have h1 : 0 ≤ (b - 1) / (b - a) := div_nonneg (by linarith) hba.le
  have h2 : 0 ≤ (1 - a) / (b - a) := div_nonneg (by linarith) hba.le
  have hsum : (b - 1) / (b - a) + (1 - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
  simp only [twoPt, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one, ← ENNReal.ofReal_add h1 h2, hsum, ENNReal.ofReal_one]

lemma lintegral_twoPt {a b : ℝ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(twoPt a b) =
      ENNReal.ofReal ((b - 1) / (b - a)) * F a + ENNReal.ofReal ((1 - a) / (b - a)) * F b := by
  simp only [twoPt, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hF,
    smul_eq_mul]

lemma lintegral_pi_twoPt : ∀ (m : ℕ) (a b : Fin m → ℝ),
    (∀ i, a i < 1) → (∀ i, 1 < b i) →
    ∀ (F : (Fin m → ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ w, F w ∂(Measure.pi fun i => twoPt (a i) (b i)) =
        ∑ s : Fin m → Bool, ENNReal.ofReal (twoPointProb a b s) *
          F (fun i => if s i then b i else a i)
  | 0, a, b, _, _, F, _ => by
    have : ∀ i : Fin 0, IsProbabilityMeasure (twoPt (a i) (b i)) := fun i => Fin.elim0 i
    have hconst : ∀ w : Fin 0 → ℝ, F w = F default := fun w => congrArg F (Subsingleton.elim w default)
    have hprob1 : ∀ s : Fin 0 → Bool, twoPointProb a b s = 1 := fun s => by
      unfold twoPointProb; simp
    have hpi : (Measure.pi fun i : Fin 0 => twoPt (a i) (b i)) Set.univ = 1 := measure_univ
    simp_rw [hconst, lintegral_const, hpi, mul_one]
    simp only [Finset.univ_unique, Finset.sum_singleton, hprob1, ENNReal.ofReal_one, one_mul]
  | m + 1, a, b, ha1, hb1, F, hF => by
    have : ∀ i : Fin (m + 1), IsProbabilityMeasure (twoPt (a i) (b i)) :=
      fun i => twoPt_isProbabilityMeasure (ha1 i) (hb1 i)
    set a' : Fin m → ℝ := fun j => a j.succ
    set b' : Fin m → ℝ := fun j => b j.succ
    have hmp := measurePreserving_piFinSuccAbove (fun i : Fin (m + 1) => twoPt (a i) (b i)) 0
    rw [← hmp.symm.lintegral_comp hF,
      lintegral_prod (f := fun p : ℝ × (Fin m → ℝ) =>
          F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p))
        (hF.comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable).aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ w' : Fin m → ℝ, F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm (x, w'))
          ∂(Measure.pi fun j : Fin m => twoPt (a' j) (b' j)) =
        ∑ s' : Fin m → Bool, ENNReal.ofReal (twoPointProb a' b' s') *
          F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
            (x, fun j => if s' j then b' j else a' j)) := by
      intro x
      exact lintegral_pi_twoPt m a' b' (fun j => ha1 j.succ) (fun j => hb1 j.succ) _
        (hF.comp ((MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable.comp
          (measurable_const.prodMk measurable_id)))
    have hsucc : (fun j : Fin m => twoPt (a ((0 : Fin (m + 1)).succAbove j)) (b ((0 : Fin (m + 1)).succAbove j))) =
        fun j => twoPt (a' j) (b' j) :=
      funext fun j => by simp [a', b']
    rw [hsucc]
    simp_rw [hinner]
    have hmeas_outer : Measurable (fun x : ℝ => ∑ s' : Fin m → Bool, ENNReal.ofReal (twoPointProb a' b' s') *
        F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
          (x, fun j => if s' j then b' j else a' j))) :=
      Finset.measurable_sum _ fun s' _ => measurable_const.mul
        (hF.comp ((MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable.comp
          (measurable_id.prodMk measurable_const)))
    rw [lintegral_twoPt hmeas_outer, Finset.mul_sum, Finset.mul_sum]
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun s => (s 0, fun j => s j.succ)
        left_inv := fun ⟨c, s'⟩ => by
          apply Prod.ext
          · rfl
          · ext j; rfl
        right_inv := fun s => by ext i; refine Fin.cases (by simp) (fun j => by simp) i }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    conv_rhs => rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun s' _ => ?_
      have hprob : ENNReal.ofReal ((b 0 - 1) / (b 0 - a 0)) * ENNReal.ofReal (twoPointProb a' b' s') =
          ENNReal.ofReal (twoPointProb a b (e (false, s'))) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (by linarith [hb1 0]) (by linarith [ha1 0, hb1 0]))]
        congr 1
        unfold twoPointProb
        rw [Fin.prod_univ_succ]
        simp [e, a', b']
      have hvec : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
            (a 0, fun j => if s' j then b' j else a' j) =
          fun i => if e (false, s') i then b i else a i := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, e]
        · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, e, a', b']
      rw [← mul_assoc, hprob, hvec]
    · refine Finset.sum_congr rfl fun s' _ => ?_
      have hprob : ENNReal.ofReal ((1 - a 0) / (b 0 - a 0)) * ENNReal.ofReal (twoPointProb a' b' s') =
          ENNReal.ofReal (twoPointProb a b (e (true, s'))) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (by linarith [ha1 0]) (by linarith [ha1 0, hb1 0]))]
        congr 1
        unfold twoPointProb
        rw [Fin.prod_univ_succ]
        simp [e, a', b']
      have hvec : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
            (b 0, fun j => if s' j then b' j else a' j) =
          fun i => if e (true, s') i then b i else a i := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, e]
        · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, e, a', b']
      rw [← mul_assoc, hprob, hvec]

lemma pi_twoPt_gaffke {m : ℕ} (a b : Fin m → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i < 1) (hb1 : ∀ i, 1 < b i)
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun i => twoPt (a i) (b i)) {w : Fin m → ℝ | Kvec w ≤ α} ≤ ENNReal.ofReal α := by
  have hmeas_S : MeasurableSet {w : Fin m → ℝ | Kvec w ≤ α} :=
    measurableSet_le (Kvec_measurable m) measurable_const
  have hm1 : Measurable (Set.indicator {w : Fin m → ℝ | Kvec w ≤ α} (1 : (Fin m → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator hmeas_S
  rw [← lintegral_indicator_one hmeas_S,
    lintegral_pi_twoPt m a b ha1 hb1 _ hm1]
  have hterm : ∀ s : Fin m → Bool,
      ENNReal.ofReal (twoPointProb a b s) *
        Set.indicator {w : Fin m → ℝ | Kvec w ≤ α} 1 (fun i => if s i then b i else a i) =
      ENNReal.ofReal (twoPointProb a b s * if Kstate a b s ≤ α then (1 : ℝ) else 0) := by
    intro s
    have hK_eq : Kvec (fun i => if s i then b i else a i) = Kstate a b s := by
      unfold Kvec Kstate stateCoeffs
      have hfilt : (List.ofFn fun i : Fin m => (if s i then b i else a i) - 1).filter (· ≠ 0) =
          List.ofFn fun i : Fin m => if s i then b i - 1 else a i - 1 := by
        have h1 : (List.ofFn fun i : Fin m => (if s i then b i else a i) - 1) =
            List.ofFn fun i : Fin m => if s i then b i - 1 else a i - 1 := by
          congr 1; ext i; split_ifs <;> rfl
        rw [h1, List.filter_eq_self]
        intro c hc
        rw [List.mem_ofFn] at hc
        rcases hc with ⟨i, rfl⟩
        simp only [ne_eq, decide_eq_true_eq]
        cases s i
        · simp; linarith [ha1 i]
        · simp; linarith [hb1 i]
      rw [hfilt]
    have hp_nn : 0 ≤ twoPointProb a b s := by
      unfold twoPointProb
      refine Finset.prod_nonneg fun i _ => ?_
      split_ifs
      · exact div_nonneg (by linarith [ha1 i]) (by linarith [ha1 i, hb1 i])
      · exact div_nonneg (by linarith [hb1 i]) (by linarith [ha1 i, hb1 i])
    by_cases hle : Kstate a b s ≤ α
    · have hmem : (fun i => if s i then b i else a i) ∈ {w : Fin m → ℝ | Kvec w ≤ α} := by
        change Kvec (fun i => if s i then b i else a i) ≤ α
        rw [hK_eq]; exact hle
      simp [Set.indicator_of_mem hmem, hle]
    · have hnot : (fun i => if s i then b i else a i) ∉ {w : Fin m → ℝ | Kvec w ≤ α} := by
        intro hmem; apply hle; rw [← hK_eq]; exact hmem
      simp [Set.indicator_of_notMem hnot, hle]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => by
    have hp_nn : 0 ≤ twoPointProb a b s := by
      unfold twoPointProb
      refine Finset.prod_nonneg fun i _ => ?_
      split_ifs
      · exact div_nonneg (by linarith [ha1 i]) (by linarith [ha1 i, hb1 i])
      · exact div_nonneg (by linarith [hb1 i]) (by linarith [ha1 i, hb1 i])
    split_ifs <;> positivity)]
  exact ENNReal.ofReal_le_ofReal (twoPoint_gaffke a b ha0 ha1 hb1 hα)

/-- Either `Measure.dirac 1` or a mean-1 two-point measure `twoPt a b` with `0 ≤ a < 1 < b`. -/
def IsAtomOrTwoPt (μ : Measure ℝ) : Prop :=
  μ = Measure.dirac 1 ∨ ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 1 < b ∧ μ = twoPt a b

lemma IsAtomOrTwoPt.isProbabilityMeasure {μ : Measure ℝ} (h : IsAtomOrTwoPt μ) :
    IsProbabilityMeasure μ := by
  rcases h with rfl | ⟨a, b, _, ha1, hb1, rfl⟩
  · infer_instance
  · exact twoPt_isProbabilityMeasure ha1 hb1

lemma atomOrTwoPt_gaffke : ∀ (n : ℕ) (μ : Fin n → Measure ℝ),
    (∀ i, IsAtomOrTwoPt (μ i)) → ∀ {α : ℝ}, 0 ≤ α →
      (Measure.pi μ) {w : Fin n → ℝ | Kvec w ≤ α} ≤ ENNReal.ofReal α
  | 0, μ, hμ, α, hα => by
    have : ∀ i : Fin 0, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProbabilityMeasure
    by_cases h1 : 1 ≤ α
    · calc (Measure.pi μ) {w : Fin 0 → ℝ | Kvec w ≤ α}
          ≤ (Measure.pi μ) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal h1
    · have hlt : α < 1 := lt_of_not_ge h1
      have hemp : {w : Fin 0 → ℝ | Kvec w ≤ α} = ∅ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hK : Kvec w = 1 := by simp [Kvec, Klist]
        linarith
      rw [hemp, measure_empty]
      exact bot_le
  | n + 1, μ, hμ, α, hα => by
    have : ∀ i : Fin (n + 1), IsProbabilityMeasure (μ i) := fun i => (hμ i).isProbabilityMeasure
    by_cases hex : ∃ i₀ : Fin (n + 1), μ i₀ = Measure.dirac 1
    · rcases hex with ⟨i₀, hi₀⟩
      have hmeas_S : MeasurableSet {w : Fin (n + 1) → ℝ | Kvec w ≤ α} :=
        measurableSet_le (Kvec_measurable (n + 1)) measurable_const
      have hm1 : Measurable (Set.indicator {w : Fin (n + 1) → ℝ | Kvec w ≤ α}
          (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞)) :=
        measurable_const.indicator hmeas_S
      have hmp := measurePreserving_piFinSuccAbove μ i₀
      rw [← lintegral_indicator_one hmeas_S,
        ← hmp.symm.lintegral_comp hm1,
        lintegral_prod (f := fun p : ℝ × (Fin n → ℝ) =>
            Set.indicator {w | Kvec w ≤ α} 1
              ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm p))
          (hm1.comp (MeasurableEquiv.piFinSuccAbove _ i₀).symm.measurable).aemeasurable,
        hi₀]
      have hmeas_g : Measurable (fun x : ℝ =>
          ∫⁻ w' : Fin n → ℝ, Set.indicator {w | Kvec w ≤ α} 1
            ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm (x, w'))
            ∂(Measure.pi fun j => μ (i₀.succAbove j))) :=
        Measurable.lintegral_prod_right' (hm1.comp
          (MeasurableEquiv.piFinSuccAbove _ i₀).symm.measurable)
      rw [lintegral_dirac' _ hmeas_g]
      have hcongr : (fun w' : Fin n → ℝ =>
          Set.indicator {w : Fin (n + 1) → ℝ | Kvec w ≤ α} (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞)
            ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm (1, w'))) =
          Set.indicator {w' : Fin n → ℝ | Kvec w' ≤ α} (1 : (Fin n → ℝ) → ℝ≥0∞) := by
        ext w'
        have hK : Kvec ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm (1, w')) = Kvec w' := by
          change Kvec (Fin.insertNth (α := fun _ => ℝ) i₀ 1 w') = Kvec w'
          exact Kvec_insertNth_one i₀ w'
        by_cases h : Kvec w' ≤ α
        · have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm (1, w') ∈ {w | Kvec w ≤ α} := by
            change Kvec _ ≤ α; rw [hK]; exact h
          have h2 : w' ∈ {w' : Fin n → ℝ | Kvec w' ≤ α} := h
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; rfl
        · have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm (1, w') ∉ {w | Kvec w ≤ α} := by
            intro hm; apply h; rw [← hK]; exact hm
          have h2 : w' ∉ {w' : Fin n → ℝ | Kvec w' ≤ α} := h
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hcongr, lintegral_indicator_one (measurableSet_le (Kvec_measurable n) measurable_const)]
      exact atomOrTwoPt_gaffke n (fun j => μ (i₀.succAbove j)) (fun j => hμ (i₀.succAbove j)) hα
    · push Not at hex
      have hall : ∀ i : Fin (n + 1), ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ p.1 < 1 ∧ 1 < p.2 ∧ μ i = twoPt p.1 p.2 := by
        intro i
        rcases hμ i with hdir | ⟨a, b, ha0, ha1, hb1, heq⟩
        · exact absurd hdir (hex i)
        · exact ⟨(a, b), ha0, ha1, hb1, heq⟩
      let a : Fin (n + 1) → ℝ := fun i => (Classical.choose (hall i)).1
      let b : Fin (n + 1) → ℝ := fun i => (Classical.choose (hall i)).2
      have ha0 : ∀ i, 0 ≤ a i := fun i => (Classical.choose_spec (hall i)).1
      have ha1 : ∀ i, a i < 1 := fun i => (Classical.choose_spec (hall i)).2.1
      have hb1 : ∀ i, 1 < b i := fun i => (Classical.choose_spec (hall i)).2.2.1
      have hμ_eq : μ = fun i => twoPt (a i) (b i) :=
        funext fun i => (Classical.choose_spec (hall i)).2.2.2
      rw [hμ_eq]
      exact pi_twoPt_gaffke a b ha0 ha1 hb1 hα

/-- 1D two-point mixture `lintegral` identity for any bounded mean-1 probability measure `ρ`. -/
lemma lintegral_twoPt_mixture {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {B : ℝ} (_hB : 0 ≤ B)
    (hsupp : ∀ᵐ z ∂ρ, z ∈ Set.Icc (0 : ℝ) B)
    (hmean : ∫ z, z ∂ρ = 1)
    (hM_pos : 0 < ∫ z in Ico (0 : ℝ) 1, (1 - z) ∂ρ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂ρ =
      ρ {1} * F 1 +
      ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
        ENNReal.ofReal ((b - a) / (∫ z in Ico (0 : ℝ) 1, (1 - z) ∂ρ)) *
          (∫⁻ z, F z ∂(twoPt a b)) ∂ρ ∂ρ := by
  set M : ℝ := ∫ z in Ico (0 : ℝ) 1, (1 - z) ∂ρ
  have hint_id : Integrable (fun z : ℝ => z) ρ := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B (hsupp.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg hz.1]; exact hz.2
  have hint_1mz : Integrable (fun z : ℝ => 1 - z) ρ := (integrable_const (1 : ℝ)).sub hint_id
  have hzero_int : ∫ z, (1 - z) ∂ρ = 0 := by
    rw [integral_sub (integrable_const 1) hint_id, integral_const, hmean]
    simp [Measure.real]
  -- Partition Ici 0 = Ico 0 1 ∪ {1} ∪ Ioi 1 (pairwise disjoint)!
  have hIci_ae : ∀ᵐ z ∂ρ, z ∈ Ici (0 : ℝ) := hsupp.mono fun z hz => hz.1
  have hρ_compl : ρ (Ici (0 : ℝ))ᶜ = 0 := by rwa [ae_iff] at hIci_ae
  have hunion1 : Ico (0 : ℝ) 1 ∪ {1} = Icc (0 : ℝ) 1 := by
    ext z; simp only [Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1, h2.le⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with hlt | rfl
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr rfl
  have hunion2 : Icc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ici (0 : ℝ) := by
    ext z; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · rintro (⟨h1, _⟩ | h2); exacts [h1, by linarith]
    · intro h1; rcases le_or_gt z 1 with hle | hgt
      exacts [Or.inl ⟨h1, hle⟩, Or.inr hgt]
  have hdisj1 : Disjoint (Ico (0 : ℝ) 1) {(1 : ℝ)} := by
    rw [Set.disjoint_singleton_right]; simp
  have hdisj2 : Disjoint (Icc (0 : ℝ) 1) (Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]; intro z hz1 hz2; linarith [hz1.2, Set.mem_Ioi.mp hz2]
  have hM_right : ∫ z in Ioi (1 : ℝ), (z - 1) ∂ρ = M := by
    have hsplit : ∫ z in Ici (0 : ℝ), (1 - z) ∂ρ =
        (∫ z in Ico (0 : ℝ) 1, (1 - z) ∂ρ) + (∫ z in {(1 : ℝ)}, (1 - z) ∂ρ) +
        (∫ z in Ioi (1 : ℝ), (1 - z) ∂ρ) := by
      rw [← hunion2, setIntegral_union hdisj2 measurableSet_Ioi hint_1mz.integrableOn hint_1mz.integrableOn,
        ← hunion1, setIntegral_union hdisj1 (measurableSet_singleton 1) hint_1mz.integrableOn hint_1mz.integrableOn]
    have hIci_eq : ∫ z in Ici (0 : ℝ), (1 - z) ∂ρ = ∫ z, (1 - z) ∂ρ := by
      rw [← integral_indicator measurableSet_Ici]
      refine integral_congr_ae (hIci_ae.mono fun z hz => by simp [Set.indicator_of_mem hz])
    have h1_zero : ∫ z in {(1 : ℝ)}, (1 - z) ∂ρ = 0 := by
      rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac]; simp
    have hneg : ∫ z in Ioi (1 : ℝ), (1 - z) ∂ρ = -(∫ z in Ioi (1 : ℝ), (z - 1) ∂ρ) := by
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioi fun z _ => by ring
    linarith [hsplit, hIci_eq, hzero_int, h1_zero, hneg]
  have hlin_L : ∫⁻ a in Ico (0 : ℝ) 1, ENNReal.ofReal ((1 - a) / M) ∂ρ = 1 := by
    have hint : IntegrableOn (fun a : ℝ => (1 - a) / M) (Ico (0 : ℝ) 1) ρ :=
      hint_1mz.integrableOn.div_const M
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ico).mpr (ae_of_all _ fun a ha =>
        div_nonneg (by linarith [ha.2]) hM_pos.le)),
      integral_div, div_self hM_pos.ne', ENNReal.ofReal_one]
  have hlin_R : ∫⁻ b in Ioi (1 : ℝ), ENNReal.ofReal ((b - 1) / M) ∂ρ = 1 := by
    have hint : IntegrableOn (fun b : ℝ => (b - 1) / M) (Ioi (1 : ℝ)) ρ :=
      (hint_id.sub (integrable_const 1)).integrableOn.div_const M
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun b hb =>
        div_nonneg (by linarith [Set.mem_Ioi.mp hb]) hM_pos.le)),
      integral_div, hM_right, div_self hM_pos.ne', ENNReal.ofReal_one]
  -- Evaluate the double lintegral directly via lintegral_twoPt!
  have hdouble :
      ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
        ENNReal.ofReal ((b - a) / M) * (∫⁻ z, F z ∂(twoPt a b)) ∂ρ ∂ρ =
      (∫⁻ a in Ico (0 : ℝ) 1, F a ∂ρ) + (∫⁻ b in Ioi (1 : ℝ), F b ∂ρ) := by
    have hinner : ∀ a ∈ Ico (0 : ℝ) 1,
        ∫⁻ b in Ioi (1 : ℝ), ENNReal.ofReal ((b - a) / M) * (∫⁻ z, F z ∂(twoPt a b)) ∂ρ =
        F a + ENNReal.ofReal ((1 - a) / M) * (∫⁻ b in Ioi (1 : ℝ), F b ∂ρ) := by
      intro a ha
      have hcongr : ∀ b ∈ Ioi (1 : ℝ),
          ENNReal.ofReal ((b - a) / M) * (∫⁻ z, F z ∂(twoPt a b)) =
          ENNReal.ofReal ((b - 1) / M) * F a + ENNReal.ofReal ((1 - a) / M) * F b := by
        intro b hb
        have hb1 : 1 < b := Set.mem_Ioi.mp hb
        have hba : 0 < b - a := by linarith [ha.2]
        rw [lintegral_twoPt hF, mul_add, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (div_nonneg hba.le hM_pos.le),
          ← ENNReal.ofReal_mul (div_nonneg hba.le hM_pos.le)]
        congr 2
        · field_simp [hba.ne', hM_pos.ne']
        · field_simp [hba.ne', hM_pos.ne']
      have hm_b1 : Measurable (fun b : ℝ => ENNReal.ofReal ((b - 1) / M) * F a) := by fun_prop
      have hm_b2 : Measurable (fun b : ℝ => ENNReal.ofReal ((b - 1) / M)) := by fun_prop
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
        lintegral_add_left hm_b1, lintegral_mul_const _ hm_b2,
        lintegral_const_mul _ hF, hlin_R, one_mul]
    have hm_a : Measurable (fun a : ℝ => ENNReal.ofReal ((1 - a) / M)) := by fun_prop
    rw [setLIntegral_congr_fun measurableSet_Ico hinner,
      lintegral_add_left hF, lintegral_mul_const _ hm_a, hlin_L, one_mul]
  rw [hdouble]
  have h1_eq : ρ {1} * F 1 = ∫⁻ z in {(1 : ℝ)}, F z ∂ρ := by
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac' 1 hF, smul_eq_mul]
  have hfull : ∫⁻ z, F z ∂ρ = ∫⁻ z in Ici (0 : ℝ), F z ∂ρ := by
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr_ae (hIci_ae.mono fun z hz => by simp [Set.indicator_of_mem hz])
  rw [h1_eq, hfull, ← hunion2, lintegral_union measurableSet_Ioi hdisj2,
    ← hunion1, lintegral_union (measurableSet_singleton 1) hdisj1]
  abel

/-- **General Gaffke Inequality for Bounded Mean-1 Measures (`general_gaffke`):**
If `ρ` is a probability measure supported a.e. on `[0, B]` with `∫ z, z ∂ρ = 1`, then
`(Measure.pi fun _ : Fin n => ρ) {w | Kvec w ≤ α} ≤ ENNReal.ofReal α` for all `α ≥ 0`. -/
lemma general_gaffke {n : ℕ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {B : ℝ} (hB : 0 ≤ B)
    (hsupp : ∀ᵐ z ∂ρ, z ∈ Set.Icc (0 : ℝ) B)
    (hmean : ∫ z, z ∂ρ = 1)
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin n => ρ) {w : Fin n → ℝ | Kvec w ≤ α} ≤ ENNReal.ofReal α := by
  classical
  by_cases hα1 : 1 ≤ α
  · calc (Measure.pi fun _ : Fin n => ρ) {w : Fin n → ℝ | Kvec w ≤ α}
        ≤ (Measure.pi fun _ : Fin n => ρ) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal hα1
  have hα_lt1 : α < 1 := lt_of_not_ge hα1
  set M : ℝ := ∫ z in Ico (0 : ℝ) 1, (1 - z) ∂ρ
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ico fun z hz => by linarith [hz.2]
  by_cases hM_pos : 0 < M
  · -- Normalize the two-point mixture weights (apply lintegral_twoPt_mixture to F ≡ 1):
    have hnorm : ρ {1} + ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
        ENNReal.ofReal ((b - a) / M) ∂ρ ∂ρ = 1 := by
      have h1 := lintegral_twoPt_mixture hB hsupp hmean hM_pos (F := fun _ => (1 : ℝ≥0∞)) measurable_const
      simp only [lintegral_const, measure_univ, one_mul, mul_one] at h1
      have htp1 : ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ioi (1 : ℝ), (twoPt a b) Set.univ = 1 := by
        intro a ha b hb
        have := twoPt_isProbabilityMeasure ha.2 (Set.mem_Ioi.mp hb)
        exact measure_univ
      have hcongr : ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
            ENNReal.ofReal ((b - a) / M) * (twoPt a b) Set.univ ∂ρ ∂ρ =
          ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ), ENNReal.ofReal ((b - a) / M) ∂ρ ∂ρ := by
        refine setLIntegral_congr_fun measurableSet_Ico fun a ha => ?_
        refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
        rw [htp1 a ha b hb, mul_one]
      change 1 = ρ {1} + ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
        ENNReal.ofReal ((b - a) / M) * (twoPt a b) Set.univ ∂ρ ∂ρ at h1
      rw [hcongr] at h1
      exact h1.symm
    -- Prove by induction on k = count of coordinates not satisfying IsAtomOrTwoPt!
    suffices hmix : ∀ k : ℕ, ∀ μ : Fin n → Measure ℝ,
        (∀ i, IsAtomOrTwoPt (μ i) ∨ μ i = ρ) →
        (Finset.univ.filter fun i : Fin n => ¬ IsAtomOrTwoPt (μ i)).card ≤ k →
        (Measure.pi μ) {w : Fin n → ℝ | Kvec w ≤ α} ≤ ENNReal.ofReal α by
      exact hmix n (fun _ => ρ) (fun _ => Or.inr rfl)
        ((Finset.card_filter_le _ _).trans (by simp))
    intro k
    induction k with
    | zero =>
      intro μ _ hcard
      have hall : ∀ i : Fin n, IsAtomOrTwoPt (μ i) := by
        intro i; by_contra hnot
        have hmem : i ∈ Finset.univ.filter fun i : Fin n => ¬ IsAtomOrTwoPt (μ i) := by simp [hnot]
        exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
      exact atomOrTwoPt_gaffke n μ hall hα
    | succ k ih =>
      intro μ hμ hcard
      by_cases hall : ∀ i : Fin n, IsAtomOrTwoPt (μ i)
      · exact atomOrTwoPt_gaffke n μ hall hα
      push Not at hall
      rcases hall with ⟨i₀, hi₀_not⟩
      have hi₀_eq : μ i₀ = ρ := (hμ i₀).resolve_left hi₀_not
      -- Since i₀ : Fin n, write n = m + 1 so measurePreserving_piFinSuccAbove applies!
      cases n with
      | zero => exact Fin.elim0 i₀
      | succ m =>
        have hprob_all : ∀ i : Fin (m + 1), IsProbabilityMeasure (μ i) := fun i => by
          rcases hμ i with h | rfl; exacts [h.isProbabilityMeasure, inferInstance]
        have hmeas_S : MeasurableSet {w : Fin (m + 1) → ℝ | Kvec w ≤ α} :=
          measurableSet_le (Kvec_measurable (m + 1)) measurable_const
        have hm1 : Measurable (Set.indicator {w : Fin (m + 1) → ℝ | Kvec w ≤ α}
            (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞)) :=
          measurable_const.indicator hmeas_S
        -- Define the marginal slice F(z) = (Measure.pi (μ ∘ i₀.succAbove)) {w' | Kvec (i₀.insertNth z w') ≤ α}
        let F : ℝ → ℝ≥0∞ := fun z =>
          ∫⁻ w' : Fin m → ℝ, Set.indicator {w | Kvec w ≤ α} 1
            ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm (z, w'))
            ∂(Measure.pi fun j : Fin m => μ (i₀.succAbove j))
        have hF_meas : Measurable F :=
          Measurable.lintegral_prod_right' (hm1.comp
            (MeasurableEquiv.piFinSuccAbove _ i₀).symm.measurable)
        have hpeel : ∀ ν' : Measure ℝ, [IsProbabilityMeasure ν'] →
            (Measure.pi (Function.update μ i₀ ν')) {w : Fin (m + 1) → ℝ | Kvec w ≤ α} =
              ∫⁻ z, F z ∂ν' := by
          intro ν' _
          have : ∀ i : Fin (m + 1), IsProbabilityMeasure (Function.update μ i₀ ν' i) := by
            intro i; by_cases hi : i = i₀
            · subst hi; simp; infer_instance
            · simp [Function.update_of_ne hi]; exact hprob_all i
          have hmp := measurePreserving_piFinSuccAbove (Function.update μ i₀ ν') i₀
          rw [← lintegral_indicator_one hmeas_S,
            ← hmp.symm.lintegral_comp hm1,
            lintegral_prod (f := fun p : ℝ × (Fin m → ℝ) =>
                Set.indicator {w | Kvec w ≤ α} 1
                  ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm p))
              (hm1.comp (MeasurableEquiv.piFinSuccAbove _ i₀).symm.measurable).aemeasurable]
          have hupd_eq : (fun j : Fin m => Function.update μ i₀ ν' (i₀.succAbove j)) =
              fun j : Fin m => μ (i₀.succAbove j) :=
            funext fun j => Function.update_of_ne (Fin.succAbove_ne i₀ j) _ _
          simp only [Function.update_self, hupd_eq, F]
        have hpeel_self : (Measure.pi μ) {w : Fin (m + 1) → ℝ | Kvec w ≤ α} = ∫⁻ z, F z ∂ρ := by
          have hμ_upd : Function.update μ i₀ ρ = μ := by
            funext i; by_cases hi : i = i₀
            · subst hi; simp [hi₀_eq]
            · simp [Function.update_of_ne hi]
          rw [← hμ_upd, hpeel ρ]
        have hcard_upd : ∀ ν' : Measure ℝ, IsAtomOrTwoPt ν' →
            (Finset.univ.filter fun i : Fin (m + 1) => ¬ IsAtomOrTwoPt (Function.update μ i₀ ν' i)).card ≤ k := by
          intro ν' hν'
          have hfilt : (Finset.univ.filter fun i : Fin (m + 1) => ¬ IsAtomOrTwoPt (Function.update μ i₀ ν' i)) =
              (Finset.univ.filter fun i : Fin (m + 1) => ¬ IsAtomOrTwoPt (μ i)).erase i₀ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hi : i = i₀
            · subst hi; simp [hν']
            · simp [hi]
          have hmem : i₀ ∈ Finset.univ.filter fun i : Fin (m + 1) => ¬ IsAtomOrTwoPt (μ i) := by
            simp [hi₀_not]
          rw [hfilt, Finset.card_erase_of_mem hmem]; omega
        have hupd_mem : ∀ ν' : Measure ℝ, IsAtomOrTwoPt ν' →
            ∀ i : Fin (m + 1), IsAtomOrTwoPt (Function.update μ i₀ ν' i) ∨ Function.update μ i₀ ν' i = ρ := by
          intro ν' hν' i
          by_cases hi : i = i₀
          · subst hi; simp [hν']
          · simp [Function.update_of_ne hi]; exact hμ i
        have hF1 : F 1 ≤ ENNReal.ofReal α := by
          have h1 : IsAtomOrTwoPt (Measure.dirac 1) := Or.inl rfl
          have hdir : F 1 = ∫⁻ z, F z ∂(Measure.dirac 1) := (lintegral_dirac' 1 hF_meas).symm
          rw [hdir, ← hpeel (Measure.dirac 1)]
          exact ih _ (hupd_mem _ h1) (hcard_upd _ h1)
        have hF_twoPt : ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ioi (1 : ℝ),
            ∫⁻ z, F z ∂(twoPt a b) ≤ ENNReal.ofReal α := by
          intro a ha b hb
          have htp : IsAtomOrTwoPt (twoPt a b) := Or.inr ⟨a, b, ha.1, ha.2, Set.mem_Ioi.mp hb, rfl⟩
          have := twoPt_isProbabilityMeasure ha.2 (Set.mem_Ioi.mp hb)
          rw [← hpeel (twoPt a b)]
          exact ih _ (hupd_mem _ htp) (hcard_upd _ htp)
        rw [hpeel_self, lintegral_twoPt_mixture hB hsupp hmean hM_pos hF_meas]
        calc ρ {1} * F 1 + ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
                ENNReal.ofReal ((b - a) / M) * (∫⁻ z, F z ∂(twoPt a b)) ∂ρ ∂ρ
            ≤ ρ {1} * ENNReal.ofReal α + ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
                ENNReal.ofReal ((b - a) / M) * ENNReal.ofReal α ∂ρ ∂ρ := by
              refine add_le_add (mul_le_mul' le_rfl hF1) ?_
              refine setLIntegral_mono' measurableSet_Ico fun a ha => ?_
              refine setLIntegral_mono' measurableSet_Ioi fun b hb => ?_
              exact mul_le_mul' le_rfl (hF_twoPt a ha b hb)
          _ = (ρ {1} + ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
                ENNReal.ofReal ((b - a) / M) ∂ρ ∂ρ) * ENNReal.ofReal α := by
              have hpull : ∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
                    ENNReal.ofReal ((b - a) / M) * ENNReal.ofReal α ∂ρ ∂ρ =
                  (∫⁻ a in Ico (0 : ℝ) 1, ∫⁻ b in Ioi (1 : ℝ),
                    ENNReal.ofReal ((b - a) / M) ∂ρ ∂ρ) * ENNReal.ofReal α := by
                have hinner : ∀ a : ℝ,
                    ∫⁻ b in Ioi (1 : ℝ), ENNReal.ofReal ((b - a) / M) * ENNReal.ofReal α ∂ρ =
                    (∫⁻ b in Ioi (1 : ℝ), ENNReal.ofReal ((b - a) / M) ∂ρ) * ENNReal.ofReal α := fun a =>
                  lintegral_mul_const _ (by fun_prop)
                simp_rw [hinner]
                exact lintegral_mul_const _ (Measurable.lintegral_prod_right' (ν := ρ.restrict (Ioi (1 : ℝ)))
                  (by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 - p.1) / M))))
              rw [hpull, add_mul]
          _ = ENNReal.ofReal α := by rw [hnorm, one_mul]
  · -- Degenerate case M = 0: ρ is supported a.e. on {1}!
    have hM0 : M = 0 := le_antisymm (not_lt.mp hM_pos) hM_nn
    have hint_id : Integrable (fun z : ℝ => z) ρ := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable B (hsupp.mono fun z hz => ?_)
      rw [Real.norm_of_nonneg hz.1]; exact hz.2
    have hint_1mz : Integrable (fun z : ℝ => 1 - z) ρ := (integrable_const (1 : ℝ)).sub hint_id
    have hzero_int : ∫ z, (1 - z) ∂ρ = 0 := by
      rw [integral_sub (integrable_const 1) hint_id, integral_const, hmean]; simp [Measure.real]
    have hIci_ae : ∀ᵐ z ∂ρ, z ∈ Ici (0 : ℝ) := hsupp.mono fun z hz => hz.1
    have hunion1 : Ico (0 : ℝ) 1 ∪ {1} = Icc (0 : ℝ) 1 := by
      ext z; simp only [Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | rfl); exacts [⟨h1, h2.le⟩, ⟨zero_le_one, le_rfl⟩]
      · rintro ⟨h1, h2⟩; rcases lt_or_eq_of_le h2 with hlt | rfl
        exacts [Or.inl ⟨h1, hlt⟩, Or.inr rfl]
    have hunion2 : Icc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ici (0 : ℝ) := by
      ext z; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · rintro (⟨h1, _⟩ | h2); exacts [h1, by linarith]
      · intro h1; rcases le_or_gt z 1 with hle | hgt
        exacts [Or.inl ⟨h1, hle⟩, Or.inr hgt]
    have hdisj1 : Disjoint (Ico (0 : ℝ) 1) {(1 : ℝ)} := by rw [Set.disjoint_singleton_right]; simp
    have hdisj2 : Disjoint (Icc (0 : ℝ) 1) (Ioi (1 : ℝ)) := by
      rw [Set.disjoint_left]; intro z hz1 hz2; linarith [hz1.2, Set.mem_Ioi.mp hz2]
    have hR0 : ∫ z in Ioi (1 : ℝ), (z - 1) ∂ρ = 0 := by
      have hsplit : ∫ z in Ici (0 : ℝ), (1 - z) ∂ρ =
          (∫ z in Ico (0 : ℝ) 1, (1 - z) ∂ρ) + (∫ z in {(1 : ℝ)}, (1 - z) ∂ρ) +
          (∫ z in Ioi (1 : ℝ), (1 - z) ∂ρ) := by
        rw [← hunion2, setIntegral_union hdisj2 measurableSet_Ioi hint_1mz.integrableOn hint_1mz.integrableOn,
          ← hunion1, setIntegral_union hdisj1 (measurableSet_singleton 1) hint_1mz.integrableOn hint_1mz.integrableOn]
      have hIci_eq : ∫ z in Ici (0 : ℝ), (1 - z) ∂ρ = ∫ z, (1 - z) ∂ρ := by
        rw [← integral_indicator measurableSet_Ici]
        refine integral_congr_ae (hIci_ae.mono fun z hz => by simp [Set.indicator_of_mem hz])
      have h1_zero : ∫ z in {(1 : ℝ)}, (1 - z) ∂ρ = 0 := by
        rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac]; simp
      have hneg : ∫ z in Ioi (1 : ℝ), (1 - z) ∂ρ = -(∫ z in Ioi (1 : ℝ), (z - 1) ∂ρ) := by
        rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioi fun z _ => by ring
      linarith [hsplit, hIci_eq, hzero_int, h1_zero, hneg, hM0]
    have hL_ae : ∀ᵐ z ∂(ρ.restrict (Ico (0 : ℝ) 1)), 1 - z = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ico).mpr (ae_of_all _ fun z hz => by
          dsimp only [Pi.zero_apply]; linarith [hz.2]))
        hint_1mz.integrableOn).mp hM0
    have hR_ae : ∀ᵐ z ∂(ρ.restrict (Ioi (1 : ℝ))), z - 1 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz => by
          dsimp only [Pi.zero_apply, Pi.sub_apply]; linarith [Set.mem_Ioi.mp hz]))
        (hint_id.sub (integrable_const 1)).integrableOn).mp hR0
    have hae_one : ∀ᵐ z ∂ρ, z = 1 := by
      have h1 : ∀ᵐ z ∂ρ, z ∈ Ico (0 : ℝ) 1 → 1 - z = 0 := (ae_restrict_iff' measurableSet_Ico).mp hL_ae
      have h2 : ∀ᵐ z ∂ρ, z ∈ Ioi (1 : ℝ) → z - 1 = 0 := (ae_restrict_iff' measurableSet_Ioi).mp hR_ae
      filter_upwards [hIci_ae, h1, h2] with z hz hzl hzr
      rcases lt_trichotomy z 1 with hlt | heq | hgt
      · linarith [hzl ⟨hz, hlt⟩]
      · exact heq
      · linarith [hzr hgt]
    have hpi_one : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => ρ), w = fun _ => 1 := by
      have hcoord : ∀ i : Fin n, ∀ᵐ w ∂(Measure.pi fun _ : Fin n => ρ), w i = 1 := by
        intro i
        have hmp := measurePreserving_eval (fun _ : Fin n => ρ) i
        exact hmp.quasiMeasurePreserving.ae hae_one
      exact (ae_all_iff.mpr hcoord).mono fun w hw => funext hw
    have hnull : (Measure.pi fun _ : Fin n => ρ) {w : Fin n → ℝ | Kvec w ≤ α} = 0 := by
      have hset : {w : Fin n → ℝ | Kvec w ≤ α} = {w : Fin n → ℝ | ¬ (α < Kvec w)} := by
        ext w; simp [not_lt]
      rw [hset, ← ae_iff]
      refine hpi_one.mono fun w hw => ?_
      have hK1 : Kvec w = 1 := by
        rw [hw]; unfold Kvec
        have hfilt : (List.ofFn fun _ : Fin n => (1 : ℝ) - 1).filter (· ≠ 0) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc; rw [List.mem_ofFn] at hc; rcases hc with ⟨_, rfl⟩; simp
        rw [hfilt]; rfl
      linarith
    rw [hnull]; exact bot_le

/-! ## Section 6: Final Assembly of the Learned-Miller–Thomas / Gaffke Theorem -/

lemma uniformLaw_isProbabilityMeasure : IsProbabilityMeasure OMA.S_arxiv_1905_06208.uniformLaw := by
  refine ⟨?_⟩
  simp [OMA.S_arxiv_1905_06208.uniformLaw]

lemma inducedMean_le_one {n : ℕ} {x u : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    OMA.S_arxiv_1905_06208.inducedMean n x u ≤ 1 := by
  unfold OMA.S_arxiv_1905_06208.inducedMean
  rw [ordered_eq_ofFn_sort n x, ordered_eq_ofFn_sort n u]
  have hsum_nn : 0 ≤ ∑ i : Fin n,
      (List.ofFn (u ∘ Tuple.sort u))[i.val]?.getD 0 *
        ((List.ofFn (x ∘ Tuple.sort x))[i.val + 1]?.getD 1 -
         (List.ofFn (x ∘ Tuple.sort x))[i.val]?.getD 0) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Function.comp_apply, Option.getD_some]
      exact (hu (Tuple.sort u i)).1
    · simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Function.comp_apply, Option.getD_some,
        Fin.eta]
      by_cases h : i.val + 1 < n
      · simp only [h, ↓reduceDIte, Option.getD_some]
        have hle : i ≤ (⟨i.val + 1, h⟩ : Fin n) := by simp only [Fin.le_iff_val_le_val]; omega
        have hmono : x (Tuple.sort x i) ≤ x (Tuple.sort x ⟨i.val + 1, h⟩) := Tuple.monotone_sort x hle
        linarith
      · simp only [h, ↓reduceDIte, Option.getD_none]
        linarith [(hx (Tuple.sort x i)).2]
  linarith

lemma inducedMean_const_one {n : ℕ} (u : Fin n → ℝ) :
    OMA.S_arxiv_1905_06208.inducedMean n (fun _ => 1) u = 1 := by
  unfold OMA.S_arxiv_1905_06208.inducedMean
  dsimp only
  rw [ordered_eq_ofFn_sort n (fun _ => 1)]
  have hzero : ∑ i : Fin n,
      (OMA.S_arxiv_1905_06208.ordered n u)[i.val]?.getD 0 *
        ((List.ofFn ((fun _ : Fin n => (1 : ℝ)) ∘ Tuple.sort (fun _ : Fin n => (1 : ℝ))))[i.val + 1]?.getD 1 -
         (List.ofFn ((fun _ : Fin n => (1 : ℝ)) ∘ Tuple.sort (fun _ : Fin n => (1 : ℝ))))[i.val]?.getD 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Function.comp_apply, Option.getD_some]
    by_cases h : i.val + 1 < n
    · simp [h]
    · simp [h]
  rw [hzero, sub_zero]

lemma main_proof :
    ∀ (n : ℕ), 0 < n → ∀ ν : Measure ℝ,
      IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (1 - α) ≤
          (Measure.pi (fun _ : Fin n => ν))
            {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n α x} := by
  intro n _hn ν hprob hsupp α hα
  have : IsProbabilityMeasure ν := hprob
  have : IsProbabilityMeasure OMA.S_arxiv_1905_06208.uniformLaw := uniformLaw_isProbabilityMeasure
  -- Trivial case α = 1:
  by_cases hα1 : α = 1
  · subst hα1; simp
  have hα_lt1 : α < 1 := lt_of_le_of_ne hα.2 hα1
  set μ : ℝ := ∫ t, t ∂ν
  have hint_id : Integrable (fun t : ℝ => t) ν := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 (hsupp.mono fun t ht => ?_)
    rw [Real.norm_of_nonneg ht.1]; exact ht.2
  have hμ_ge0 : 0 ≤ μ := integral_nonneg_of_ae (hsupp.mono fun _ ht => ht.1)
  have hμ_le1 : μ ≤ 1 := by
    calc μ = ∫ t, t ∂ν := rfl
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := integral_mono_ae hint_id (integrable_const 1)
          (hsupp.mono fun _ ht => ht.2)
      _ = 1 := by simp [Measure.real]
  -- Product support of ν on [0, 1]^n:
  have hpi_supp : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := by
    have hcoord : ∀ i : Fin n, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), x i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      exact (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae hsupp
    exact ae_all_iff.mpr hcoord
  -- Case μ = 1: ν = δ_1 a.e., inducedMean = 1, so upperBound = 1 = μ a.e.!
  by_cases hμ1 : μ = 1
  · have h1mt_zero : ∫ t, (1 - t) ∂ν = 0 := by
      rw [integral_sub (integrable_const 1) hint_id, integral_const]; simp [Measure.real, μ, hμ1]
    have hae1 : ∀ᵐ t ∂ν, t = 1 := by
      have h := (integral_eq_zero_iff_of_nonneg_ae
        (hsupp.mono fun t ht => by dsimp only [Pi.zero_apply, Pi.sub_apply]; linarith [ht.2])
        ((integrable_const 1).sub hint_id)).mp h1mt_zero
      exact h.mono fun t ht => by linarith [show 1 - t = 0 from ht]
    have hpi1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), x = fun _ => 1 := by
      have hcoord : ∀ i : Fin n, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), x i = 1 := fun i =>
        (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae hae1
      exact (ae_all_iff.mpr hcoord).mono fun x hx => funext hx
    have hupper1 : 1 ≤ OMA.S_arxiv_1905_06208.upperBound n α (fun _ => 1) := by
      unfold OMA.S_arxiv_1905_06208.upperBound
      refine le_csInf ?_ ?_
      · refine ⟨1, ?_⟩
        change ENNReal.ofReal (1 - α) ≤
          (Measure.pi fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)
            {u | OMA.S_arxiv_1905_06208.inducedMean n (fun _ => 1) u ≤ 1}
        have huniv : {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n (fun _ => 1) u ≤ 1} = Set.univ := by
          ext u; simp [inducedMean_const_one u]
        rw [huniv, measure_univ]
        exact ENNReal.ofReal_le_one.mpr (by linarith [hα.1])
      · intro y hy
        by_contra hlt
        push Not at hlt
        have hemp : {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n (fun _ => 1) u ≤ y} = ∅ := by
          ext u; simp [inducedMean_const_one u, not_le.mpr hlt]
        have h0 : ENNReal.ofReal (1 - α) ≤ 0 := by
          have hy' : ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)
              {u | OMA.S_arxiv_1905_06208.inducedMean n (fun _ => 1) u ≤ y} := hy
          rwa [hemp, measure_empty] at hy'
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - α) :=
          ENNReal.ofReal_pos.mpr (by linarith)
        exact not_lt_of_ge h0 hpos
    have hsub1 : ({(fun _ : Fin n => (1 : ℝ))} : Set (Fin n → ℝ)) ⊆
        {x : Fin n → ℝ | μ ≤ OMA.S_arxiv_1905_06208.upperBound n α x} := by
      rintro x rfl
      change μ ≤ OMA.S_arxiv_1905_06208.upperBound n α (fun _ => 1)
      rw [hμ1]; exact hupper1
    have hsing1 : (Measure.pi fun _ : Fin n => ν) {(fun _ : Fin n => (1 : ℝ))} = 1 := by
      have hc : (Measure.pi fun _ : Fin n => ν) {(fun _ : Fin n => (1 : ℝ))}ᶜ = 0 :=
        ae_iff.mp hpi1
      have h := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => ν)
        (measurableSet_singleton (fun _ : Fin n => (1 : ℝ)))
      rw [hc] at h
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h.symm)
    calc ENNReal.ofReal (1 - α)
        ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [hα.1])
      _ = (Measure.pi fun _ : Fin n => ν) {(fun _ : Fin n => (1 : ℝ))} := hsing1.symm
      _ ≤ (Measure.pi fun _ : Fin n => ν)
            {x : Fin n → ℝ | μ ≤ OMA.S_arxiv_1905_06208.upperBound n α x} :=
          measure_mono hsub1
  -- Main case: 0 ≤ μ < 1 and 0 ≤ α < 1!
  have hμ_lt1 : μ < 1 := lt_of_le_of_ne hμ_le1 hμ1
  set m : ℝ := 1 - μ
  have hm_pos : 0 < m := by linarith
  -- Map ν via f(t) = (1 - t) / m to obtain bounded mean-1 probability measure ρ on [0, 1/m]!
  let f : ℝ → ℝ := fun t => (1 - t) / m
  have hf_meas : Measurable f := (measurable_const.sub measurable_id).div_const m
  set ρ : Measure ℝ := ν.map f
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hf_meas.aemeasurable
  have hρ_supp : ∀ᵐ z ∂ρ, z ∈ Set.Icc (0 : ℝ) (1 / m) :=
    (ae_map_iff hf_meas.aemeasurable measurableSet_Icc).mpr
      (hsupp.mono fun t ht => ⟨div_nonneg (by linarith [ht.2]) hm_pos.le,
        div_le_div_of_nonneg_right (by linarith [ht.1]) hm_pos.le⟩)
  have hρ_mean : ∫ z, z ∂ρ = 1 := by
    have hid : ∫ z, z ∂ρ = ∫ z, id z ∂(ν.map f) := rfl
    rw [hid, integral_map hf_meas.aemeasurable measurable_id.aestronglyMeasurable]
    change ∫ t, (1 - t) / m ∂ν = 1
    rw [integral_div, integral_sub (integrable_const 1) hint_id, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change (1 - μ) / (1 - μ) = 1
    exact div_self hm_pos.ne'
  -- Key inclusion: if x ∈ [0, 1]^n and α < Kvec (fun i => f (x i)), then μ ≤ upperBound n α x!
  have hgood_sub : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ α < Kvec (fun i => f (x i))} ⊆
      {x : Fin n → ℝ | μ ≤ OMA.S_arxiv_1905_06208.upperBound n α x} := by
    intro x ⟨hx_cc, hK_gt⟩
    change μ ≤ OMA.S_arxiv_1905_06208.upperBound n α x
    unfold OMA.S_arxiv_1905_06208.upperBound
    refine le_csInf ?_ ?_
    · refine ⟨1, ?_⟩
      change ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)
        {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ 1}
      have hcube_sub : (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) ⊆
          {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ 1} :=
        fun u hu => inducedMean_le_one hx_cc (fun i => hu i (Set.mem_univ i))
      have hcube_meas : (Measure.pi fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)
          (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) = 1 := by
        rw [Measure.pi_pi]
        refine Finset.prod_eq_one fun i _ => ?_
        simp [OMA.S_arxiv_1905_06208.uniformLaw]
      calc ENNReal.ofReal (1 - α) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [hα.1])
        _ = (Measure.pi fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)
              (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) := hcube_meas.symm
        _ ≤ _ := measure_mono hcube_sub
    · intro y hy
      by_contra hlt
      push Not at hlt
      have hle_y : ENNReal.ofReal (1 - α) ≤
          (Measure.pi fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)
            {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ μ} :=
        le_trans hy (measure_mono fun u hu => le_trans hu hlt.le)
      rw [uniformLaw_inducedMean_le_eq x hμ_lt1] at hle_y
      have hlt_real : 1 - Kvec (fun i => f (x i)) < 1 - α := by linarith
      have hlt_enn : ENNReal.ofReal (1 - Kvec (fun i => f (x i))) < ENNReal.ofReal (1 - α) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt_real
      exact not_lt_of_ge hle_y hlt_enn
  -- Apply general_gaffke to ρ and push forward via Measure.pi_map_pi!
  have hF_meas : Measurable (fun (x : Fin n → ℝ) (i : Fin n) => f (x i)) :=
    measurable_pi_lambda _ fun i => hf_meas.comp (measurable_pi_apply i)
  have hmap_pi : Measure.map (fun (x : Fin n → ℝ) (i : Fin n) => f (x i))
      (Measure.pi fun _ : Fin n => ν) = Measure.pi fun _ : Fin n => ρ :=
    Measure.pi_map_pi (fun _ => hf_meas.aemeasurable)
  have hbad_meas : MeasurableSet {x : Fin n → ℝ | Kvec (fun i => f (x i)) ≤ α} :=
    measurableSet_le ((Kvec_measurable n).comp hF_meas) measurable_const
  have hbad_le : (Measure.pi fun _ : Fin n => ν) {x : Fin n → ℝ | Kvec (fun i => f (x i)) ≤ α} ≤
      ENNReal.ofReal α := by
    have hpre : {x : Fin n → ℝ | Kvec (fun i => f (x i)) ≤ α} =
        (fun (x : Fin n → ℝ) (i : Fin n) => f (x i)) ⁻¹' {w : Fin n → ℝ | Kvec w ≤ α} := rfl
    rw [hpre, ← Measure.map_apply hF_meas (measurableSet_le (Kvec_measurable n) measurable_const), hmap_pi]
    exact general_gaffke (by positivity) hρ_supp hρ_mean hα.1
  have hcompl_eq : (Measure.pi fun _ : Fin n => ν) {x : Fin n → ℝ | α < Kvec (fun i => f (x i))} =
      1 - (Measure.pi fun _ : Fin n => ν) {x : Fin n → ℝ | Kvec (fun i => f (x i)) ≤ α} := by
    have hset : {x : Fin n → ℝ | α < Kvec (fun i => f (x i))} =
        {x : Fin n → ℝ | Kvec (fun i => f (x i)) ≤ α}ᶜ := by
      ext x; simp [not_le]
    rw [hset, prob_compl_eq_one_sub hbad_meas]
  have hgt_ge : ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n => ν) {x : Fin n → ℝ | α < Kvec (fun i => f (x i))} := by
    rw [hcompl_eq, ENNReal.ofReal_sub 1 hα.1, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hbad_le 1
  have hgood_eq : (Measure.pi fun _ : Fin n => ν)
      {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ α < Kvec (fun i => f (x i))} =
      (Measure.pi fun _ : Fin n => ν) {x : Fin n → ℝ | α < Kvec (fun i => f (x i))} := by
    refine measure_congr ?_
    filter_upwards [hpi_supp] with x hx
    exact propext ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  calc ENNReal.ofReal (1 - α)
      ≤ (Measure.pi fun _ : Fin n => ν) {x : Fin n → ℝ | α < Kvec (fun i => f (x i))} := hgt_ge
    _ = (Measure.pi fun _ : Fin n => ν)
          {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ α < Kvec (fun i => f (x i))} :=
        hgood_eq.symm
    _ ≤ (Measure.pi fun _ : Fin n => ν)
          {x : Fin n → ℝ | μ ≤ OMA.S_arxiv_1905_06208.upperBound n α x} :=
        measure_mono hgood_sub

end Arxiv1905_06208Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06208.main :=
  Arxiv1905_06208Proof.main_proof

