import OMAStatements.S_mo_225299

/-!
# One-sided rates for minimum-weight rooted subtrees

The hypotheses give the exponential rates of the scalar lower and upper
tails. The unary tree has its own hypothesis for ordinary sample means.
The proof constructs the good rate function, proves
the bounds for arbitrary open and closed sets, and proves almost-sure
convergence. The common center is defined from the expected minimum averages.

Source: https://mathoverflow.net/questions/225299
The formula in the unary case is the exponential specialization of Cramér’s theorem:
https://arxiv.org/abs/1802.05988
-/

namespace OMA.R_mo_225299_R1

open Filter MeasureTheory ProbabilityTheory Set
open OMA.S_mo_225299
open scoped ENNReal Topology

private noncomputable def center {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (weight : Edge d → Ω → ℝ) : ℝ :=
  liminf (fun n => ∫ ω, minAverage weight n ω ∂μ) atTop

/-- Eventual two-sided bounds at every exponent strictly bracketing the rate. -/
private def TailRate (p : ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ a < r, ∀ᶠ n : ℕ in atTop, p n ≤ Real.exp (-(n : ℝ) * a)) ∧
  (∀ b > r, ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * b) ≤ p n)

/-- The left profile decreases from arbitrarily large rates to zero. -/
private def LeftRates {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (c : ℝ) (L : ℝ → ℝ) : Prop :=
  StrictAntiOn L (Ioc 0 c) ∧ L c = 0 ∧
  (∀ r > 0, ∃ x ∈ Ioo 0 c, L x = r) ∧
  ∀ x ∈ Ioo 0 c, TailRate (fun n => μ.real (X n ⁻¹' Iic x)) (L x)

/-- The right profile increases from zero to arbitrarily large rates. -/
private def RightRates {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (c : ℝ) (R : ℝ → ℝ) : Prop :=
  StrictMonoOn R (Ici c) ∧ R c = 0 ∧
  (∀ r > 0, ∃ x ∈ Ioi c, R x = r) ∧
  ∀ x ∈ Ioi c, TailRate (fun n => μ.real (X n ⁻¹' Ici x)) (R x)

/-- The lower-tail profile for a branching tree, with center fixed by its means. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (weight : Edge d → Ω → ℝ),
    iIndepFun weight μ →
    (∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) →
    let X := minAverage weight
    let c := liminf (fun n => ∫ ω, X n ω ∂μ) atTop
    0 < c ∧ ∃ L : ℝ → ℝ, StrictAntiOn L (Ioc 0 c) ∧ L c = 0 ∧
      (∀ r > 0, ∃ x ∈ Ioo 0 c, L x = r) ∧
      ∀ x ∈ Ioo 0 c,
        (∀ a < L x, ∀ᶠ n : ℕ in atTop, μ.real (X n ⁻¹' Iic x) ≤ Real.exp (-(n : ℝ) * a)) ∧
        (∀ b > L x, ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * b) ≤ μ.real (X n ⁻¹' Iic x))

/-- On a branching tree, the exponent above the center is the excess cost. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (weight : Edge d → Ω → ℝ),
    iIndepFun weight μ →
    (∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) →
    let X := minAverage weight
    let c := liminf (fun n => ∫ ω, X n ω ∂μ) atTop
    ∀ x > c,
      (∀ a < x - c, ∀ᶠ n : ℕ in atTop, μ.real (X n ⁻¹' Ici x) ≤ Real.exp (-(n : ℝ) * a)) ∧
      (∀ b > x - c, ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * b) ≤ μ.real (X n ⁻¹' Ici x))

/-- The two scalar Cramér bounds for the path model. -/
def H3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (weight : Edge 1 → Ω → ℝ),
    iIndepFun weight μ →
    (∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure 1) →
    let X := minAverage weight
    let J : ℝ → ℝ := fun x => x - 1 - Real.log x
    (∀ x ∈ Ioo 0 1,
      (∀ a < J x, ∀ᶠ n : ℕ in atTop, μ.real (X n ⁻¹' Iic x) ≤ Real.exp (-(n : ℝ) * a)) ∧
      (∀ b > J x, ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * b) ≤ μ.real (X n ⁻¹' Iic x))) ∧
    ∀ x ∈ Ioi 1,
      (∀ a < J x, ∀ᶠ n : ℕ in atTop, μ.real (X n ⁻¹' Ici x) ≤ Real.exp (-(n : ℝ) * a)) ∧
      (∀ b > J x, ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * b) ≤ μ.real (X n ⁻¹' Ici x))

section

private noncomputable def exponentialRate (x : ℝ) : ℝ := x - 1 - Real.log x

private noncomputable def rate (c : ℝ) (L R : ℝ → ℝ) (x : ℝ) : EReal :=
  if x ≤ 0 then ⊤ else if x ≤ c then (L x : EReal) else (R x : EReal)

private theorem eventually_twice_exp_le {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-(n : ℝ) * b) ≤ Real.exp (-(n : ℝ) * a) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop (Real.log 2 / (b - a)))] with n hn
  rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_add, Real.exp_le_exp]
  have h := (div_le_iff₀ (sub_pos.mpr hab)).mp hn
  linarith

private theorem scaledLog_le_of_real_le {n : ℕ} {p : ℝ≥0∞} {r : ℝ}
    (hn : 0 < n) (hp : p ≠ ∞) (h : p.toReal ≤ Real.exp (-(n : ℝ) * r)) :
    scaledLog n p ≤ ((-r : ℝ) : EReal) := by
  by_cases hz : p = 0
  · simp [scaledLog, hz]
  rw [scaledLog, if_neg hz, EReal.coe_le_coe_iff, ← div_eq_inv_mul]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ hn').2
  have hlog := Real.log_le_log (ENNReal.toReal_pos hz hp) h
  rw [Real.log_exp] at hlog
  linarith

private theorem le_scaledLog_of_le_real {n : ℕ} {p : ℝ≥0∞} {r : ℝ}
    (hn : 0 < n) (h : Real.exp (-(n : ℝ) * r) ≤ p.toReal) :
    ((-r : ℝ) : EReal) ≤ scaledLog n p := by
  have hp : 0 < p.toReal := (Real.exp_pos _).trans_le h
  have hz : p ≠ 0 := by
    rintro rfl
    simp at hp
  rw [scaledLog, if_neg hz, EReal.coe_le_coe_iff, ← div_eq_inv_mul]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (le_div_iff₀ hn').2
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hlog
  linarith

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℝ} {L R : ℝ → ℝ}

private theorem left_pos (hc : 0 < c) (hL : LeftRates μ X c L)
    {x : ℝ} (hx : x ∈ Ioo 0 c) : 0 < L x := by
  rw [← hL.2.1]
  exact hL.1 ⟨hx.1, hx.2.le⟩ ⟨hc, le_rfl⟩ hx.2

private theorem right_pos (hR : RightRates μ X c R)
    {x : ℝ} (hx : x ∈ Ioi c) : 0 < R x := by
  rw [← hR.2.1]
  exact hR.1 (show c ≤ c from le_rfl) (show c ≤ x from le_of_lt hx) hx

private theorem rate_nonneg (hc : 0 < c) (hL : LeftRates μ X c L)
    (hR : RightRates μ X c R) (x : ℝ) : 0 ≤ rate c L R x := by
  rcases lt_trichotomy x c with h | rfl | h
  · by_cases hx : x ≤ 0
    · simp [rate, hx]
    · simpa [rate, hx, h.le] using (left_pos hc hL ⟨lt_of_not_ge hx, h⟩).le
  · simp [rate, hc.not_ge, hL.2.1]
  · simpa [rate, (hc.trans h).not_ge, h.not_ge] using (right_pos hR h).le

private theorem rate_level_zero (hc : 0 < c) (hL : LeftRates μ X c L)
    (hR : RightRates μ X c R) : {x | rate c L R x ≤ 0} = {c} := by
  ext x
  rcases lt_trichotomy x c with h | rfl | h
  · by_cases hx : x ≤ 0
    · simp [rate, hx, h.ne]
    · simp [rate, hx, h.le, (left_pos hc hL ⟨lt_of_not_ge hx, h⟩).not_ge, h.ne]
  · simp [rate, hc.not_ge, hL.2.1]
  · simp [rate, (hc.trans h).not_ge, h.not_ge, (right_pos hR h).not_ge, h.ne']

private theorem rate_level_pos (hL : LeftRates μ X c L)
    (hR : RightRates μ X c R) {r a b : ℝ}
    (ha : a ∈ Ioo 0 c) (hb : b ∈ Ioi c) (hla : L a = r) (hrb : R b = r) :
    {x | rate c L R x ≤ (r : EReal)} = Icc a b := by
  ext x
  by_cases hx : x ≤ 0
  · have hax : ¬ a ≤ x := (hx.trans_lt ha.1).not_ge
    simp [rate, hx, hax]
  have hx' : 0 < x := lt_of_not_ge hx
  by_cases hxc : x ≤ c
  · have hxb : x ≤ b := hxc.trans hb.le
    simp only [mem_ofPred_eq, rate, if_neg hx, if_pos hxc, EReal.coe_le_coe_iff,
      mem_Icc, hxb, and_true, ← hla]
    exact (hL.1.le_iff_ge ⟨hx', hxc⟩ ⟨ha.1, ha.2.le⟩)
  · have hax : a ≤ x := ha.2.le.trans (le_of_not_ge hxc)
    simp only [mem_ofPred_eq, rate, if_neg hx, if_neg hxc, EReal.coe_le_coe_iff,
      mem_Icc, hax, true_and, ← hrb]
    exact hR.1.le_iff_le (le_of_not_ge hxc) (show c ≤ b from le_of_lt hb)

private theorem good_rate (hc : 0 < c) (hL : LeftRates μ X c L)
    (hR : RightRates μ X c R) : GoodRate (rate c L R) := by
  have hlevel (r : ℝ) : IsCompact {x | rate c L R x ≤ (r : EReal)} := by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hh : {x | rate c L R x ≤ (r : EReal)} = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro x hx
        have := (rate_nonneg hc hL hR x).trans hx
        exact hr.not_ge (by simpa using this)
      rw [hh]
      exact isCompact_empty
    · simp [rate_level_zero hc hL hR]
    · obtain ⟨a, ha, hla⟩ := hL.2.2.1 r hr
      obtain ⟨b, hb, hrb⟩ := hR.2.2.1 r hr
      rw [rate_level_pos hL hR ha hb hla hrb]
      exact isCompact_Icc
  refine ⟨rate_nonneg hc hL hR, lowerSemicontinuous_iff_isClosed_preimage.2 ?_, hlevel⟩
  intro y
  induction y using EReal.rec with
  | bot =>
    have hh : rate c L R ⁻¹' Iic (⊥ : EReal) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      exact (show (⊥ : EReal) < 0 by simp).not_ge ((rate_nonneg hc hL hR x).trans hx)
    exact hh ▸ isClosed_empty
  | coe r => exact (hlevel r).isClosed
  | top => simp

variable [IsProbabilityMeasure μ]

private theorem liminf_of_band
    {G A B : Set ℝ} {p q r : ℝ} (hpq : p < q) (hpr : p < r)
    (hA : TailRate (fun n => μ.real (X n ⁻¹' A)) p)
    (hB : TailRate (fun n => μ.real (X n ⁻¹' B)) q) (hsub : A ⊆ G ∪ B) :
    ((-r : ℝ) : EReal) ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' G))) atTop := by
  obtain ⟨s, hps, hsr⟩ := exists_between (lt_min hpq hpr)
  obtain ⟨t, hst, htq⟩ := exists_between (lt_of_lt_of_le hsr (min_le_left q r))
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [hA.2 s hps, hB.1 t htq, eventually_twice_exp_le hst,
    eventually_twice_exp_le (hsr.trans_le (min_le_right q r)), eventually_gt_atTop 0]
    with n hnA hnB hts hrs hn
  have hsum : μ.real (X n ⁻¹' A) ≤ μ.real (X n ⁻¹' G) + μ.real (X n ⁻¹' B) :=
    (measureReal_mono (preimage_mono hsub)).trans (measureReal_union_le _ _)
  apply le_scaledLog_of_le_real hn
  change Real.exp (-(n : ℝ) * r) ≤ μ.real (X n ⁻¹' G)
  linarith

private theorem center_cuts (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo 0 c, ∃ b ∈ Ioi c, Ioo a b ⊆ Metric.ball c ε := by
  obtain ⟨a, ha, hac⟩ := exists_between (max_lt hc (by linarith : c - ε < c))
  obtain ⟨b, hcb, hb⟩ := exists_between (show c < c + ε by linarith)
  refine ⟨a, ⟨(le_max_left 0 (c - ε)).trans_lt ha, hac⟩, b, hcb, ?_⟩
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hax : a < x := hx.1
  have hxb : x < b := hx.2
  have hca : c - ε < a := (le_max_right 0 (c - ε)).trans_lt ha
  constructor <;> linarith

private theorem lower_at_center (hc : 0 < c) (hL : LeftRates μ X c L)
    (hR : RightRates μ X c R) {G : Set ℝ} (hG : IsOpen G) (hcG : c ∈ G) :
    0 ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' G))) atTop := by
  by_contra! h
  obtain ⟨s, hs₁, hs₂⟩ := EReal.exists_between_coe_real h
  let r : ℝ := -s
  have hr : 0 < r := by simpa [r] using hs₂
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG c hcG
  obtain ⟨a, ha, b, hb, hab⟩ := center_cuts hc hε
  obtain ⟨t, ht, htmin⟩ := exists_between (lt_min (left_pos hc hL ha) (right_pos hR hb))
  have hle : ((-r : ℝ) : EReal) ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' G))) atTop := by
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [(hL.2.2.2 a ha).1 t (htmin.trans_le (min_le_left _ _)),
      (hR.2.2.2 b hb).1 t (htmin.trans_le (min_le_right _ _)),
      eventually_twice_exp_le (show (0 : ℝ) < t / 2 by positivity),
      eventually_twice_exp_le (show t / 2 < t by linarith),
      eventually_twice_exp_le hr, eventually_gt_atTop 0]
      with n hnA hnB hnt₁ hnt₂ hnr hn
    have hsub : (univ : Set Ω) ⊆ X n ⁻¹' Iic a ∪ X n ⁻¹' Ici b ∪ X n ⁻¹' G := by
      intro ω _
      by_cases haω : X n ω ≤ a
      · exact Or.inl (Or.inl haω)
      by_cases hbω : b ≤ X n ω
      · exact Or.inl (Or.inr hbω)
      exact Or.inr (hball (hab ⟨lt_of_not_ge haω, lt_of_not_ge hbω⟩))
    have hsum : 1 ≤ μ.real (X n ⁻¹' Iic a) + μ.real (X n ⁻¹' Ici b) +
        μ.real (X n ⁻¹' G) := by
      calc
        1 = μ.real univ := by simp [Measure.real]
        _ ≤ μ.real _ := measureReal_mono hsub
        _ ≤ _ := measureReal_union_le _ _
        _ ≤ _ := by gcongr; exact measureReal_union_le _ _
    simp only [mul_zero, Real.exp_zero] at hnt₁ hnr
    apply le_scaledLog_of_le_real hn
    change Real.exp (-(n : ℝ) * r) ≤ μ.real (X n ⁻¹' G)
    linarith
  exact hs₁.not_ge (by simpa [r] using hle)

private theorem ldp_of_rates (hc : 0 < c) (hL : LeftRates μ X c L)
    (hR : RightRates μ X c R) : LargeDeviations μ X (rate c L R) := by
  constructor
  · intro G hG
    rw [← neg_neg (liminf _ _), EReal.neg_le_neg_iff]
    apply le_sInf
    rintro _ ⟨x, hxG, rfl⟩
    rw [← EReal.neg_le_neg_iff, neg_neg]
    by_cases hx : x ≤ 0
    · simp [rate, hx, EReal.neg_top]
    rcases lt_trichotomy x c with hxc | rfl | hcx
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG x hxG
      obtain ⟨b, hxb, hb⟩ := exists_between
        (lt_min hxc (show x < x + ε by linarith))
      have hx' : 0 < x := lt_of_not_ge hx
      have hbc := hb.trans_le (min_le_left c (x + ε))
      have hbx := hb.trans_le (min_le_right c (x + ε))
      have hsub : Iic b ⊆ G ∪ Iic x := by
        intro y hy
        by_cases hyx : y ≤ x
        · exact Or.inr hyx
        · refine Or.inl (hball ?_)
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hyb : y ≤ b := hy
          constructor <;> linarith
      have hrlt := hL.1 ⟨hx', hxc.le⟩ ⟨hx'.trans hxb, hbc.le⟩ hxb
      rw [rate, if_neg hx, if_pos hxc.le, ← EReal.coe_neg]
      exact liminf_of_band hrlt hrlt (hL.2.2.2 b ⟨hx'.trans hxb, hbc⟩)
        (hL.2.2.2 x ⟨hx', hxc⟩) hsub
    · simpa [rate, hc.not_ge, hL.2.1] using lower_at_center hc hL hR hG hxG
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG x hxG
      obtain ⟨a, ha, hax⟩ := exists_between
        (max_lt hcx (show x - ε < x by linarith))
      have hca := (le_max_left c (x - ε)).trans_lt ha
      have hxa := (le_max_right c (x - ε)).trans_lt ha
      have hsub : Ici a ⊆ G ∪ Ici x := by
        intro y hy
        by_cases hxy : x ≤ y
        · exact Or.inr hxy
        · refine Or.inl (hball ?_)
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hay : a ≤ y := hy
          constructor <;> linarith
      have hrlt := hR.1 (show c ≤ a from hca.le) (show c ≤ x from hcx.le) hax
      rw [rate, if_neg hx, if_neg hcx.not_ge, ← EReal.coe_neg]
      exact liminf_of_band hrlt hrlt (hR.2.2.2 a hca) (hR.2.2.2 x hcx) hsub
  · intro F _
    have hz : limsup (fun n => scaledLog n (μ (X n ⁻¹' F))) atTop ≤ 0 := by
      apply limsup_le_of_le (by isBoundedDefault)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hf : (μ (X n ⁻¹' F)).toReal ≤ Real.exp (-(n : ℝ) * 0) := by
        change μ.real (X n ⁻¹' F) ≤ Real.exp (-(n : ℝ) * 0)
        simpa only [mul_zero, Real.exp_zero] using
          (measureReal_le_one (μ := μ) (s := X n ⁻¹' F))
      simpa using scaledLog_le_of_real_le hn (measure_ne_top _ _) hf
    by_contra! h
    obtain ⟨s, hs₁, hs₂⟩ := EReal.exists_between_coe_real h
    let r : ℝ := -s
    have hr : 0 < r := by simpa [r] using hs₂.trans_le hz
    have hri : (r : EReal) < sInf (rate c L R '' F) := by
      simpa [r, EReal.coe_neg] using (EReal.neg_lt_neg_iff.mpr hs₁)
    obtain ⟨t, hrt, hti⟩ := EReal.exists_between_coe_real hri
    have hrt' : r < t := EReal.coe_lt_coe_iff.mp hrt
    have ht := hr.trans hrt'
    obtain ⟨a, ha, hla⟩ := hL.2.2.1 t ht
    obtain ⟨b, hb, hrb⟩ := hR.2.2.1 t ht
    have hsub : F ⊆ Iic a ∪ Ici b := by
      intro x hx
      by_contra! h
      have hinside : x ∈ Icc a b := ⟨le_of_lt (lt_of_not_ge (fun hax => h (Or.inl hax))),
        le_of_lt (lt_of_not_ge (fun hbx => h (Or.inr hbx)))⟩
      rw [← rate_level_pos hL hR ha hb hla hrb] at hinside
      exact hti.not_ge ((sInf_le (mem_image_of_mem _ hx)).trans hinside)
    obtain ⟨u, hru, hut⟩ := exists_between hrt'
    have hu : limsup (fun n => scaledLog n (μ (X n ⁻¹' F))) atTop ≤ ((-r : ℝ) : EReal) := by
      apply limsup_le_of_le (by isBoundedDefault)
      filter_upwards [(hL.2.2.2 a ha).1 u (by rwa [hla]),
        (hR.2.2.2 b hb).1 u (by rwa [hrb]), eventually_twice_exp_le hru,
        eventually_gt_atTop 0] with n hnA hnB heu hn
      apply scaledLog_le_of_real_le hn (measure_ne_top _ _)
      change μ.real (X n ⁻¹' F) ≤ Real.exp (-(n : ℝ) * r)
      have hsum : μ.real (X n ⁻¹' F) ≤ μ.real (X n ⁻¹' Iic a) + μ.real (X n ⁻¹' Ici b) :=
        (measureReal_mono (preimage_mono hsub)).trans (measureReal_union_le _ _)
      linarith
    exact hs₂.not_ge (by simpa [r] using hu)

private theorem ae_eventually_of_exp_bound {A : ℕ → Set Ω} {a : ℝ}
    (ha : 0 < a) (hA : ∀ᶠ n : ℕ in atTop, μ.real (A n) ≤ Real.exp (-(n : ℝ) * a)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ A n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  have hgeom : Summable (fun n : ℕ => Real.exp (-(n : ℝ) * a)) := by
    convert Real.summable_pow_mul_exp_neg_nat_mul 0 ha using 1
    ext n
    simp [mul_comm]
  have hs : Summable (fun n => μ.real (A n)) := by
    apply (summable_nat_add_iff N).1
    apply Summable.of_nonneg_of_le (f := fun n => Real.exp (-((n + N : ℕ) : ℝ) * a))
    · intro n
      exact ENNReal.toReal_nonneg
    · intro n
      exact hN (n + N) (Nat.le_add_left _ _)
    · exact (summable_nat_add_iff N).2 hgeom
  apply ae_eventually_notMem
  convert hs.tsum_ofReal_ne_top using 2
  ext n
  exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm

private theorem ae_tendsto_of_rates (hc : 0 < c) (hL : LeftRates μ X c L)
    (hR : RightRates μ X c R) : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 c) := by
  have hl : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 c →
      ∀ᶠ n in atTop, (q : ℝ) < X n ω := by
    apply ae_all_iff.2
    intro q
    by_cases hq : (q : ℝ) ∈ Ioo 0 c
    · obtain ⟨a, ha, hal⟩ := exists_between (left_pos hc hL hq)
      filter_upwards [ae_eventually_of_exp_bound ha ((hL.2.2.2 q hq).1 a hal)] with ω hω _
      exact hω.mono fun n hn => lt_of_not_ge hn
    · exact Eventually.of_forall fun _ h => (hq h).elim
  have hr : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) ∈ Ioi c →
      ∀ᶠ n in atTop, X n ω < (q : ℝ) := by
    apply ae_all_iff.2
    intro q
    by_cases hq : (q : ℝ) ∈ Ioi c
    · obtain ⟨a, ha, har⟩ := exists_between (right_pos hR hq)
      filter_upwards [ae_eventually_of_exp_bound ha ((hR.2.2.2 q hq).1 a har)] with ω hω _
      exact hω.mono fun n hn => lt_of_not_ge hn
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hl, hr] with ω hωL hωR
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨a, ha, hac⟩ := exists_rat_btwn (max_lt hc (by linarith : c - ε < c))
  obtain ⟨b, hcb, hb⟩ := exists_rat_btwn (show c < c + ε by linarith)
  have ha0 := (le_max_left 0 (c - ε)).trans_lt ha
  have hca := (le_max_right 0 (c - ε)).trans_lt ha
  filter_upwards [hωL a ⟨ha0, hac⟩, hωR b hcb] with n hnL hnR
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

private theorem exponentialRate_continuousOn : ContinuousOn exponentialRate (Ioi 0) := by
  exact (continuousOn_id.sub continuousOn_const).sub
    (Real.continuousOn_log.mono fun x hx => hx.ne')

private theorem hasDerivAt_exponentialRate {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt exponentialRate (1 - x⁻¹) x :=
  ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx)

private theorem exponentialRate_left : StrictAntiOn exponentialRate (Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (exponentialRate_continuousOn.mono Ioc_subset_Ioi_self)
  intro x hx
  rw [interior_Ioc] at hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  rw [(hasDerivAt_exponentialRate hx0.ne').deriv, sub_neg]
  exact (one_lt_inv₀ hx0).2 hx1

private theorem exponentialRate_right : StrictMonoOn exponentialRate (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (exponentialRate_continuousOn.mono fun x hx => (show (0 : ℝ) < x from zero_lt_one.trans_le hx))
  intro x hx
  rw [interior_Ici] at hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  rw [(hasDerivAt_exponentialRate hx0.ne').deriv, sub_pos]
  exact (inv_lt_one₀ hx0).2 hx1

private theorem exponentialRate_one : exponentialRate 1 = 0 := by
  simp [exponentialRate]

private theorem exponentialRate_left_levels (r : ℝ) (hr : 0 < r) :
    ∃ x ∈ Ioo 0 1, exponentialRate x = r := by
  let a := Real.exp (-(r + 2))
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hra : r ≤ exponentialRate a := by
    dsimp [exponentialRate, a]
    rw [Real.log_exp]
    linarith
  have hsub : Icc a 1 ⊆ Ioi 0 := fun x hx => ha0.trans_le hx.1
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc' ha1.le
    (exponentialRate_continuousOn.mono hsub) (show r ∈ Icc (exponentialRate 1)
      (exponentialRate a) from ⟨exponentialRate_one ▸ hr.le, hra⟩)
  have hx1 : x < 1 := lt_of_le_of_ne hx.2 (by
    intro h
    rw [h, exponentialRate_one] at hxr
    exact hr.ne' hxr.symm)
  exact ⟨x, ⟨ha0.trans_le hx.1, hx1⟩, hxr⟩

private theorem exponentialRate_right_levels (r : ℝ) (hr : 0 < r) :
    ∃ x ∈ Ioi 1, exponentialRate x = r := by
  let y := r + 2
  let b := 2 * y
  have hy : 0 < y := by dsimp [y]; linarith
  have hb : 1 < b := by dsimp [b, y]; linarith
  have hlog : Real.log b ≤ y := by
    rw [show b = 2 * y from rfl, Real.log_mul (by norm_num) hy.ne']
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    have h := Real.log_le_sub_one_of_pos hy
    linarith
  have hrb : r ≤ exponentialRate b := by
    dsimp [exponentialRate, b, y] at *
    linarith
  have hsub : Icc 1 b ⊆ Ioi 0 := fun x hx => zero_lt_one.trans_le hx.1
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc hb.le
    (exponentialRate_continuousOn.mono hsub) (show r ∈ Icc (exponentialRate 1)
      (exponentialRate b) from ⟨exponentialRate_one ▸ hr.le, hrb⟩)
  have hx1 : 1 < x := lt_of_le_of_ne hx.1 (by
    intro h
    rw [← h, exponentialRate_one] at hxr
    exact hr.ne' hxr.symm)
  exact ⟨x, hx1, hxr⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_225299.main := by
  intro h1 h2 h3 d hd Ω _ μ _ weight hi hw
  by_cases hd1 : d = 1
  · subst d
    obtain ⟨hl, hr⟩ := h3 Ω μ weight hi (by simpa using hw)
    have hL : LeftRates μ (minAverage weight) 1 exponentialRate :=
      ⟨exponentialRate_left, exponentialRate_one, exponentialRate_left_levels, hl⟩
    have hR : RightRates μ (minAverage weight) 1 exponentialRate :=
      ⟨exponentialRate_right, exponentialRate_one, exponentialRate_right_levels, hr⟩
    exact ⟨rate 1 exponentialRate exponentialRate, 1, good_rate zero_lt_one hL hR,
      ldp_of_rates zero_lt_one hL hR, ae_tendsto_of_rates zero_lt_one hL hR⟩
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨hc, L, hL⟩ := h1 d hd2 Ω μ weight hi hw
    let c := center μ weight
    let R := fun x : ℝ => x - c
    have hR : RightRates μ (minAverage weight) c R := by
      refine ⟨fun x _ y _ hxy => sub_lt_sub_right hxy c, sub_self c, ?_,
        h2 d hd2 Ω μ weight hi hw⟩
      intro r hr
      have hcr : c < c + r := by linarith
      exact ⟨c + r, hcr, by dsimp [R]; ring⟩
    exact ⟨rate c L R, c, good_rate hc hL hR, ldp_of_rates hc hL hR,
      ae_tendsto_of_rates hc hL hR⟩

end OMA.R_mo_225299_R1
