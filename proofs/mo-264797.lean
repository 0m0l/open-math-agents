import OMAStatements.S_mo_264797

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace OMA.S_mo_264797

structure Shape (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  bounds : ∀ x, F x ∈ Icc (0 : ℝ) 1
  zero : ∀ x < 0, F x = 0

lemma shape_of_cdf {F : ℝ → ℝ} (h : IsSupportedCDF F) : Shape F := by
  obtain ⟨μ, hμ, hz, rfl⟩ := h
  refine ⟨monotone_cdf μ, fun x => ⟨cdf_nonneg μ x, cdf_le_one μ x⟩, ?_⟩
  intro x hx
  have hnull : μ (Iic x) = 0 := measure_mono_null (fun y hy => lt_of_le_of_lt hy hx) hz
  simp [cdf_eq_real, Measure.real, hnull]

lemma cdf_of_shape {F : ℝ → ℝ} (h : Shape F) (ht : Tendsto F atTop (𝓝 1))
    (hr : ∀ x, ContinuousWithinAt F (Ici x) x) : IsSupportedCDF F := by
  let f : StieltjesFunction ℝ := ⟨F, h.mono, hr⟩
  have hb : Tendsto (⇑f) atBot (𝓝 0) := tendsto_nhds_of_eventually_eq
    (eventually_atBot.2 ⟨-1, fun x hx => h.zero x (by linarith)⟩)
  have hl : Function.leftLim (⇑f) 0 = 0 := by
    apply leftLim_eq_of_tendsto
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with x hx
    exact h.zero x hx
  refine ⟨f.measure, f.isProbabilityMeasure hb ht, ?_, ?_⟩
  · rw [f.measure_Iio hb, hl, sub_zero, ENNReal.ofReal_zero]
  · exact congrArg (fun s : StieltjesFunction ℝ => ⇑s) (cdf_measure_stieltjesFunction f hb ht).symm

noncomputable def conv (g F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, F (x - y) * g y

lemma conv_eq {g F : ℝ → ℝ} (hz : ∀ x < 0, F x = 0)
    (hg : ∀ᵐ y ∂volume, y < 0 → g y = 0) (x : ℝ) :
    conv g F x = ∫ y in Icc 0 x, F (x - y) * g y := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  by_cases hm : y ∈ Icc 0 x
  · simp [hm]
  · rw [indicator_of_notMem hm]
    by_cases h : y < 0
    · simp [hy h]
    · have hxy : x < y := lt_of_not_ge (fun hle => hm ⟨le_of_not_gt h, hle⟩)
      simp [hz _ (sub_neg.mpr hxy)]

lemma conv_bound {g F : ℝ → ℝ} (hg : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ∀ᵐ y ∂volume, ‖F (x - y) * g y‖ ≤ g y := by
  filter_upwards [hg] with y hy
  rcases hF (x - y) with ⟨ha, hb⟩
  rw [Real.norm_of_nonneg (mul_nonneg ha hy)]
  simpa using mul_le_mul_of_nonneg_right hb hy

lemma conv_meas {g F : ℝ → ℝ} (hg : Integrable g) (hF : Monotone F) (x : ℝ) :
    AEStronglyMeasurable (fun y => F (x - y) * g y) volume :=
  (hF.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
    hg.aestronglyMeasurable

lemma conv_int {g F : ℝ → ℝ} (hg : Integrable g) (hn : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hF : Shape F) (x : ℝ) : Integrable (fun y => F (x - y) * g y) :=
  hg.mono' (conv_meas hg hF.mono x) (conv_bound hn hF.bounds x)

lemma conv_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ℝ → ℝ} (hg : Integrable g) (hn : ∀ᵐ y ∂volume, 0 ≤ g y)
    {A : ι → ℝ → ℝ} {X : ι → ℝ} {B : ℝ → ℝ}
    (ha : ∀ i, Shape (A i))
    (ht : ∀ᵐ y ∂volume, Tendsto (fun i => A i (X i - y)) l (𝓝 (B y))) :
    Tendsto (fun i => conv g (A i) (X i)) l (𝓝 (∫ y, B y * g y)) := by
  exact tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun i => conv_meas hg (ha i).mono (X i))
    (Eventually.of_forall fun i => conv_bound hn (ha i).bounds (X i)) hg
    (ht.mono fun y hy => hy.mul_const (g y))

lemma conv_top {g F : ℝ → ℝ} (hg : Integrable g) (hn : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hm : (∫ y, g y) = 1) (hF : Shape F)
    {L : ℝ} (ht : Tendsto F atTop (𝓝 L)) : Tendsto (conv g F) atTop (𝓝 L) := by
  have hs (y : ℝ) : Tendsto (fun x : ℝ => x - y) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b + y, ?_⟩
    intro x hx
    exact le_sub_iff_add_le.mpr hx
  have H := conv_limit (l := (atTop : Filter ℝ)) hg hn
    (A := fun _ : ℝ => F) (X := id) (B := fun _ => L)
    (fun _ => hF) (Eventually.of_forall fun y => ht.comp (hs y))
  simpa [integral_const_mul, hm] using H

lemma conv_cont {g F : ℝ → ℝ} (hg : Integrable g) (hn : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hF : Shape F) : Continuous (conv g F) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply conv_limit hg hn (A := fun _ : ℝ => F) (X := id) (B := fun y => F (x - y))
    (fun _ => hF)
  have hc := hF.mono.countable_not_continuousAt.preimage (f := fun y => x - y)
    (by intro a b hab; linarith)
  filter_upwards [hc.ae_notMem volume] with y hy
  have hy' : ContinuousAt F (x - y) := not_not.mp hy
  exact hy'.tendsto.comp (continuous_id.sub continuous_const).continuousAt.tendsto

lemma conv_mono {g F G : ℝ → ℝ} (hg : Integrable g) (hn : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hf : Shape F) (hG : Shape G) {x z : ℝ}
    (h : ∀ y, F (x - y) ≤ G (z - y)) : conv g F x ≤ conv g G z := by
  apply integral_mono_ae (conv_int hg hn hf x) (conv_int hg hn hG z)
  filter_upwards [hn] with y hy using mul_le_mul_of_nonneg_right (h y) hy

lemma conv_le_self {g F : ℝ → ℝ} (hg : Integrable g) (hn : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hz : ∀ᵐ y ∂volume, y < 0 → g y = 0) (hm : (∫ y, g y) = 1)
    (hf : Shape F) (x : ℝ) : conv g F x ≤ F x := by
  calc
    conv g F x ≤ ∫ y, F x * g y := by
      apply integral_mono_ae (conv_int hg hn hf x) (hg.const_mul _)
      filter_upwards [hn, hz] with y hy hyz
      by_cases h : y < 0
      · simp [hyz h]
      · exact mul_le_mul_of_nonneg_right (hf.mono (sub_le_self _ (le_of_not_gt h))) hy
    _ = F x := by rw [integral_const_mul, hm, mul_one]

noncomputable def extendZero (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then f x else 0

lemma extend_shape {f : ℝ → ℝ} (hf : Monotone f) (hb : ∀ x ≥ 0, f x ∈ Icc (0 : ℝ) 1) :
    Shape (extendZero f) := by
  refine ⟨?_, ?_, fun x hx => if_neg (not_le_of_gt hx)⟩
  · intro x z hxz
    by_cases hx : 0 ≤ x
    · simpa only [extendZero, if_pos hx, if_pos (hx.trans hxz)] using hf hxz
    · by_cases hz : 0 ≤ z
      · simpa only [extendZero, if_neg hx, if_pos hz] using (hb z hz).1
      · simp [extendZero, hx, hz]
  · intro x
    by_cases hx : 0 ≤ x
    · simpa [extendZero, hx] using hb x hx
    · simp [extendZero, hx]

lemma extend_right {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    ContinuousWithinAt (extendZero f) (Ici x) x := by
  by_cases hx : 0 ≤ x
  · refine hf.continuousAt.continuousWithinAt.congr ?_ (if_pos hx)
    intro z hz
    exact if_pos (hx.trans hz)
  · have hneg := lt_of_not_ge hx
    change Tendsto (extendZero f) (𝓝[Ici x] x) (𝓝 (extendZero f x))
    rw [show extendZero f x = 0 from if_neg hx]
    apply tendsto_nhds_of_eventually_eq
    have h : ∀ᶠ z in 𝓝[Ici x] x, z < 0 := nhdsWithin_le_nhds (Iio_mem_nhds hneg)
    exact h.mono fun z hz => if_neg (not_le_of_gt hz)

lemma extend_top {f : ℝ → ℝ} {c : ℝ} (h : Tendsto f atTop (𝓝 c)) :
    Tendsto (extendZero f) atTop (𝓝 c) := by
  apply h.congr'
  exact eventually_atTop.2 ⟨0, fun x hx => (if_pos hx).symm⟩

noncomputable def response (η : ℝ) (v : ℝ) : ℝ := Real.exp (-η * (1 - v))

lemma response_cont (η : ℝ) : Continuous (response η) := by
  unfold response
  fun_prop

lemma response_mono {η : ℝ} (hη : 0 ≤ η) : Monotone (response η) := by
  intro x y hxy
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (sub_le_sub_left hxy 1) (neg_nonpos.mpr hη)

noncomputable def step (η : ℝ) (g F : ℝ → ℝ) : ℝ → ℝ :=
  extendZero (response η ∘ conv g F)

lemma step_rhs {η : ℝ} {g F : ℝ → ℝ} (hf : Shape F)
    (hz : ∀ᵐ y ∂volume, y < 0 → g y = 0) {x : ℝ} (hx : 0 ≤ x) :
    step η g F x = equationRhs η g F x := by
  simp [step, extendZero, hx, response, conv_eq hf.zero hz x, equationRhs]

lemma step_shape {η : ℝ} {g F : ℝ → ℝ} (hη : 0 ≤ η) (hg : Integrable g)
    (hn : ∀ᵐ y ∂volume, 0 ≤ g y) (hz : ∀ᵐ y ∂volume, y < 0 → g y = 0)
    (hm : (∫ y, g y) = 1) (hf : Shape F) : Shape (step η g F) := by
  refine extend_shape ((response_mono hη).comp ?_) ?_
  · intro x z hxz
    exact conv_mono hg hn hf hf (fun y => hf.mono (sub_le_sub_right hxz y))
  · intro x _
    exact ⟨(Real.exp_pos _).le, (response_mono hη
      ((conv_le_self hg hn hz hm hf x).trans (hf.bounds x).2)).trans (by simp [response])⟩

lemma step_order {η : ℝ} {g F G : ℝ → ℝ} (hη : 0 ≤ η) (hg : Integrable g)
    (hn : ∀ᵐ y ∂volume, 0 ≤ g y) (hf : Shape F) (hG : Shape G)
    (h : ∀ x, F x ≤ G x) (x : ℝ) : step η g F x ≤ step η g G x := by
  by_cases hx : 0 ≤ x
  · simpa only [step, extendZero, if_pos hx, Function.comp_apply] using
      response_mono hη (conv_mono hg hn hf hG (fun y => h (x - y)))
  · simp [step, extendZero, hx]

lemma step_top {η : ℝ} {g F : ℝ → ℝ} (hg : Integrable g)
    (hn : ∀ᵐ y ∂volume, 0 ≤ g y) (hm : (∫ y, g y) = 1) (hf : Shape F)
    {L : ℝ} (ht : Tendsto F atTop (𝓝 L)) :
    Tendsto (step η g F) atTop (𝓝 (response η L)) :=
  extend_top (((response_cont η).tendsto L).comp (conv_top hg hn hm hf ht))

lemma necessary {η : ℝ} {g F : ℝ → ℝ} (hg : Integrable g)
    (hn : ∀ᵐ y ∂volume, 0 ≤ g y) (hz : ∀ᵐ y ∂volume, y < 0 → g y = 0)
    (hm : (∫ y, g y) = 1) (hs : IsSolution η g F) : η ∈ Icc (0 : ℝ) 1 := by
  have hf := shape_of_cdf hs.1
  have hv : F 0 = Real.exp (-η) := by simpa [equationRhs] using hs.2 0 le_rfl
  have hη : 0 ≤ η := by
    have hh := (hf.bounds 0).2
    rw [hv, Real.exp_le_one_iff] at hh
    exact neg_nonpos.mp hh
  refine ⟨hη, ?_⟩
  by_contra! hlarge
  obtain ⟨t, ht, ht'⟩ := exists_between hlarge
  let r := t / η
  have hη' : 0 < η := by linarith
  have hr : 0 < r := div_pos (by linarith) hη'
  have hr' : r < 1 := (div_lt_one hη').mpr ht'
  have hrt : η * r = t := by dsimp [r]; field_simp
  have hsmall : response η r < r := by
    unfold response
    have he := Real.add_one_le_exp (η * (1 - r))
    have hprod : 0 < (η * r - 1) * (1 - r) := mul_pos (by linarith) (by linarith)
    have H : 1 < (η * (1 - r) + 1) * r := by nlinarith only [hprod]
    rw [neg_mul, Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _), mul_comm]
    exact H.trans_le (mul_le_mul_of_nonneg_right he hr.le)
  have h0 : F 0 ≤ r := by
    calc
      F 0 = response η 0 := by simpa [response] using hv
      _ ≤ response η r := response_mono hη hr.le
      _ ≤ r := hsmall.le
  have heq (x : ℝ) (hx : 0 ≤ x) : F x = response η (conv g F x) := by
    rw [hs.2 x hx, equationRhs, response, conv_eq hf.zero hz x]
  have htF : Tendsto F atTop (𝓝 1) := by
    obtain ⟨μ, _, _, rfl⟩ := hs.1
    exact tendsto_cdf_atTop μ
  obtain ⟨b, hb, hbr⟩ : ∃ b : ℝ, 0 ≤ b ∧ r ≤ F b := by
    have H : ∀ᶠ b in atTop, F b ∈ Ioi r := htF (Ioi_mem_nhds hr')
    exact ((eventually_ge_atTop (0 : ℝ)).and H).exists.imp fun b hb => ⟨hb.1, le_of_lt hb.2⟩
  have hc : ContinuousOn F (Icc 0 b) :=
    (((response_cont η).comp (conv_cont hg hn hf)).continuousOn).congr (fun x hx => heq x hx.1)
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc hb hc ⟨h0, hbr⟩
  have hle := (response_mono hη (conv_le_self hg hn hz hm hf x))
  rw [← heq x hx.1, hxr] at hle
  exact (not_lt_of_ge hle) hsmall

noncomputable def iteration (η : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => extendZero (fun _ => 1)
  | n + 1 => step η g (iteration η g n)

lemma sufficient {η : ℝ} {g : ℝ → ℝ} (hg : Integrable g)
    (hn : ∀ᵐ y ∂volume, 0 ≤ g y) (hz : ∀ᵐ y ∂volume, y < 0 → g y = 0)
    (hm : (∫ y, g y) = 1) (hη : η ∈ Icc (0 : ℝ) 1) :
    ∃ F : ℝ → ℝ, IsSolution η g F ∧
      (∀ n, IsSupportedCDF (iteration η g n)) ∧
      ∀ x : ℝ, Tendsto (fun n => iteration η g n x) atTop (𝓝 (F x)) := by
  let A := iteration η g
  have ha (n : ℕ) : Shape (A n) := by
    induction n with
    | zero => exact extend_shape (fun _ _ _ => le_rfl) (by simp)
    | succ n ih => exact step_shape hη.1 hg hn hz hm ih
  have had (n : ℕ) (x : ℝ) : A (n + 1) x ≤ A n x := by
    induction n generalizing x with
    | zero =>
      by_cases hx : 0 ≤ x
      · simpa [A, iteration, extendZero, hx] using (ha 1).bounds x |>.2
      · rw [(ha 1).zero x (lt_of_not_ge hx), (ha 0).zero x (lt_of_not_ge hx)]
    | succ n ih => exact step_order hη.1 hg hn (ha (n + 1)) (ha n) ih x
  let F (x : ℝ) := ⨅ n, A n x
  have hl (x : ℝ) : Tendsto (fun n => A n x) atTop (𝓝 (F x)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le (fun n => had n x))
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (ha n).bounds x |>.1⟩
  have hF : Shape F := by
    refine ⟨?_, ?_, ?_⟩
    · intro x z hxz
      exact le_of_tendsto_of_tendsto' (hl x) (hl z) (fun n => (ha n).mono hxz)
    · intro x
      exact ⟨ge_of_tendsto' (hl x) (fun n => (ha n).bounds x |>.1),
        le_of_tendsto' (hl x) (fun n => (ha n).bounds x |>.2)⟩
    · intro x hx
      exact tendsto_nhds_unique (hl x) (tendsto_nhds_of_eventually_eq
        (Eventually.of_forall fun n => (ha n).zero x hx))
  have hfix : F = step η g F := by
    funext x
    by_cases hx : 0 ≤ x
    · have hc : Tendsto (fun n => conv g (A n) x) atTop (𝓝 (conv g F x)) :=
        conv_limit hg hn (X := fun _ => x) ha (Eventually.of_forall fun y => hl (x - y))
      have hresp := ((response_cont η).tendsto (conv g F x)).comp hc
      have hshift : Tendsto (fun n => A (n + 1) x) atTop (𝓝 (F x)) :=
        (hl x).comp (tendsto_add_atTop_nat 1)
      have hh : Tendsto (fun n => A (n + 1) x) atTop (𝓝 (step η g F x)) := by
        change Tendsto (fun n => step η g (A n) x) atTop (𝓝 (step η g F x))
        simpa only [step, extendZero, if_pos hx, Function.comp_def] using hresp
      exact tendsto_nhds_unique hshift hh
    · rw [hF.zero x (lt_of_not_ge hx)]
      exact (if_neg hx).symm
  let L := ⨆ x, F x
  have htop : Tendsto F atTop (𝓝 L) := tendsto_atTop_ciSup hF.mono
    ⟨1, by rintro _ ⟨x, rfl⟩; exact (hF.bounds x).2⟩
  have hLle : L ≤ 1 := le_of_tendsto' htop (fun x => (hF.bounds x).2)
  have hLfix : L = response η L := tendsto_nhds_unique htop
    ((step_top hg hn hm hF htop).congr' (Eventually.of_forall fun x => (congrFun hfix x).symm))
  have hL : L = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne hLle hne
    have hex : L < Real.exp (-(1 - L)) := by
      have H := Real.one_sub_lt_exp_neg (x := 1 - L) (by linarith)
      simpa using H
    have hcompare : Real.exp (-(1 - L)) ≤ response η L := by
      apply Real.exp_le_exp.mpr
      change -(1 - L) ≤ -η * (1 - L)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hη.2) (sub_nonneg.mpr hlt.le)]
    exact (ne_of_lt (hex.trans_le hcompare)) hLfix
  have hAtop (n : ℕ) : Tendsto (A n) atTop (𝓝 1) := by
    induction n with
    | zero => exact extend_top tendsto_const_nhds
    | succ n ih =>
      change Tendsto (step η g (A n)) atTop (𝓝 1)
      simpa only [response, sub_self, mul_zero, Real.exp_zero] using (step_top (η := η) hg hn hm (ha n) ih)
  refine ⟨F, ⟨cdf_of_shape hF (hL ▸ htop) ?_, ?_⟩, ?_, hl⟩
  · intro x
    rw [hfix]
    exact extend_right ((response_cont η).comp (conv_cont hg hn hF)) x
  · intro x hx
    exact (congrFun hfix x).trans (step_rhs hF hz hx)
  · intro n
    apply cdf_of_shape (ha n) (hAtop n)
    cases n with
    | zero => exact extend_right continuous_const
    | succ n => exact extend_right ((response_cont η).comp (conv_cont hg hn (ha n)))

end OMA.S_mo_264797

open OMA.S_mo_264797 in
theorem OMA.solution : type_of% @OMA.S_mo_264797.main := by
  intro η g hg hn hz hm
  refine ⟨fun ⟨F, hF⟩ => necessary hg hn hz hm hF, ?_⟩
  intro hη
  obtain ⟨F, hf, ha, hl⟩ := sufficient hg hn hz hm hη
  refine ⟨F, iteration η g, hf, ha, ?_, ?_, fun x _ => hl x⟩
  · intro x hx
    exact if_pos hx
  · intro n x hx
    exact step_rhs (shape_of_cdf (ha n)) hz hx