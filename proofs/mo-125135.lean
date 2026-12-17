import OMAStatements.S_mo_125135

-- Problem: Result like Brezis-Kato Lemma for Biharmonic equation.
-- Upstream: formal-conjectures statements/mo-125135.lean:0 (declaration OMA.S_mo_125135.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open MeasureTheory
open scoped ENNReal
open OMA.S_mo_125135

namespace OMA.Mo125135

private theorem restrictedVolume_isFiniteMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : Bornology.IsBounded S) :
    IsFiniteMeasure (restrictedVolume S) := by
  rw [restrictedVolume, isFiniteMeasure_restrict]
  exact hS.measure_lt_top.ne

private theorem local_memLp_of_le_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u : E → ℝ} (hΩopen : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (hu2 : MemLp u 2 (restrictedVolume Ω)) {q : ℝ} (hq : q ≤ 2) :
    LocallyMemLpIn Ω q u := by
  intro x hx
  refine ⟨Ω, hΩopen, hx, Set.Subset.rfl, ?_⟩
  have : IsFiniteMeasure (restrictedVolume Ω) := restrictedVolume_isFiniteMeasure hΩbdd
  have hqle : ENNReal.ofReal q ≤ (2 : ℝ≥0∞) := by
    have : ENNReal.ofReal q ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hq
    simpa using this
  exact hu2.mono_exponent hqle

open Filter Set Metric
open scoped Topology ContDiff

private theorem lp_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) : lpNorm f p μ ≤ lpNorm g p μ := by
  rw [← toReal_eLpNorm hf, ← toReal_eLpNorm hg.1]
  exact ENNReal.toReal_mono hg.2.ne (eLpNorm_mono_ae_real h)

-- Upgrade the integrability of a subsolution by successive upper bounds.
private theorem lp_lift {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) (hq : 1 ≤ q)
    {u b : α → ℝ} (hu : MemLp u p μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hb : MemLp b q μ) (hb0 : ∀ᵐ x ∂μ, 0 ≤ b x)
    (T : (α → ℝ) → α → ℝ)
    (hT : ∀ r ∈ ({p, q} : Set ℝ≥0∞), ∀ f, MemLp f r μ →
      MemLp (T f) r μ ∧ lpNorm (T f) r μ ≤ lpNorm f r μ / 2 ∧ ∀ᵐ x ∂μ, 0 ≤ T f x)
    (hle : ∀ g, MemLp g q μ → ∀ᵐ x ∂μ, u x ≤ b x + T g x + T (u - g) x) :
    MemLp u q μ := by
  have aux (n : ℕ) : ∃ g : α → ℝ, MemLp g q μ ∧ lpNorm g q μ ≤ 2 * lpNorm b q μ ∧
      lpNorm (g - u) p μ ≤ (1 / 2 : ℝ) ^ n * lpNorm u p μ := by
    induction n with
    | zero => exact ⟨0, MemLp.zero, by simp [lpNorm_nonneg], by simp⟩
    | succ n ih =>
      obtain ⟨g, hg, hgn, hge⟩ := ih
      obtain ⟨ht, htn, ht0⟩ := hT q (by simp) g hg
      obtain ⟨hr, hrn, hr0⟩ := hT p (by simp) (u - g) (hu.sub (hg.mono_exponent hpq))
      let v := fun x => min (u x) ((b + T g) x)
      have vm : AEStronglyMeasurable v μ :=
        (continuous_fst.min continuous_snd).comp_aestronglyMeasurable
          (hu.1.prodMk (hb.add ht).1)
      have vl : ∀ᵐ x ∂μ, ‖v x‖ ≤ (b + T g) x := by
        filter_upwards [hu0, hb0, ht0] with x h1 h2 h3
        have hx : 0 ≤ v x := le_min h1 (add_nonneg h2 h3)
        rw [Real.norm_of_nonneg hx]
        exact min_le_right _ _
      refine ⟨v, (hb.add ht).mono' vm vl, ?_, ?_⟩
      · refine (lp_mono_ae vm (hb.add ht) vl).trans ((lpNorm_add_le hb hq).trans ?_)
        linarith
      · have ve : ∀ᵐ x ∂μ, ‖(v - u) x‖ ≤ T (u - g) x := by
          filter_upwards [hle g hg, hr0] with x hx hx0
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
          dsimp [v]
          rw [neg_sub, sub_le_comm]
          exact le_min (sub_le_self _ hx0) (by linarith)
        refine (lp_mono_ae (vm.sub hu.1) hr ve).trans (hrn.trans ?_)
        rw [lpNorm_sub_comm, pow_succ]
        linarith
  choose g hg hbnd he using aux
  refine ⟨hu.1, lt_of_le_of_lt (eLpNorm_le_of_tendstoInMeasure
    (C := ENNReal.ofReal (2 * lpNorm b q μ)) (u := atTop) (f := g) ?_ ?_ (fun n => (hg n).1))
    ENNReal.ofReal_lt_top⟩
  · filter_upwards with n
    rw [← ofReal_lpNorm (hg n)]
    exact ENNReal.ofReal_le_ofReal (hbnd n)
  · apply tendstoInMeasure_of_tendsto_eLpNorm hp (fun n => (hg n).1) hu.1
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (lpNorm u p μ)
    simp only [zero_mul] at hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hz) (fun _ => bot_le) ?_
    intro n
    dsimp only
    rw [← ofReal_lpNorm (((hg n).mono_exponent hpq).sub hu)]
    exact ENNReal.ofReal_le_ofReal (he n)

-- A form of Young's inequality adapted to the critical fractional integral.
private theorem young_half {A B H a b c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha' : a < 1) (hb' : b < 1)
    (hs : a + b + c = 2) (hle : B ≤ A) :
    A ^ a * B ^ b * H ^ c ≤ A * B + min (A ^ (a + b) * H ^ c) (A ^ a * H ^ (b + c)) := by
  by_cases hh : H ≤ B
  · have hc' : c = (1 - a) + (1 - b) := by linarith
    calc
      _ = A ^ a * B ^ b * (H ^ (1-a) * H ^ (1-b)) := by
        rw [← Real.rpow_add_of_nonneg hH (by linarith) (by linarith), ← hc']
      _ ≤ A ^ a * B ^ b * (A ^ (1-a) * B ^ (1-b)) := by
        have := hh.trans hle
        gcongr
      _ = A * B := by
        rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg hA ha.le (by linarith),
          ← Real.rpow_add_of_nonneg hB hb.le (by linarith)]
        simp
      _ ≤ _ := le_add_of_nonneg_right (le_min (by positivity) (by positivity))
  · have hbh := le_of_not_ge hh
    refine le_add_of_nonneg_of_le (mul_nonneg hA hB) (le_min ?_ ?_)
    · rw [Real.rpow_add_of_nonneg hA ha.le hb.le]
      gcongr
    · rw [Real.rpow_add_of_nonneg hH hb.le hc.le, ← mul_assoc]
      gcongr

private theorem young_kernel {A B H a b c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha' : a < 1) (hb' : b < 1)
    (hs : a + b + c = 2) :
    A ^ a * B ^ b * H ^ c ≤ A * B + min (A ^ (a + b) * H ^ c) (A ^ a * H ^ (b + c)) +
      min (B ^ (b + a) * H ^ c) (B ^ b * H ^ (a + c)) := by
  rcases le_total B A with h | h
  · exact (young_half hA hB hH ha hb hc ha' hb' hs h).trans
      (le_add_of_nonneg_right (le_min (by positivity) (by positivity)))
  · rw [mul_comm (A ^ a), mul_comm A B, add_right_comm]
    exact (young_half hB hA hH hb ha hc hb' ha' (by linarith) h).trans
      (le_add_of_nonneg_right (le_min (by positivity) (by positivity)))

section Potentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def dimR (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] := (Module.finrank ℝ E : ℝ)

private noncomputable def ker (c : ℝ) (z : E) : ℝ := ‖z‖ ^ (-dimR E * c)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ker_nn (c : ℝ) (z : E) : 0 ≤ ker c z :=
  Real.rpow_nonneg (norm_nonneg _) _

private noncomputable def profile (c d : ℝ) (z : E) := min (ker c z) (ker d z)

private theorem profile_int (hn : 0 < dimR E) {c d : ℝ} (hc : c < 1) (hd : 1 < d) :
    Integrable (profile c d : E → ℝ) := by
  have hN : 0 < Module.finrank ℝ E := by unfold dimR at hn; exact_mod_cast hn
  have : Nontrivial E := Module.finrank_pos_iff.mp hN
  let v := fun t : ℝ => min (t ^ (-dimR E * c)) (t ^ (-dimR E * d))
  apply (integrable_fun_norm_addHaar volume (f := v)).mpr
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  have bd (t : ℝ) (ht : 0 < t) (e : ℝ) (he : v t ≤ t ^ (-dimR E * e)) :
      ‖t ^ (Module.finrank ℝ E - 1) • v t‖ ≤ t ^ (dimR E - 1 - dimR E * e) := by
    have hv : 0 ≤ v t := le_min (by positivity) (by positivity)
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ t ^ (Module.finrank ℝ E - 1) * t ^ (-dimR E * e) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht, Nat.cast_sub hN, Nat.cast_one]
        unfold dimR
        ring_nf
  constructor
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (zero_lt_one : (0 : ℝ) < 1)).2
      (show -1 < dimR E - 1 - dimR E * c by nlinarith)
    refine h.mono' (by unfold v; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      bd t ht.1 c (min_le_left _ _)
  · have h := integrableOn_Ioi_rpow_of_lt (show dimR E - 1 - dimR E * d < -1 by nlinarith)
      (zero_lt_one : (0 : ℝ) < 1)
    refine h.mono' (by unfold v; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      bd t (lt_trans zero_lt_one ht) d (min_le_right _ _)

private noncomputable def major (a b c A : ℝ) (z : E) : ℝ :=
  min (A ^ (a + b) * ker c z) (A ^ a * ker (b + c) z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem major_nn {A : ℝ} (ha : 0 ≤ A) (a b c : ℝ) (z : E) :
    0 ≤ major a b c A z :=
  le_min (mul_nonneg (Real.rpow_nonneg ha _) (ker_nn ..))
    (mul_nonneg (Real.rpow_nonneg ha _) (ker_nn ..))

private theorem major_integral (hn : 0 < dimR E) {a b c A : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a < 1) (hc : c < 1) (hs : a + b + c = 2) (hA : 0 ≤ A) :
    Integrable (major a b c A : E → ℝ) ∧
    (∫ z : E, major a b c A z) = A * ∫ z : E, profile c (b + c) z := by
  rcases hA.eq_or_lt with h|hA
  · subst A
    have ez : (major a b c 0 : E → ℝ) = 0 := by
      funext x
      simp [major, Real.zero_rpow ha.ne', Real.zero_rpow (add_pos ha hb).ne']
    simp [ez]
  let R := A ^ (dimR E)⁻¹
  have hr : 0 < R := by unfold R; positivity
  have hrpow : R ^ Module.finrank ℝ E = A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_inv_rpow hA.le hn.ne'
  have hk (t : ℝ) (z : E) : A ^ 2 * ker t (R • z) = A ^ (2 - t) * ker t z := by
    unfold ker
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _),
      ← mul_assoc]
    congr 1
    unfold R
    rw [← Real.rpow_mul hA.le, ← Real.rpow_two A, ← Real.rpow_add hA]
    congr 1
    field_simp
    ring
  have he : (major a b c A : E → ℝ) = fun z => A ^ 2 * profile c (b+c) (R • z) := by
    funext z
    unfold profile major
    rw [mul_min_of_nonneg _ _ (sq_nonneg A), hk, hk, show 2 - c = a + b by linarith,
      show 2 - (b + c) = a by linarith]
  rw [he]
  refine ⟨((profile_int hn hc (show 1 < b+c by linarith)).comp_smul hr.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ R (hR := hr.le),
    hrpow, smul_eq_mul]
  field_simp

variable {μ : Measure E} [IsFiniteMeasure μ]

private theorem major_prod (hn : 0 < dimR E) (hμ : μ ≤ volume)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : a < 1) (hc : c < 1)
    (hs : a + b + c = 2) {F : E → ℝ} (hF : Integrable F μ) (hF0 : ∀ x, 0 ≤ F x) :
    Integrable (fun z : E × E => major a b c (F z.1) (z.2 - z.1)) (μ.prod μ) ∧
    (∫ z : E × E, major a b c (F z.1) (z.2 - z.1) ∂μ.prod μ) ≤
      (∫ x, F x ∂μ) * ∫ x : E, profile c (b+c) x := by
  let v := fun z : E × E => major a b c (F z.1) (z.2 - z.1)
  let C := ∫ x : E, profile c (b+c) x
  have vm : AEStronglyMeasurable v (μ.prod μ) := by
    have hm : AEMeasurable (fun z : E × E => F z.1) (μ.prod μ) := hF.1.aemeasurable.comp_fst
    apply AEMeasurable.aestronglyMeasurable
    unfold v major ker
    fun_prop
  have v0 (z : E × E) : 0 ≤ v z := major_nn (hF0 _) _ _ _ _
  have vs (x : E) : Integrable (fun y => v (x,y)) μ ∧
      (∫ y, v (x,y) ∂μ) ≤ F x * C := by
    obtain ⟨hi, he⟩ := major_integral hn ha hb ha' hc hs (hF0 x)
    have hi' : Integrable (fun y => v (x,y)) volume := hi.comp_sub_right x
    refine ⟨hi'.mono_measure hμ, (integral_mono_measure hμ (.of_forall fun y => v0 (x,y))
      hi').trans_eq ?_⟩
    exact (integral_sub_right_eq_self (major a b c (F x)) x).trans he
  have vi : Integrable v (μ.prod μ) := by
    refine (integrable_prod_iff vm).mpr ⟨.of_forall fun x => (vs x).1,
      (hF.mul_const C).mono' vm.norm.integral_prod_right' ?_⟩
    filter_upwards with x
    simp only [Real.norm_of_nonneg (v0 _), Real.norm_of_nonneg
      (integral_nonneg (μ := μ) (fun y => v0 (x,y)))]
    exact (vs x).2
  refine ⟨vi, ?_⟩
  rw [integral_prod _ vi, ← integral_mul_const]
  exact integral_mono vi.integral_prod_left (hF.mul_const C) fun x => (vs x).2

private noncomputable def ex (t : ℝ) := ENNReal.ofReal t⁻¹

private theorem ex_pos {t : ℝ} (ht : 0 < t) : 0 < ex t :=
  ENNReal.ofReal_pos.mpr (inv_pos.mpr ht)

private theorem ex_one {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : 1 ≤ ex t :=
  ENNReal.one_le_ofReal.mpr (one_le_inv₀ ht |>.mpr ht')

private theorem ex_anti {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) : ex a ≤ ex b :=
  ENNReal.ofReal_le_ofReal (inv_anti₀ hb hab)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem ex_moment {a : ℝ} (ha : 0 < a) {f : E → ℝ} (hf : MemLp f (ex a) μ) :
    Integrable (fun x => ‖f x‖ ^ a⁻¹) μ ∧
    lpNorm f (ex a) μ = (∫ x, ‖f x‖ ^ a⁻¹ ∂μ) ^ a := by
  have he : (ex a).toReal = a⁻¹ := ENNReal.toReal_ofReal (by positivity)
  constructor
  · simpa only [he] using hf.integrable_norm_rpow' 
  · rw [lpNorm_eq_integral_norm_rpow_toReal (ex_pos ha).ne' ENNReal.ofReal_ne_top hf.1, he, inv_inv]

private noncomputable def pot (c : ℝ) (μ : Measure E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, ‖f y‖ * ker c (y - x) ∂μ

omit [IsFiniteMeasure μ] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem pot_nn (c : ℝ) (μ : Measure E) (f : E → ℝ) (x : E) : 0 ≤ pot c μ f x :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (ker_nn ..)

private noncomputable def hlsConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a b c : ℝ) :=
  1 + (∫ x : E, profile c (b+c) x) + (∫ x : E, profile c (a+c) x)

private theorem hls_bil (hn : 0 < dimR E) (hμ : μ ≤ volume)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a < 1) (hb' : b < 1) (hc' : c < 1) (hs : a + b + c = 2)
    {f : E → ℝ} (hf : MemLp f (ex a) μ) {G : E → ℝ} (hG : Integrable G μ)
    (hG0 : ∀ x, 0 ≤ G x) :
    Integrable (fun z : E × E => G z.1 ^ b * (‖f z.2‖ * ker c (z.2 - z.1))) (μ.prod μ) ∧
    ((lpNorm f (ex a) μ ≤ 1) → (∫ x, G x ∂μ) ≤ 1 →
      (∫ x, G x ^ b * pot c μ f x ∂μ) ≤ hlsConst E a b c) := by
  let F := fun x => ‖f x‖ ^ a⁻¹
  have hF0 (x : E) : 0 ≤ F x := by unfold F; positivity
  obtain ⟨hF, hFn⟩ := ex_moment ha hf
  obtain ⟨h1, e1⟩ := major_prod hn hμ hb ha hb' hc' (by linarith) hG hG0
  obtain ⟨h2, e2⟩ := major_prod hn hμ ha hb ha' hc' hs hF hF0
  let v := fun z : E × E => G z.1 ^ b * (‖f z.2‖ * ker c (z.2 - z.1))
  have vm : AEStronglyMeasurable v (μ.prod μ) := by
    have hm : AEMeasurable (fun z : E × E => G z.1) (μ.prod μ) := hG.1.aemeasurable.comp_fst
    have hm' : AEMeasurable (fun z : E × E => f z.2) (μ.prod μ) := hf.1.aemeasurable.comp_snd
    apply AEMeasurable.aestronglyMeasurable
    exact (hm.pow aemeasurable_const).mul (hm'.norm.mul (by unfold ker; fun_prop))
  have v0 (z : E × E) : 0 ≤ v z :=
    mul_nonneg (Real.rpow_nonneg (hG0 _) _) (mul_nonneg (norm_nonneg _) (ker_nn ..))
  let w := fun z : E × E => G z.1 * F z.2 + major b a c (G z.1) (z.2-z.1) +
    major a b c (F z.2) (z.1-z.2)
  have vw (z : E × E) : v z ≤ w z := by
    have h := young_kernel (hG0 z.1) (hF0 z.2) (Real.rpow_nonneg (norm_nonneg (z.2-z.1))
      (-dimR E)) hb ha hc hb' ha' (by linarith)
    unfold v w major ker F
    unfold F at h
    rw [← mul_assoc, norm_sub_rev z.1 z.2]
    simp only [Real.rpow_inv_rpow (norm_nonneg _) ha.ne',
      ← Real.rpow_mul (norm_nonneg _)] at h ⊢
    exact h
  have wi : Integrable w (μ.prod μ) := ((hG.mul_prod hF).add h1).add h2.swap
  have vi := wi.mono' vm (.of_forall fun z => (Real.norm_of_nonneg (v0 z)).le.trans (vw z))
  refine ⟨vi, fun hf1 hg1 => ?_⟩
  have ff : (∫ x, F x ∂μ) ≤ 1 := by
    rw [hFn] at hf1
    exact (Real.rpow_le_rpow_iff (integral_nonneg hF0) zero_le_one ha).mp
      (hf1.trans_eq (Real.one_rpow a).symm)
  have ei : (∫ x, G x ^ b * pot c μ f x ∂μ) = ∫ z, v z ∂μ.prod μ := by
    rw [integral_prod v vi]
    simp only [v, integral_const_mul, pot]
  rw [ei]
  refine (integral_mono vi wi vw).trans ?_
  unfold w
  erw [integral_add ((hG.mul_prod hF).add h1) h2.swap, integral_add (hG.mul_prod hF) h1,
    integral_prod_mul G F]
  have es := (integral_prod_swap (μ := μ) (ν := μ)
    (fun z : E × E => major a b c (F z.1) (z.2-z.1))).le.trans e2
  have cp (d : ℝ) : 0 ≤ ∫ x : E, profile c d x :=
    integral_nonneg fun _ => le_min (ker_nn ..) (ker_nn ..)
  have e0 : (∫ x, G x ∂μ) * (∫ x, F x ∂μ) ≤ 1 := by
    simpa using mul_le_mul hg1 ff (integral_nonneg hF0) zero_le_one
  unfold hlsConst
  rw [add_right_comm (1 : ℝ)]
  exact add_le_add (add_le_add e0 (e1.trans (mul_le_of_le_one_left (cp _) hg1)))
    (es.trans (mul_le_of_le_one_left (cp _) ff))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem hls_dual {v : E → ℝ} (vm : AEStronglyMeasurable v μ) (v0 : ∀ x, 0 ≤ v x)
    {b C : ℝ} (hb : 0 < b) (hb' : b < 1) (hC : 0 ≤ C)
    (test : ∀ G : E → ℝ, Integrable G μ → (∀ x, 0 ≤ G x) → (∫ x, G x ∂μ) ≤ 1 →
      Integrable (fun x => G x ^ b * v x) μ ∧ (∫ x, G x ^ b * v x ∂μ) ≤ C) :
    MemLp v (ex (1-b)) μ ∧ lpNorm v (ex (1-b)) μ ≤ C := by
  let t := 1-b
  have ht : 0 < t := sub_pos.mpr hb'
  let w (n : ℕ) := fun x => min (v x) (n : ℝ)
  have w0 (n : ℕ) (x : E) : 0 ≤ w n x := le_min (v0 x) (by positivity)
  have wm (n : ℕ) : MemLp (w n) (ex t) μ :=
    MemLp.of_bound ((continuous_fst.min continuous_snd).comp_aestronglyMeasurable
      (vm.prodMk aestronglyMeasurable_const)) n (.of_forall fun x =>
        (Real.norm_of_nonneg (w0 n x)).le.trans (min_le_right _ _))
  have wb (n : ℕ) : eLpNorm (w n) (ex t) μ ≤ ENNReal.ofReal C := by
    rw [← ofReal_lpNorm (wm n)]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hi, he⟩ := ex_moment ht (wm n)
    let F := fun x => ‖w n x‖ ^ t⁻¹
    let S := ∫ x, F x ∂μ
    change lpNorm (w n) (ex t) μ = S ^ t at he
    rw [he]
    have hF (x : E) : 0 ≤ F x := Real.rpow_nonneg (norm_nonneg _) _
    have hS : 0 ≤ S := integral_nonneg hF
    rcases hS.eq_or_lt with e|hs
    · rw [← e, Real.zero_rpow ht.ne']
      exact hC
    let G := fun x => F x / S
    have hGi : (∫ x, G x ∂μ) ≤ 1 := by
      unfold G
      rw [integral_div, show (∫ x, F x ∂μ) = S from rfl, div_self hs.ne']
    obtain ⟨hi', he'⟩ := test G (hi.div_const S) (fun x => div_nonneg (hF x) hS) hGi
    have hv (x : E) : F x / S ^ b ≤ G x ^ b * v x := by
      calc
        _ = G x ^ b * w n x := by
          have hw : F x ^ t = w n x :=
            (Real.rpow_inv_rpow (norm_nonneg _) ht.ne').trans (Real.norm_of_nonneg (w0 n x))
          unfold G
          rw [Real.div_rpow (hF _) hS, div_mul_eq_mul_div, ← hw,
            ← Real.rpow_add_of_nonneg (hF x) hb.le ht.le, show b + t = 1 by unfold t; ring,
            Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_left _ _)
            (Real.rpow_nonneg (div_nonneg (hF _) hS) b)
    have hu := (integral_mono (hi.div_const (S^b)) hi' hv).trans he'
    rw [integral_div] at hu
    rw [show t = 1 - b from rfl, Real.rpow_sub hs, Real.rpow_one]
    exact hu
  have wt : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (v x)) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (v x))]
      with n hn using (min_eq_left hn).symm
  have hv := Lp.eLpNorm_le_of_ae_tendsto (.of_forall wb) (fun n => (wm n).1) wt
  refine ⟨⟨vm, hv.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [← toReal_eLpNorm vm, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hv

private theorem hls (hn : 0 < dimR E) (hμ : μ ≤ volume)
    {s t c : ℝ} (ht : 0 < t) (hst : t < s) (hs : s < 1) (he : c = 1 + t - s)
    {f : E → ℝ} (hf : MemLp f (ex s) μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => ‖f y‖ * ker c (y-x)) μ) ∧
    MemLp (pot c μ f) (ex t) μ ∧
    lpNorm (pot c μ f) (ex t) μ ≤ hlsConst E s (1-t) c * lpNorm f (ex s) μ := by
  have hs0 := ht.trans hst
  let b := 1 - t
  have hb : 0 < b := by unfold b; linarith
  have hb' : b < 1 := by unfold b; linarith
  have B := @hls_bil E _ _ _ _ _ μ _ hn hμ s b c hs0 hb (by linarith)
    hs hb' (by linarith) (by unfold b; linarith)
  have hi (g : E → ℝ) (hg : MemLp g (ex s) μ) :
      Integrable (fun z : E × E => ‖g z.2‖ * ker c (z.2-z.1)) (μ.prod μ) := by
    simpa only [Real.one_rpow, one_mul] using
      (B hg (integrable_const (1 : ℝ)) (fun _ => zero_le_one)).1
  refine ⟨(hi f hf).prod_right_ae, ?_⟩
  have cp (d : ℝ) : 0 ≤ ∫ x : E, profile c d x :=
    integral_nonneg fun _ => le_min (ker_nn ..) (ker_nn ..)
  have C0 : 0 ≤ hlsConst E s b c := add_nonneg (add_nonneg zero_le_one (cp _)) (cp _)
  let L := lpNorm f (ex s) μ
  rcases (show 0 ≤ L from lpNorm_nonneg).eq_or_lt with hz|hL
  · have hez := (lpNorm_eq_zero hf (ex_pos hs0).ne').mp hz.symm
    have ez : pot c μ f = 0 := by
      ext x
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [hez] with y hy
      simp [hy]
    rw [ez, lpNorm_zero]
    exact ⟨MemLp.zero, mul_nonneg C0 lpNorm_nonneg⟩
  let g := L⁻¹ • f
  have hg : MemLp g (ex s) μ := hf.const_mul _
  have hg1 : lpNorm g (ex s) μ ≤ 1 := by
    unfold g
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_cancel₀ hL.ne').le
  have hh : MemLp (pot c μ g) (ex t) μ ∧ lpNorm (pot c μ g) (ex t) μ ≤ hlsConst E s b c := by
    rw [show ex t = ex (1-b) by unfold b; ring_nf]
    refine hls_dual (hi g hg).integral_prod_left.1 (pot_nn c μ g) hb hb' C0 ?_
    intro G hG hG0 hG1
    obtain ⟨i, e⟩ := B hg hG hG0
    refine ⟨?_, e hg1 hG1⟩
    simpa only [integral_const_mul, pot] using i.integral_prod_left
  have eq : pot c μ f = L • pot c μ g := by
    ext x
    simp only [pot, g, Pi.smul_apply, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_assoc, integral_const_mul]
    rw [mul_inv_cancel_left₀ hL.ne']
  rw [eq, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hL.le, mul_comm L]
  exact ⟨hh.1.const_mul L, mul_le_mul_of_nonneg_right hh.2 hL.le⟩

private theorem ex_holder {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ENNReal.HolderTriple (ex s) (ex t) (ex (s+t)) := by
  constructor
  have e (x : ℝ) (hx : 0 < x) : (ex x)⁻¹ = ENNReal.ofReal x := by
    unfold ex
    rw [ENNReal.ofReal_inv_of_pos hx, inv_inv]
  rw [e s hs, e t ht, e _ (add_pos hs ht), ENNReal.ofReal_add hs.le ht.le]

private theorem lp_product {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p q r : ℝ≥0∞} (h : ENNReal.HolderTriple p q r)
    {f g : α → ℝ} (hf : MemLp f p ν) (hg : MemLp g q ν) :
    MemLp (f*g) r ν ∧ lpNorm (f*g) r ν ≤ lpNorm f p ν * lpNorm g q ν := by
  have hi : MemLp (f*g) r ν := hg.mul hf (hpqr := h)
  have hh : eLpNorm (f • g) r ν ≤ eLpNorm f p ν * eLpNorm g q ν :=
    eLpNorm_smul_le_mul_eLpNorm hg.1 hf.1 (hpqr := h)
  refine ⟨hi, ?_⟩
  rw [← toReal_eLpNorm hi.1, ← toReal_eLpNorm hf.1, ← toReal_eLpNorm hg.1,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne hg.2.ne) hh

end Potentials

noncomputable section
open scoped RealInnerProductSpace Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private def dir (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v
private def dirs : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | v :: vs, f => dir v (dirs vs f)

omit [FiniteDimensional ℝ E] in
private theorem dir_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (dir v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
private theorem dirs_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (l : List E) :
    ContDiff ℝ ∞ (dirs l f) := by
  induction l with
  | nil => exact hf
  | cons v l ih => exact dir_smooth ih v

omit [FiniteDimensional ℝ E] in
private theorem dir_dir {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w x : E) :
    dir v (dir w f) x = bilinearIteratedFDerivTwo ℝ f x v w := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold dir
  rw [fderiv_clm_apply h (differentiableAt_const w)]
  simp [bilinearIteratedFDerivTwo]

private theorem lap_dir_sum {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ f = fun x => ∑ i, dir ((stdOrthonormalBasis ℝ E) i) (dir ((stdOrthonormalBasis ℝ E) i) f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp_rw [dir_dir hf, bilinearIteratedFDerivTwo_eq_iteratedFDeriv]

private theorem lap_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  rw [lap_dir_sum hf]
  exact ContDiff.sum fun i _ => dir_smooth (dir_smooth hf _) _

private def rad (g : ℝ → ℝ) (x : E) := g (‖x‖ ^ 2)
private def radialL (n : ℝ) (g : ℝ → ℝ) (s : ℝ) :=
  4 * deriv (deriv g) s * s + 2 * deriv g s * n

private theorem d_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg).2

private theorem radialL_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℝ) :
    ContDiff ℝ ∞ (radialL n g) := by
  have := d_smooth hg
  have := d_smooth this
  unfold radialL
  fun_prop

omit [FiniteDimensional ℝ E] in
private theorem rad_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (rad g : E → ℝ) :=
  hg.comp (contDiff_norm_sq ℝ)

omit [FiniteDimensional ℝ E] in
private theorem dir_rad {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v : E) :
    dir v (rad g) = fun x => deriv g (‖x‖ ^ 2) * (2 * ⟪x,v⟫) := by
  funext x
  have h := ((hg.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).fderiv
  unfold dir
  change (fderiv ℝ (g ∘ fun x : E => ‖x‖ ^ 2) x) v = _
  rw [h]
  simp [two_smul, two_mul, mul_add]

omit [FiniteDimensional ℝ E] in
private theorem dir2_rad {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v x : E) :
    dir v (dir v (rad g)) x =
      4 * deriv (deriv g) (‖x‖ ^ 2) * (⟪x,v⟫ * ⟪v,x⟫) + 2 * deriv g (‖x‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [dir_rad hg]
  have h1 := ((d_smooth hg).differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_const v x)).const_mul (2 : ℝ)
  change fderiv ℝ ((deriv g ∘ fun y : E => ‖y‖ ^ 2) * (fun y : E => 2 * ⟪y,v⟫)) x v = _
  erw [(h1.mul h2).fderiv]
  simp [two_smul, fderivInnerCLM_apply,
    real_inner_comm v x]
  ring

private theorem lap_rad {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Δ (rad g : E → ℝ) = rad (radialL (dimR E) g) := by
  rw [lap_dir_sum (rad_smooth hg)]
  funext x
  simp_rw [dir2_rad hg, OrthonormalBasis.norm_eq_one, one_pow, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, OrthonormalBasis.sum_inner_mul_inner,
    real_inner_self_eq_norm_sq, Finset.sum_const]
  simp [rad, radialL, dimR, mul_comm]

private def outside (p s : ℝ) := Real.smoothTransition (4 * s - 1) * s ^ p

private theorem outside_smooth (p : ℝ) : ContDiff ℝ ∞ (outside p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    simp [outside, Real.smoothTransition.zero_of_nonpos (show 4 * s - 1 ≤ 0 by linarith)]
  · exact (Real.smoothTransition.contDiff.comp
      (show ContDiff ℝ ∞ (fun t : ℝ => 4 * t - 1) by fun_prop)).contDiffAt.mul
        (Real.contDiffAt_rpow_const_of_ne hx)

private theorem out_eq {s : ℝ} (hs : 1/2 < s) (p : ℝ) : outside p s = s ^ p := by
  rw [outside, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem tail_deriv {g : ℝ → ℝ} {p A : ℝ}
    (h : ∀ s, 1/2 < s → g s = A * s ^ p) {s : ℝ} (hs : 1/2 < s) :
    deriv g s = A * p * s ^ (p - 1) := by
  have he : g =ᶠ[𝓝 s] fun t => A * t ^ p :=
    (lt_mem_nhds hs).mono fun t ht => h t ht
  rw [he.deriv_eq, ((Real.hasDerivAt_rpow_const (x := s) (p := p)
    (.inl (by linarith))).const_mul A).deriv, mul_assoc]

private theorem tail_lap {g : ℝ → ℝ} {p A : ℝ}
    (h : ∀ s, 1/2 < s → g s = A * s ^ p) (n : ℝ) {s : ℝ} (hs : 1/2 < s) :
    radialL n g s = (2 * A * p * (2 * (p-1) + n)) * s ^ (p-1) := by
  have hs' : 0 < s := by linarith
  have hd : ∀ t, 1/2 < t → deriv g t = A*p * t^(p-1) := fun _ ht => tail_deriv h ht
  rw [radialL, tail_deriv hd hs, hd _ hs, Real.rpow_sub_one hs'.ne']
  field_simp
  ring

private theorem tail_harmonic {g : ℝ → ℝ} {n A : ℝ}
    (h : ∀ s, 1/2 < s → g s = A * s ^ (1 - n/2)) {s : ℝ} (hs : 1/2 < s) :
    radialL n g s = 0 := by
  rw [tail_lap h n hs]
  ring

private theorem flux_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {N : ℕ} (hN : 0 < N)
    (x : ℝ) : HasDerivAt (fun r : ℝ => r ^ N * (2 * deriv g (r ^ 2)))
      (x ^ (N-1) • radialL N g (x ^ 2)) x := by
  have hd := ((d_smooth hg).differentiable (by simp) (x^2)).hasDerivAt
  have h := (hasDerivAt_pow N x).fun_mul ((hd.comp (h := fun y : ℝ => y ^ 2) x (hasDerivAt_pow 2 x)).const_mul 2)
  convert! h using 1
  simp only [smul_eq_mul, radialL, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show x ^ N = x ^ (N-1) * x by rw [← pow_succ, Nat.sub_add_cancel hN]]
  ring

private theorem flux_tail {g : ℝ → ℝ} {N : ℕ} {A : ℝ}
    (h : ∀ s, 1/2 < s → g s = A * s ^ (1 - (N:ℝ)/2)) :
    Tendsto (fun r : ℝ => r ^ N * (2 * deriv g (r ^ 2))) atTop (𝓝 (2 * A * (1 - (N:ℝ)/2))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hxp : 0 < x := by linarith
  rw [tail_deriv h (show 1/2 < x^2 by nlinarith),
    ← Real.rpow_natCast x 2, ← Real.rpow_mul hxp.le,
    show (2:ℕ) * (1 - (N:ℝ)/2 - 1) = -(N:ℝ) by push_cast; ring,
    Real.rpow_neg hxp.le, Real.rpow_natCast]
  field_simp

variable [MeasurableSpace E] [BorelSpace E]

private theorem radial_mass (hn : 2 < dimR E) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {A : ℝ} (hA : A ≠ 0) (ht : ∀ s, 1/2 < s → g s = A * s ^ (1 - dimR E/2)) :
    Function.support (Δ (rad g : E → ℝ)) ⊆ closedBall 0 1 ∧
    (∫ x : E, Δ (rad g : E → ℝ) x) ≠ 0 := by
  have hN : 0 < Module.finrank ℝ E := by
    have h0 : 0 < dimR E := by linarith
    unfold dimR at h0
    exact_mod_cast h0
  have : Nontrivial E := Module.finrank_pos_iff.mp hN
  rw [lap_rad hg]
  let F := fun r : ℝ => radialL (dimR E) g (r^2)
  have hs : Function.support (rad (radialL (dimR E) g) : E → ℝ) ⊆ closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! hx'
    exact hx (tail_harmonic ht (by nlinarith : 1/2 < ‖x‖^2))
  refine ⟨hs, ?_⟩
  have hi : Integrable (fun x : E => F ‖x‖) :=
    (rad_smooth (radialL_smooth hg (dimR E))).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs)
  have hg' := (d_smooth hg).continuous
  have ei := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun r : ℝ => r ^ Module.finrank ℝ E * (2 * deriv g (r ^ 2)))
    (by fun_prop) (fun x _ => flux_deriv hg hN x)
    ((integrable_fun_norm_addHaar volume (f := F)).mp hi) (flux_tail ht)
  change (∫ x : E, F ‖x‖) ≠ 0
  rw [integral_fun_norm_addHaar volume F]
  erw [ei]
  have hv : 0 < (volume : Measure E).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  simp only [zero_pow hN.ne', zero_mul, sub_zero, smul_eq_mul, nsmul_eq_mul]
  have hn' : 1 - (Module.finrank ℝ E : ℝ)/2 ≠ 0 := by unfold dimR at hn; linarith
  exact mul_ne_zero (by positivity) (mul_ne_zero hv.ne'
    (mul_ne_zero (mul_ne_zero (by norm_num) hA) hn'))

private def lapN (k : ℕ) (f : E → ℝ) := (Laplacian.laplacian)^[k] f

omit [MeasurableSpace E] [BorelSpace E] in
private theorem lapN_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (lapN k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    unfold lapN
    rw [Function.iterate_succ_apply']
    exact lap_smooth ih

private theorem fundamental {k : ℕ} (hk : k = 1 ∨ k = 2) (hn : 2 * (k : ℝ) < dimR E) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ z, 1/2 < ‖z‖ ^ 2 → f z = ‖z‖ ^ (2 * (k : ℝ) - dimR E)) ∧
      Function.support (lapN k f) ⊆ closedBall 0 1 ∧ (∫ x, lapN k f x) ≠ 0 := by
  let p := (k : ℝ) - dimR E / 2
  refine ⟨rad (outside p), rad_smooth (outside_smooth _), fun z hz => ?_, ?_⟩
  · rw [rad, out_eq hz, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    push_cast
    unfold p
    ring_nf
  have hh : ∀ s, 1/2 < s → outside p s = 1 * s ^ p := fun s h => by rw [one_mul, out_eq h]
  rcases hk with rfl|rfl
  · norm_num at hn
    apply radial_mass hn (outside_smooth _) one_ne_zero
    simpa [p] using hh
  · norm_num at hn
    change Function.support (Δ (Δ (rad (outside p) : E → ℝ))) ⊆ closedBall 0 1 ∧
      (∫ x : E, Δ (Δ (rad (outside p) : E → ℝ)) x) ≠ 0
    rw [lap_rad (outside_smooth p)]
    have hA : 2 * 1 * p * (2 * (p - 1) + dimR E) ≠ 0 := by
      unfold p
      push_cast
      have e : 2 * (2 - dimR E / 2 - 1) + dimR E = 2 := by ring
      rw [e]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by norm_num)
    refine radial_mass (by linarith) (radialL_smooth (outside_smooth p) _) hA ?_
    intro s hs
    rw [tail_lap hh _ hs, show p - 1 = 1 - dimR E / 2 by unfold p; push_cast; ring]

section Scales
omit [MeasurableSpace E] [BorelSpace E]

private def scaleFn (f : E → ℝ) (x : E) (r p : ℝ) (y : E) :=
  r ^ p * f (r⁻¹ • (y - x))

omit [FiniteDimensional ℝ E] in
private theorem scale_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) (r p : ℝ) :
    ContDiff ℝ ∞ (scaleFn f x r p) := by
  unfold scaleFn
  fun_prop

omit [FiniteDimensional ℝ E] in
private theorem dir_scale {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) {r : ℝ}
    (hr : 0 < r) (p : ℝ) (v : E) :
    dir v (scaleFn f x r p) = scaleFn (dir v f) x r (p - 1) := by
  funext y
  let a := fun y : E => r⁻¹ • (y - x)
  have ha : HasFDerivAt a (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul _
  have hd := (((hf.differentiable (by simp) (a y)).hasFDerivAt.comp y ha).const_mul (r ^ p))
  unfold dir scaleFn
  erw [hd.fderiv]
  simp [a, Real.rpow_sub_one hr.ne', div_eq_mul_inv, mul_assoc]

omit [FiniteDimensional ℝ E] in
private theorem dirs_scale {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) {r : ℝ}
    (hr : 0 < r) (p : ℝ) (l : List E) :
    dirs l (scaleFn f x r p) = scaleFn (dirs l f) x r (p - l.length) := by
  induction l with
  | nil => simp [dirs]
  | cons v l ih =>
    rw [dirs, ih, dir_scale (dirs_smooth hf _) _ hr]
    simp [dirs, sub_add_eq_sub_sub]

private theorem lap_scale {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) {r : ℝ}
    (hr : 0 < r) (p : ℝ) :
    Δ (scaleFn f x r p) = scaleFn (Δ f) x r (p - 2) := by
  rw [lap_dir_sum (scale_smooth hf ..), lap_dir_sum hf]
  funext y
  simp_rw [dir_scale hf _ hr, dir_scale (dir_smooth hf _) _ hr]
  simp [scaleFn, Finset.mul_sum, show p - 1 - 1 = p - 2 by ring]

private theorem lapN_scale {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) {r : ℝ}
    (hr : 0 < r) (p : ℝ) (k : ℕ) :
    lapN k (scaleFn f x r p) = scaleFn (lapN k f) x r (p - 2*k) := by
  induction k with
  | zero => simp [lapN]
  | succ k ih =>
    have hs (g : E → ℝ) : lapN (k+1) g = Δ (lapN k g) := Function.iterate_succ_apply' _ _ _
    rw [hs, hs, ih, lap_scale (lapN_smooth hf k) _ hr]
    push_cast
    ring_nf

omit [FiniteDimensional ℝ E] in
private theorem smooth_two {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := by
  simpa using contDiff_infty.mp hf 2

private theorem lapN_sub {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    lapN k (f-g) = lapN k f - lapN k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs (u : E → ℝ) : lapN (k+1) u = Δ (lapN k u) := Function.iterate_succ_apply' _ _ _
    rw [hs, hs, hs, ih]
    funext x
    exact (smooth_two (lapN_smooth hf k)).contDiffAt.laplacian_sub
      (smooth_two (lapN_smooth hg k)).contDiffAt

omit [FiniteDimensional ℝ E] in
private theorem dirs_sub {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List E) :
    dirs l (f-g) = dirs l f - dirs l g := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [dirs, dirs, dirs, ih]
    funext x
    unfold dir
    rw [fderiv_sub ((dirs_smooth hf l).differentiable (by simp) x)
      ((dirs_smooth hg l).differentiable (by simp) x)]
    rfl

omit [FiniteDimensional ℝ E] in
private theorem dirs_congr {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) (l : List E) :
    dirs l f =ᶠ[𝓝 x] dirs l g := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy using congrArg (fun L : E →L[ℝ] ℝ => L v) hy

omit [FiniteDimensional ℝ E] in
private theorem scale_tail {f : E → ℝ} {p : ℝ}
    (h : ∀ z, 1/2 < ‖z‖ ^ 2 → f z = ‖z‖ ^ p) (x : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : r ≤ ‖y-x‖) :
    scaleFn f x r p =ᶠ[𝓝 y] (fun z => ‖z-x‖ ^ p) := by
  have hm : 1 ≤ ‖r⁻¹ • (y-x)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hr, mul_one]
    exact hy
  have he : 1/2 < ‖r⁻¹ • (y-x)‖ ^ 2 := by nlinarith
  filter_upwards [(show Continuous (fun z : E => ‖r⁻¹ • (z-x)‖ ^ 2) by fun_prop).continuousAt
    |>.preimage_mem_nhds (lt_mem_nhds he)] with z hz
  rw [scaleFn, h _ hz, norm_smul, Real.norm_of_nonneg (by positivity),
    ← Real.mul_rpow hr.le (by positivity), mul_inv_cancel_left₀ hr.ne']

private theorem scale_bound {f : E → ℝ} {p : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ z, 1/2 < ‖z‖ ^ 2 → f z = ‖z‖ ^ p) (hp : p < 0) (l : List E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (r : ℝ), 0 < r → ∀ y, y ≠ x →
      ‖dirs l (scaleFn f x r p) y‖ ≤ C * ‖y-x‖ ^ (p - l.length) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (dirs_smooth hf l).continuous.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  intro x r hr y hy
  let R := max r ‖y-x‖
  have hR : 0 < R := hr.trans_le (le_max_left ..)
  have hle : ‖y-x‖ ≤ R := le_max_right ..
  have eq : scaleFn f x r p =ᶠ[𝓝 y] scaleFn f x R p := by
    rcases le_total ‖y-x‖ r with h'|h'
    · rw [show R = r by exact max_eq_left h']
    · exact (scale_tail h x hr h').trans (scale_tail h x hR (max_le h' le_rfl)).symm
  have hm : R⁻¹ • (y-x) ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR,
      mul_one]
    exact hle
  rw [(dirs_congr eq l).eq_of_nhds, dirs_scale hf _ hR, scaleFn, norm_mul,
    Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul ((hC _ hm).trans (le_max_left ..))
    (Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hy) hle (by have := Nat.cast_nonneg (α := ℝ) l.length; linarith))
    (by positivity) (by positivity)

end Scales

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scale_support {f : E → ℝ} (hs : Function.support f ⊆ closedBall 0 1)
    (x : E) {r : ℝ} (hr : 0 < r) (p : ℝ) :
    Function.support (scaleFn f x r p) ⊆ closedBall x r := by
  intro y hy
  have hne : f (r⁻¹ • (y-x)) ≠ 0 := fun he => hy (by rw [scaleFn, he, mul_zero])
  have h := hs hne
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hr, mul_one] at h
  rwa [mem_closedBall, dist_eq_norm_sub]

private theorem scale_mass (f : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    (∫ y, scaleFn f x r (-dimR E) y) = ∫ y, f y := by
  unfold scaleFn dimR
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => f (r⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume f hr.le, smul_eq_mul,
    Real.rpow_neg hr.le, Real.rpow_natCast, inv_mul_cancel_left₀ (by positivity)]

private theorem scale_limit {f u : E → ℝ} (hf : Continuous f)
    (hs : Function.support f ⊆ closedBall 0 1) (hm : (∫ z, f z) = 1)
    (hu : Integrable u) :
    ∀ᵐ x, Tendsto (fun r : ℝ => ∫ y, u y * scaleFn f x r (-dimR E) y)
      (𝓝[>] 0) (𝓝 (u x)) := by
  obtain ⟨K, hK⟩ := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hs).exists_bound_of_continuous hf
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub
    hu.locallyIntegrable] with x hx
  have ht := hx.comp (Besicovitch.tendsto_filterAt volume x)
  let g := fun r : ℝ => scaleFn f x r (-dimR E)
  have h0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have h := tendsto_integral_smul_of_tendsto_average_norm_sub (g := g)
    (K * volume.real (ball (0 : E) 1)) ht
    (.of_forall fun _ => hu.integrableOn)
    (tendsto_const_nhds.congr' (h0.mono fun r hr => (hm.symm.trans (scale_mass f x hr).symm)))
    (h0.mono fun r hr => scale_support hs x hr _)
  have hb : 0 < (volume : Measure E).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  have h' := h (by
    filter_upwards [h0] with r hr y
    change |scaleFn f x r (-dimR E) y| ≤ _ / volume.real (closedBall x r)
    rw [Measure.addHaar_real_closedBall volume x hr.le, scaleFn, abs_mul,
      Real.rpow_neg hr.le, dimR, Real.rpow_natCast, abs_of_pos (by positivity : 0 < (r ^ Module.finrank ℝ E)⁻¹)]
    calc
      _ ≤ (r ^ Module.finrank ℝ E)⁻¹ * K := mul_le_mul_of_nonneg_left (hK _) (by positivity)
      _ = _ := by field_simp)
  simpa only [g, smul_eq_mul, mul_comm] using h'

private theorem scale_limit_on {f u : E → ℝ} (hf : Continuous f)
    (hs : Function.support f ⊆ closedBall 0 1) (hm : (∫ z, f z) ≠ 0)
    {V : Set E} (hV : MeasurableSet V) (hu : Integrable u (restrictedVolume V)) :
    ∀ᵐ x ∂restrictedVolume V, Tendsto
      (fun r : ℝ => ∫ y, u y * scaleFn f x r (-dimR E) y ∂restrictedVolume V)
      (𝓝[>] 0) (𝓝 ((∫ z, f z) * u x)) := by
  let M := ∫ z, f z
  let F := fun z => f z / M
  have hi : Integrable (V.indicator u) := IntegrableOn.integrable_indicator hu hV
  have hF : Function.support F ⊆ closedBall 0 1 := by
    intro z hz
    exact hs (show f z ≠ 0 from fun he => hz (by simp [F, he]))
  have hm' : (∫ z, F z) = 1 := by
    unfold F
    rw [integral_div, div_self hm]
  have ht := scale_limit (hf.div_const M) hF hm' hi
  rw [restrictedVolume, ae_restrict_iff' hV]
  filter_upwards [ht] with x hx hxV
  rw [indicator_of_mem hxV] at hx
  apply (hx.const_mul M).congr
  intro r
  rw [← integral_const_mul, ← integral_indicator hV]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ V
  · simp only [indicator_of_mem hy, scaleFn]
    change M * (u y * (r ^ (-dimR E) * (f (r⁻¹ • (y - x)) / M))) = _
    have hm0 : M ≠ 0 := hm
    field_simp
  · simp [indicator_of_notMem hy]

section TestOps
omit [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private theorem dir_comm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w : E) :
    dir v (dir w f) = dir w (dir v f) := by
  funext x
  rw [dir_dir hf, dir_dir hf]
  exact (smooth_two hf).contDiffAt.isSymmSndFDerivAt (by simp) v w

private theorem dir_lap {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    dir v (Δ f) = Δ (dir v f) := by
  rw [lap_dir_sum hf, lap_dir_sum (dir_smooth hf v)]
  let e := stdOrthonormalBasis ℝ E
  funext x
  have hd (i) (_ : i ∈ Finset.univ) := (dir_smooth (dir_smooth hf (e i)) (e i)).differentiable
    (by simp) x
  unfold dir
  erw [fderiv_fun_sum hd, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change dir v (dir (e i) (dir (e i) f)) x = dir (e i) (dir (e i) (dir v f)) x
  rw [dir_comm (dir_smooth hf _) v, dir_comm hf v]

private theorem dirs_lap {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (l : List E) :
    dirs l (Δ f) = Δ (dirs l f) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [dirs, dirs, ih, dir_lap (dirs_smooth hf l)]

omit [FiniteDimensional ℝ E] in
private theorem dir_test {Ω : Set E} {f : E → ℝ} (hf : SmoothCompactlySupportedIn Ω f) (v : E) :
    SmoothCompactlySupportedIn Ω (dir v f) :=
  ⟨dir_smooth hf.1 v, hf.2.1.fderiv_apply ℝ v,
    (tsupport_fderiv_apply_subset ℝ v).trans hf.2.2⟩

omit [FiniteDimensional ℝ E] in
private theorem dirs_test {Ω : Set E} {f : E → ℝ} (hf : SmoothCompactlySupportedIn Ω f) (l : List E) :
    SmoothCompactlySupportedIn Ω (dirs l f) := by
  induction l with
  | nil => exact hf
  | cons v l ih => exact dir_test ih v

private theorem lap_test {Ω : Set E} {f : E → ℝ} (hf : SmoothCompactlySupportedIn Ω f) :
    SmoothCompactlySupportedIn Ω (Δ f) := by
  have hs : Function.support (Δ f) ⊆ tsupport f := by
    intro x hx
    by_contra hh
    apply hx
    rw [lap_dir_sum hf.1]
    refine Finset.sum_eq_zero fun i _ => ?_
    let v := (stdOrthonormalBasis ℝ E) i
    have hi : tsupport (dir v (dir v f)) ⊆ tsupport f :=
      (tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ v)
    exact not_not.mp fun h => hh (hi (subset_tsupport _ h))
  exact ⟨lap_smooth hf.1, HasCompactSupport.of_support_subset_isCompact hf.2.1 hs,
    (closure_minimal hs (isClosed_tsupport _)).trans hf.2.2⟩

private theorem lapN_test {Ω : Set E} {f : E → ℝ} (hf : SmoothCompactlySupportedIn Ω f)
    (k : ℕ) : SmoothCompactlySupportedIn Ω (lapN k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    unfold lapN
    rw [Function.iterate_succ_apply']
    exact lap_test ih

end TestOps

private def WeakRel (Ω : Set E) (k : ℕ) (l : List E) (v f : E → ℝ) :=
  ∀ φ, SmoothCompactlySupportedIn Ω φ →
    ‖∫ y, v y * lapN k φ y ∂restrictedVolume Ω‖ =
    ‖∫ y, f y * dirs l φ y ∂restrictedVolume Ω‖

private theorem restrict_pair {V Ω : Set E} (hv : V ⊆ Ω) {φ : E → ℝ}
    (hφ : SmoothCompactlySupportedIn V φ) (v : E → ℝ) :
    (∫ y, v y * φ y ∂restrictedVolume V) = ∫ y, v y * φ y ∂restrictedVolume Ω := by
  unfold restrictedVolume
  rw [← Measure.restrict_restrict_of_subset hv]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    have he : φ y = 0 := not_not.mp fun h => hy (hφ.2.2 (subset_tsupport φ h))
    rw [he, mul_zero]

private theorem weak_restrict {V Ω : Set E} (hv : V ⊆ Ω) {k : ℕ} {l : List E} {v f : E → ℝ}
    (h : WeakRel Ω k l v f) : WeakRel V k l v f := by
  intro φ hφ
  rw [restrict_pair hv (lapN_test hφ k), restrict_pair hv (dirs_test hφ l)]
  exact h φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hv⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem scale_test {f : E → ℝ} {p : ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : ∀ z, 1/2 < ‖z‖ ^ 2 → f z = ‖z‖ ^ p)
    {x : E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {V : Set E} (h : closedBall x R ⊆ V) :
    SmoothCompactlySupportedIn V (scaleFn f x r p - scaleFn f x R p) := by
  have hs : Function.support (scaleFn f x r p - scaleFn f x R p) ⊆ closedBall x R := by
    intro y hy
    by_contra hne
    rw [mem_closedBall, dist_eq_norm_sub, not_le] at hne
    apply hy
    rw [Pi.sub_apply, (scale_tail ht x hr (hrR.trans hne.le)).eq_of_nhds,
      (scale_tail ht x (hr.trans_le hrR) hne.le).eq_of_nhds, sub_self]
  exact ⟨(scale_smooth hf ..).sub (scale_smooth hf ..),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs,
    (closure_minimal hs isClosed_closedBall).trans h⟩

private theorem smoothed_int {φ : E → ℝ} (hc : Continuous φ)
    (hs : Function.support φ ⊆ closedBall 0 1)
    {v : E → ℝ} {μ : Measure E} (hv : Integrable v μ) (x : E) (r : ℝ) :
    Integrable (fun y => v y * scaleFn φ x r (-dimR E) y) μ := by
  obtain ⟨K,hK⟩ := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hs).exists_bound_of_continuous hc
  refine hv.mul_bdd (c := ‖r ^ (-dimR E)‖ * K) (by unfold scaleFn; fun_prop) ?_
  filter_upwards with y
  rw [scaleFn, norm_mul]
  exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)

omit [BorelSpace E] in
private theorem smoothed_bound {φ : E → ℝ} (hc : Continuous φ)
    (hs : Function.support φ ⊆ closedBall 0 1)
    {v : E → ℝ} {μ : Measure E} (hv : Integrable v μ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E,
      ‖∫ y, v y * scaleFn φ x R (-dimR E) y ∂μ‖ ≤ B := by
  obtain ⟨K,hK⟩ := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hs).exists_bound_of_continuous hc
  have hK0 := (norm_nonneg _).trans (hK 0)
  refine ⟨∫ y, ‖v y‖ * (‖R ^ (-dimR E)‖ * K) ∂μ, integral_nonneg (fun _ => by positivity),
    fun x => norm_integral_le_of_norm_le (hv.norm.mul_const _) ?_⟩
  filter_upwards with y
  rw [norm_mul, scaleFn, norm_mul]
  gcongr
  apply hK

private theorem test_estimate {V : Set E} {v f φ : E → ℝ} {k : ℕ} {l : List E}
    (h : WeakRel V k l v f) (hv : Integrable v (restrictedVolume V))
    (hφ : ContDiff ℝ ∞ φ) (ht : ∀ z, 1/2 < ‖z‖ ^ 2 → φ z = ‖z‖ ^ (2 * (k:ℝ) - dimR E))
    (hs : Function.support (lapN k φ) ⊆ closedBall 0 1)
    {c C : ℝ} (hbound : ∀ (x : E) (r : ℝ), 0 < r → ∀ y, y ≠ x →
      ‖dirs l (scaleFn φ x r (2 * (k:ℝ) - dimR E)) y‖ ≤ C * ker c (y-x))
    {x : E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hV : closedBall x R ⊆ V)
    (hi : Integrable (fun y => ‖f y‖ * ker c (y-x)) (restrictedVolume V))
    (hn : 0 < dimR E) :
    ‖(∫ y, v y * scaleFn (lapN k φ) x r (-dimR E) y ∂restrictedVolume V) -
     (∫ y, v y * scaleFn (lapN k φ) x R (-dimR E) y ∂restrictedVolume V)‖ ≤
      (2*C) * pot c (restrictedVolume V) f x := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (by unfold dimR at hn; exact_mod_cast hn)
  have hR := hr.trans_le hrR
  have hc := (lapN_smooth hφ k).continuous
  have hw := h _ (scale_test hφ ht hr hrR hV)
  rw [lapN_sub (scale_smooth hφ ..) (scale_smooth hφ ..),
    lapN_scale hφ _ hr, lapN_scale hφ _ hR,
    show 2 * (k:ℝ) - dimR E - 2 * (k:ℝ) = -dimR E by ring,
    dirs_sub (scale_smooth hφ ..) (scale_smooth hφ ..)] at hw
  simp only [Pi.sub_apply, mul_sub] at hw
  rw [integral_sub (smoothed_int hc hs hv _ _) (smoothed_int hc hs hv _ _)] at hw
  rw [hw, pot, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  have hne : ∀ᵐ y : E, y ≠ x := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae (s := V) hne] with y hy
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (hbound x r hr y hy) (hbound x R hR y hy))) (norm_nonneg (f y))).trans_eq ?_
  ring

-- A local potential estimate, with the coefficient independent of the chosen ball.
private def Interior (V : Set E) (v f : E → ℝ) (c C : ℝ) (x : E) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ball x R ⊆ V ∧ ∃ B : ℝ, 0 ≤ B ∧
    ∀ᵐ z ∂restrictedVolume V, z ∈ ball x R →
      Integrable (fun y => ‖f y‖ * ker c (y-z)) (restrictedVolume V) →
      ‖v z‖ ≤ B + C * pot c (restrictedVolume V) f z

private theorem interior {Ω : Set E} {v f : E → ℝ} {k : ℕ} {l : List E}
    (hk : k = 1 ∨ k = 2) (hn : 2 * (k:ℝ) < dimR E)
    (h : WeakRel Ω k l v f) (hv : Integrable v (restrictedVolume Ω))
    {c : ℝ} (hc : -dimR E * c = 2 * (k:ℝ) - dimR E - l.length) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Set E), IsOpen V → V ⊆ Ω →
      ∀ x ∈ V, Interior V v f c C x := by
  have hn0 : 0 < dimR E := lt_of_le_of_lt (by positivity) hn
  obtain ⟨φ, hφ, ht, hs, hm⟩ := fundamental hk hn
  obtain ⟨K, hK, hb⟩ := scale_bound hφ ht (sub_neg.mpr hn) l
  let M := ∫ y, lapN k φ y
  have hM : 0 < ‖M‖ := norm_pos_iff.mpr hm
  refine ⟨2*K / ‖M‖, by positivity, ?_⟩
  intro V hV hVo x hx
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  let R := r / 2
  have hR : 0 < R := by unfold R; positivity
  have hsmall : ball x R ⊆ V := (ball_subset_ball (show R ≤ r by unfold R; linarith)).trans hrV
  have hi : Integrable v (restrictedVolume V) := hv.mono_measure (Measure.restrict_mono_set _ hVo)
  have hcont := (lapN_smooth hφ k).continuous
  obtain ⟨B, hB, hbound⟩ := smoothed_bound hcont hs hi R
  refine ⟨R, hR, hsmall, B / ‖M‖, by positivity, ?_⟩
  filter_upwards [scale_limit_on hcont hs hm hV.measurableSet hi] with z hz hzR hzI
  have hzV : closedBall z R ⊆ V := by
    intro w hw
    apply hrV
    rw [mem_ball] at hzR ⊢
    rw [mem_closedBall] at hw
    exact (dist_triangle w z x).trans_lt (by unfold R at *; linarith)
  let A := fun ε : ℝ => ∫ y, v y * scaleFn (lapN k φ) z ε (-dimR E) y ∂restrictedVolume V
  let P := pot c (restrictedVolume V) f z
  have est : ‖M * v z - A R‖ ≤ 2*K * P := by
    apply le_of_tendsto (hz.sub_const (A R)).norm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with ε hε hεR
    refine test_estimate (weak_restrict hVo h) hi hφ ht hs ?_ hε (le_of_lt hεR) hzV hzI hn0
    intro a r hr y hy
    rw [ker, hc]
    exact hb a r hr y hy
  have he : ‖M * v z‖ ≤ B + 2*K*P := by
    calc
      _ ≤ ‖M * v z - A R‖ + ‖A R‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := (add_le_add est (hbound _)).trans_eq (add_comm ..)
  rw [norm_mul] at he
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hM, mul_comm]
  exact he

section WeakIdentities
variable {Ω : Set E} {u : E → ℝ}
  {G : Fin (Module.finrank ℝ E) → E → ℝ}
  {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}

private theorem trace_mem (hd : HasWeakH2DerivativesIn Ω u G D) :
    MemLp (weakSecondDerivativeTrace D) 2 (restrictedVolume Ω) :=
  memLp_finsetSum (f := fun i => D i i) _ fun i _ => hd.2.2.1 i i

private theorem trace_eq (hd : HasWeakH2DerivativesIn Ω u G D)
    {φ : E → ℝ} (hφ : SmoothCompactlySupportedIn Ω φ) :
    (∫ y, u y * (Δ φ) y ∂restrictedVolume Ω) =
      ∫ y, weakSecondDerivativeTrace D y * φ y ∂restrictedVolume Ω := by
  have : IsFiniteMeasureOnCompacts (restrictedVolume Ω) := by
    unfold restrictedVolume
    infer_instance
  let e := stdOrthonormalBasis ℝ E
  have hi (i) : Integrable (fun y => u y * dir (e i) (dir (e i) φ) y) (restrictedVolume Ω) := by
    have h := dir_test (dir_test hφ (e i)) (e i)
    exact hd.1.integrable_mul (h.1.continuous.memLp_of_hasCompactSupport (p := 2) h.2.1)
  have hi' (i) : Integrable (fun y => D i i y * φ y) (restrictedVolume Ω) :=
    (hd.2.2.1 i i).integrable_mul (hφ.1.continuous.memLp_of_hasCompactSupport (p := 2) hφ.2.1)
  rw [lap_dir_sum hφ.1]
  simp only [weakSecondDerivativeTrace, Finset.mul_sum, Finset.sum_mul]
  erw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hi' i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [dir_dir hφ.1]
  exact hd.2.2.2.2 φ hφ i i

private theorem weak_base (hd : HasWeakH2DerivativesIn Ω u G D) :
    WeakRel Ω 1 [] u (weakSecondDerivativeTrace D) := by
  intro φ hφ
  exact congrArg norm (trace_eq hd hφ)

private theorem weak_grad (hd : HasWeakH2DerivativesIn Ω u G D)
    (i : Fin (Module.finrank ℝ E)) :
    WeakRel Ω 1 [(stdOrthonormalBasis ℝ E) i] (G i) (weakSecondDerivativeTrace D) := by
  intro φ hφ
  have e := hd.2.2.2.1 _ (lap_test hφ) i
  let v := (stdOrthonormalBasis ℝ E) i
  change (∫ y, u y * dir v (Δ φ) y ∂restrictedVolume Ω) = _ at e
  rw [dir_lap hφ.1, trace_eq hd (dir_test hφ v)] at e
  symm
  exact (congrArg norm e).trans (norm_neg _)

private def Equation (Ω : Set E) (D : Fin (Module.finrank ℝ E) →
    Fin (Module.finrank ℝ E) → E → ℝ) (f : E → ℝ) : Prop :=
  ∀ φ, SmoothCompactlySupportedIn Ω φ →
    (∫ y, weakSecondDerivativeTrace D y * (Δ φ) y ∂restrictedVolume Ω) =
    ∫ y, f y * φ y ∂restrictedVolume Ω

private theorem bih_eq (hd : HasWeakH2DerivativesIn Ω u G D) {f : E → ℝ}
    (he : Equation Ω D f) {φ : E → ℝ} (hφ : SmoothCompactlySupportedIn Ω φ) :
    (∫ y, u y * (Δ (Δ φ)) y ∂restrictedVolume Ω) =
      ∫ y, f y * φ y ∂restrictedVolume Ω :=
  (trace_eq hd (lap_test hφ)).trans (he _ hφ)

private theorem weak_bih (hd : HasWeakH2DerivativesIn Ω u G D) {f : E → ℝ}
    (he : Equation Ω D f) : WeakRel Ω 2 [] u f := by
  intro φ hφ
  exact congrArg norm (bih_eq hd he hφ)

private theorem weak_bih_grad (hd : HasWeakH2DerivativesIn Ω u G D) {f : E → ℝ}
    (he : Equation Ω D f) (i : Fin (Module.finrank ℝ E)) :
    WeakRel Ω 2 [(stdOrthonormalBasis ℝ E) i] (G i) f := by
  intro φ hφ
  have e := hd.2.2.2.1 _ (lap_test (lap_test hφ)) i
  let v := (stdOrthonormalBasis ℝ E) i
  change (∫ y, u y * dir v (Δ (Δ φ)) y ∂restrictedVolume Ω) = _ at e
  rw [dir_lap (lap_smooth hφ.1), dir_lap hφ.1, bih_eq hd he (dir_test hφ v)] at e
  symm
  exact (congrArg norm e).trans (norm_neg _)

private theorem weak_bih_hess (hd : HasWeakH2DerivativesIn Ω u G D) {f : E → ℝ}
    (he : Equation Ω D f) (i j : Fin (Module.finrank ℝ E)) :
    WeakRel Ω 2 [(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) j] (D i j) f := by
  intro φ hφ
  let l := [(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) j]
  have e := hd.2.2.2.2 _ (lap_test (lap_test hφ)) i j
  simp_rw [← dir_dir (lap_smooth (lap_smooth hφ.1))] at e
  change (∫ y, u y * dirs l (Δ (Δ φ)) y ∂restrictedVolume Ω) = _ at e
  rw [dirs_lap (lap_smooth hφ.1), dirs_lap hφ.1, bih_eq hd he (dirs_test hφ l)] at e
  exact congrArg norm e.symm

end WeakIdentities

private theorem ex_half : ex (1/2) = 2 := by norm_num [ex]

private theorem vol_mono {U V : Set E} (h : U ⊆ V) : restrictedVolume U ≤ restrictedVolume V :=
  Measure.restrict_mono_set _ h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem small_balls {V : Set E} (hV : IsOpen V) {x : E} (hx : x ∈ V) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ball x r ⊆ V := by
  obtain ⟨R,hR,hRV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr using
    (ball_subset_ball (le_of_lt hr)).trans hRV

private theorem gain {Ω V : Set E} {k : ℕ} {l : List E} {v f : E → ℝ}
    (hk : k = 1 ∨ k = 2) (hn : 2 * (k:ℝ) < dimR E)
    (h : WeakRel Ω k l v f) (hv : MemLp v 2 (restrictedVolume Ω))
    (hΩ : Bornology.IsBounded Ω) (hV : IsOpen V) (hVo : V ⊆ Ω)
    {x : E} (hx : x ∈ V) {s t : ℝ} (ht : 0 < t) (hst : t < s) (hs : s < 1)
    (he : s - t = (2 * (k:ℝ) - l.length) / dimR E)
    (hf : MemLp f (ex s) (restrictedVolume V)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, MemLp v (ex t) (restrictedVolume (ball x r)) := by
  have : IsFiniteMeasure (restrictedVolume Ω) := restrictedVolume_isFiniteMeasure hΩ
  have : IsFiniteMeasure (restrictedVolume V) := restrictedVolume_isFiniteMeasure (hΩ.subset hVo)
  have hn0 : 0 < dimR E := lt_of_le_of_lt (by positivity) hn
  let c := 1+t-s
  have hc : -dimR E * c = 2 * (k:ℝ) - dimR E - l.length := by
    rw [eq_div_iff hn0.ne'] at he
    unfold c
    linarith
  obtain ⟨C, _, hC⟩ := interior hk hn h (hv.integrable (by norm_num)) hc
  obtain ⟨R,hR,hRV,B,_,hb⟩ := hC V hV hVo x hx
  obtain ⟨hi,hp,_⟩ := hls hn0 (μ := restrictedVolume V) Measure.restrict_le_self ht hst hs
    (show c = _ from rfl) hf
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr
  have hrv := (ball_subset_ball (x := x) (le_of_lt hr)).trans hRV
  have hm := vol_mono hrv
  have hmajor := ((memLp_const B).add (hp.const_mul C)).mono_measure hm
  apply hmajor.mono' (hv.mono_measure (vol_mono (hrv.trans hVo))).1
  filter_upwards [(ae_mono hm) hi, (ae_mono hm) hb,
    ae_restrict_mem (isOpen_ball (x := x) (ε := r)).measurableSet] with z hz hz' hzr
  exact hz' (ball_subset_ball (le_of_lt hr) hzr) hz

private theorem weak_h2_gain {Ω : Set E} {u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    (hn : 2 < dimR E) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : HasWeakH2DerivativesIn Ω u G D)
    {x : E} (hx : x ∈ Ω) {t : ℝ} (ht : 0 < t) (ht' : t + 2/dimR E < 1)
    (ht2 : 1/2 ≤ t + 2/dimR E) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, MemLp u (ex t) (restrictedVolume (ball x r)) := by
  have : IsFiniteMeasure (restrictedVolume Ω) := restrictedVolume_isFiniteMeasure hb
  have hn0 : 0 < dimR E := by linarith
  refine gain (.inl rfl) (by simpa using hn) (weak_base hd) hd.1 hb ho Set.Subset.rfl hx ht
    (lt_add_of_pos_right _ (by positivity)) ht' ?_ ?_
  · simp
  · apply (trace_mem hd).mono_exponent
    rw [← ex_half]
    exact ex_anti (by norm_num) ht2

private theorem local_small {V : Set E} {x : E} (ho : IsOpen V) (hb : Bornology.IsBounded V)
    (hx : x ∈ V) (hn : 0 < dimR E) {d : ℝ} (hd : 0 < d) {a : E → ℝ}
    (ha : MemLp a (ex d) (restrictedVolume V)) :
    Tendsto (fun r => lpNorm a (ex d) (restrictedVolume (ball x r))) (𝓝[>] 0) (𝓝 0) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (by unfold dimR at hn; exact_mod_cast hn)
  have : IsFiniteMeasure (restrictedVolume V) := restrictedVolume_isFiniteMeasure hb
  let F := fun y => ‖a y‖ ^ d⁻¹
  have hi : Integrable F (restrictedVolume V) := (ex_moment hd ha).1
  have hlim : Tendsto (fun r : ℝ => ∫ y, (ball x r).indicator F y ∂restrictedVolume V)
      (𝓝[>] 0) (𝓝 (∫ _y : E, (0:ℝ) ∂restrictedVolume V)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖F y‖)
      (.of_forall fun r => hi.1.indicator isOpen_ball.measurableSet)
      (.of_forall fun r => .of_forall fun y => norm_indicator_le_norm_self _ _) hi.norm
    have hne : ∀ᵐ y : E, y ≠ x := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae (s := V) hne] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr hy))]
      with r hr using (indicator_of_notMem (s := ball x r) (a := y)
        (fun hy' => (not_lt_of_ge (le_of_lt hr)) (mem_ball.mp hy')) F).symm
  rw [integral_zero] at hlim
  apply (hlim.rpow_const_nhds_zero hd).congr'
  filter_upwards [small_balls ho hx] with r hr
  have : IsFiniteMeasure (restrictedVolume (ball x r)) :=
    restrictedVolume_isFiniteMeasure (hb.subset hr)
  rw [(ex_moment hd (ha.mono_measure (vol_mono hr))).2, integral_indicator isOpen_ball.measurableSet]
  unfold restrictedVolume
  rw [Measure.restrict_restrict_of_subset hr]

private def weight (m R : ℝ) (x y : E) := (max 0 (R - dist y x)) ^ m

section Weights
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem weight_nn (m R : ℝ) (x y : E) : 0 ≤ weight m R x y :=
  Real.rpow_nonneg (le_max_left ..) _

private theorem weight_le {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (x y : E) :
    weight m R x y ≤ R ^ m :=
  Real.rpow_le_rpow (le_max_left ..) (max_le hR.le (sub_le_self _ dist_nonneg)) hm.le

private theorem weight_lower {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (x y : E)
    (hy : y ∈ ball x (R/2)) : (R/2) ^ m ≤ weight m R x y := by
  rw [mem_ball] at hy
  exact Real.rpow_le_rpow (by positivity) (le_max_of_le_right (by linarith)) hm.le

private theorem weight_zero {m R : ℝ} (hm : 0 < m) (x y : E) (hy : y ∉ ball x R) :
    weight m R x y = 0 := by
  rw [weight, max_eq_left (sub_nonpos.mpr (not_lt.mp (mt mem_ball.mpr hy))),
    Real.zero_rpow hm.ne']

private theorem weight_split {m : ℝ} (hm : 0 < m) (R : ℝ) (x y z : E) :
    weight m R x z ≤ (2 : ℝ) ^ m * (weight m R x y + ‖y-z‖ ^ m) := by
  let w := max 0 (R - dist y x)
  have hw : 0 ≤ w := le_max_left ..
  have hd : max 0 (R - dist z x) ≤ w + ‖y-z‖ := by
    have h := dist_triangle y z x
    rw [dist_eq_norm_sub y z] at h
    exact max_le (by positivity) (by have h' : R - dist y x ≤ w := le_max_right ..; linarith)
  rcases le_total w ‖y-z‖ with h|h
  · refine (Real.rpow_le_rpow (le_max_left ..) (hd.trans (show w + ‖y-z‖ ≤ 2*‖y-z‖ by linarith))
      hm.le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (weight_nn ..)) (by positivity)
  · refine (Real.rpow_le_rpow (le_max_left ..) (hd.trans (show w + ‖y-z‖ ≤ 2*w by linarith))
      hm.le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hw]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end Weights

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_ker {m c : ℝ} (hm : 0 < m) (hc : -dimR E*c = -m) (R : ℝ) (x y z : E) :
    weight m R x z * ker c (y-z) ≤
      (2:ℝ) ^ m * (weight m R x y * ker c (y-z) + 1) := by
  apply (mul_le_mul_of_nonneg_right (weight_split hm R x y z) (ker_nn c _)).trans
  rw [mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  rw [ker, hc, Real.rpow_neg (norm_nonneg _)]
  by_cases h : ‖y-z‖ ^ m = 0
  · simp [h]
  · rw [mul_inv_cancel₀ h]

private def weighted (m R : ℝ) (x : E) (u : E → ℝ) (z : E) :=
  weight m R x z * ‖u z‖

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem point_split {m c : ℝ} (hm : 0 < m) (hc : -dimR E*c = -m)
    (R : ℝ) (x y z : E) (a u g : E → ℝ) :
    weight m R x z * (‖(a*u) y‖ * ker c (y-z)) ≤
      (2:ℝ)^m * (‖(a*u) y‖ + (‖(a*g) y‖ * ker c (y-z) +
      ‖(a*(weighted m R x u - g)) y‖ * ker c (y-z))) := by
  have hA : ‖(a*u) y‖ * weight m R x y = ‖(a * weighted m R x u) y‖ := by
    rw [Pi.mul_apply, Pi.mul_apply, weighted, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (weight_nn ..), norm_norm]
    ring
  have hb : ‖(a * weighted m R x u) y‖ ≤ ‖(a*g) y‖ + ‖(a*(weighted m R x u - g)) y‖ := by
    refine (le_of_eq ?_).trans (norm_add_le _ _)
    simp only [Pi.mul_apply, Pi.sub_apply, mul_sub, add_sub_cancel]
  calc
    _ = ‖(a*u) y‖ * (weight m R x z * ker c (y-z)) := by ring
    _ ≤ ‖(a*u) y‖ * (2^m * (weight m R x y * ker c (y-z) + 1)) :=
      mul_le_mul_of_nonneg_left (weight_ker hm hc R x y z) (norm_nonneg _)
    _ = 2^m * (‖(a*u) y‖ + ‖(a * weighted m R x u) y‖ * ker c (y-z)) := by rw [← hA]; ring
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (ker_nn ..))) (by positivity)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integral_split {μ : Measure E} {m c : ℝ} (hm : 0 < m) (hc : -dimR E*c = -m)
    (R : ℝ) (x z : E) (a u g : E → ℝ) (hi : Integrable (a*u) μ)
    (hiu : Integrable (fun y => ‖(a*u) y‖ * ker c (y-z)) μ)
    (hig : Integrable (fun y => ‖(a*g) y‖ * ker c (y-z)) μ)
    (hir : Integrable (fun y => ‖(a*(weighted m R x u - g)) y‖ * ker c (y-z)) μ) :
    weight m R x z * pot c μ (a*u) z ≤
      (2:ℝ)^m * ((∫ y, ‖(a*u) y‖ ∂μ) + (pot c μ (a*g) z +
        pot c μ (a*(weighted m R x u - g)) z)) := by
  have h := integral_mono (hiu.const_mul (weight m R x z))
    ((hi.norm.add (hig.add hir)).const_mul ((2:ℝ)^m)) (fun y => point_split hm hc R x y z a u g)
  rw [integral_const_mul, integral_const_mul] at h
  erw [integral_add hi.norm (hig.add hir), integral_add hig hir] at h
  exact h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem weight_mem {μ : Measure E} {m R : ℝ} (hm : 0 < m) (hR : 0 < R)
    {p : ℝ≥0∞} {u : E → ℝ} (hu : MemLp u p μ) (x : E) :
    MemLp (weighted m R x u) p μ := by
  have hw : Continuous (weight m R x) := by
    unfold weight
    exact (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).rpow_const
      fun _ => Or.inr hm.le
  refine (hu.norm.const_mul (R ^ m)).mono' (hw.aestronglyMeasurable.mul hu.1.norm) ?_
  filter_upwards with z
  rw [weighted, Real.norm_of_nonneg (mul_nonneg (weight_nn ..) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (weight_le hm hR x z) (norm_nonneg _)

private theorem weight_remove {V : Set E} {x : E} {m R : ℝ} {p : ℝ≥0∞} {u : E → ℝ}
    (hm : 0 < m) (hR : 0 < R) (hr : ball x R ⊆ V)
    (hu : AEStronglyMeasurable u (restrictedVolume V))
    (hw : MemLp (weighted m R x u) p (restrictedVolume V)) :
    MemLp u p (restrictedVolume (ball x (R/2))) := by
  have hs := vol_mono ((ball_subset_ball (x := x) (half_le_self hR.le)).trans hr)
  refine ((hw.mono_measure hs).const_mul (((R/2)^m)⁻¹)).mono' (hu.mono_measure hs) ?_
  filter_upwards [ae_restrict_mem (isOpen_ball (x := x) (ε := R/2)).measurableSet] with y hy
  rw [le_inv_mul_iff₀ (by positivity), weighted]
  exact mul_le_mul_of_nonneg_right (weight_lower hm hR _ _ hy) (norm_nonneg _)

private def coeff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d s K : ℝ) :=
  K * hlsConst E (d+s) (1-s) (1-d)

private def op (μ : Measure E) (a : E → ℝ) (d K : ℝ) (g : E → ℝ) :=
  K • pot (1-d) μ (a*g)

private theorem op_bound {μ : Measure E} [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    (hn : 0 < dimR E) {K d s : ℝ} (hK : 0 < K) (hd : 0 < d) (hs : 0 < s) (hds : d + s < 1)
    {a : E → ℝ} (ha : MemLp a (ex d) μ) (hsmall : coeff E d s K * lpNorm a (ex d) μ ≤ 1/2)
    (g : E → ℝ) (hg : MemLp g (ex s) μ) :
    MemLp (op μ a d K g) (ex s) μ ∧
    lpNorm (op μ a d K g) (ex s) μ ≤ lpNorm g (ex s) μ / 2 ∧
    ∀ᵐ z ∂μ, 0 ≤ op μ a d K g z := by
  obtain ⟨hprod, hpn⟩ := lp_product (ex_holder hd hs) ha hg
  obtain ⟨_, hi, hnorm⟩ := hls hn hμ hs (by linarith) hds
    (show 1-d = 1+s-(d+s) by ring) hprod
  refine ⟨hi.const_mul K, ?_, .of_forall fun z => mul_nonneg hK.le (pot_nn ..)⟩
  unfold op
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hK.le]
  have hpos (t : ℝ) : 0 ≤ ∫ y : E, profile (1-d) t y :=
    integral_nonneg fun _ => le_min (ker_nn ..) (ker_nn ..)
  have hcp : 0 ≤ hlsConst E (d+s) (1-s) (1-d) :=
    add_nonneg (add_nonneg zero_le_one (hpos _)) (hpos _)
  refine (mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hpn hcp)) hK.le).trans ?_
  calc
    _ = (coeff E d s K * lpNorm a (ex d) μ) * lpNorm g (ex s) μ := by unfold coeff; ring
    _ ≤ (1/2) * lpNorm g (ex s) μ := mul_le_mul_of_nonneg_right hsmall lpNorm_nonneg
    _ = _ := by ring

private theorem op_small {V : Set E} {x : E} (ho : IsOpen V) (hb : Bornology.IsBounded V)
    (hx : x ∈ V) (hn : 0 < dimR E) {d : ℝ} (hd : 0 < d) {a : E → ℝ}
    (ha : MemLp a (ex d) (restrictedVolume V)) (s K : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), coeff E d s K * lpNorm a (ex d) (restrictedVolume (ball x r)) ≤ 1/2 := by
  have h := (local_small ho hb hx hn hd ha).const_mul (coeff E d s K)
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds (by norm_num))

private theorem weighted_gain {V : Set E} [IsFiniteMeasure (restrictedVolume V)]
    (hn : 0 < dimR E) {d p q m R B C : ℝ} (hd : 0 < d) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (hdp : d+p < 1) (hm : 0 < m) (hc : -dimR E*(1-d) = -m)
    (hR : 0 < R) (hB : 0 ≤ B) (hC : 0 < C) {x : E} {a u : E → ℝ}
    (ha : MemLp a (ex d) (restrictedVolume V)) (hu : MemLp u (ex p) (restrictedVolume V))
    (hp' : coeff E d p (C * 2^m) * lpNorm a (ex d) (restrictedVolume V) ≤ 1/2)
    (hq' : coeff E d q (C * 2^m) * lpNorm a (ex d) (restrictedVolume V) ≤ 1/2)
    (hi : ∀ᵐ z ∂restrictedVolume V, z ∈ ball x R →
      Integrable (fun y => ‖(a*u) y‖ * ker (1-d) (y-z)) (restrictedVolume V) →
      ‖u z‖ ≤ B + C * pot (1-d) (restrictedVolume V) (a*u) z) :
    MemLp (weighted m R x u) (ex q) (restrictedVolume V) := by
  let μ := restrictedVolume V
  let v := weighted m R x u
  let K := C * 2 ^ m
  have hK : 0 < K := by unfold K; positivity
  have hμ : μ ≤ volume := Measure.restrict_le_self
  have hq1 := ex_one hq (by linarith)
  have hw := weight_mem hm hR hu x
  have hv : MemLp v (ex p) μ := hw
  have hf : MemLp (a*u) (ex (d+p)) μ := (lp_product (ex_holder hd hp) ha hu).1
  have hfi : Integrable (a*u) μ := hf.integrable (ex_one (by positivity) hdp.le)
  let A := ∫ y, ‖(a*u) y‖ ∂μ
  let b := R ^ m * B + K * A
  have ha0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hb : 0 ≤ b := by unfold b; positivity
  have hw0 : ∀ᵐ z ∂μ, 0 ≤ v z :=
    .of_forall fun _ => mul_nonneg (weight_nn ..) (norm_nonneg _)
  have hpq := ex_anti hq hqp.le
  refine lp_lift (ex_pos hp).ne' hpq hq1 hv hw0 (memLp_const b) (.of_forall fun _ => hb)
    (op μ a d K) ?_ ?_
  · intro r hr
    rcases (show r = ex p ∨ r = ex q by simpa using hr) with rfl|rfl
    · exact op_bound hμ hn hK hd hp hdp ha hp'
    · exact op_bound hμ hn hK hd hq (by linarith) ha hq'
  intro g hg
  have hslice (g : E → ℝ) (hg : MemLp g (ex p) μ) :=
    (hls hn hμ hp (by linarith) hdp (show 1-d = 1+p-(d+p) by ring)
      (lp_product (ex_holder hd hp) ha hg).1).1
  have hg' := hg.mono_exponent hpq
  filter_upwards [hi, hslice u hu, hslice g hg', hslice (v-g) (hv.sub hg')] with z hz hu' hg'' hr'
  change v z ≤ b + K * pot (1-d) μ (a*g) z + K * pot (1-d) μ (a*(v-g)) z
  by_cases hzR : z ∈ ball x R
  · have he := integral_split hm hc R x z a u g hfi hu' hg'' hr'
    calc
      _ ≤ weight m R x z * (B + C * pot (1-d) μ (a*u) z) :=
        mul_le_mul_of_nonneg_left (hz hzR hu') (weight_nn ..)
      _ = weight m R x z * B + C * (weight m R x z * pot (1-d) μ (a*u) z) := by ring
      _ ≤ _ := by
        have hle := add_le_add (mul_le_mul_of_nonneg_right (weight_le hm hR x z) hB)
          (mul_le_mul_of_nonneg_left he hC.le)
        refine hle.trans_eq ?_
        unfold b K A v
        ring
  · have hz0 : v z = 0 := by unfold v; rw [weighted, weight_zero hm x z hzR, zero_mul]
    rw [hz0]
    exact add_nonneg (add_nonneg hb (mul_nonneg hK.le (pot_nn ..)))
      (mul_nonneg hK.le (pot_nn ..))

private theorem critical_gain {Ω V : Set E} {a u : E → ℝ}
    (hn : 4 < dimR E) (hΩ : Bornology.IsBounded Ω)
    (h : WeakRel Ω 2 [] u (a*u)) (hu2 : MemLp u 2 (restrictedVolume Ω))
    (hV : IsOpen V) (hVo : V ⊆ Ω) {x : E} (hx : x ∈ V)
    {d p q : ℝ} (hd : 0 < d) (hed : d = 4/dimR E)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hdp : d+p < 1)
    (ha : MemLp a (ex d) (restrictedVolume V)) (hu : MemLp u (ex p) (restrictedVolume V)) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ MemLp u (ex q) (restrictedVolume U) := by
  have : IsFiniteMeasure (restrictedVolume Ω) := restrictedVolume_isFiniteMeasure hΩ
  have hn0 : 0 < dimR E := by linarith
  let m := dimR E - 4
  have hm : 0 < m := sub_pos.mpr hn
  have hc : -dimR E*(1-d) = -m := by
    unfold m
    rw [hed]
    field_simp
  obtain ⟨C,hC,hint⟩ := interior (.inr rfl) (by norm_num; exact hn) h
    (hu2.integrable (by norm_num)) (c := 1-d) (by rw [hc]; unfold m; simp; ring)
  have hb := hΩ.subset hVo
  have hsmall := op_small hV hb hx hn0 hd ha
  obtain ⟨r,hr,hrV,hs,hs'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((small_balls hV hx).and ((hsmall p (C*2^m)).and (hsmall q (C*2^m))))).exists
  have : IsFiniteMeasure (restrictedVolume (ball x r)) :=
    restrictedVolume_isFiniteMeasure (hb.subset hrV)
  obtain ⟨R,hR,hRr,B,hB,hpoint⟩ := hint _ isOpen_ball (hrV.trans hVo) x (mem_ball_self hr)
  have hu' := hu.mono_measure (vol_mono hrV)
  have hw := weighted_gain hn0 hd hp hq hqp hdp hm hc hR hB hC
    (ha.mono_measure (vol_mono hrV)) hu' hs hs' hpoint
  exact ⟨ball x (R/2), isOpen_ball, mem_ball_self (half_pos hR),
    (ball_subset_ball (half_le_self hR.le)).trans (hRr.trans hrV),
    weight_remove hm hR hRr hu'.1 hw⟩


end

private theorem h2_dim4_locally_memLp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 4)
    {Ω : Set E} {u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    (hΩopen : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (hH2 : HasWeakH2DerivativesIn Ω u G D)
    {q : ℝ} (hq : 1 ≤ q) :
    LocallyMemLpIn Ω q u := by
  by_cases hq2 : q ≤ 2
  · exact local_memLp_of_le_two hΩopen hΩbdd hH2.1 hq2
  intro x hx
  have hn : dimR E = 4 := by simp [dimR, hdim]
  have hp : 0 < q := by linarith
  have hlt : q⁻¹ < 1/2 := by rw [one_div, inv_lt_inv₀ hp (by norm_num)]; linarith
  have hu := weak_h2_gain (by rw [hn]; norm_num) hΩopen hΩbdd hH2 hx
    (t := q⁻¹) (by positivity) (by rw [hn]; linarith)
    (by rw [hn]; linarith [inv_pos.mpr hp])
  obtain ⟨r, hr, hro, hu'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((small_balls hΩopen hx).and hu)).exists
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, hro, ?_⟩
  simpa [ex] using hu'

private def HasLocalThetaLpBounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (U : Set E) (u : E → ℝ)
    (G : Fin (Module.finrank ℝ E) → E → ℝ)
    (D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (θ : ℝ) : Prop :=
  let n : ℝ := Module.finrank ℝ E
  MemLp u (ENNReal.ofReal (θ - 2 / n)⁻¹) (restrictedVolume U) ∧
    (∀ i, MemLp (G i) (ENNReal.ofReal (θ - 1 / n)⁻¹) (restrictedVolume U)) ∧
      (∀ i j, MemLp (D i j) (ENNReal.ofReal θ⁻¹) (restrictedVolume U))

private theorem h2_dim_ge5_base
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 5 ≤ Module.finrank ℝ E)
    {Ω : Set E} {u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    (hΩopen : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (hH2 : HasWeakH2DerivativesIn Ω u G D)
    {x : E} (hx : x ∈ Ω) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      HasLocalThetaLpBounds U u G D (1 / 2 : ℝ) := by
  have hn5 : 5 ≤ dimR E := by unfold dimR; exact_mod_cast hdim
  have hn0 : 0 < dimR E := by linarith
  have h2 : 2 / dimR E < 1/2 := by rw [div_lt_div_iff₀ hn0 (by norm_num)]; linarith
  have h1 : 1 / dimR E < 1/2 :=
    lt_trans (div_lt_div_of_pos_right (by norm_num) hn0) h2
  have hu := weak_h2_gain (by linarith) hΩopen hΩbdd hH2 hx (sub_pos.mpr h2)
    (by linarith) (by linarith)
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, MemLp (G i) (ex (1/2 - 1/dimR E))
      (restrictedVolume (ball x r)) := by
    apply eventually_all.mpr
    intro i
    refine gain (.inl rfl) (by norm_num; linarith) (weak_grad hH2 i) (hH2.2.1 i)
      hΩbdd hΩopen Set.Subset.rfl hx (sub_pos.mpr h1) (s := 1/2)
      (sub_lt_self _ (by positivity)) (by norm_num) ?_ ?_
    · norm_num
    · rw [ex_half]
      exact trace_mem hH2
  obtain ⟨r, hr, hrΩ, hur, hgr⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((small_balls hΩopen hx).and (hu.and hg))).exists
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, hrΩ, hur, hgr, fun i j => ?_⟩
  change MemLp _ (ex (1/2)) _
  rw [ex_half]
  exact (hH2.2.2.1 i j).mono_measure (vol_mono hrΩ)

private theorem biharmonic_bootstrap_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 5 ≤ Module.finrank ℝ E)
    {Ω : Set E} {a u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    (hΩopen : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (ha : HasCriticalPotentialIn Ω a)
    (hH2 : HasWeakH2DerivativesIn Ω u G D)
    (hpde : ∀ φ : E → ℝ, SmoothCompactlySupportedIn Ω φ →
      (∫ x, weakSecondDerivativeTrace D x * (Laplacian.laplacian φ) x
          ∂(restrictedVolume Ω)) =
        ∫ x, a x * u x * φ x ∂(restrictedVolume Ω))
    {x : E} {V : Set E} (hVopen : IsOpen V) (hxV : x ∈ V) (hVΩ : V ⊆ Ω)
    {θ θ' : ℝ}
    (hθ'_gt : 2 / (Module.finrank ℝ E : ℝ) < θ')
    (hθ'_lt : θ' < θ)
    (hθ_le : θ ≤ 1 / 2)
    (hstep : θ - θ' ≤ 1 / (2 * (Module.finrank ℝ E : ℝ)))
    (hcur : HasLocalThetaLpBounds V u G D θ) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧
      HasLocalThetaLpBounds U u G D θ' := by
  -- The estimate on V allows any smaller admissible exponent in one step.
  clear hΩopen hstep
  let n := dimR E
  have hn : 4 < n := by
    have h : 5 ≤ dimR E := by unfold dimR; exact_mod_cast hdim
    exact lt_of_lt_of_le (by norm_num) h
  have hn0 : 0 < n := by linarith
  have hn2 : 2 / n < 1/2 := by rw [div_lt_div_iff₀ hn0 (by norm_num)]; linarith
  change 2 / n < θ' at hθ'_gt
  let d := 4/n
  let p := θ - 2/n
  let q := θ' - 2/n
  have hd : 0 < d := by unfold d; positivity
  have hq : 0 < q := sub_pos.mpr hθ'_gt
  have hqp : q < p := by unfold q p; linarith
  have hp := hq.trans hqp
  have h4 : d = 2/n + 2/n := by unfold d; ring
  have hdp : d+p < 1 := by unfold p; linarith
  have ha' : MemLp a (ex d) (restrictedVolume Ω) := by
    have e : d⁻¹ = (Module.finrank ℝ E : ℝ) / 4 := by
      unfold d n dimR
      rw [inv_div]
    rw [ex, e]
    exact ha
  have he : Equation Ω D (a*u) := hpde
  obtain ⟨W,hW,hxW,hWV,hu⟩ := critical_gain hn hΩbdd (weak_bih hH2 he) hH2.1
    hVopen hVΩ hxV hd rfl hp hq hqp hdp (ha'.mono_measure (vol_mono hVΩ)) hcur.1
  have hWo := hWV.trans hVΩ
  have hf := (lp_product (ex_holder hd hq) (ha'.mono_measure (vol_mono hWo)) hu).1
  have hsum : d+q < 1 := by linarith
  have h1 : 0 < 1/n := by positivity
  have h2 : 2/n = 1/n + 1/n := by ring
  have hq' : 0 < θ' - 1/n := by linarith
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, MemLp (G i) (ex (θ' - 1/n))
      (restrictedVolume (ball x r)) := by
    apply eventually_all.mpr
    intro i
    refine gain (.inr rfl) (by norm_num; exact hn) (weak_bih_grad hH2 he i)
      (hH2.2.1 i) hΩbdd hW hWo hxW hq' ?_ hsum ?_ hf
    · unfold q; linarith
    · change d + q - (θ' - 1/n) = (2 * ((2:ℕ) : ℝ) - ((1:ℕ) : ℝ)) / n
      unfold d q
      push_cast
      ring
  have hD : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, MemLp (D i j) (ex θ')
      (restrictedVolume (ball x r)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    refine gain (.inr rfl) (by norm_num; exact hn) (weak_bih_hess hH2 he i j)
      (hH2.2.2.1 i j) hΩbdd hW hWo hxW (by linarith) ?_ hsum ?_ hf
    · unfold q; linarith
    · change d + q - θ' = (2 * ((2:ℕ) : ℝ) - ((2:ℕ) : ℝ)) / n
      unfold d q
      push_cast
      ring
  obtain ⟨r,hr,hrW,hgr,hDr⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((small_balls hW hxW).and (hg.and hD))).exists
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hrW.trans hWV,
    hu.mono_measure (vol_mono hrW), hgr, hDr⟩

private theorem biharmonic_bootstrap_iter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 5 ≤ Module.finrank ℝ E)
    {Ω : Set E} {a u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    (hΩopen : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (ha : HasCriticalPotentialIn Ω a)
    (hH2 : HasWeakH2DerivativesIn Ω u G D)
    (hpde : ∀ φ : E → ℝ, SmoothCompactlySupportedIn Ω φ →
      (∫ x, weakSecondDerivativeTrace D x * (Laplacian.laplacian φ) x
          ∂(restrictedVolume Ω)) =
        ∫ x, a x * u x * φ x ∂(restrictedVolume Ω))
    {x : E} (hx : x ∈ Ω)
    {θ₀ : ℝ} (hθ₀_gt : 2 / (Module.finrank ℝ E : ℝ) < θ₀) (hθ₀_le : θ₀ ≤ 1 / 2) :
    ∀ k : ℕ, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      HasLocalThetaLpBounds U u G D
        (max θ₀ (1 / 2 - (k : ℝ) / (2 * (Module.finrank ℝ E : ℝ)))) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨U, hUopen, hxU, hUΩ, hUbounds⟩ :=
      h2_dim_ge5_base hdim hΩopen hΩbdd hH2 hx
    refine ⟨U, hUopen, hxU, hUΩ, ?_⟩
    have hmax0 :
        max θ₀ (1 / 2 - ((0 : ℕ) : ℝ) / (2 * (Module.finrank ℝ E : ℝ))) = 1 / 2 := by
      simp [one_div]
      simpa [one_div] using hθ₀_le
    rw [hmax0]
    exact hUbounds
  | succ k ih =>
    obtain ⟨V, hVopen, hxV, hVΩ, hVbounds⟩ := ih
    set n : ℝ := (Module.finrank ℝ E : ℝ)
    set θk : ℝ := max θ₀ (1 / 2 - (k : ℝ) / (2 * n))
    set θk1 : ℝ := max θ₀ (1 / 2 - ((k + 1 : ℕ) : ℝ) / (2 * n))
    have hn_pos : (0 : ℝ) < n := by
      have : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
      change (5 : ℝ) ≤ n at this
      linarith
    by_cases hdone : θk ≤ θ₀
    · have hθk_eq : θk = θ₀ := le_antisymm hdone (le_max_left _ _)
      have hθk1_eq : θk1 = θ₀ := by
        apply le_antisymm _ (le_max_left _ _)
        apply max_le le_rfl
        have h1 : 1 / 2 - ((k + 1 : ℕ) : ℝ) / (2 * n) ≤ 1 / 2 - (k : ℝ) / (2 * n) := by
          push_cast
          rw [add_div]
          have : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
          linarith
        exact h1.trans ((le_max_right _ _).trans hdone)
      refine ⟨V, hVopen, hxV, hVΩ, ?_⟩
      simpa [θk, θk1, hθk_eq, hθk1_eq] using hVbounds
    · push Not at hdone
      have hθk_gt : θ₀ < θk := hdone
      have hθk_eq : θk = 1 / 2 - (k : ℝ) / (2 * n) := by
        rw [max_eq_right_iff]
        by_contra hlt
        push Not at hlt
        have : θk = θ₀ := max_eq_left hlt.le
        linarith
      have hθk_le : θk ≤ 1 / 2 := by
        rw [hθk_eq]
        have : (0 : ℝ) ≤ (k : ℝ) / (2 * n) := by positivity
        linarith
      have hθk1_gt : 2 / n < θk1 := lt_of_lt_of_le hθ₀_gt (le_max_left _ _)
      have hθk1_lt : θk1 < θk := by
        apply max_lt hθk_gt
        rw [hθk_eq]
        push_cast
        rw [add_div]
        have : (0 : ℝ) < 1 / (2 * n) := by positivity
        linarith
      have hstep : θk - θk1 ≤ 1 / (2 * n) := by
        have h1 : 1 / 2 - ((k + 1 : ℕ) : ℝ) / (2 * n) ≤ θk1 := le_max_right _ _
        rw [hθk_eq]
        push_cast at h1 ⊢
        rw [add_div] at h1
        linarith
      obtain ⟨U, hUopen, hxU, hUV, hUbounds⟩ :=
        biharmonic_bootstrap_step hdim hΩopen hΩbdd ha hH2 hpde
          hVopen hxV hVΩ hθk1_gt hθk1_lt hθk_le hstep hVbounds
      exact ⟨U, hUopen, hxU, hUV.trans hVΩ, hUbounds⟩

end OMA.Mo125135

theorem OMA.solution : type_of% @OMA.S_mo_125135.main := by
  intro E _ _ _ _ _ hdim Ω a u hΩopen hΩbdd ha hsol q hq
  by_cases hq2 : q ≤ 2
  · obtain ⟨G, D, hH2, _⟩ := hsol
    exact OMA.Mo125135.local_memLp_of_le_two hΩopen hΩbdd hH2.1 hq2
  · push Not at hq2
    by_cases h4 : Module.finrank ℝ E = 4
    · obtain ⟨G, D, hH2, _⟩ := hsol
      exact OMA.Mo125135.h2_dim4_locally_memLp h4 hΩopen hΩbdd hH2 hq
    · have h5 : 5 ≤ Module.finrank ℝ E := by omega
      obtain ⟨G, D, hH2, hpde⟩ := hsol
      intro x hx
      set n : ℝ := (Module.finrank ℝ E : ℝ)
      have hn_pos : (0 : ℝ) < n := by
        have : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast h5
        change (5 : ℝ) ≤ n at this
        linarith
      set θ₀ : ℝ := min (1 / 2) (2 / n + 1 / q)
      have hθ₀_gt : 2 / n < θ₀ := by
        apply lt_min
        · have : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast h5
          change (5 : ℝ) ≤ n at this
          rw [div_lt_div_iff₀ hn_pos (by norm_num)]
          linarith
        · have : (0 : ℝ) < 1 / q := by positivity
          linarith
      have hθ₀_le : θ₀ ≤ 1 / 2 := min_le_left _ _
      obtain ⟨k, hk⟩ := exists_nat_gt (n * (1 - 2 * θ₀))
      obtain ⟨U, hUopen, hxU, hUΩ, hUbounds⟩ :=
        OMA.Mo125135.biharmonic_bootstrap_iter h5 hΩopen hΩbdd ha hH2 hpde hx hθ₀_gt hθ₀_le k
      have hmax_eq : max θ₀ (1 / 2 - (k : ℝ) / (2 * n)) = θ₀ := by
        apply max_eq_left
        have hk' : n * (1 - 2 * θ₀) < (k : ℝ) := hk
        have : (1 - 2 * θ₀) / 2 < (k : ℝ) / (2 * n) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith
      rw [hmax_eq] at hUbounds
      have huθ := hUbounds.1
      have hUbdd : Bornology.IsBounded U := hΩbdd.subset hUΩ
      have : IsFiniteMeasure (restrictedVolume U) :=
        OMA.Mo125135.restrictedVolume_isFiniteMeasure hUbdd
      have hq_le_inv : q ≤ (θ₀ - 2 / n)⁻¹ := by
        have hpos : 0 < θ₀ - 2 / n := sub_pos.mpr hθ₀_gt
        have hle : θ₀ - 2 / n ≤ 1 / q := by
          have : θ₀ ≤ 2 / n + 1 / q := min_le_right _ _
          linarith
        rw [le_inv_comm₀ (by linarith) hpos]
        simpa [one_div] using hle
      refine ⟨U, hUopen, hxU, hUΩ, huθ.mono_exponent (ENNReal.ofReal_le_ofReal hq_le_inv)⟩
