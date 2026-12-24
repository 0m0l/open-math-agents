import OMAStatements.S_mo_130207
import Mathlib
-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory Real

lemma d133_exp_le (x : ℝ) : rexp x ≤ 1 + x + x ^ 2 * rexp (max x 0) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    have h1 : 1 - x ≤ rexp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hex : 0 < rexp x := Real.exp_pos x
    have key : 1 ≤ rexp (-x) * (1 + x) + x ^ 2 := by
      rcases le_total x 1 with hx1 | hx1
      · nlinarith
      · nlinarith [Real.exp_pos (-x)]
    have : rexp (-x) * rexp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  · rw [max_eq_right hx, Real.exp_zero, mul_one]
    rcases le_total x (-1) with hx1 | hx1
    · nlinarith [Real.exp_le_one_iff.mpr hx]
    · have h1 : 1 - x ≤ rexp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have : rexp (-x) * rexp x = 1 := by rw [← Real.exp_add]; simp
      have hex : 0 < rexp x := Real.exp_pos x
      have : (1 - x) * rexp x ≤ 1 := by nlinarith
      nlinarith [sq_nonneg x, mul_pos hex hex]

lemma d133_mgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (V H : Ω → ℝ) (l D : ℝ) (hl : 0 ≤ l) (hVi : Integrable V μ) (hV0 : ∫ ω, V ω ∂μ = 0)
    (hexp : Integrable (fun ω => rexp (l * V ω)) μ) (hH : Integrable H μ)
    (hHD : ∫ ω, H ω ∂μ ≤ D)
    (hpt : ∀ ω, V ω ^ 2 * rexp (max (l * V ω) 0) ≤ H ω) :
    mgf V μ l ≤ rexp (l ^ 2 * D) := by
  have hle : ∀ ω, rexp (l * V ω) ≤ 1 + l * V ω + l ^ 2 * H ω := by
    intro ω
    have := d133_exp_le (l * V ω)
    have h2 := hpt ω
    have : (l * V ω) ^ 2 * rexp (max (l * V ω) 0) ≤ l ^ 2 * H ω := by
      rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hint : Integrable (fun ω => 1 + l * V ω + l ^ 2 * H ω) μ :=
    ((integrable_const 1).add (hVi.const_mul l)).add (hH.const_mul _)
  calc mgf V μ l = ∫ ω, rexp (l * V ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + l * V ω + l ^ 2 * H ω) ∂μ := integral_mono hexp hint hle
    _ = 1 + l * ∫ ω, V ω ∂μ + l ^ 2 * ∫ ω, H ω ∂μ := by
        have e1 := integral_add (μ := μ) (f := fun ω => 1 + l * V ω) (g := fun ω => l ^ 2 * H ω)
          ((integrable_const 1).add (hVi.const_mul l)) (hH.const_mul _)
        have e2 := integral_add (μ := μ) (f := fun _ => (1:ℝ)) (g := fun ω => l * V ω)
          (integrable_const 1) (hVi.const_mul l)
        rw [e1, e2, integral_const_mul, integral_const_mul]
        simp
    _ ≤ 1 + l ^ 2 * D := by
        rw [hV0, mul_zero, add_zero]
        have : 0 ≤ l ^ 2 := by positivity
        nlinarith
    _ ≤ rexp (l ^ 2 * D) := by linarith [Real.add_one_le_exp (l ^ 2 * D)]

lemma d133_chernoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (V : Fin n → Ω → ℝ) (hind : iIndepFun V μ) (hmeas : ∀ i, Measurable (V i))
    (A : ℝ) (hA : ∀ i ω, V i ω ≤ A) (l D : ℝ) (hl : 0 ≤ l)
    (hmgf : ∀ i, mgf (V i) μ l ≤ rexp (l ^ 2 * D)) (s : ℝ) :
    (μ {ω | s ≤ ∑ i, V i ω}).toReal ≤ rexp (-l * s + n * l ^ 2 * D) := by
  have hsum : (fun ω => ∑ i, V i ω) = ∑ i, V i := by ext ω; simp
  have hm : Measurable (fun ω => ∑ i, V i ω) := Finset.measurable_sum _ (fun i _ => hmeas i)
  have hint : Integrable (fun ω => rexp (l * ∑ i, V i ω)) μ := by
    refine Integrable.of_bound (C := rexp (l * (n * A))) ?_ (ae_of_all _ ?_)
    · exact (Real.measurable_exp.comp (hm.const_mul l)).aestronglyMeasurable
    · intro ω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hl
      calc ∑ i, V i ω ≤ ∑ _i : Fin n, A := Finset.sum_le_sum (fun i _ => hA i ω)
        _ = n * A := by simp
  have h1 := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ i, V i ω) s hl hint
  have h2 : mgf (fun ω => ∑ i, V i ω) μ l = ∏ i, mgf (V i) μ l := by
    rw [hsum]; exact hind.mgf_sum hmeas Finset.univ
  have h3 : ∏ i, mgf (V i) μ l ≤ ∏ _i : Fin n, rexp (l ^ 2 * D) :=
    Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at h3
  calc _ ≤ _ := h1
    _ ≤ rexp (-l * s) * rexp (n * (l ^ 2 * D)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

noncomputable def d133F (p q : ℕ) (y : ℝ) : ℝ := (1 + y ^ (2 * p)) * rexp (y ^ q / 4)

noncomputable def d133B (p q : ℕ) : ℝ :=
  d133F p q 1 + ∑' k : ℕ, d133F p q ((k : ℝ) + 2) * rexp (1 - ((k : ℝ) + 1) ^ q)

lemma d133F_pos (p q : ℕ) (y : ℝ) (hy : 0 ≤ y) : 0 < d133F p q y := by
  unfold d133F; positivity

lemma d133F_mono (p q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : d133F p q a ≤ d133F p q b := by
  unfold d133F
  have h1 : a ^ (2 * p) ≤ b ^ (2 * p) := pow_le_pow_left₀ ha hab _
  have h2 : rexp (a ^ q / 4) ≤ rexp (b ^ q / 4) := by
    apply Real.exp_le_exp.mpr
    have := pow_le_pow_left₀ ha hab q
    linarith
  have hb : 0 ≤ b := ha.trans hab
  apply mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by positivity)

lemma d133_summable (p q : ℕ) (hq : q = 1 ∨ q = 2) :
    Summable (fun k : ℕ => d133F p q ((k : ℝ) + 2) * rexp (1 - ((k : ℝ) + 1) ^ q)) := by
  set r := rexp (-1 / 2) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0, hr]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hg1 : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 (by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0] at hr1; exact hr1)
  have hg2 : Summable (fun k : ℕ => ((k : ℝ) + 2) ^ (2 * p) * r ^ k) := by
    have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (2 * p) * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one (2 * p) hr1
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (2 * p) * r ^ n) 2).mpr h0
    have h' := h.mul_left (r⁻¹ ^ 2)
    refine h'.congr (fun k => ?_)
    have hr' : r ≠ 0 := (Real.exp_pos _).ne'
    push_cast
    rw [pow_add]
    field_simp
  have hg : Summable (fun k : ℕ => rexp (3 / 2) * (r ^ k + ((k : ℝ) + 2) ^ (2 * p) * r ^ k)) :=
    (hg1.add hg2).mul_left _
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hg
  · unfold d133F; positivity
  · unfold d133F
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hrk : r ^ k = rexp (k * (-1 / 2)) := by rw [hr, Real.exp_nat_mul]
    have hexp : rexp (((k : ℝ) + 2) ^ q / 4) * rexp (1 - ((k : ℝ) + 1) ^ q) ≤
        rexp (3 / 2) * r ^ k := by
      rw [hrk, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rcases hq with rfl | rfl
      · simp only [pow_one]; linarith
      · nlinarith
    calc (1 + ((k : ℝ) + 2) ^ (2 * p)) * rexp (((k : ℝ) + 2) ^ q / 4) * rexp (1 - ((k : ℝ) + 1) ^ q)
        = (1 + ((k : ℝ) + 2) ^ (2 * p)) * (rexp (((k : ℝ) + 2) ^ q / 4) * rexp (1 - ((k : ℝ) + 1) ^ q)) := by ring
      _ ≤ (1 + ((k : ℝ) + 2) ^ (2 * p)) * (rexp (3 / 2) * r ^ k) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring

lemma d133_pointwise (p q : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    ENNReal.ofReal (d133F p q y) ≤ ENNReal.ofReal (d133F p q 1) +
      ∑' k : ℕ, ({z : ℝ | (k : ℝ) + 1 < z}).indicator
        (fun _ => ENNReal.ofReal (d133F p q ((k : ℝ) + 2))) y := by
  rcases le_or_gt y 1 with h1 | h1
  · exact le_add_right (ENNReal.ofReal_le_ofReal (d133F_mono p q hy h1))
  · set m := ⌈y⌉₊ - 2 with hm
    have hc1 : y ≤ ⌈y⌉₊ := Nat.le_ceil y
    have hc2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
    have hc3 : 2 ≤ ⌈y⌉₊ := by
      have : (1 : ℝ) < ⌈y⌉₊ := lt_of_lt_of_le h1 hc1
      exact_mod_cast this
    have hmr : (m : ℝ) = ⌈y⌉₊ - 2 := by rw [hm]; push_cast [hc3]; ring
    refine le_trans ?_ (le_add_left (ENNReal.le_tsum m))
    rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; rw [hmr]; linarith)]
    exact ENNReal.ofReal_le_ofReal (d133F_mono p q hy (by rw [hmr]; linarith))

lemma d133F_meas (p q : ℕ) : Measurable (d133F p q) := by
  unfold d133F; fun_prop

lemma d133_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p q : ℕ) (hq : q = 1 ∨ q = 2) (Y : Ω → ℝ) (hY : Measurable Y)
    (htail : ∀ u : ℝ, 0 < u → (μ {ω | u < |Y ω|}).toReal ≤ rexp (1 - u ^ q)) :
    Integrable (fun ω => d133F p q |Y ω|) μ ∧ ∫ ω, d133F p q |Y ω| ∂μ ≤ d133B p q := by
  have hsum := d133_summable p q hq
  have hnn : ∀ k : ℕ, 0 ≤ d133F p q ((k : ℝ) + 2) * rexp (1 - ((k : ℝ) + 1) ^ q) := fun k =>
    mul_nonneg (d133F_pos p q _ (by positivity)).le (Real.exp_pos _).le
  have hB0 : 0 ≤ d133B p q := by
    unfold d133B
    exact add_nonneg (d133F_pos p q 1 zero_le_one).le (tsum_nonneg hnn)
  have hms : ∀ k : ℕ, MeasurableSet {ω | (k : ℝ) + 1 < |Y ω|} := fun k =>
    measurableSet_lt measurable_const hY.abs
  have hpt : ∀ ω, ENNReal.ofReal (d133F p q |Y ω|) ≤ ENNReal.ofReal (d133F p q 1) +
      ∑' k : ℕ, ({ω | (k : ℝ) + 1 < |Y ω|}).indicator
        (fun _ => ENNReal.ofReal (d133F p q ((k : ℝ) + 2))) ω := by
    intro ω
    have := d133_pointwise p q |Y ω| (abs_nonneg _)
    simpa [Set.indicator] using this
  have hlin : ∫⁻ ω, ENNReal.ofReal (d133F p q |Y ω|) ∂μ ≤ ENNReal.ofReal (d133B p q) := by
    calc ∫⁻ ω, ENNReal.ofReal (d133F p q |Y ω|) ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal (d133F p q 1) +
          ∑' k : ℕ, ({ω | (k : ℝ) + 1 < |Y ω|}).indicator
            (fun _ => ENNReal.ofReal (d133F p q ((k : ℝ) + 2))) ω) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (d133F p q 1) + ∑' k : ℕ,
          ENNReal.ofReal (d133F p q ((k : ℝ) + 2)) * μ {ω | (k : ℝ) + 1 < |Y ω|} := by
          rw [lintegral_add_left measurable_const, lintegral_tsum (fun k =>
            (measurable_const.indicator (hms k)).aemeasurable)]
          simp only [lintegral_indicator_const (hms _), measure_univ, mul_one, lintegral_const]
      _ ≤ ENNReal.ofReal (d133F p q 1) + ∑' k : ℕ,
          ENNReal.ofReal (d133F p q ((k : ℝ) + 2) * rexp (1 - ((k : ℝ) + 1) ^ q)) := by
          gcongr with k
          rw [ENNReal.ofReal_mul (d133F_pos p q _ (by positivity)).le]
          gcongr
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal (htail _ (by positivity))
      _ = ENNReal.ofReal (d133B p q) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.ofReal_add
            (d133F_pos p q 1 zero_le_one).le (tsum_nonneg hnn)]
          rfl
  have hfm : Measurable (fun ω => d133F p q |Y ω|) := (d133F_meas p q).comp hY.abs
  have hnn' : 0 ≤ᵐ[μ] (fun ω => d133F p q |Y ω|) :=
    ae_of_all _ (fun ω => (d133F_pos p q _ (abs_nonneg _)).le)
  have hint : Integrable (fun ω => d133F p q |Y ω|) μ :=
    ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn').mpr
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn' hfm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hlin

lemma d133_rpow_q (p q : ℕ) (hp : 0 < p) (y : ℝ) (hy : 0 ≤ y) :
    (y ^ p) ^ ((q : ℝ) / p) = y ^ q := by
  rw [← Real.rpow_natCast y p, ← Real.rpow_mul hy, ← Real.rpow_natCast y q]
  congr 1
  field_simp

lemma d133_trunc (p q : ℕ) (hp : 0 < p) (hq1 : 1 ≤ q) (hqp : q ≤ p) (T y : ℝ) (hT : 0 < T)
    (hy : 0 ≤ y) : min (y ^ p) T * T ^ ((q : ℝ) / p - 1) ≤ y ^ q := by
  set α : ℝ := (q : ℝ) / p with hα
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α - 1 ≤ 0 := by
    rw [hα, sub_nonpos, div_le_one hp']; exact_mod_cast hqp
  rw [← d133_rpow_q p q hp y hy]
  set Z := y ^ p with hZ
  have hZ0 : 0 ≤ Z := by positivity
  rcases le_total Z T with h | h
  · rw [min_eq_left h]
    rcases hZ0.eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · calc Z * T ^ (α - 1) ≤ Z * Z ^ (α - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h0 h hα1) hZ0
        _ = Z ^ α := by
            conv_lhs => arg 1; rw [← Real.rpow_one Z]
            rw [← Real.rpow_add h0]; ring_nf
  · rw [min_eq_right h]
    calc T * T ^ (α - 1) = T ^ α := by
          conv_lhs => arg 1; rw [← Real.rpow_one T]
          rw [← Real.rpow_add hT]; ring_nf
      _ ≤ Z ^ α := Real.rpow_le_rpow hT.le h hα0

lemma d133_pow_le_F (p q : ℕ) (y : ℝ) (hy : 0 ≤ y) : y ^ p ≤ d133F p q y ∧ y ^ (2 * p) ≤ d133F p q y := by
  unfold d133F
  have he : 1 ≤ rexp (y ^ q / 4) := Real.one_le_exp (by positivity)
  have h2 : y ^ (2 * p) = (y ^ p) ^ 2 := by ring
  have hyp : 0 ≤ y ^ p := by positivity
  have h1 : y ^ p ≤ 1 + y ^ (2 * p) := by rw [h2]; nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1 + y ^ (2 * p))]
  · nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1 + y ^ (2 * p))]

noncomputable def d133D (p q : ℕ) : ℝ := rexp (d133B p q) * (1 + d133B p q ^ 2) * d133B p q

lemma d133_H_facts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p q : ℕ) (hq : q = 1 ∨ q = 2) (Y : Ω → ℝ) (hY : Measurable Y)
    (htail : ∀ u : ℝ, 0 < u → (μ {ω | u < |Y ω|}).toReal ≤ rexp (1 - u ^ q)) :
    0 ≤ d133B p q ∧
    Integrable (fun ω => rexp (d133B p q) * (1 + d133B p q ^ 2) * d133F p q |Y ω|) μ ∧
    ∫ ω, rexp (d133B p q) * (1 + d133B p q ^ 2) * d133F p q |Y ω| ∂μ ≤ d133D p q ∧
    Integrable (fun ω => |Y ω| ^ p) μ ∧ ∫ ω, |Y ω| ^ p ∂μ ≤ d133B p q := by
  obtain ⟨hI, hB⟩ := d133_moment p q hq Y hY htail
  have hB0 : 0 ≤ d133B p q := le_trans (integral_nonneg (fun ω => (d133F_pos p q _
    (abs_nonneg _)).le)) hB
  have hIp : Integrable (fun ω => |Y ω| ^ p) μ := by
    refine hI.mono' ((hY.abs.pow_const p).aestronglyMeasurable) (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (d133_pow_le_F p q _ (abs_nonneg _)).1
  refine ⟨hB0, hI.const_mul _, ?_, hIp, ?_⟩
  · rw [integral_const_mul, d133D]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  · exact le_trans (integral_mono hIp hI (fun ω => (d133_pow_le_F p q _ (abs_nonneg _)).1)) hB

lemma d133_mgf_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p q : ℕ) (hq : q = 1 ∨ q = 2) (Y : Ω → ℝ) (hY : Measurable Y)
    (htail : ∀ u : ℝ, 0 < u → (μ {ω | u < |Y ω|}).toReal ≤ rexp (1 - u ^ q))
    (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    mgf (fun ω => (∫ x, |Y x| ^ p ∂μ) - |Y ω| ^ p) μ l ≤ rexp (l ^ 2 * d133D p q) := by
  obtain ⟨hB0, hHi, hHD, hIp, hmB⟩ := d133_H_facts p q hq Y hY htail
  set B := d133B p q
  set m := ∫ x, |Y x| ^ p ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg (fun ω => by positivity)
  apply d133_mgf_le _ _ l _ hl0 ((integrable_const m).sub hIp) _ _ hHi hHD
  · intro ω
    have hz : 0 ≤ |Y ω| ^ p := by positivity
    have hF := d133_pow_le_F p q _ (abs_nonneg (Y ω))
    have h1 : max (l * (m - |Y ω| ^ p)) 0 ≤ B := by
      apply max_le _ hB0
      have : l * (m - |Y ω| ^ p) ≤ l * m := by nlinarith
      nlinarith
    have h2 : rexp (max (l * (m - |Y ω| ^ p)) 0) ≤ rexp B := Real.exp_le_exp.mpr h1
    have h3 : (m - |Y ω| ^ p) ^ 2 ≤ (1 + B ^ 2) * d133F p q |Y ω| := by
      have : (|Y ω| ^ p) ^ 2 = |Y ω| ^ (2 * p) := by ring
      have hF1 : 1 ≤ d133F p q |Y ω| := by
        have he := Real.one_le_exp (by positivity : (0:ℝ) ≤ |Y ω| ^ q / 4)
        have hp2 := pow_nonneg (abs_nonneg (Y ω)) (2 * p)
        unfold d133F; nlinarith
      nlinarith [mul_le_mul hmB hmB hm0 hB0]
    calc (m - |Y ω| ^ p) ^ 2 * rexp (max (l * (m - |Y ω| ^ p)) 0)
        ≤ ((1 + B ^ 2) * d133F p q |Y ω|) * rexp B :=
          mul_le_mul h3 h2 (Real.exp_pos _).le (by
            have := d133F_pos p q _ (abs_nonneg (Y ω)); positivity)
      _ = _ := by ring
  · show ∫ ω, (m - |Y ω| ^ p) ∂μ = 0
    rw [integral_sub (integrable_const m) hIp]; simp [hm]
  · refine Integrable.of_bound (C := rexp (l * m)) ?_ (ae_of_all _ (fun ω => ?_))
    · exact (Real.measurable_exp.comp ((measurable_const.sub (hY.abs.pow_const p)).const_mul
        l)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ |Y ω| ^ p := by positivity
      show l * (m - |Y ω| ^ p) ≤ l * m
      nlinarith

lemma d133_mgf_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p q : ℕ) (hq : q = 1 ∨ q = 2) (hp : 0 < p) (hqp : q ≤ p) (Y : Ω → ℝ) (hY : Measurable Y)
    (htail : ∀ u : ℝ, 0 < u → (μ {ω | u < |Y ω|}).toReal ≤ rexp (1 - u ^ q))
    (T : ℝ) (hT : 0 < T) (l : ℝ) (hl0 : 0 ≤ l) (hl : l ≤ T ^ ((q : ℝ) / p - 1) / 4) :
    mgf (fun ω => min (|Y ω| ^ p) T - ∫ x, min (|Y x| ^ p) T ∂μ) μ l ≤
      rexp (l ^ 2 * d133D p q) := by
  obtain ⟨hB0, hHi, hHD, hIp, hmB⟩ := d133_H_facts p q hq Y hY htail
  have hq1 : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  set B := d133B p q
  have hWm : Measurable (fun ω => min (|Y ω| ^ p) T) := (hY.abs.pow_const p).min measurable_const
  have hWi : Integrable (fun ω => min (|Y ω| ^ p) T) μ := by
    refine hIp.mono' hWm.aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
    have : 0 ≤ |Y ω| ^ p := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min this hT.le)]
    exact min_le_left _ _
  set m := ∫ x, min (|Y x| ^ p) T ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg (fun ω => le_min (by positivity) hT.le)
  have hmB' : m ≤ B := le_trans (integral_mono hWi hIp (fun ω => min_le_left _ _)) hmB
  apply d133_mgf_le (fun ω => min (|Y ω| ^ p) T - m) _ l _ hl0 (hWi.sub (integrable_const m))
    _ _ hHi hHD
  · intro ω
    show (min (|Y ω| ^ p) T - m) ^ 2 * rexp (max (l * (min (|Y ω| ^ p) T - m)) 0) ≤ _
    have hz : 0 ≤ |Y ω| ^ p := by positivity
    set W := min (|Y ω| ^ p) T with hW
    have hW0 : 0 ≤ W := le_min hz hT.le
    have hWZ : W ≤ |Y ω| ^ p := min_le_left _ _
    have htr := d133_trunc p q hp hq1 hqp T |Y ω| hT (abs_nonneg _)
    have hTp : 0 ≤ T ^ ((q : ℝ) / p - 1) := Real.rpow_nonneg hT.le _
    have h1 : max (l * (W - m)) 0 ≤ |Y ω| ^ q / 4 := by
      apply max_le _ (by positivity)
      have : l * W ≤ T ^ ((q : ℝ) / p - 1) / 4 * W := mul_le_mul_of_nonneg_right hl hW0
      have : l * (W - m) ≤ l * W := by nlinarith
      rw [← hW] at htr
      nlinarith
    have h2 : rexp (max (l * (W - m)) 0) ≤ rexp (|Y ω| ^ q / 4) := Real.exp_le_exp.mpr h1
    have h3 : (W - m) ^ 2 ≤ (1 + B ^ 2) * (1 + |Y ω| ^ (2 * p)) := by
      have e : (|Y ω| ^ p) ^ 2 = |Y ω| ^ (2 * p) := by ring
      have : W ^ 2 ≤ (|Y ω| ^ p) ^ 2 := pow_le_pow_left₀ hW0 hWZ 2
      have : m ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hm0 hmB' 2
      have hp2 : 0 ≤ |Y ω| ^ (2 * p) := by positivity
      nlinarith [mul_nonneg hW0 hm0, mul_nonneg (sq_nonneg B) hp2]
    have hBe : 1 ≤ rexp B := Real.one_le_exp hB0
    calc (W - m) ^ 2 * rexp (max (l * (W - m)) 0)
        ≤ ((1 + B ^ 2) * (1 + |Y ω| ^ (2 * p))) * rexp (|Y ω| ^ q / 4) :=
          mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
      _ = 1 * ((1 + B ^ 2) * d133F p q |Y ω|) := by unfold d133F; ring
      _ ≤ rexp B * ((1 + B ^ 2) * d133F p q |Y ω|) :=
          mul_le_mul_of_nonneg_right hBe (by
            have := d133F_pos p q _ (abs_nonneg (Y ω)); positivity)
      _ = _ := by ring
  · show ∫ ω, (min (|Y ω| ^ p) T - m) ∂μ = 0
    rw [integral_sub hWi (integrable_const m)]; simp [hm]
  · refine Integrable.of_bound (C := rexp (l * T)) ?_ (ae_of_all _ (fun ω => ?_))
    · exact (Real.measurable_exp.comp ((hWm.sub measurable_const).const_mul
        l)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      show l * (min (|Y ω| ^ p) T - m) ≤ l * T
      have := min_le_right (|Y ω| ^ p) T
      nlinarith

lemma d133_tailp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p q : ℕ) (hp : 0 < p) (Y : Ω → ℝ)
    (htail : ∀ u : ℝ, 0 < u → (μ {ω | u < |Y ω|}).toReal ≤ rexp (1 - u ^ q))
    (t : ℝ) (ht : 0 < t) :
    μ.real {ω | t < |Y ω| ^ p} ≤ rexp (1 - t ^ ((q : ℝ) / p)) := by
  set u := t ^ ((p : ℝ)⁻¹) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos ht _
  have hsub : {ω | t < |Y ω| ^ p} ⊆ {ω | u < |Y ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ (abs_nonneg _) h p
    rw [hu, Real.rpow_inv_natCast_pow ht.le hp.ne'] at this
    linarith
  have huq : u ^ q = t ^ ((q : ℝ) / p) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1; field_simp
  calc μ.real {ω | t < |Y ω| ^ p} ≤ μ.real {ω | u < |Y ω|} := measureReal_mono hsub
    _ ≤ _ := by rw [← huq]; exact htail u hu0

lemma d133_core {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p q : ℕ) (hq : q = 1 ∨ q = 2) (hp2 : 2 ≤ p) {n : ℕ} (Y : Fin n → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (htail : ∀ i, ∀ u : ℝ, 0 < u → (μ {ω | u < |Y i ω|}).toReal ≤ rexp (1 - u ^ q))
    (t : ℝ) (ht : 0 < t) (l1 l2 : ℝ) (hl1 : 0 ≤ l1) (hl1' : l1 ≤ t ^ ((q : ℝ) / p - 1) / 4)
    (hl2 : 0 ≤ l2) (hl2' : l2 ≤ 1) :
    μ.real {ω | t < |∑ i, (|Y i ω| ^ p - ∫ x, |Y i x| ^ p ∂μ)|} ≤
      n * rexp (1 - t ^ ((q : ℝ) / p)) + rexp (-l1 * t + n * l1 ^ 2 * d133D p q) +
        rexp (-l2 * t + n * l2 ^ 2 * d133D p q) := by
  have hp : 0 < p := by omega
  have hqp : q ≤ p := by rcases hq with rfl | rfl <;> omega
  set g1 : Fin n → ℝ → ℝ := fun i y => min (|y| ^ p) t - ∫ x, min (|Y i x| ^ p) t ∂μ with hg1
  set g2 : Fin n → ℝ → ℝ := fun i y => (∫ x, |Y i x| ^ p ∂μ) - |y| ^ p with hg2
  have hg1m : ∀ i, Measurable (g1 i) := fun i =>
    ((measurable_id.abs.pow_const p).min measurable_const).sub measurable_const
  have hg2m : ∀ i, Measurable (g2 i) := fun i =>
    measurable_const.sub (measurable_id.abs.pow_const p)
  have hI := fun i => d133_H_facts p q hq (Y i) (hY i) (htail i)
  have hsub : {ω | t < |∑ i, (|Y i ω| ^ p - ∫ x, |Y i x| ^ p ∂μ)|} ⊆
      ((⋃ i, {ω | t < |Y i ω| ^ p}) ∪ {ω | t ≤ ∑ i, (g1 i ∘ Y i) ω}) ∪
        {ω | t ≤ ∑ i, (g2 i ∘ Y i) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Function.comp, hg1, hg2] at hω ⊢
    rcases lt_abs.mp hω with h | h
    · left
      by_cases hex : ∃ i, t < |Y i ω| ^ p
      · left; exact hex
      · right
        push Not at hex
        refine le_trans h.le (Finset.sum_le_sum (fun i _ => ?_))
        rw [min_eq_left (hex i)]
        have hWi : Integrable (fun x => min (|Y i x| ^ p) t) μ := by
          refine (hI i).2.2.2.1.mono' (((hY i).abs.pow_const p).min
            measurable_const).aestronglyMeasurable (ae_of_all _ (fun x => ?_))
          have : 0 ≤ |Y i x| ^ p := by positivity
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min this ht.le)]
          exact min_le_left _ _
        have := integral_mono hWi (hI i).2.2.2.1 (fun x => min_le_left (|Y i x| ^ p) t)
        linarith
    · right
      rw [Finset.sum_sub_distrib] at h ⊢
      linarith
  have hA1 : μ.real (⋃ i, {ω | t < |Y i ω| ^ p}) ≤ n * rexp (1 - t ^ ((q : ℝ) / p)) := by
    calc _ ≤ ∑ i, μ.real {ω | t < |Y i ω| ^ p} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, rexp (1 - t ^ ((q : ℝ) / p)) := Finset.sum_le_sum (fun i _ =>
          d133_tailp p q hp (Y i) (htail i) t ht)
      _ = _ := by simp
  have hB1 : μ.real {ω | t ≤ ∑ i, (g1 i ∘ Y i) ω} ≤ rexp (-l1 * t + n * l1 ^ 2 * d133D p q) := by
    refine d133_chernoff (fun i => g1 i ∘ Y i) (hind.comp g1 hg1m)
      (fun i => (hg1m i).comp (hY i)) t ?_ l1 _ hl1 ?_ t
    · intro i ω
      simp only [Function.comp, hg1]
      have := min_le_right (|Y i ω| ^ p) t
      have : 0 ≤ ∫ x, min (|Y i x| ^ p) t ∂μ :=
        integral_nonneg (fun x => le_min (by positivity) ht.le)
      linarith
    · intro i
      exact d133_mgf_upper p q hq hp hqp (Y i) (hY i) (htail i) t ht l1 hl1 hl1'
  have hB2 : μ.real {ω | t ≤ ∑ i, (g2 i ∘ Y i) ω} ≤ rexp (-l2 * t + n * l2 ^ 2 * d133D p q) := by
    refine d133_chernoff (fun i => g2 i ∘ Y i) (hind.comp g2 hg2m)
      (fun i => (hg2m i).comp (hY i)) (d133B p q) ?_ l2 _ hl2 ?_ t
    · intro i ω
      simp only [Function.comp, hg2]
      have : 0 ≤ |Y i ω| ^ p := by positivity
      linarith [(hI i).2.2.2.2]
    · intro i
      exact d133_mgf_lower p q hq (Y i) (hY i) (htail i) l2 hl2 hl2'
  calc _ ≤ μ.real (((⋃ i, {ω | t < |Y i ω| ^ p}) ∪ {ω | t ≤ ∑ i, (g1 i ∘ Y i) ω}) ∪
        {ω | t ≤ ∑ i, (g2 i ∘ Y i) ω}) := measureReal_mono hsub
    _ ≤ μ.real ((⋃ i, {ω | t < |Y i ω| ^ p}) ∪ {ω | t ≤ ∑ i, (g1 i ∘ Y i) ω}) +
        μ.real {ω | t ≤ ∑ i, (g2 i ∘ Y i) ω} := measureReal_union_le _ _
    _ ≤ μ.real (⋃ i, {ω | t < |Y i ω| ^ p}) + μ.real {ω | t ≤ ∑ i, (g1 i ∘ Y i) ω} +
        μ.real {ω | t ≤ ∑ i, (g2 i ∘ Y i) ω} := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ _ := by gcongr

lemma d133_opt (n : ℕ) (hn : 0 < n) (D t Λ : ℝ) (hD : 0 < D) (ht : 0 < t) (hΛ : 0 ≤ Λ) :
    rexp (-(min (t / (2 * n * D)) Λ) * t + n * (min (t / (2 * n * D)) Λ) ^ 2 * D) ≤
      rexp (-(1 / 2) * min (t ^ 2 / (2 * n * D)) (Λ * t)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set l := min (t / (2 * n * D)) Λ with hl
  have hl0 : 0 ≤ l := le_min (by positivity) hΛ
  have hl1 : l ≤ t / (2 * n * D) := min_le_left _ _
  have h2 : n * l * D ≤ t / 2 := by
    have := mul_le_mul_of_nonneg_left hl1 (by positivity : (0:ℝ) ≤ n * D)
    have e : (n : ℝ) * D * (t / (2 * n * D)) = t / 2 := by field_simp
    nlinarith
  have hlt : l * t = min (t ^ 2 / (2 * n * D)) (Λ * t) := by
    rw [hl, min_mul_of_nonneg _ _ ht.le]; congr 1; ring
  apply Real.exp_le_exp.mpr
  rw [← hlt]
  nlinarith [mul_le_mul_of_nonneg_left h2 hl0]

lemma d133_growth (p q : ℕ) (hq : q = 1 ∨ q = 2) (hp : 0 < p) (t : ℝ) (ht : 0 < t)
    (hs : 1 ≤ t ^ ((q : ℝ) / p)) :
    t ^ 2 ≤ 4 ^ (2 * p) * ((2 * p).factorial : ℝ) * rexp (t ^ ((q : ℝ) / p) / 4) := by
  set s := t ^ ((q : ℝ) / p) with hsdef
  have hq0 : (0 : ℝ) < q := by rcases hq with rfl | rfl <;> norm_num
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ht1 : 1 ≤ t := by
    by_contra h
    push Not at h
    have := Real.rpow_lt_one ht.le h (by positivity : (0:ℝ) < (q : ℝ) / p)
    linarith
  have hsp : s ^ p = t ^ q := by
    rw [hsdef, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_natCast]
    congr 1; field_simp
  have hqne : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
  have h1 : t ≤ t ^ q := le_self_pow₀ ht1 hqne
  have h2 : t ^ 2 ≤ s ^ (2 * p) := by
    rw [pow_mul', hsp]
    exact pow_le_pow_left₀ ht.le h1 2
  have h3 := Real.pow_div_factorial_le_exp (s / 4) (by positivity) (2 * p)
  have hf : (0 : ℝ) < ((2 * p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf, div_pow] at h3
  have h4 : s ^ (2 * p) = 4 ^ (2 * p) * (s ^ (2 * p) / 4 ^ (2 * p)) := by field_simp
  have h5 : (0:ℝ) < 4 ^ (2 * p) := by positivity
  calc t ^ 2 ≤ s ^ (2 * p) := h2
    _ = 4 ^ (2 * p) * (s ^ (2 * p) / 4 ^ (2 * p)) := h4
    _ ≤ 4 ^ (2 * p) * (rexp (s / 4) * ((2 * p).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 h5.le
    _ = _ := by ring

lemma d133_final (p q : ℕ) (hq : q = 1 ∨ q = 2) (hp2 : 2 ≤ p) (D : ℝ) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t → ∀ P : ℝ, P ≤ 1 →
      (∀ l1 l2 : ℝ, 0 ≤ l1 → l1 ≤ t ^ ((q : ℝ) / p - 1) / 4 → 0 ≤ l2 → l2 ≤ 1 →
        P ≤ n * rexp (1 - t ^ ((q : ℝ) / p)) + rexp (-l1 * t + n * l1 ^ 2 * D) +
          rexp (-l2 * t + n * l2 ^ 2 * D)) →
      P ≤ 2 * rexp (-c * min (t ^ 2 / n) (t ^ ((q : ℝ) / p))) := by
  have hp : 0 < p := by omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set G : ℝ := 4 ^ (2 * p) * ((2 * p).factorial : ℝ) with hG
  have hG1 : 1 ≤ G := by
    have : (1 : ℝ) ≤ ((2 * p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have : (1 : ℝ) ≤ 4 ^ (2 * p) := one_le_pow₀ (by norm_num)
    nlinarith
  set K0 : ℝ := 4 * rexp 1 * G with hK0
  have he1 : 1 ≤ rexp 1 := Real.one_le_exp zero_le_one
  have hK1 : 1 ≤ K0 := by nlinarith
  set c1 : ℝ := min (1 / (4 * D)) (1 / 8) with hc1
  have hc1p : 0 < c1 := lt_min (by positivity) (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set c : ℝ := min (c1 / 2) (Real.log 2 / K0) with hc
  have hcp : 0 < c := lt_min (by positivity) (by positivity)
  have hcc1 : c ≤ c1 / 2 := min_le_left _ _
  have hcK : c * K0 ≤ Real.log 2 := by
    have := min_le_right (c1 / 2) (Real.log 2 / K0)
    rw [← hc, le_div_iff₀ (by positivity)] at this; exact this
  have hc_half : c ≤ 1 / 2 := by nlinarith
  refine ⟨c, hcp, ?_⟩
  intro n hn t ht P hP1 hP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set α : ℝ := (q : ℝ) / p with hα
  have hα0 : 0 < α := by rcases hq with rfl | rfl <;> positivity
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hp']; rcases hq with rfl | rfl <;> (push_cast; linarith [show (2:ℝ) ≤ p by exact_mod_cast hp2])
  set s := t ^ α with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos ht α
  set μ0 := min (t ^ 2 / n) s with hμ0
  have hμ0p : 0 < μ0 := lt_min (by positivity) hs0
  have hμs : μ0 ≤ s := min_le_right _ _
  have hμn : μ0 ≤ t ^ 2 / n := min_le_left _ _
  by_cases hcase : 1 ≤ 2 * rexp (-c * μ0)
  · linarith
  push Not at hcase
  have hlog : Real.log 2 < c * μ0 := by
    by_contra h
    push Not at h
    have : rexp (-Real.log 2) ≤ rexp (-c * μ0) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
    linarith
  set e0 := rexp (-c * μ0) with he0
  have he0p : 0 < e0 := Real.exp_pos _
  -- choose parameters
  have hΛ1 : 0 ≤ t ^ (α - 1) / 4 := by have := Real.rpow_nonneg ht.le (α - 1); positivity
  have hP' := hP (min (t / (2 * n * D)) (t ^ (α - 1) / 4)) (min (t / (2 * n * D)) 1)
    (le_min (by positivity) hΛ1) (min_le_right _ _) (le_min (by positivity) zero_le_one)
    (min_le_right _ _)
  have hE1 := d133_opt n hn D t (t ^ (α - 1) / 4) hD ht hΛ1
  have hE2 := d133_opt n hn D t 1 hD ht zero_le_one
  have hts : t ^ (α - 1) / 4 * t = s / 4 := by
    rw [Real.rpow_sub_one ht.ne', hs]; field_simp
  rw [hts] at hE1
  have hA : 2 * c1 * μ0 ≤ t ^ 2 / (2 * n * D) := by
    have h1 : c1 ≤ 1 / (4 * D) := min_le_left _ _
    have h2 : 2 * c1 * μ0 ≤ 2 * (1 / (4 * D)) * (t ^ 2 / n) := by
      apply mul_le_mul (by linarith) hμn hμ0p.le (by positivity)
    have h3 : 2 * (1 / (4 * D)) * (t ^ 2 / n) = t ^ 2 / (2 * n * D) := by field_simp; ring
    linarith
  have hc18 : c1 ≤ 1 / 8 := min_le_right _ _
  have hc1μ := mul_le_mul_of_nonneg_right hc18 hμ0p.le
  have hB1 : 2 * c1 * μ0 ≤ s / 4 := by linarith
  have hB2 : 2 * c1 * μ0 ≤ 1 * t := by
    rcases le_total 1 t with ht1 | ht1
    · have : s ≤ t := by
        rw [hs]; calc t ^ α ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hα1
          _ = t := Real.rpow_one t
      linarith
    · have h1 : t ^ 2 / n ≤ t ^ 2 := div_le_self (sq_nonneg t) hn1
      have h2 : t ^ 2 ≤ t := by
        have := mul_le_mul_of_nonneg_left ht1 ht.le
        nlinarith
      linarith
  have hF1 : rexp (-(1 / 2) * min (t ^ 2 / (2 * n * D)) (s / 4)) ≤ rexp (-c1 * μ0) :=
    Real.exp_le_exp.mpr (by have := le_min hA hB1; linarith)
  have hF2 : rexp (-(1 / 2) * min (t ^ 2 / (2 * n * D)) (1 * t)) ≤ rexp (-c1 * μ0) :=
    Real.exp_le_exp.mpr (by have := le_min hA hB2; linarith)
  have hF3 : rexp (-c1 * μ0) ≤ e0 * e0 := by
    have : 2 * c * μ0 ≤ c1 * μ0 := mul_le_mul_of_nonneg_right (by linarith) hμ0p.le
    rw [he0, ← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  have he0h : e0 ≤ 1 / 2 := by rw [he0]; linarith
  have hF4 : e0 * e0 ≤ e0 / 2 := by
    have := mul_le_mul_of_nonneg_left he0h he0p.le; linarith
  -- union-bound term
  have hcs : c * μ0 ≤ c * s := mul_le_mul_of_nonneg_left hμs hcp.le
  have hsK : K0 < s := lt_of_mul_lt_mul_left (by linarith : c * K0 < c * s) hcp.le
  have hgr := d133_growth p q hq hp t ht (by rw [← hα, ← hs]; linarith)
  rw [← hα, ← hs, ← hG] at hgr
  set x := rexp (s / 4) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx2 : x ^ 2 = rexp (s / 2) := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hx4 : x ^ 4 = rexp s := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hxs : s / 4 < x := by have := Real.add_one_le_exp (s / 4); rw [← hx] at this; linarith
  have hnt : n * μ0 ≤ t ^ 2 := by rw [le_div_iff₀ hn'] at hμn; linarith
  have hnl : n * Real.log 2 ≤ c * t ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hlog hn'
    have h2 := mul_le_mul_of_nonneg_left hnt hcp.le
    linarith
  have hn_x : n * Real.log 2 ≤ c * G * x := by
    have := mul_le_mul_of_nonneg_left hgr hcp.le
    linarith
  have hclog : c ≤ Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hK1 hcp.le; linarith
  have hcGe : c * K0 * c ≤ Real.log 2 * Real.log 2 := by
    have h1 : c * K0 * c ≤ Real.log 2 * c := mul_le_mul_of_nonneg_right hcK hcp.le
    have h2 := mul_le_mul_of_nonneg_left hclog hl2.le
    linarith
  have hne : n * rexp 1 ≤ x ^ 2 := by
    have hpos : 0 < Real.log 2 * (4 * c) := by positivity
    have h1 : n * Real.log 2 * (4 * c * rexp 1) ≤ c * G * x * (4 * c * rexp 1) :=
      mul_le_mul_of_nonneg_right hn_x (by positivity)
    have h2 : c * G * x * (4 * c * rexp 1) = c * K0 * c * x := by rw [hK0]; ring
    have h3 : c * K0 * c * x ≤ Real.log 2 * Real.log 2 * x :=
      mul_le_mul_of_nonneg_right hcGe hx0.le
    have h4 : Real.log 2 ≤ 4 * c * x := by
      have : c * s ≤ c * (4 * x) := mul_le_mul_of_nonneg_left (by linarith) hcp.le
      linarith
    have h5 : Real.log 2 * Real.log 2 * x ≤ Real.log 2 * (4 * c * x) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hl2.le) hx0.le
    have : n * rexp 1 * (Real.log 2 * (4 * c)) ≤ x ^ 2 * (Real.log 2 * (4 * c)) := by
      have e1 : n * rexp 1 * (Real.log 2 * (4 * c)) = n * Real.log 2 * (4 * c * rexp 1) := by ring
      have e2 : x ^ 2 * (Real.log 2 * (4 * c)) = Real.log 2 * (4 * c * x) * x := by ring
      rw [e1, e2]; linarith
    exact le_of_mul_le_mul_right this hpos
  have hT1 : n * rexp (1 - s) ≤ e0 := by
    have h1 : n * rexp (1 - s) = n * rexp 1 / x ^ 4 := by
      rw [hx4, Real.exp_sub]; ring
    have h2 : n * rexp 1 / x ^ 4 ≤ x ^ 2 / x ^ 4 := div_le_div_of_nonneg_right hne (by positivity)
    have h3 : x ^ 2 / x ^ 4 = rexp (-(s / 2)) := by
      rw [Real.exp_neg, ← hx2]; field_simp
    have h4 : rexp (-(s / 2)) ≤ e0 := by
      have : c * s ≤ 1 / 2 * s := mul_le_mul_of_nonneg_right hc_half hs0.le
      rw [he0]; apply Real.exp_le_exp.mpr; linarith
    linarith
  calc P ≤ _ := hP'
    _ ≤ e0 + e0 / 2 + e0 / 2 := by
        gcongr
        · exact hE1.trans (hF1.trans (hF3.trans hF4))
        · exact hE2.trans (hF2.trans (hF3.trans hF4))
    _ = 2 * e0 := by ring

lemma d133_gauss_lower (t : ℝ) (ht : 1 ≤ t) :
    (√(2 * π))⁻¹ * rexp (-3) * rexp (-1 * √t) ≤
      ((gaussianReal 0 1) {x : ℝ | t < x ^ 4 - 3}).toReal := by
  set b := √(√t + 2) with hb
  have hst : 0 ≤ √t := Real.sqrt_nonneg t
  have hb2 : b ^ 2 = √t + 2 := Real.sq_sqrt (by positivity)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hts : (√t) ^ 2 = t := Real.sq_sqrt (by linarith)
  set k := (√(2 * π))⁻¹ * rexp (-3) * rexp (-1 * √t) with hk
  have hk0 : 0 ≤ k := by positivity
  have hsub : Set.Ioo b (b + 1) ⊆ {x : ℝ | t < x ^ 4 - 3} := by
    intro x hx
    simp only [Set.mem_Ioo] at hx
    simp only [Set.mem_ofPred_eq]
    have h1 : b ^ 2 < x ^ 2 := by nlinarith
    have h2 : (b ^ 2) ^ 2 < (x ^ 2) ^ 2 := by nlinarith
    nlinarith
  have hpt : ∀ x ∈ Set.Ioo b (b + 1), ENNReal.ofReal k ≤ gaussianPDF 0 1 x := by
    intro x hx
    simp only [Set.mem_Ioo] at hx
    rw [gaussianPDF_def]
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [hk, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hx0 : 0 ≤ x := by linarith
    have h1 : x ^ 2 ≤ (b + 1) ^ 2 := by nlinarith
    have : x ^ 2 ≤ 2 * √t + 6 := by nlinarith [sq_nonneg (b - 1)]
    linarith
  have hmeas : ENNReal.ofReal k ≤ (gaussianReal 0 1) {x : ℝ | t < x ^ 4 - 3} := by
    rw [gaussianReal_apply 0 one_ne_zero]
    calc ENNReal.ofReal k = ∫⁻ _ in Set.Ioo b (b + 1), ENNReal.ofReal k := by
          rw [setLIntegral_const, Real.volume_Ioo]; simp
      _ ≤ ∫⁻ x in Set.Ioo b (b + 1), gaussianPDF 0 1 x :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ ≤ _ := lintegral_mono_set hsub
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hmeas

lemma d133_conj2 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 1 ≤ t →
        c * Real.exp (-C * Real.sqrt t) ≤
          ((gaussianReal 0 1) {x : ℝ | t < x ^ 4 - 3}).toReal :=
  ⟨(√(2 * π))⁻¹ * rexp (-3), 1, by positivity, one_pos, fun t ht => by
    simpa using d133_gauss_lower t ht⟩

lemma d133_D_pos (p q : ℕ) (hq : q = 1 ∨ q = 2) : 0 < d133D p q := by
  have hB : 0 < d133B p q := by
    unfold d133B
    have := d133F_pos p q 1 zero_le_one
    have : 0 ≤ ∑' k : ℕ, d133F p q ((k : ℝ) + 2) * rexp (1 - ((k : ℝ) + 1) ^ q) :=
      tsum_nonneg (fun k => mul_nonneg (d133F_pos p q _ (by positivity)).le (Real.exp_pos _).le)
    linarith
  unfold d133D; positivity

lemma d133_conj1 :
    ∀ (q p : ℕ), (q = 1 ∨ q = 2) → 2 ≤ p →
      ∃ c : ℝ, 0 < c ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (n : ℕ) (X : Fin n → Ω → ℝ) (K : ℝ),
          0 < n → 0 < K → (∀ i, Measurable (X i)) → iIndepFun X μ →
          (∀ i, ∀ u : ℝ, 0 < u →
            (μ {ω | u < |X i ω|}).toReal ≤ Real.exp (1 - (u / K) ^ q)) →
          ∀ t : ℝ, 0 < t →
            (μ {ω | t < |OMA.S_mo_130207.centeredPowerSum μ X p ω|}).toReal ≤
              2 * Real.exp (-c * min
                (t ^ 2 / ((n : ℝ) * K ^ (2 * p)))
                ((t / K ^ p) ^ ((q : ℝ) / (p : ℝ)))) := by
  intro q p hq hp2
  obtain ⟨c, hc, hfin⟩ := d133_final p q hq hp2 (d133D p q) (d133_D_pos p q hq)
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ n X K hn hK hX hind htail t ht
  set Y : Fin n → Ω → ℝ := fun i ω => X i ω / K with hYdef
  have hY : ∀ i, Measurable (Y i) := fun i => (hX i).div_const K
  have hindY : iIndepFun Y μ := hind.comp (fun _ y => y / K) (fun _ => measurable_id.div_const K)
  have htailY : ∀ i, ∀ u : ℝ, 0 < u → (μ {ω | u < |Y i ω|}).toReal ≤ rexp (1 - u ^ q) := by
    intro i u hu
    have hset : {ω | u < |Y i ω|} = {ω | K * u < |X i ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hYdef, abs_div, abs_of_pos hK]
      rw [lt_div_iff₀ hK, mul_comm]
    rw [hset]
    have := htail i (K * u) (by positivity)
    rwa [mul_div_cancel_left₀ u hK.ne'] at this
  have hKp : 0 < K ^ p := by positivity
  set S : Ω → ℝ := fun ω => ∑ i, (|Y i ω| ^ p - ∫ x, |Y i x| ^ p ∂μ) with hS
  have hcps : ∀ ω, OMA.S_mo_130207.centeredPowerSum μ X p ω = K ^ p * S ω := by
    intro ω
    unfold OMA.S_mo_130207.centeredPowerSum
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hx : ∀ x, |X i x| ^ p = K ^ p * |Y i x| ^ p := by
      intro x
      simp only [hYdef, abs_div, abs_of_pos hK, div_pow]
      field_simp
    simp only [hx, integral_const_mul]
    ring
  have hset : {ω | t < |OMA.S_mo_130207.centeredPowerSum μ X p ω|} =
      {ω | t / K ^ p < |S ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hcps, abs_mul, abs_of_pos hKp]
    rw [div_lt_iff₀ hKp, mul_comm]
  rw [hset]
  have ht' : 0 < t / K ^ p := by positivity
  have hfinal := hfin n hn (t / K ^ p) ht' (μ.real {ω | t / K ^ p < |S ω|}) measureReal_le_one
    (fun l1 l2 h1 h1' h2 h2' => d133_core p q hq hp2 Y hY hindY htailY (t / K ^ p) ht' l1 l2
      h1 h1' h2 h2')
  have he : (t / K ^ p) ^ 2 / n = t ^ 2 / ((n : ℝ) * K ^ (2 * p)) := by
    rw [pow_mul', div_pow]; field_simp
  rw [he] at hfinal
  exact hfinal

theorem OMA.solution : type_of% @OMA.S_mo_130207.main := ⟨d133_conj1, d133_conj2⟩
