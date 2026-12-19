import OMAStatements.S_mo_473163

open OMA.S_mo_473163
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace OMA.P_mo_473163

instance instIsProbabilityMeasureCoeff : IsProbabilityMeasure coefficientMeasure := by
  constructor
  simp only [coefficientMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  rw [show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

instance instIsProbabilityMeasureLaw (n : ℕ) : IsProbabilityMeasure (law n) := by
  dsimp only [law]
  infer_instance

lemma measurePreserving_neg_coeff :
    MeasurePreserving (fun x : ℝ => -x) coefficientMeasure coefficientMeasure := by
  have hvol : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hres : MeasurePreserving (fun x : ℝ => -x)
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    refine ⟨measurable_neg, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
      Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter,
      hvol.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet, hpre]
  refine ⟨measurable_neg, ?_⟩
  rw [coefficientMeasure, Measure.map_smul, hres.map_eq]

lemma measurePreserving_signFlip (n : ℕ) (p : Fin (n + 1) → Prop) [DecidablePred p] :
    MeasurePreserving (fun (a : Fin (n + 1) → ℝ) i => if p i then -a i else a i)
      (law n) (law n) := by
  have hm : Measurable (fun (a : Fin (n + 1) → ℝ) i => if p i then -a i else a i) := by
    refine measurable_pi_lambda _ (fun i => ?_)
    by_cases hi : p i
    · simp only [hi, ↓reduceIte]
      exact (measurable_pi_apply i).neg
    · simp only [hi, ↓reduceIte]
      exact measurable_pi_apply i
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (a : Fin (n + 1) → ℝ) i => if p i then -a i else a i) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i => (fun x : ℝ => if p i then -x else x) ⁻¹' s i) := by
    ext a
    simp
  rw [hpre, law, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : p i
  · simp only [hi, ↓reduceIte]
    exact measurePreserving_neg_coeff.measure_preimage (hs i).nullMeasurableSet
  · simp [hi]

lemma ae_mem_Ioo_law (n : ℕ) :
    ∀ᵐ a ∂(law n), ∀ i : Fin (n + 1), a i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin (n + 1) => Set.Ioo (-1 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have h1 : law n (Set.univ.pi fun _ : Fin (n + 1) => Set.Ioo (-1 : ℝ) 1) = 1 := by
    rw [law, Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [coefficientMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
    rw [show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hcompl : law n (Set.univ.pi fun _ : Fin (n + 1) => Set.Ioo (-1 : ℝ) 1)ᶜ = 0 := by
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, h1, tsub_self]
  filter_upwards [compl_mem_ae_iff.mpr hcompl] with a ha i
  have ha' : a ∈ Set.univ.pi fun _ : Fin (n + 1) => Set.Ioo (-1 : ℝ) 1 := by simpa using ha
  exact ha' i (Set.mem_univ i)

lemma ae_ne_zero_law (n : ℕ) : ∀ᵐ a ∂(law n), a 0 ≠ 0 := by
  have h0 : law n {a : Fin (n + 1) → ℝ | a 0 = 0} = 0 := by
    have hmp : MeasurePreserving (Function.eval (0 : Fin (n + 1))) (law n) coefficientMeasure :=
      measurePreserving_eval (fun _ => coefficientMeasure) 0
    have hpre : {a : Fin (n + 1) → ℝ | a 0 = 0} =
        (Function.eval (0 : Fin (n + 1)) : (Fin (n + 1) → ℝ) → ℝ) ⁻¹' {(0 : ℝ)} := rfl
    rw [hpre, hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    simp [coefficientMeasure]
  rw [ae_iff]
  convert h0 using 2
  ext a
  simp

lemma coeff_integral_pow (k : ℕ) :
    ∫ x, x ^ k ∂coefficientMeasure = ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (2 * (k + 1)) := by
  rw [coefficientMeasure, integral_smul_measure, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_inv, one_div, smul_eq_mul]
  field_simp

lemma coeff_measure_abs_add_le (c ε : ℝ) (_hε : 0 ≤ ε) :
    coefficientMeasure {x : ℝ | |x + c| ≤ ε} ≤ ENNReal.ofReal ε := by
  have hsub : {x : ℝ | |x + c| ≤ ε} ⊆ Set.Icc (-c - ε) (-c + ε) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  calc coefficientMeasure {x : ℝ | |x + c| ≤ ε}
      ≤ coefficientMeasure (Set.Icc (-c - ε) (-c + ε)) := measure_mono hsub
    _ ≤ (1 / 2 : ℝ≥0∞) * volume (Set.Icc (-c - ε) (-c + ε)) := by
        simp only [coefficientMeasure, Measure.smul_apply, smul_eq_mul]
        gcongr
        exact Measure.restrict_le_self
    _ = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * ε) := by
        rw [Real.volume_Icc]
        congr 2
        ring
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
        simp only [one_div, ENNReal.ofReal_ofNat]
        rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

noncomputable def revPoly (n : ℕ) (a : Fin (n + 1) → ℝ) (w : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), a i * w ^ i.val

lemma continuous_revPoly (n : ℕ) (a : Fin (n + 1) → ℝ) : Continuous (revPoly n a) := by
  unfold revPoly
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i.val)

lemma measurable_revPoly (n : ℕ) (w : ℝ) : Measurable (fun a => revPoly n a w) := by
  unfold revPoly
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const

lemma randomPolynomial_ne_zero {n : ℕ} {a : Fin (n + 1) → ℝ} (ha0 : a 0 ≠ 0) :
    randomPolynomial n a ≠ 0 := by
  intro h
  have hc : (randomPolynomial n a).coeff n = (a 0 : ℂ) := by
    unfold randomPolynomial
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      have : 0 < i.val := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
      omega
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  rw [h, Polynomial.coeff_zero] at hc
  exact ha0 (Complex.ofReal_eq_zero.mp hc.symm)

lemma revPoly_eq_zero_imp_root {n : ℕ} {a : Fin (n + 1) → ℝ} {w : ℝ}
    (hw : w ≠ 0) (h0 : revPoly n a w = 0) :
    (randomPolynomial n a).eval ((w⁻¹ : ℝ) : ℂ) = 0 := by
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have hpow : (w : ℂ) ^ n ≠ 0 := pow_ne_zero n hwC
  have hmul : (w : ℂ) ^ n * (randomPolynomial n a).eval ((w⁻¹ : ℝ) : ℂ) = 0 := by
    unfold randomPolynomial
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    have hterm : ∀ i : Fin (n + 1),
        (w : ℂ) ^ n * (Polynomial.C (a i : ℂ) * Polynomial.X ^ (n - i.val)).eval ((w⁻¹ : ℝ) : ℂ) =
        (a i : ℂ) * (w : ℂ) ^ i.val := by
      intro i
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Complex.ofReal_inv]
      have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
      have h1 : (w : ℂ) ^ n * ((w : ℂ)⁻¹) ^ (n - i.val) = (w : ℂ) ^ i.val := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hwC), ← pow_add,
          Nat.add_sub_of_le hi]
      calc (w : ℂ) ^ n * ((a i : ℂ) * (w : ℂ)⁻¹ ^ (n - i.val))
          = (a i : ℂ) * ((w : ℂ) ^ n * (w : ℂ)⁻¹ ^ (n - i.val)) := by ring
        _ = (a i : ℂ) * (w : ℂ) ^ i.val := by rw [h1]
    simp_rw [hterm]
    have hcast : ∑ i : Fin (n + 1), (a i : ℂ) * (w : ℂ) ^ i.val = ((revPoly n a w : ℝ) : ℂ) := by
      unfold revPoly
      push_cast
      rfl
    rw [hcast, h0, Complex.ofReal_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hpow

lemma exists_root_in_Ioo {n : ℕ} {a : Fin (n + 1) → ℝ} {u v : ℝ} (huv : u < v)
    (hsign : revPoly n a u * revPoly n a v < 0) :
    ∃ w ∈ Set.Ioo u v, revPoly n a w = 0 := by
  have hc : ContinuousOn (revPoly n a) (Set.Icc u v) := (continuous_revPoly n a).continuousOn
  by_cases hu : revPoly n a u < 0
  · have hv : 0 < revPoly n a v := by nlinarith
    exact intermediate_value_Ioo huv.le hc ⟨hu, hv⟩
  · push Not at hu
    have hu' : 0 < revPoly n a u := by
      rcases eq_or_lt_of_le hu with h | h
      · rw [← h, zero_mul] at hsign; linarith
      · exact h
    have hv : revPoly n a v < 0 := by nlinarith
    exact intermediate_value_Ioo' huv.le hc ⟨hv, hu'⟩

lemma outsideCount_ge_signChanges {n : ℕ} {a : Fin (n + 1) → ℝ} (ha0 : a 0 ≠ 0)
    {r : ℝ} (_hr : 0 < r) {k : ℕ} (u v : Fin k → ℝ)
    (huv : ∀ j, u j < v j)
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (Set.Ioo (u j₁) (v j₁)) (Set.Ioo (u j₂) (v j₂)))
    (hbd : ∀ j, ∀ w ∈ Set.Ioo (u j) (v j), w ≠ 0 ∧ |w| ≤ r) :
    (∑ j : Fin k, if revPoly n a (u j) * revPoly n a (v j) < 0 then (1 : ℕ) else 0) ≤
      outsideCount n (1 / r) a := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun j => revPoly n a (u j) * revPoly n a (v j) < 0
  have hsum : (∑ j : Fin k, if revPoly n a (u j) * revPoly n a (v j) < 0 then (1 : ℕ) else 0) =
      S.card := by
    simp [S]
  rw [hsum]
  have hpick : ∀ j ∈ S, ∃ w ∈ Set.Ioo (u j) (v j), revPoly n a w = 0 := fun j hj =>
    exists_root_in_Ioo (huv j) (Finset.mem_filter.mp hj).2
  choose w hw_mem hw_zero using hpick
  let f : Fin k → ℂ := fun j => if hj : j ∈ S then (((w j hj)⁻¹ : ℝ) : ℂ) else 0
  have hinj : Set.InjOn f S := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ ∈ S := Finset.mem_coe.mp hj₁
    have hj₂' : j₂ ∈ S := Finset.mem_coe.mp hj₂
    simp only [f, dif_pos hj₁', dif_pos hj₂'] at heq
    have hinv : (w j₁ hj₁')⁻¹ = (w j₂ hj₂')⁻¹ := Complex.ofReal_injective heq
    have hw_eq : w j₁ hj₁' = w j₂ hj₂' := inv_injective hinv
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hw_mem j₁ hj₁') (hw_eq ▸ hw_mem j₂ hj₂')
  have hcard : S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  unfold outsideCount
  have hle : (S.image f).val ≤
      (randomPolynomial n a).roots.filter (fun z => 1 / r ≤ ‖z‖) := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ S.image f
    · have hc1 : Multiset.count z (S.image f).val = 1 :=
        Multiset.count_eq_one_of_mem (S.image f).nodup hz
      rw [hc1]
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      have hwj := hbd j (w j hj) (hw_mem j hj)
      have hroot : f j ∈ (randomPolynomial n a).roots := by
        rw [Polynomial.mem_roots (randomPolynomial_ne_zero ha0), Polynomial.IsRoot.def]
        simp only [f, dif_pos hj]
        exact revPoly_eq_zero_imp_root hwj.1 (hw_zero j hj)
      have hnorm : 1 / r ≤ ‖f j‖ := by
        simp only [f, dif_pos hj, Complex.norm_real, Real.norm_eq_abs, abs_inv]
        rw [one_div]
        exact inv_anti₀ (abs_pos.mpr hwj.1) hwj.2
      exact Multiset.one_le_count_iff_mem.mpr (Multiset.mem_filter.mpr ⟨hroot, hnorm⟩)
    · rw [Multiset.count_eq_zero.mpr hz]
      exact Nat.zero_le _
  exact Multiset.card_le_card hle

noncomputable def linForm (n : ℕ) (S : Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ)
    (a : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i ∈ S, c i * a i

lemma integrable_linForm_pow (n : ℕ) (S : Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ) (k : ℕ) :
    Integrable (fun a => linForm n S c a ^ k) (law n) := by
  have hcont : Continuous (fun a : Fin (n + 1) → ℝ => linForm n S c a ^ k) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).pow k
  refine Integrable.of_bound hcont.aestronglyMeasurable ((∑ i ∈ S, |c i|) ^ k) ?_
  filter_upwards [ae_mem_Ioo_law n] with a ha
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  calc |∑ i ∈ S, c i * a i|
      ≤ ∑ i ∈ S, |c i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, |c i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hai : |a i| ≤ 1 := by
          rw [abs_le]
          exact ⟨le_of_lt (ha i).1, le_of_lt (ha i).2⟩
        nlinarith [abs_nonneg (c i)]

lemma integral_mul_coord_pow_eq (n : ℕ) (S : Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hj : j ∉ S) (p q : ℕ) :
    ∫ a, linForm n S c a ^ p * a j ^ q ∂(law n) =
      (∫ a, linForm n S c a ^ p ∂(law n)) * (∫ x, x ^ q ∂coefficientMeasure) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have hmp : MeasurePreserving e.symm
      (coefficientMeasure.prod (Measure.pi fun _ : Fin n => coefficientMeasure)) (law n) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => coefficientMeasure) j).symm
  rw [← hmp.integral_comp']
  let g : (Fin n → ℝ) → ℝ := fun b =>
    (∑ i ∈ S, c i * e.symm (0, b) i) ^ p
  have hfg : ∀ z : ℝ × (Fin n → ℝ),
      linForm n S c (e.symm z) ^ p * (e.symm z j) ^ q = (z.1 ^ q) * g z.2 := by
    intro ⟨x, b⟩
    have hj_app : e.symm (x, b) j = x := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hS_app : ∀ i ∈ S, e.symm (x, b) i = e.symm (0, b) i := by
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hj_app, mul_comm]
    congr 1
    dsimp only [linForm, g]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hS_app i hi]
  simp_rw [hfg]
  rw [integral_prod_mul (fun x : ℝ => x ^ q) g, mul_comm]
  congr 1
  rw [← hmp.integral_comp']
  have hfg0 : ∀ z : ℝ × (Fin n → ℝ), linForm n S c (e.symm z) ^ p = (1 : ℝ) * g z.2 := by
    intro ⟨x, b⟩
    rw [one_mul]
    have hS_app : ∀ i ∈ S, e.symm (x, b) i = e.symm (0, b) i := by
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    dsimp only [linForm, g]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hS_app i hi]
  simp_rw [hfg0]
  rw [integral_prod_mul (fun _ : ℝ => (1 : ℝ)) g]
  simp [measureReal_def]

lemma moments_linForm (n : ℕ) (S : Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ) :
    (∫ a, linForm n S c a ^ 2 ∂(law n) = (1 / 3 : ℝ) * ∑ i ∈ S, c i ^ 2) ∧
    (∫ a, linForm n S c a ^ 4 ∂(law n) ≤ 3 * (∫ a, linForm n S c a ^ 2 ∂(law n)) ^ 2) := by
  classical
  have h1 : ∫ x : ℝ, x ^ 1 ∂coefficientMeasure = 0 := by
    rw [coeff_integral_pow 1]; norm_num
  have h2 : ∫ x : ℝ, x ^ 2 ∂coefficientMeasure = 1 / 3 := by
    rw [coeff_integral_pow 2]; norm_num
  have h3 : ∫ x : ℝ, x ^ 3 ∂coefficientMeasure = 0 := by
    rw [coeff_integral_pow 3]; norm_num
  have h4 : ∫ x : ℝ, x ^ 4 ∂coefficientMeasure = 1 / 5 := by
    rw [coeff_integral_pow 4]; norm_num
  induction S using Finset.induction_on with
  | empty =>
    simp [linForm]
  | @insert j S hj ih =>
    have hlin : ∀ a, linForm n (insert j S) c a = linForm n S c a + c j * a j := by
      intro a
      simp [linForm, Finset.sum_insert hj, add_comm]
    have hint_pq : ∀ p q : ℕ, Integrable (fun a => linForm n S c a ^ p * a j ^ q) (law n) := by
      intro p q
      have hcont : Continuous (fun a : Fin (n + 1) → ℝ => linForm n S c a ^ p * a j ^ q) :=
        ((continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).pow p).mul
          ((continuous_apply j).pow q)
      refine Integrable.of_bound hcont.aestronglyMeasurable ((∑ i ∈ S, |c i|) ^ p * 1) ?_
      filter_upwards [ae_mem_Ioo_law n] with a ha
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
      have hS : |linForm n S c a| ^ p ≤ (∑ i ∈ S, |c i|) ^ p := by
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
        calc |∑ i ∈ S, c i * a i|
            ≤ ∑ i ∈ S, |c i * a i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ S, |c i| := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              have hai : |a i| ≤ 1 := abs_le.mpr ⟨le_of_lt (ha i).1, le_of_lt (ha i).2⟩
              nlinarith [abs_nonneg (c i)]
      have haj : |a j| ^ q ≤ 1 := by
        have : |a j| ≤ 1 := abs_le.mpr ⟨le_of_lt (ha j).1, le_of_lt (ha j).2⟩
        exact pow_le_one₀ (abs_nonneg _) this
      exact mul_le_mul hS haj (pow_nonneg (abs_nonneg _) _) (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) _)
    have hsq : ∫ a, linForm n (insert j S) c a ^ 2 ∂(law n) =
        (∫ a, linForm n S c a ^ 2 ∂(law n)) + (1 / 3 : ℝ) * c j ^ 2 := by
      have hexp : (fun a => linForm n (insert j S) c a ^ 2) =
          (fun a => linForm n S c a ^ 2 + (2 * c j) * (linForm n S c a ^ 1 * a j ^ 1) +
            c j ^ 2 * (linForm n S c a ^ 0 * a j ^ 2)) := by
        ext a; rw [hlin]; ring
      rw [hexp, integral_add, integral_add, integral_const_mul, integral_const_mul,
        integral_mul_coord_pow_eq n S c j hj 1 1, integral_mul_coord_pow_eq n S c j hj 0 2,
        h1, h2]
      · simp [measureReal_def]; ring
      · exact integrable_linForm_pow n S c 2
      · exact (hint_pq 1 1).const_mul _
      · exact (integrable_linForm_pow n S c 2).add ((hint_pq 1 1).const_mul _)
      · exact (hint_pq 0 2).const_mul _
    refine ⟨?_, ?_⟩
    · rw [hsq, ih.1, Finset.sum_insert hj]
      ring
    · have hexp4 : (fun a => linForm n (insert j S) c a ^ 4) =
          (fun a => linForm n S c a ^ 4 +
            (4 * c j) * (linForm n S c a ^ 3 * a j ^ 1) +
            (6 * c j ^ 2) * (linForm n S c a ^ 2 * a j ^ 2) +
            (4 * c j ^ 3) * (linForm n S c a ^ 1 * a j ^ 3) +
            c j ^ 4 * (linForm n S c a ^ 0 * a j ^ 4)) := by
        ext a; rw [hlin]; ring
      have hi0 := integrable_linForm_pow n S c 4
      have hi1 := (hint_pq 3 1).const_mul (4 * c j)
      have hi2 := (hint_pq 2 2).const_mul (6 * c j ^ 2)
      have hi3 := (hint_pq 1 3).const_mul (4 * c j ^ 3)
      have hi4 := (hint_pq 0 4).const_mul (c j ^ 4)
      rw [hexp4, integral_add, integral_add, integral_add, integral_add,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_mul_coord_pow_eq n S c j hj 3 1,
        integral_mul_coord_pow_eq n S c j hj 2 2,
        integral_mul_coord_pow_eq n S c j hj 1 3,
        integral_mul_coord_pow_eq n S c j hj 0 4,
        h1, h2, h3, h4]
      · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
        rw [hsq]
        nlinarith [ih.2, sq_nonneg (c j ^ 2)]
      · exact hi0
      · exact hi1
      · exact hi0.add hi1
      · exact hi2
      · exact (hi0.add hi1).add hi2
      · exact hi3
      · exact ((hi0.add hi1).add hi2).add hi3
      · exact hi4

lemma paley_zygmund_law {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Measurable f)
    (hf2 : Integrable (fun a => f a ^ 2) (law n))
    (hf4 : Integrable (fun a => f a ^ 4) (law n))
    (h4 : ∫ a, f a ^ 4 ∂(law n) ≤ 3 * (∫ a, f a ^ 2 ∂(law n)) ^ 2)
    {M : ℝ} (_hM : 0 ≤ M) (hV : 10 * M ^ 2 ≤ ∫ a, f a ^ 2 ∂(law n))
    (hVpos : 0 < ∫ a, f a ^ 2 ∂(law n)) :
    ENNReal.ofReal (27 / 100 : ℝ) ≤ law n {a | M < |f a|} := by
  let E : Set (Fin (n + 1) → ℝ) := {a | M < |f a|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hf.abs
  set V := ∫ a, f a ^ 2 ∂(law n)
  set I_E := ∫ a in E, f a ^ 2 ∂(law n)
  set p := (law n E).toReal
  have hp_nonneg : 0 ≤ p := ENNReal.toReal_nonneg
  have hsplit : V = I_E + ∫ a in Eᶜ, f a ^ 2 ∂(law n) :=
    (integral_add_compl hE hf2).symm
  have hcompl_le : ∫ a in Eᶜ, f a ^ 2 ∂(law n) ≤ M ^ 2 := by
    have h1 : ∫ a in Eᶜ, f a ^ 2 ∂(law n) ≤ ∫ _ in Eᶜ, M ^ 2 ∂(law n) := by
      refine setIntegral_mono_on hf2.integrableOn (integrableOn_const (measure_ne_top _ _))
        hE.compl fun a ha => ?_
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at ha
      calc f a ^ 2 = |f a| ^ 2 := (sq_abs _).symm
        _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    refine h1.trans ?_
    simp only [setIntegral_const, smul_eq_mul, Measure.real]
    have hle1 : (law n Eᶜ).toReal ≤ 1 := by
      have : law n Eᶜ ≤ 1 := by rw [← measure_univ (μ := law n)]; exact measure_mono (Set.subset_univ _)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    nlinarith [sq_nonneg M]
  have hIE_ge : V - M ^ 2 ≤ I_E := by linarith
  have hIE_pos : 0 < I_E := by nlinarith
  have hcs : ∀ t : ℝ, 0 ≤ t ^ 2 * p - 2 * t * I_E + ∫ a in E, f a ^ 4 ∂(law n) := by
    intro t
    have hnn : 0 ≤ ∫ a in E, (t - f a ^ 2) ^ 2 ∂(law n) :=
      setIntegral_nonneg hE fun a _ => sq_nonneg _
    have hexp : (fun a => (t - f a ^ 2) ^ 2) = (fun a => t ^ 2 - (2 * t) * f a ^ 2 + f a ^ 4) := by
      ext a; ring
    rw [hexp, integral_add, integral_sub, setIntegral_const, integral_const_mul] at hnn
    · simp only [smul_eq_mul, Measure.real] at hnn
      linarith
    · exact integrableOn_const (measure_ne_top _ _)
    · exact hf2.integrableOn.const_mul _
    · exact (integrableOn_const (measure_ne_top _ _)).sub (hf2.integrableOn.const_mul _)
    · exact hf4.integrableOn
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := le_antisymm (not_lt.mp hp0) hp_nonneg
    have hmu0 : law n E = 0 := (ENNReal.toReal_eq_zero_iff _).mp hpz |>.resolve_right (measure_ne_top _ _)
    have : I_E = 0 := by simp [I_E, hmu0]
    linarith
  have h4E : ∫ a in E, f a ^ 4 ∂(law n) ≤ 3 * V ^ 2 := by
    have : ∫ a in E, f a ^ 4 ∂(law n) ≤ ∫ a, f a ^ 4 ∂(law n) :=
      setIntegral_le_integral hf4 (ae_of_all _ fun a => by positivity)
    linarith
  have hcs_t := hcs (I_E / p)
  have hkey : I_E ^ 2 ≤ p * (3 * V ^ 2) := by
    have h1 : (I_E / p) ^ 2 * p - 2 * (I_E / p) * I_E = -(I_E ^ 2 / p) := by
      field_simp; ring
    rw [h1] at hcs_t
    have h2 : I_E ^ 2 / p ≤ 3 * V ^ 2 := by linarith
    have h3 := (div_le_iff₀ hp_pos).mp h2
    linarith
  have hp_ge : (27 / 100 : ℝ) ≤ p := by
    have hsq : (9 / 10 * V) ^ 2 ≤ I_E ^ 2 := by nlinarith
    have hV2 : 0 < 3 * V ^ 2 := by positivity
    nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law n) E)]
  exact ENNReal.ofReal_le_ofReal hp_ge

lemma exists_next_radius (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ s ∈ Set.Ioo r 1, ∃ N : ℕ, ∀ n ≥ N,
      ENNReal.ofReal (1 / 4 : ℝ) ≤ 2 * law n {a | revPoly n a r * revPoly n a s < 0} := by
  have htend : Tendsto (fun m : ℕ => r ^ (m + 1) / (1 - r)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => r ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
    simpa using h0.div_const (1 - r)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))).exists
  let M : ℝ := (m + 1 : ℝ)
  have hM_pos : 0 < M := by positivity
  let K : ℕ := Nat.ceil (60 * M ^ 2) + 1
  let N : ℕ := m + K
  have hK_ge : 60 * M ^ 2 ≤ (K : ℝ) := by
    have := Nat.le_ceil (60 * M ^ 2)
    have : (Nat.ceil (60 * M ^ 2) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have htend_s : Tendsto (fun s : ℝ => s ^ (2 * N)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ => s ^ (2 * N)) := continuous_pow (2 * N)
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), (1 / 2 : ℝ) < s ^ (2 * N) :=
    htend_s.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev2 : ∀ᶠ s in 𝓝[<] (1 : ℝ), r < s ∧ s < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hr1)).and self_mem_nhdsWithin
  obtain ⟨s, hs_pow, hsr, hs1⟩ := (hev1.and hev2).exists
  have hs0 : 0 < s := lt_of_le_of_lt hr0 hsr
  refine ⟨s, ⟨hsr, hs1⟩, N, fun n hn => ?_⟩
  let S_A : Finset (Fin (n + 1)) := Finset.univ.filter fun i => i.val ≤ m
  let S_B : Finset (Fin (n + 1)) := Finset.univ.filter fun i => m < i.val
  let A : (Fin (n + 1) → ℝ) → ℝ → ℝ := fun a w => ∑ i ∈ S_A, a i * w ^ i.val
  let B : (Fin (n + 1) → ℝ) → ℝ → ℝ := fun a w => ∑ i ∈ S_B, a i * w ^ i.val
  have hAB : ∀ a w, revPoly n a w = A a w + B a w := by
    intro a w
    unfold revPoly
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => i.val ≤ m)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i; simp [S_B]
  let E_A : Set (Fin (n + 1) → ℝ) := {a | 1 / 20 < |A a r|}
  let E_B : Set (Fin (n + 1) → ℝ) := {a | M < |B a s|}
  let S_sign : Set (Fin (n + 1) → ℝ) := {a | revPoly n a r * revPoly n a s < 0}
  have hmeasA : Measurable (fun a => A a r) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const
  have hmeasB : Measurable (fun a => B a s) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const
  have hEA_meas : MeasurableSet E_A := measurableSet_lt measurable_const hmeasA.abs
  have hEB_meas : MeasurableSet E_B := measurableSet_lt measurable_const hmeasB.abs
  have hSsign_meas : MeasurableSet S_sign :=
    measurableSet_lt ((measurable_revPoly n r).mul (measurable_revPoly n s)) measurable_const
  -- Independence of E_A and E_B via piEquivPiSubtypeProd
  have hindep : law n (E_A ∩ E_B) = law n E_A * law n E_B := by
    let p : Fin (n + 1) → Prop := fun i => i.val ≤ m
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + 1) => ℝ) p
    have hmp : MeasurePreserving e (law n)
        ((Measure.pi fun _ : {i : Fin (n + 1) // p i} => coefficientMeasure).prod
          (Measure.pi fun _ : {i : Fin (n + 1) // ¬ p i} => coefficientMeasure)) :=
      measurePreserving_piEquivPiSubtypeProd (fun _ => coefficientMeasure) p
    let A' : ({i : Fin (n + 1) // p i} → ℝ) → ℝ := fun x =>
      ∑ i : {i : Fin (n + 1) // p i}, x i * r ^ i.1.val
    let B' : ({i : Fin (n + 1) // ¬ p i} → ℝ) → ℝ := fun y =>
      ∑ i : {i : Fin (n + 1) // ¬ p i}, y i * s ^ i.1.val
    let U : Set ({i : Fin (n + 1) // p i} → ℝ) := {x | 1 / 20 < |A' x|}
    let V : Set ({i : Fin (n + 1) // ¬ p i} → ℝ) := {y | M < |B' y|}
    have hU : MeasurableSet U := measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const).abs
    have hV : MeasurableSet V := measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const).abs
    have hEA_eq : E_A = e ⁻¹' (U ×ˢ Set.univ) := by
      ext a
      simp only [E_A, U, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
      have : A a r = A' (e a).1 := by
        dsimp only [A, A', S_A]
        refine Finset.sum_bij
          (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun i hi => by
            simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd])
      rw [this]
    have hEB_eq : E_B = e ⁻¹' (Set.univ ×ˢ V) := by
      ext a
      simp only [E_B, V, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq]
      have : B a s = B' (e a).2 := by
        dsimp only [B, B', S_B]
        refine Finset.sum_bij
          (fun i hi => ⟨i, not_le.mpr (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp i.2⟩, rfl⟩)
          (fun i hi => by
            simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd])
      rw [this]
    have hinter_eq : E_A ∩ E_B = e ⁻¹' (U ×ˢ V) := by
      rw [hEA_eq, hEB_eq, ← Set.preimage_inter, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
    rw [hinter_eq, hEA_eq, hEB_eq,
      hmp.measure_preimage (hU.prod hV).nullMeasurableSet,
      hmp.measure_preimage (hU.prod MeasurableSet.univ).nullMeasurableSet,
      hmp.measure_preimage (MeasurableSet.univ.prod hV).nullMeasurableSet,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp
  -- Lower bound on law n E_A via coordinate 0
  have hEA_ge : ENNReal.ofReal (19 / 20 : ℝ) ≤ law n E_A := by
    have hcompl : law n E_Aᶜ ≤ ENNReal.ofReal (1 / 20 : ℝ) := by
      let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp0 : MeasurePreserving e0.symm
          (coefficientMeasure.prod (Measure.pi fun _ : Fin n => coefficientMeasure)) (law n) :=
        (measurePreserving_piFinSuccAbove (fun _ => coefficientMeasure) 0).symm
      rw [← hmp0.measure_preimage hEA_meas.compl.nullMeasurableSet]
      -- Use swap to integrate over rest first
      have hswap : ∀ b : Fin n → ℝ,
          coefficientMeasure {x : ℝ | e0.symm (x, b) ∈ E_Aᶜ} ≤ ENNReal.ofReal (1 / 20 : ℝ) := by
        intro b
        let rest : ℝ := ∑ i ∈ S_A.erase 0, e0.symm (0, b) i * r ^ i.val
        have hset : {x : ℝ | e0.symm (x, b) ∈ E_Aᶜ} = {x : ℝ | |x + rest| ≤ 1 / 20} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, E_A, not_lt]
          have h0in : (0 : Fin (n + 1)) ∈ S_A := by simp [S_A]
          have hsum : A (e0.symm (x, b)) r = x + rest := by
            dsimp only [A, rest]
            rw [← Finset.add_sum_erase _ _ h0in]
            have h0val : e0.symm (x, b) 0 * r ^ (0 : Fin (n + 1)).val = x := by
              simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply]
            rw [h0val]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
            simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [hsum]
        rw [hset]
        exact coeff_measure_abs_add_le rest (1 / 20) (by norm_num)
      rw [Measure.prod_apply_symm (hmp0.measurable hEA_meas.compl)]
      calc _
          ≤ ∫⁻ _b, ENNReal.ofReal (1 / 20 : ℝ)
              ∂(Measure.pi fun _ : Fin n => coefficientMeasure) :=
            lintegral_mono fun b => hswap b
        _ = ENNReal.ofReal (1 / 20 : ℝ) := by simp
    have h1 : law n E_A + law n E_Aᶜ = 1 := by
      rw [measure_add_measure_compl hEA_meas, measure_univ]
    have h19 : ENNReal.ofReal (19 / 20 : ℝ) + ENNReal.ofReal (1 / 20 : ℝ) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hne : ENNReal.ofReal (1 / 20 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hle : ENNReal.ofReal (19 / 20 : ℝ) + ENNReal.ofReal (1 / 20 : ℝ) ≤
        law n E_A + ENNReal.ofReal (1 / 20 : ℝ) := by
      rw [h19, ← h1]
      gcongr
    exact (ENNReal.add_le_add_iff_right hne).mp hle
  -- Lower bound on law n E_B via Paley-Zygmund
  have hEB_ge : ENNReal.ofReal (27 / 100 : ℝ) ≤ law n E_B := by
    let c : Fin (n + 1) → ℝ := fun i => s ^ i.val
    have hBeq : ∀ a, B a s = linForm n S_B c a := fun a => by
      simp only [B, linForm, c]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hmom := moments_linForm n S_B c
    have hsum_ge : 30 * M ^ 2 ≤ ∑ i ∈ S_B, c i ^ 2 := by
      let T : Finset (Fin (n + 1)) := Finset.univ.filter fun i => m < i.val ∧ i.val ≤ N
      have hTsub : T ⊆ S_B := fun i hi => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [S_B, hi.1]
      have hTcard : T.card = K := by
        have hbij : T.card = (Finset.Ioc m N).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_Ioc.mpr hi
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro j hj
            rw [Finset.mem_Ioc] at hj
            have hlt : j < n + 1 := by omega
            exact ⟨⟨j, hlt⟩, by simp [T, hj.1, hj.2], rfl⟩
        rw [hbij, Nat.card_Ioc]
        omega
      have hterm : ∀ i ∈ T, (1 / 2 : ℝ) ≤ c i ^ 2 := by
        intro i hi
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have : c i ^ 2 = s ^ (2 * i.val) := by
          simp only [c, ← pow_mul, mul_comm]
        rw [this]
        have hpow_le : s ^ (2 * N) ≤ s ^ (2 * i.val) :=
          pow_le_pow_of_le_one hs0.le hs1.le (by omega)
        linarith
      calc 30 * M ^ 2
          ≤ (K : ℝ) * (1 / 2 : ℝ) := by linarith
        _ = ∑ _i ∈ T, (1 / 2 : ℝ) := by simp [hTcard]
        _ ≤ ∑ i ∈ T, c i ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ S_B, c i ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hTsub fun i _ _ => sq_nonneg _
    have hEB_eq' : E_B = {a | M < |linForm n S_B c a|} := by
      ext a; simp only [E_B, Set.mem_ofPred_eq, hBeq]
    have hV_ge : 10 * M ^ 2 ≤ ∫ a, linForm n S_B c a ^ 2 ∂(law n) := by
      rw [hmom.1]; linarith
    have hV_pos : 0 < ∫ a, linForm n S_B c a ^ 2 ∂(law n) := by nlinarith
    have hmeasL : Measurable (linForm n S_B c) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    rw [hEB_eq']
    exact paley_zygmund_law hmeasL (integrable_linForm_pow n S_B c 2)
      (integrable_linForm_pow n S_B c 4) hmom.2 hM_pos.le hV_ge hV_pos
  -- Relate E_A ∩ E_B to S_sign via sign flip on S_B
  let flipB : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun a i => if m < i.val then -a i else a i
  have hmp_flipB : MeasurePreserving flipB (law n) (law n) :=
    measurePreserving_signFlip n (fun i => m < i.val)
  have hcov : ∀ᵐ a ∂(law n), a ∈ E_A ∩ E_B → a ∈ S_sign ∪ flipB ⁻¹' S_sign := by
    filter_upwards [ae_mem_Ioo_law n] with a ha ⟨hA, hB⟩
    simp only [E_A, E_B, Set.mem_ofPred_eq] at hA hB
    have hBr : |B a r| < |A a r| := by
      have hB_le : |B a r| ≤ r ^ (m + 1) / (1 - r) := by
        calc |∑ i ∈ S_B, a i * r ^ i.val|
            ≤ ∑ i ∈ S_B, |a i * r ^ i.val| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ S_B, r ^ i.val := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
              have hai : |a i| ≤ 1 := abs_le.mpr ⟨le_of_lt (ha i).1, le_of_lt (ha i).2⟩
              nlinarith [pow_nonneg hr0 i.val]
          _ = ∑ j ∈ Finset.Ico (m + 1) (n + 1), r ^ j := by
              refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
              · intro i hi
                simp only [S_B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro j hj
                rw [Finset.mem_Ico] at hj
                exact ⟨⟨j, hj.2⟩, by simp [S_B]; omega, rfl⟩
              · intro _ _; rfl
          _ ≤ r ^ (m + 1) / (1 - r) := by
              have hshift : ∑ j ∈ Finset.Ico (m + 1) (n + 1), r ^ j =
                  r ^ (m + 1) * ∑ k ∈ Finset.range (n - m), r ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun j _ => j - (m + 1)) ?_ ?_ ?_ ?_
                · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
                · intro j₁ hj₁ j₂ hj₂ h
                  rw [Finset.mem_Ico] at hj₁ hj₂; omega
                · intro k hk; rw [Finset.mem_range] at hk
                  exact ⟨k + (m + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j hj; rw [Finset.mem_Ico] at hj
                  rw [← pow_add]; congr 1; omega
              rw [hshift, geom_sum_eq (ne_of_lt hr1)]
              have h1r : 0 < 1 - r := sub_pos.mpr hr1
              have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
              have hnum : (r ^ (n - m) - 1) / (r - 1) ≤ 1 / (1 - r) := by
                rw [show (r ^ (n - m) - 1) / (r - 1) = (1 - r ^ (n - m)) / (1 - r) by
                  field_simp; ring]
                exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (n - m)]) h1r.le
              calc r ^ (m + 1) * ((r ^ (n - m) - 1) / (r - 1))
                  ≤ r ^ (m + 1) * (1 / (1 - r)) :=
                    mul_le_mul_of_nonneg_left hnum (pow_nonneg hr0 _)
                _ = r ^ (m + 1) / (1 - r) := by ring
      linarith
    have hAs : |A a s| < |B a s| := by
      have hA_le : |A a s| ≤ M := by
        calc |∑ i ∈ S_A, a i * s ^ i.val|
            ≤ ∑ i ∈ S_A, |a i * s ^ i.val| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ S_A, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg hs0.le _)]
              have hai : |a i| ≤ 1 := abs_le.mpr ⟨le_of_lt (ha i).1, le_of_lt (ha i).2⟩
              have hsi : s ^ i.val ≤ 1 := pow_le_one₀ hs0.le hs1.le
              nlinarith [abs_nonneg (a i), pow_nonneg hs0.le i.val]
          _ = (S_A.card : ℝ) := by simp
          _ ≤ M := by
              have hcard : S_A.card ≤ m + 1 := by
                have hbij : S_A.card ≤ (Finset.range (m + 1)).card := by
                  refine Finset.card_le_card_of_injOn (fun i => i.val) ?_ ?_
                  · intro i hi
                    have hi' := Finset.mem_coe.mp hi
                    simp only [S_A, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
                    simp [Nat.lt_succ_iff.mpr hi']
                  · intro i₁ _ i₂ _ h; exact Fin.ext h
                simpa using hbij
              dsimp only [M]
              exact_mod_cast hcard
      linarith
    have hAflip : ∀ w, A (flipB a) w = A a w := fun w => by
      dsimp only [A, flipB]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [S_A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hnot : ¬ (m < i.val) := not_lt.mpr hi
      simp [hnot]
    have hBflip : ∀ w, B (flipB a) w = -B a w := fun w => by
      dsimp only [B, flipB]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [S_B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    simp only [Set.mem_union, Set.mem_preimage, S_sign, Set.mem_ofPred_eq, hAB, hAflip, hBflip]
    have h1 : B a r ^ 2 < A a r ^ 2 := sq_lt_sq.mpr hBr
    have h2 : A a s ^ 2 < B a s ^ 2 := sq_lt_sq.mpr hAs
    have hprod : ((A a r + B a r) * (A a s + B a s)) *
        ((A a r + -B a r) * (A a s + -B a s)) < 0 := by
      have : ((A a r + B a r) * (A a s + B a s)) *
          ((A a r + -B a r) * (A a s + -B a s)) =
          (A a r ^ 2 - B a r ^ 2) * (A a s ^ 2 - B a s ^ 2) := by ring
      rw [this]
      nlinarith
    by_contra h
    push Not at h
    nlinarith
  have hle_union : law n (E_A ∩ E_B) ≤ law n (S_sign ∪ flipB ⁻¹' S_sign) :=
    measure_mono_ae hcov
  have hunion_le : law n (S_sign ∪ flipB ⁻¹' S_sign) ≤ 2 * law n S_sign := by
    calc law n (S_sign ∪ flipB ⁻¹' S_sign)
        ≤ law n S_sign + law n (flipB ⁻¹' S_sign) := measure_union_le _ _
      _ = law n S_sign + law n S_sign := by
          rw [hmp_flipB.measure_preimage hSsign_meas.nullMeasurableSet]
      _ = 2 * law n S_sign := by rw [two_mul]
  calc ENNReal.ofReal (1 / 4 : ℝ)
      ≤ ENNReal.ofReal (19 / 20 : ℝ) * ENNReal.ofReal (27 / 100 : ℝ) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ ≤ law n E_A * law n E_B := mul_le_mul' hEA_ge hEB_ge
    _ = law n (E_A ∩ E_B) := hindep.symm
    _ ≤ 2 * law n S_sign := hle_union.trans hunion_le

lemma law_signChange_neg (n : ℕ) (u v : ℝ) :
    law n {a | revPoly n a (-v) * revPoly n a (-u) < 0} =
      law n {a | revPoly n a u * revPoly n a v < 0} := by
  let flipOdd : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun a i => if Odd i.val then -a i else a i
  have hmp : MeasurePreserving flipOdd (law n) (law n) :=
    measurePreserving_signFlip n (fun i => Odd i.val)
  have hrev : ∀ a w, revPoly n (flipOdd a) w = revPoly n a (-w) := by
    intro a w
    unfold revPoly
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [flipOdd]
    rcases Nat.even_or_odd i.val with he | ho
    · have hnot : ¬ Odd i.val := Nat.not_odd_iff_even.mpr he
      simp only [hnot, ↓reduceIte, he.neg_pow]
    · simp only [ho, ↓reduceIte, ho.neg_pow, neg_mul, mul_neg]
  have hpre : {a | revPoly n a (-v) * revPoly n a (-u) < 0} =
      flipOdd ⁻¹' {a | revPoly n a u * revPoly n a v < 0} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hrev, mul_comm]
  rw [hpre]
  exact hmp.measure_preimage
    (measurableSet_lt ((measurable_revPoly n u).mul (measurable_revPoly n v)) measurable_const).nullMeasurableSet

end OMA.P_mo_473163

open OMA.P_mo_473163

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473163.main) := by
  intro ⟨_, hlim⟩
  obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, N₁, hN₁⟩ := exists_next_radius 0 le_rfl zero_lt_one
  obtain ⟨r₂, ⟨hr₂1, hr₂2⟩, N₂, hN₂⟩ :=
    exists_next_radius r₁ hr₁0.le hr₁1
  obtain ⟨r₃, ⟨hr₃2, hr₃3⟩, N₃, hN₃⟩ :=
    exists_next_radius r₂ (hr₁0.trans hr₂1).le hr₂2
  have hr₃0 : 0 < r₃ := hr₁0.trans (hr₂1.trans hr₃2)
  have hx1 : 1 < 1 / r₃ := (one_lt_div hr₃0).mpr hr₃3
  have htend := hlim (1 / r₃) hx1
  let N := max N₁ (max N₂ N₃)
  have hge : ∀ n ≥ N, ENNReal.ofReal (3 / 4 : ℝ) ≤ expectedOutside n (1 / r₃) := by
    intro n hn
    let u : Fin 6 → ℝ := ![0, r₁, r₂, -r₁, -r₂, -r₃]
    let v : Fin 6 → ℝ := ![r₁, r₂, r₃, 0, -r₁, -r₂]
    have huv : ∀ j : Fin 6, u j < v j := by
      intro j; fin_cases j <;> dsimp [u, v] <;> linarith
    have hdisj : Pairwise fun j₁ j₂ : Fin 6 =>
        Disjoint (Set.Ioo (u j₁) (v j₁)) (Set.Ioo (u j₂) (v j₂)) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      fin_cases j₁ <;> fin_cases j₂ <;>
        first
        | exact absurd rfl hne
        | (dsimp [u, v] at hw₁ hw₂; linarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2])
    have hbd : ∀ j : Fin 6, ∀ w ∈ Set.Ioo (u j) (v j), w ≠ 0 ∧ |w| ≤ r₃ := by
      intro j w hw
      fin_cases j <;> dsimp [u, v] at hw <;>
        exact ⟨by intro h0; linarith [hw.1, hw.2], abs_le.mpr ⟨by linarith [hw.1, hw.2], by linarith [hw.1, hw.2]⟩⟩
    have hae : ∀ᵐ a ∂(law n),
        (∑ j : Fin 6, Set.indicator {a | revPoly n a (u j) * revPoly n a (v j) < 0}
          (fun _ => (1 : ℝ≥0∞)) a) ≤ (outsideCount n (1 / r₃) a : ℝ≥0∞) := by
      filter_upwards [ae_ne_zero_law n] with a ha0
      have hnat := outsideCount_ge_signChanges ha0 hr₃0 u v huv hdisj hbd
      have hcast : (∑ j : Fin 6, Set.indicator {a | revPoly n a (u j) * revPoly n a (v j) < 0}
            (fun _ => (1 : ℝ≥0∞)) a) =
          ((∑ j : Fin 6, if revPoly n a (u j) * revPoly n a (v j) < 0 then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : revPoly n a (u j) * revPoly n a (v j) < 0 <;> simp [h]
      rw [hcast]
      exact_mod_cast hnat
    have hlint : (∑ j : Fin 6, law n {a | revPoly n a (u j) * revPoly n a (v j) < 0}) ≤
        expectedOutside n (1 / r₃) := by
      unfold expectedOutside
      calc (∑ j : Fin 6, law n {a | revPoly n a (u j) * revPoly n a (v j) < 0})
          = ∑ j : Fin 6, ∫⁻ a, Set.indicator {a | revPoly n a (u j) * revPoly n a (v j) < 0}
              (fun _ => (1 : ℝ≥0∞)) a ∂(law n) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hm : MeasurableSet {a | revPoly n a (u j) * revPoly n a (v j) < 0} :=
              measurableSet_lt ((measurable_revPoly n (u j)).mul
                (measurable_revPoly n (v j))) measurable_const
            rw [lintegral_indicator_const hm, one_mul]
        _ = ∫⁻ a, (∑ j : Fin 6, Set.indicator {a | revPoly n a (u j) * revPoly n a (v j) < 0}
              (fun _ => (1 : ℝ≥0∞)) a) ∂(law n) := by
            rw [lintegral_finsetSum]
            intro j _
            exact measurable_const.indicator (measurableSet_lt
              ((measurable_revPoly n (u j)).mul
                (measurable_revPoly n (v j))) measurable_const)
        _ ≤ ∫⁻ a, (outsideCount n (1 / r₃) a : ℝ≥0∞) ∂(law n) := lintegral_mono_ae hae
    have hsum6 : (∑ j : Fin 6, law n {a | revPoly n a (u j) * revPoly n a (v j) < 0}) =
        2 * law n {a | revPoly n a 0 * revPoly n a r₁ < 0} +
        2 * law n {a | revPoly n a r₁ * revPoly n a r₂ < 0} +
        2 * law n {a | revPoly n a r₂ * revPoly n a r₃ < 0} := by
      rw [Fin.sum_univ_six]
      dsimp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hneg1 : law n {a | revPoly n a (-r₁) * revPoly n a 0 < 0} =
          law n {a | revPoly n a 0 * revPoly n a r₁ < 0} := by
        simpa using law_signChange_neg n 0 r₁
      have hneg2 : law n {a | revPoly n a (-r₂) * revPoly n a (-r₁) < 0} =
          law n {a | revPoly n a r₁ * revPoly n a r₂ < 0} :=
        law_signChange_neg n r₁ r₂
      have hneg3 : law n {a | revPoly n a (-r₃) * revPoly n a (-r₂) < 0} =
          law n {a | revPoly n a r₂ * revPoly n a r₃ < 0} :=
        law_signChange_neg n r₂ r₃
      rw [hneg1, hneg2, hneg3]
      ring
    have hb1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hb2 := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hb3 := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    calc ENNReal.ofReal (3 / 4 : ℝ)
        = ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
      _ ≤ 2 * law n {a | revPoly n a 0 * revPoly n a r₁ < 0} +
          2 * law n {a | revPoly n a r₁ * revPoly n a r₂ < 0} +
          2 * law n {a | revPoly n a r₂ * revPoly n a r₃ < 0} :=
        add_le_add (add_le_add hb1 hb2) hb3
      _ = ∑ j : Fin 6, law n {a | revPoly n a (u j) * revPoly n a (v j) < 0} := hsum6.symm
      _ ≤ expectedOutside n (1 / r₃) := hlint
  have hlim_ge : ENNReal.ofReal (3 / 4 : ℝ) ≤ ENNReal.ofReal (1 / (2 * (1 / r₃))) :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨N, hge⟩)
  have hlim_lt : ENNReal.ofReal (1 / (2 * (1 / r₃))) < ENNReal.ofReal (3 / 4 : ℝ) := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
    have : 1 / (2 * (1 / r₃)) = r₃ / 2 := by field_simp
    rw [this]
    linarith
  exact not_lt_of_ge hlim_ge hlim_lt
