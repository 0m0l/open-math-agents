import OMAReductions.R_arxiv_2604_05938_R1
import Mathlib
namespace OMA.P_arxiv_2604_05938_R1_H3
open MeasureTheory Set Filter Topology OMA.S_arxiv_2604_05938
open scoped ContDiff BigOperators
noncomputable section
private abbrev sf := spatialFourier
private abbrev wb := waveBracket
private abbrev wv := waveVelocity
private abbrev tD := truncatedData
private abbrev fN := fourierNoise
private def freq (β : ℝ) (n : ℤ) : ℝ := |2 * Real.pi * (n : ℝ)| ^ β
private def sM (β t : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then t else Real.sin (t * freq β n) / freq β n
private def eM (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)
private lemma nc_inf (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
private lemma f_neg (β : ℝ) (n : ℤ) : freq β (-n) = freq β n := by
  simp [freq, abs_neg]
private lemma f_pos {β : ℝ} {n : ℤ} (hn : n ≠ 0) : 0 < freq β n := by
  refine Real.rpow_pos_of_pos ?_ β
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  exact abs_pos.mpr (mul_ne_zero hpi.ne' hn')
private lemma nAbs_eq (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]
private lemma wb_pos (n : ℤ) : 0 < wb n :=
  Real.sqrt_pos.mpr (by positivity)
private lemma wb_ge1 (n : ℤ) : 1 ≤ wb n :=
  Real.one_le_sqrt.mpr (by linarith [sq_nonneg (2 * Real.pi * (n : ℝ))])
private lemma wb_neg (n : ℤ) :
    wb (-n) = wb n := by
  unfold wb waveBracket
  congr 1; push_cast; ring
private lemma wb_0 : wb 0 = 1 := by
  simp [wb, waveBracket]
private lemma freq_le_waveBracket {β : ℝ} (hβ0 : 0 < β) (n : ℤ) :
    freq β n ≤ wb n ^ β := by
  unfold freq wb waveBracket
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hβ0.le
  rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
  linarith
private lemma wb_le_2f {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {n : ℤ} (hn : n ≠ 0) :
    wb n ^ β ≤ 2 * freq β n := by
  have h2pin_ge1 : (1 : ℝ) ≤ |2 * Real.pi * (n : ℝ)| := by
    have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← nAbs_eq]
    nlinarith [Real.pi_gt_three]
  have hwb_le : wb n ≤ 2 * |2 * Real.pi * (n : ℝ)| := by
    unfold wb waveBracket
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq_rhs : (2 * |2 * Real.pi * (n : ℝ)|) ^ 2 = 4 * (2 * Real.pi * (n : ℝ)) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [hsq_rhs]
    have : (1 : ℝ) ≤ (2 * Real.pi * (n : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact one_le_pow₀ h2pin_ge1
    linarith
  calc wb n ^ β
      ≤ (2 * |2 * Real.pi * (n : ℝ)|) ^ β :=
        Real.rpow_le_rpow (wb_pos n).le hwb_le hβ0.le
    _ = (2 : ℝ) ^ β * freq β n := Real.mul_rpow (by norm_num) (abs_nonneg _)
    _ ≤ 2 * freq β n := by
        refine mul_le_mul_of_nonneg_right ?_ (f_pos hn).le
        calc (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
          _ = 2 := Real.rpow_one 2
private lemma fsq_rp {β : ℝ} (n : ℤ) :
    freq β n ^ 2 = |2 * Real.pi * (n : ℝ)| ^ (2 * β) := by
  unfold freq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; push_cast; ring
private lemma fsq_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (n : ℤ) :
    freq β n ^ 2 ≤ 2 * Real.pi * (1 + (n.natAbs : ℝ)) := by
  by_cases hn : n = 0
  · subst hn; simp [freq, Real.zero_rpow hβ0.ne']; positivity
  · have hge1 : (1 : ℝ) ≤ |2 * Real.pi * (n : ℝ)| := by
      have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← nAbs_eq]
      nlinarith [Real.pi_gt_three]
    rw [fsq_rp]
    calc |2 * Real.pi * (n : ℝ)| ^ (2 * β)
        ≤ |2 * Real.pi * (n : ℝ)| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      _ = |2 * Real.pi * (n : ℝ)| := Real.rpow_one _
      _ = 2 * Real.pi * (n.natAbs : ℝ) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← nAbs_eq]
      _ ≤ 2 * Real.pi * (1 + (n.natAbs : ℝ)) := by
          have : (0 : ℝ) ≤ 2 * Real.pi := by positivity
          linarith
private lemma sinMult_neg (β t : ℝ) (n : ℤ) : sM β t (-n) = sM β t n := by
  by_cases hn : n = 0
  · subst hn; simp [sM]
  · simp [sM, hn, neg_eq_zero, f_neg]
private lemma sinMult_zero (β : ℝ) (n : ℤ) : sM β 0 n = 0 := by
  by_cases hn : n = 0
  · subst hn; simp [sM]
  · simp [sM, hn]
private lemma asm_le {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hs : |s| ≤ 1) (n : ℤ) :
    wb n ^ β * |sM β s n| ≤ 2 := by
  by_cases hn : n = 0
  · subst hn
    simp only [wb_0, Real.one_rpow, one_mul, sM, ↓reduceIte]
    linarith
  · have hfp : 0 < freq β n := f_pos hn
    have hsm : |sM β s n| ≤ 1 / freq β n := by
      simp only [sM, if_neg hn, abs_div, abs_of_pos hfp]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hfp.le
    calc wb n ^ β * |sM β s n|
        ≤ (2 * freq β n) * (1 / freq β n) :=
          mul_le_mul (wb_le_2f hβ0 hβ1 hn) hsm (abs_nonneg _) (by positivity)
      _ = 2 := by field_simp [hfp.ne']
private lemma asm_lel {β s R : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hR : 1 ≤ R) (hs : |s| ≤ R) (n : ℤ) :
    wb n ^ β * |sM β s n| ≤ 2 * R := by
  by_cases hn : n = 0
  · subst hn
    simp only [wb_0, Real.one_rpow, one_mul, sM, ↓reduceIte]
    linarith
  · have hfp : 0 < freq β n := f_pos hn
    have hsm : |sM β s n| ≤ 1 / freq β n := by
      simp only [sM, if_neg hn, abs_div, abs_of_pos hfp]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hfp.le
    calc wb n ^ β * |sM β s n|
        ≤ (2 * freq β n) * (1 / freq β n) :=
          mul_le_mul (wb_le_2f hβ0 hβ1 hn) hsm (abs_nonneg _) (by positivity)
      _ = 2 := by field_simp [hfp.ne']
      _ ≤ 2 * R := by linarith
private lemma eM_norm (n : ℤ) (x : ℝ) : ‖eM n x‖ = 1 := by
  unfold eM
  exact Complex.norm_exp_ofReal_mul_I _
private lemma expMode_zero (x : ℝ) : eM 0 x = 1 := by
  simp [eM]
private lemma eM_add (m n : ℤ) (x : ℝ) : eM (m + n) x = eM m x * eM n x := by
  unfold eM
  rw [← Complex.exp_add]
  congr 1; push_cast; ring
private lemma eM_per (n : ℤ) : Function.Periodic (eM n) 1 := by
  intro x
  unfold eM
  have h : ((2 * Real.pi * (n : ℝ) * (x + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I + (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma eM_conj (n : ℤ) (x : ℝ) : starRingEnd ℂ (eM n x) = eM (-n) x := by
  unfold eM
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring
private lemma cont_eM (n : ℤ) : Continuous (eM n) := by
  unfold eM
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id))).mul continuous_const)
private lemma cd_eM (n : ℤ) : ContDiff ℝ ∞ (eM n) := by
  unfold eM
  have hlin : ContDiff ℝ ∞ (fun x : ℝ => ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  exact Complex.contDiff_exp.comp hlin
private lemma int_eM (n : ℤ) :
    (∫ x in (0 : ℝ)..1, eM n x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [eM]
  · simp only [if_neg hn]
    set c : ℂ := ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      have h1 : (2 * Real.pi * (n : ℝ) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h1) Complex.I_ne_zero
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)) / c) (eM n x) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      have hval : Complex.exp (c * (x : ℂ)) * (c * 1) / c = eM n x := by
        rw [mul_one, mul_div_cancel_right₀ _ hc]
        unfold eM; congr 1; simp only [c]; push_cast; ring
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((cont_eM n).intervalIntegrable _ _)]
    have h1 : Complex.exp c = 1 := by
      have heq : c = (n : ℤ) * (2 * Real.pi * Complex.I) := by simp only [c]; push_cast; ring
      rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I n
    simp [h1]
private lemma sf_eM (f : ℝ → ℝ) (n : ℤ) :
    sf f n =
      ∫ x in (0 : ℝ)..1, (f x : ℂ) * eM (-n) x := by
  unfold sf spatialFourier eM
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 2; push_cast; ring
private lemma sum_inv2 :
    Summable (fun n : ℤ => (1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
  have hnat : Summable (fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ)) ^ 2) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_succ, add_comm, one_div]
  have hpos : Summable (fun k : ℕ => (1 : ℝ) / (1 + ((k : ℤ).natAbs : ℝ)) ^ 2) := by
    simpa using hnat
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hpos, ?_⟩
  refine hnat.congr fun k => ?_
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
private lemma int_cs {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b)) :
    ∫ x in a..b, f x * g x ≤
      Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have hfi : IntervalIntegrable (fun x => f x ^ 2) volume a b := (hf.pow 2).intervalIntegrable
  have hgi : IntervalIntegrable (fun x => g x ^ 2) volume a b := (hg.pow 2).intervalIntegrable
  have hfgi : IntervalIntegrable (fun x => f x * g x) volume a b := (hf.mul hg).intervalIntegrable
  set A := ∫ x in a..b, f x ^ 2
  set B := ∫ x in a..b, g x ^ 2
  set C := ∫ x in a..b, f x * g x
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * C * t + B := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have hexp : (∫ x in a..b, (t * f x + g x) ^ 2) = A * t ^ 2 + 2 * C * t + B := by
      have hpt : (fun x => (t * f x + g x) ^ 2) =
          fun x => (t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) + g x ^ 2 := by ext x; ring
      rw [hpt, intervalIntegral.integral_add ((hfi.const_mul _).add (hfgi.const_mul _)) hgi,
        intervalIntegral.integral_add (hfi.const_mul _) (hfgi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [A, B, C]; ring
    linarith
  have hdisc : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * C * t + B := fun t => by simpa [hA0] using hquad t
      have hC0 : C = 0 := by
        by_contra hne
        have := hlin (-(B + 1) / (2 * C))
        have h2C : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hne
        have hval : 2 * C * (-(B + 1) / (2 * C)) + B = -1 := by field_simp [h2C]; ring
        linarith
      simp [hA0, hC0]
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hquad (-C / A)
      have hval : A * (-C / A) ^ 2 + 2 * C * (-C / A) + B = (A * B - C ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hval, div_nonneg_iff] at this
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  calc C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B
private lemma finset_sum_mul_le_sqrt_mul_sqrt {ι : Type*} (S : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ S, f i * g i ≤ Real.sqrt (∑ i ∈ S, f i ^ 2) * Real.sqrt (∑ i ∈ S, g i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S f g
  have hA : 0 ≤ ∑ i ∈ S, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ i ∈ S, f i * g i ≤ |∑ i ∈ S, f i * g i| := le_abs_self _
    _ = Real.sqrt ((∑ i ∈ S, f i * g i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i ∈ S, f i ^ 2) * (∑ i ∈ S, g i ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i ∈ S, f i ^ 2) * Real.sqrt (∑ i ∈ S, g i ^ 2) := Real.sqrt_mul hA _
private lemma l2_finsetSum_triangle {ι : Type*} (S : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ S, Continuous (g i)) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (∑ i ∈ S, g i x) ^ 2) ≤
      ∑ i ∈ S, Real.sqrt (∫ x in (0 : ℝ)..1, (g i x) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hga : Continuous (g a) := hg a (Finset.mem_insert_self a s)
      have hgs : Continuous (fun x => ∑ i ∈ s, g i x) :=
        continuous_finsetSum s fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hia : IntervalIntegrable (fun x => g a x ^ 2) volume 0 1 := (hga.pow 2).intervalIntegrable _ _
      have his : IntervalIntegrable (fun x => (∑ i ∈ s, g i x) ^ 2) volume 0 1 :=
        (hgs.pow 2).intervalIntegrable _ _
      have him : IntervalIntegrable (fun x => g a x * ∑ i ∈ s, g i x) volume 0 1 :=
        (hga.mul hgs).intervalIntegrable _ _
      have hexp : (∫ x in (0 : ℝ)..1, (∑ i ∈ insert a s, g i x) ^ 2) =
          (∫ x in (0 : ℝ)..1, g a x ^ 2) +
            2 * (∫ x in (0 : ℝ)..1, g a x * ∑ i ∈ s, g i x) +
            (∫ x in (0 : ℝ)..1, (∑ i ∈ s, g i x) ^ 2) := by
        have hpt : (fun x => (∑ i ∈ insert a s, g i x) ^ 2) =
            fun x => (g a x ^ 2 + 2 * (g a x * ∑ i ∈ s, g i x)) + (∑ i ∈ s, g i x) ^ 2 := by
          ext x; rw [Finset.sum_insert ha]; ring
        rw [hpt, intervalIntegral.integral_add (hia.add (him.const_mul 2)) his,
          intervalIntegral.integral_add hia (him.const_mul 2), intervalIntegral.integral_const_mul]
      have hcs := int_cs (by norm_num : (0 : ℝ) ≤ 1)
        hga.continuousOn hgs.continuousOn
      have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..1, g a x ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∫ x in (0 : ℝ)..1, (∑ i ∈ s, g i x) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      have hsq : ∫ x in (0 : ℝ)..1, (∑ i ∈ insert a s, g i x) ^ 2 ≤
          (Real.sqrt (∫ x in (0 : ℝ)..1, g a x ^ 2) +
            Real.sqrt (∫ x in (0 : ℝ)..1, (∑ i ∈ s, g i x) ^ 2)) ^ 2 := by
        rw [hexp, add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
        linarith
      rw [Finset.sum_insert ha]
      calc Real.sqrt (∫ x in (0 : ℝ)..1, (∑ i ∈ insert a s, g i x) ^ 2)
          ≤ Real.sqrt ((Real.sqrt (∫ x in (0 : ℝ)..1, g a x ^ 2) +
              Real.sqrt (∫ x in (0 : ℝ)..1, (∑ i ∈ s, g i x) ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∫ x in (0 : ℝ)..1, g a x ^ 2) +
              Real.sqrt (∫ x in (0 : ℝ)..1, (∑ i ∈ s, g i x) ^ 2) :=
            Real.sqrt_sq (by positivity)
        _ ≤ Real.sqrt (∫ x in (0 : ℝ)..1, g a x ^ 2) +
              ∑ i ∈ s, Real.sqrt (∫ x in (0 : ℝ)..1, g i x ^ 2) :=
            add_le_add le_rfl (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
private lemma pars_fin {g : ℝ → ℂ} (hg : Continuous g) (S : Finset ℤ) :
    S.sum (fun n => ‖∫ x in (0 : ℝ)..1, g x * eM (-n) x‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 := by
  have hab : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hL2 : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound hg.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x (Ioc_subset_Icc_self hx)
  have hhs := hasSum_sq_fourierCoeffOn hab hL2
  have hcoeff : ∀ n : ℤ, fourierCoeffOn hab g n = ∫ x in (0 : ℝ)..1, g x * eM (-n) x := by
    intro n
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 1
    simp only [eM, div_one]
    congr 1; push_cast; ring
  have hrhs : ((1 : ℝ) - 0)⁻¹ • (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) = ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 := by
    simp only [sub_zero, inv_one, one_smul]
  rw [hrhs] at hhs
  have hhs' : HasSum (fun n : ℤ => ‖∫ x in (0 : ℝ)..1, g x * eM (-n) x‖ ^ 2)
      (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) := hhs.congr_fun fun n => by rw [hcoeff n]
  exact hhs'.summable.sum_le_tsum S (fun _ _ => sq_nonneg _) |>.trans_eq hhs'.tsum_eq
private lemma pars_tsum {g : ℝ → ℝ} (hg : Continuous g) :
    HasSum (fun n : ℤ => ‖sf g n‖ ^ 2)
      (∫ x in (0 : ℝ)..1, |g x| ^ 2) := by
  have hab : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp hg).continuousOn
  have hL2 : MemLp (fun x : ℝ => (g x : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound (Complex.continuous_ofReal.comp hg).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x (Ioc_subset_Icc_self hx)
  have hhs := hasSum_sq_fourierCoeffOn hab hL2
  have hcoeff : ∀ n : ℤ, fourierCoeffOn hab (fun x : ℝ => (g x : ℂ)) n =
      sf g n := by
    intro n
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, sf_eM]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 1
    simp only [eM, div_one]
    congr 1; push_cast; ring
  have hrhs : ((1 : ℝ) - 0)⁻¹ • (∫ x in (0 : ℝ)..1, ‖(g x : ℂ)‖ ^ 2) = ∫ x in (0 : ℝ)..1, |g x| ^ 2 := by
    simp only [sub_zero, inv_one, one_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [hrhs] at hhs
  exact hhs.congr_fun fun n => by rw [hcoeff n]
private def SB (σ M : ℝ) (p : ℤ → ℂ) : Prop :=
  0 ≤ M ∧ ∀ F : Finset ℤ, F.sum (fun n => wb n ^ (2 * σ) * ‖p n‖ ^ 2) ≤ M ^ 2
private lemma SB.zero {σ M : ℝ} (hM : 0 ≤ M) :
    SB σ M (fun _ => 0) :=
  ⟨hM, fun F => by simp [sq_nonneg M]⟩
private lemma SB.mono_M {σ M₁ M₂ : ℝ} {p : ℤ → ℂ} (h : SB σ M₁ p)
    (hle : M₁ ≤ M₂) : SB σ M₂ p :=
  ⟨h.1.trans hle, fun F => (h.2 F).trans (pow_le_pow_left₀ h.1 hle 2)⟩
private lemma SB.mono_σ {σ₁ σ₂ M : ℝ} {p : ℤ → ℂ} (h : SB σ₂ M p)
    (hle : σ₁ ≤ σ₂) : SB σ₁ M p := by
  refine ⟨h.1, fun F => (Finset.sum_le_sum fun n _ => ?_).trans (h.2 F)⟩
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (wb_ge1 n) (by linarith)
private lemma SB.neg {σ M : ℝ} {p : ℤ → ℂ} (h : SB σ M p) :
    SB σ M (fun n => -p n) :=
  ⟨h.1, fun F => by simpa [norm_neg] using h.2 F⟩
private lemma SB.smul {σ M c : ℝ} {p : ℤ → ℂ} (hc : 0 ≤ c) (h : SB σ M p) :
    SB σ (c * M) (fun n => (c : ℂ) * p n) := by
  refine ⟨mul_nonneg hc h.1, fun F => ?_⟩
  have heq : F.sum (fun n => wb n ^ (2 * σ) * ‖(c : ℂ) * p n‖ ^ 2) =
      c ^ 2 * F.sum (fun n => wb n ^ (2 * σ) * ‖p n‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]; ring
  rw [heq, mul_pow]
  exact mul_le_mul_of_nonneg_left (h.2 F) (sq_nonneg c)
private lemma SB.add {σ M₁ M₂ : ℝ} {p q : ℤ → ℂ}
    (hp : SB σ M₁ p) (hq : SB σ M₂ q) :
    SB σ (M₁ + M₂) (fun n => p n + q n) := by
  refine ⟨add_nonneg hp.1 hq.1, fun F => ?_⟩
  let a : ℤ → ℝ := fun n => wb n ^ σ * ‖p n‖
  let b : ℤ → ℝ := fun n => wb n ^ σ * ‖q n‖
  have ha2 : ∀ n, a n ^ 2 = wb n ^ (2 * σ) * ‖p n‖ ^ 2 := fun n => by
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (wb_pos n).le]
    congr 2; push_cast; ring
  have hb2 : ∀ n, b n ^ 2 = wb n ^ (2 * σ) * ‖q n‖ ^ 2 := fun n => by
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (wb_pos n).le]
    congr 2; push_cast; ring
  have hsumA : F.sum (fun n => a n ^ 2) ≤ M₁ ^ 2 := by simpa only [ha2] using hp.2 F
  have hsumB : F.sum (fun n => b n ^ 2) ≤ M₂ ^ 2 := by simpa only [hb2] using hq.2 F
  have hcs := finset_sum_mul_le_sqrt_mul_sqrt F a b
  have hcs' : F.sum (fun n => a n * b n) ≤ M₁ * M₂ :=
    hcs.trans (mul_le_mul ((Real.sqrt_le_sqrt hsumA).trans_eq (Real.sqrt_sq hp.1))
      ((Real.sqrt_le_sqrt hsumB).trans_eq (Real.sqrt_sq hq.1)) (Real.sqrt_nonneg _) hp.1)
  have hpt : ∀ n ∈ F, wb n ^ (2 * σ) * ‖p n + q n‖ ^ 2 ≤
      a n ^ 2 + 2 * (a n * b n) + b n ^ 2 := by
    intro n _
    have h1 : ‖p n + q n‖ ≤ ‖p n‖ + ‖q n‖ := norm_add_le _ _
    have h2 : ‖p n + q n‖ ^ 2 ≤ (‖p n‖ + ‖q n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hw_nn : 0 ≤ wb n ^ (2 * σ) := Real.rpow_nonneg (wb_pos n).le _
    have hmul := mul_le_mul_of_nonneg_left h2 hw_nn
    have hrew : wb n ^ (2 * σ) * (‖p n‖ + ‖q n‖) ^ 2 =
        a n ^ 2 + 2 * (a n * b n) + b n ^ 2 := by
      have hw : wb n ^ (2 * σ) =
          wb n ^ σ * wb n ^ σ := by
        rw [← Real.rpow_add (wb_pos n)]; congr 1; ring
      dsimp only [a, b]; rw [hw]; ring
    linarith
  calc F.sum (fun n => wb n ^ (2 * σ) * ‖p n + q n‖ ^ 2)
      ≤ F.sum (fun n => a n ^ 2 + 2 * (a n * b n) + b n ^ 2) := Finset.sum_le_sum hpt
    _ = F.sum (fun n => a n ^ 2) + 2 * F.sum (fun n => a n * b n) + F.sum (fun n => b n ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ M₁ ^ 2 + 2 * (M₁ * M₂) + M₂ ^ 2 := by linarith
    _ = (M₁ + M₂) ^ 2 := by ring
private lemma SB.sub {σ M₁ M₂ : ℝ} {p q : ℤ → ℂ}
    (hp : SB σ M₁ p) (hq : SB σ M₂ q) :
    SB σ (M₁ + M₂) (fun n => p n - q n) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg
private lemma SB.norm_le {σ M : ℝ} {p : ℤ → ℂ} (h : SB σ M p) (n : ℤ) :
    ‖p n‖ ≤ M / wb n ^ σ := by
  have h1 := h.2 {n}
  simp only [Finset.sum_singleton] at h1
  have hwpos : 0 < wb n ^ σ := Real.rpow_pos_of_pos (wb_pos n) σ
  have hsq : (wb n ^ σ * ‖p n‖) ^ 2 ≤ M ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (wb_pos n).le]
    simpa [mul_comm (2 : ℝ) σ] using h1
  have hle : wb n ^ σ * ‖p n‖ ≤ M := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg hwpos.le (norm_nonneg _)), Real.sqrt_sq h.1] at this
  exact (le_div_iff₀ hwpos).mpr (by linarith)
private lemma SB.sum_sq {σ M : ℝ} {p : ℤ → ℂ} (h : SB σ M p) :
    Summable (fun n : ℤ => wb n ^ (2 * σ) * ‖p n‖ ^ 2) :=
  summable_of_sum_le (fun n => mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (sq_nonneg _)) h.2
private lemma SB.ts_sq {σ M : ℝ} {p : ℤ → ℂ} (h : SB σ M p) :
    (∑' n : ℤ, wb n ^ (2 * σ) * ‖p n‖ ^ 2) ≤ M ^ 2 :=
  h.sum_sq.tsum_le_of_sum_le h.2
private lemma SB.of_tendsto {σ M : ℝ} {p_seq : ℕ → ℤ → ℂ} {p : ℤ → ℂ}
    (hM : 0 ≤ M) (hb : ∀ k, SB σ M (p_seq k))
    (ht : ∀ n : ℤ, Tendsto (fun k => p_seq k n) atTop (𝓝 (p n))) :
    SB σ M p := by
  refine ⟨hM, fun F => ?_⟩
  have htf : Tendsto (fun k => F.sum (fun n => wb n ^ (2 * σ) * ‖p_seq k n‖ ^ 2))
      atTop (𝓝 (F.sum (fun n => wb n ^ (2 * σ) * ‖p n‖ ^ 2))) :=
    tendsto_finsetSum F fun n _ => tendsto_const_nhds.mul ((ht n).norm.pow 2)
  exact le_of_tendsto htf (Eventually.of_forall fun k => (hb k).2 F)
private lemma SB.decay_nat {m : ℕ} {M : ℝ} {p : ℤ → ℂ} (h : SB (m : ℝ) M p) (n : ℤ) :
    ‖p n‖ ≤ (2 : ℝ) ^ m * M / (1 + (n.natAbs : ℝ)) ^ m := by
  have h1 := h.norm_le n
  have hpos : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
  have hwb_ge : (1 + (n.natAbs : ℝ)) / 2 ≤ wb n := by
    by_cases hn : n = 0
    · subst hn; rw [wb_0]; norm_num
    · have hge1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
      have hwb : 2 * Real.pi * (n.natAbs : ℝ) ≤ wb n := by
        unfold wb waveBracket
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have hsq : (2 * Real.pi * (n.natAbs : ℝ)) ^ 2 = (2 * Real.pi * (n : ℝ)) ^ 2 := by
          rw [nAbs_eq, mul_pow, sq_abs, mul_pow]; ring
        linarith
      nlinarith [Real.pi_gt_three]
  have hpow_ge : ((1 + (n.natAbs : ℝ)) / 2) ^ m ≤ wb n ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hwb_ge m
  calc ‖p n‖ ≤ M / wb n ^ (m : ℝ) := h1
    _ ≤ M / ((1 + (n.natAbs : ℝ)) / 2) ^ m :=
        div_le_div_of_nonneg_left h.1 (by positivity) hpow_ge
    _ = (2 : ℝ) ^ m * M / (1 + (n.natAbs : ℝ)) ^ m := by
        rw [div_pow]; field_simp [hpos.ne']
private lemma SB.summable_norm {M : ℝ} {p : ℤ → ℂ} (h : SB 2 M p) :
    Summable (fun n : ℤ => ‖p n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (sum_inv2.mul_left (4 * M))
  have h1 := h.decay_nat (m := 2) n
  have heq : (2 : ℝ) ^ 2 * M / (1 + (n.natAbs : ℝ)) ^ 2 = 4 * M * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by ring
  exact h1.trans_eq heq
private def C_tri : ℝ := 6 / (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2
private lemma rpow_6 : (2 : ℝ) ^ (-(1 / 6 : ℝ)) < 1 := by
  calc (2 : ℝ) ^ (-(1 / 6 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 1 := Real.rpow_zero 2
private lemma C_tri_pos : 0 < C_tri := by
  unfold C_tri
  have h1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)) := sub_pos.mpr rpow_6
  positivity
private def dSh (Q j : ℕ) : Finset ℤ :=
  match j with
  | 0 => {0}
  | j + 1 => (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).filter (fun n => 2 ^ j ≤ n.natAbs ∧ n.natAbs < 2 ^ (j + 1))
private lemma dSh_sub (Q j : ℕ) : dSh Q j ⊆ Finset.Icc (-(Q : ℤ)) (Q : ℤ) := by
  cases j with
  | zero => intro n hn; simp only [dSh, Finset.mem_singleton] at hn; subst hn; simp
  | succ j => exact Finset.filter_subset _ _
private lemma dSh_disj (Q : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (dSh Q i) (dSh Q j) := by
  rw [Finset.disjoint_left]
  intro n hi hj
  cases i with
  | zero =>
      cases j with
      | zero => exact hij rfl
      | succ j =>
          simp only [dSh, Finset.mem_singleton] at hi
          simp only [dSh, Finset.mem_filter] at hj
          subst hi
          have : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
          simp at hj
  | succ i =>
      cases j with
      | zero =>
          simp only [dSh, Finset.mem_singleton] at hj
          simp only [dSh, Finset.mem_filter] at hi
          subst hj
          have : 0 < 2 ^ i := Nat.pos_of_ne_zero (by positivity)
          simp at hi
      | succ j =>
          simp only [dSh, Finset.mem_filter] at hi hj
          have hne : i ≠ j := fun h => hij (congrArg Nat.succ h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
            omega
          · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
            omega
private lemma dSh_biU (Q : ℕ) :
    (Finset.range (Q + 2)).biUnion (dSh Q) = Finset.Icc (-(Q : ℤ)) (Q : ℤ) := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨j, _, hj⟩
    exact dSh_sub Q j hj
  · intro hn
    by_cases h0 : n = 0
    · subst h0; exact ⟨0, by omega, by simp [dSh]⟩
    · have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr h0
      have hleQ : n.natAbs ≤ Q := by simp only [Finset.mem_Icc] at hn; omega
      have hlog : Nat.log 2 n.natAbs ≤ Q := (Nat.log_le_self 2 n.natAbs).trans hleQ
      refine ⟨Nat.log 2 n.natAbs + 1, by omega, ?_⟩
      simp only [dSh, Finset.mem_filter]
      exact ⟨hn, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
private lemma dSh_card (Q j : ℕ) : (dSh Q j).card ≤ 2 ^ (j + 1) := by
  cases j with
  | zero => simp [dSh]
  | succ j =>
      let S : Finset ℤ := (Finset.range (2 ^ j)).image (fun k => ((2 ^ j + k : ℕ) : ℤ)) ∪
        (Finset.range (2 ^ j)).image (fun k => -((2 ^ j + k : ℕ) : ℤ))
      have hsub : dSh Q (j + 1) ⊆ S := by
        intro n hn
        simp only [dSh, Finset.mem_filter] at hn
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        rcases Int.natAbs_eq n with h | h
        · left
          refine ⟨n.natAbs - 2 ^ j, by omega, ?_⟩
          have : 2 ^ j + (n.natAbs - 2 ^ j) = n.natAbs := by omega
          rw [this, ← h]
        · right
          refine ⟨n.natAbs - 2 ^ j, by omega, ?_⟩
          have : 2 ^ j + (n.natAbs - 2 ^ j) = n.natAbs := by omega
          rw [this, ← h]
      calc (dSh Q (j + 1)).card ≤ S.card := Finset.card_le_card hsub
        _ ≤ ((Finset.range (2 ^ j)).image (fun k => ((2 ^ j + k : ℕ) : ℤ))).card +
              ((Finset.range (2 ^ j)).image (fun k => -((2 ^ j + k : ℕ) : ℤ))).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.range (2 ^ j)).card + (Finset.range (2 ^ j)).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 ^ j + 2 ^ j := by simp
        _ ≤ 2 ^ (j + 2) := by
            have : 2 ^ (j + 2) = 2 ^ j * 4 := by ring
            omega
private lemma dSh_wb (Q j : ℕ) {n : ℤ} (hn : n ∈ dSh Q j) :
    (2 : ℝ) ^ j ≤ wb n := by
  cases j with
  | zero =>
      simp only [dSh, Finset.mem_singleton] at hn
      subst hn; rw [wb_0]; norm_num
  | succ j =>
      simp only [dSh, Finset.mem_filter] at hn
      have h1 : (2 : ℝ) ^ j ≤ (n.natAbs : ℝ) := by exact_mod_cast hn.2.1
      have hwb : 2 * Real.pi * (n.natAbs : ℝ) ≤ wb n := by
        unfold wb waveBracket
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have hsq : (2 * Real.pi * (n.natAbs : ℝ)) ^ 2 = (2 * Real.pi * (n : ℝ)) ^ 2 := by
          rw [nAbs_eq, mul_pow, sq_abs, mul_pow]; ring
        linarith
      have hpi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
        _ ≤ (2 * Real.pi) * (n.natAbs : ℝ) := mul_le_mul hpi h1 (by positivity) (by positivity)
        _ ≤ wb n := hwb
private lemma dyadic_cone_sum_le {J : ℕ} {d₁ d₂ d₃ : ℕ → ℝ} {M₁ M₂ M₃ : ℝ}
    (hd1_nn : ∀ j, 0 ≤ d₁ j) (hd2_nn : ∀ j, 0 ≤ d₂ j) (hd3_nn : ∀ j, 0 ≤ d₃ j)
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hM3 : 0 ≤ M₃)
    (hS1 : (Finset.range J).sum (fun j => d₁ j ^ 2) ≤ M₁ ^ 2)
    (hS2 : (Finset.range J).sum (fun j => d₂ j ^ 2) ≤ M₂ ^ 2)
    (hS3 : (Finset.range J).sum (fun j => d₃ j ^ 2) ≤ M₃ ^ 2) :
    ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
      (2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
        d₁ j₁ * d₂ j₂ * d₃ j₃ ≤
      (1 / (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2) * M₁ * M₂ * M₃ := by
  set q : ℝ := (2 : ℝ) ^ (-(1 / 6 : ℝ))
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := rpow_6
  have hq_pow : ∀ a : ℕ, (2 : ℝ) ^ (-((a : ℝ) / 6)) = q ^ a := fun a => by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hstep : (∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
      (2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
        d₁ j₁ * d₂ j₂ * d₃ j₃) ≤
      ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J,
        q ^ a * q ^ b * ∑ j₁ ∈ Finset.range J,
          if a ≤ j₁ ∧ b ≤ j₁ then d₁ j₁ * d₂ (j₁ - a) * d₃ (j₁ - b) else 0 := by
    have hrew1 : ∀ j₁ ∈ Finset.range J,
        (∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
          (2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
            d₁ j₁ * d₂ j₂ * d₃ j₃) =
        ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J,
          if a ≤ j₁ ∧ b ≤ j₁ then q ^ a * q ^ b * (d₁ j₁ * d₂ (j₁ - a) * d₃ (j₁ - b)) else 0 := by
      intro j₁ hj₁
      simp only [Finset.mem_range] at hj₁
      have hbij_a : (∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
          (2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
            d₁ j₁ * d₂ j₂ * d₃ j₃) =
          ∑ a ∈ Finset.range (j₁ + 1), ∑ b ∈ Finset.range (j₁ + 1),
            q ^ a * q ^ b * (d₁ j₁ * d₂ (j₁ - a) * d₃ (j₁ - b)) := by
        refine Finset.sum_bij (fun j₂ _ => j₁ - j₂)
          (fun j₂ hj₂ => Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj₂; omega))
          (fun x₁ hx₁ x₂ hx₂ h => by simp only [Finset.mem_range] at hx₁ hx₂; omega)
          (fun a ha => ⟨j₁ - a, Finset.mem_range.mpr (by simp only [Finset.mem_range] at ha; omega),
            by simp only [Finset.mem_range] at ha; omega⟩)
          (fun j₂ hj₂ => ?_)
        simp only [Finset.mem_range] at hj₂
        refine Finset.sum_bij (fun j₃ _ => j₁ - j₃)
          (fun j₃ hj₃ => Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj₃; omega))
          (fun x₁ hx₁ x₂ hx₂ h => by simp only [Finset.mem_range] at hx₁ hx₂; omega)
          (fun b hb => ⟨j₁ - b, Finset.mem_range.mpr (by simp only [Finset.mem_range] at hb; omega),
            by simp only [Finset.mem_range] at hb; omega⟩)
          (fun j₃ hj₃ => ?_)
        simp only [Finset.mem_range] at hj₃
        have hsub2 : j₁ - (j₁ - j₂) = j₂ := by omega
        have hsub3 : j₁ - (j₁ - j₃) = j₃ := by omega
        rw [hsub2, hsub3, hq_pow, hq_pow]; ring
      rw [hbij_a]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : j₁ + 1 ≤ J)) (fun a ha hna => by
        simp only [Finset.mem_range] at ha hna
        exact Finset.sum_eq_zero fun b _ => by rw [if_neg (by omega)])]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_range] at ha
      rw [← Finset.sum_subset (Finset.range_mono (by omega : j₁ + 1 ≤ J)) (fun b hb hnb => by
        simp only [Finset.mem_range] at hb hnb
        rw [if_neg (by omega)])]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_range] at hb
      rw [if_pos ⟨by omega, by omega⟩]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => by split_ifs <;> ring
  have hinner : ∀ a b : ℕ,
      (∑ j₁ ∈ Finset.range J, if a ≤ j₁ ∧ b ≤ j₁ then d₁ j₁ * d₂ (j₁ - a) * d₃ (j₁ - b) else 0) ≤
        M₁ * M₂ * M₃ := by
    intro a b
    have hd3_le : ∀ j ∈ Finset.range J, d₃ j ≤ M₃ := fun j hj => by
      have hsq : d₃ j ^ 2 ≤ M₃ ^ 2 :=
        (Finset.single_le_sum (fun i _ => sq_nonneg (d₃ i)) hj).trans hS3
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (hd3_nn j), Real.sqrt_sq hM3] at this
    have hstep1 : (∑ j₁ ∈ Finset.range J, if a ≤ j₁ ∧ b ≤ j₁ then d₁ j₁ * d₂ (j₁ - a) * d₃ (j₁ - b) else 0) ≤
        M₃ * ∑ j₁ ∈ Finset.range J, d₁ j₁ * (if a ≤ j₁ then d₂ (j₁ - a) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j₁ hj₁ => ?_
      simp only [Finset.mem_range] at hj₁
      split_ifs with h1 h2 h2
      · have hle3 := hd3_le (j₁ - b) (Finset.mem_range.mpr (by omega))
        have h12 : 0 ≤ d₁ j₁ * d₂ (j₁ - a) := mul_nonneg (hd1_nn _) (hd2_nn _)
        nlinarith
      · exact (h2 h1.1).elim
      · exact mul_nonneg hM3 (mul_nonneg (hd1_nn _) (hd2_nn _))
      · simp
    have hcs := finset_sum_mul_le_sqrt_mul_sqrt (Finset.range J) d₁ (fun j₁ => if a ≤ j₁ then d₂ (j₁ - a) else 0)
    have hS2_shift : (∑ j₁ ∈ Finset.range J, (if a ≤ j₁ then d₂ (j₁ - a) else 0) ^ 2) ≤ M₂ ^ 2 := by
      have h1 : (∑ j₁ ∈ Finset.range J, (if a ≤ j₁ then d₂ (j₁ - a) else 0) ^ 2) =
          ∑ j₁ ∈ (Finset.range J).filter (fun j₁ => a ≤ j₁), d₂ (j₁ - a) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j₁ _ => by split_ifs <;> simp
      rw [h1]
      have h2 : (∑ j₁ ∈ (Finset.range J).filter (fun j₁ => a ≤ j₁), d₂ (j₁ - a) ^ 2) ≤
          ∑ k ∈ Finset.range J, d₂ k ^ 2 := by
        let S' := ((Finset.range J).filter (fun j₁ => a ≤ j₁)).image (fun j₁ => j₁ - a)
        have hinj : Set.InjOn (fun j₁ => j₁ - a) ((Finset.range J).filter (fun j₁ => a ≤ j₁) : Set ℕ) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
          dsimp only at hxy
          omega
        have heq : (∑ j₁ ∈ (Finset.range J).filter (fun j₁ => a ≤ j₁), d₂ (j₁ - a) ^ 2) =
            ∑ k ∈ S', d₂ k ^ 2 := (Finset.sum_image (f := fun k => d₂ k ^ 2) hinj).symm
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => sq_nonneg _)
        simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hk ⊢
        rcases hk with ⟨j₁, ⟨hj₁, _⟩, rfl⟩
        omega
      exact h2.trans hS2
    have hcs' : (∑ j₁ ∈ Finset.range J, d₁ j₁ * (if a ≤ j₁ then d₂ (j₁ - a) else 0)) ≤ M₁ * M₂ :=
      hcs.trans (mul_le_mul ((Real.sqrt_le_sqrt hS1).trans_eq (Real.sqrt_sq hM1))
        ((Real.sqrt_le_sqrt hS2_shift).trans_eq (Real.sqrt_sq hM2)) (Real.sqrt_nonneg _) hM1)
    calc (∑ j₁ ∈ Finset.range J, if a ≤ j₁ ∧ b ≤ j₁ then d₁ j₁ * d₂ (j₁ - a) * d₃ (j₁ - b) else 0)
        ≤ M₃ * (M₁ * M₂) := hstep1.trans (mul_le_mul_of_nonneg_left hcs' hM3)
      _ = M₁ * M₂ * M₃ := by ring
  have hgeom : (∑ a ∈ Finset.range J, q ^ a) ≤ 1 / (1 - q) := by
    rw [one_div]
    exact ((summable_geometric_of_lt_one hq_nn hq_lt).sum_le_tsum (Finset.range J)
      fun _ _ => pow_nonneg hq_nn _).trans_eq (tsum_geometric_of_lt_one hq_nn hq_lt)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  calc _ ≤ ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J, q ^ a * q ^ b * (M₁ * M₂ * M₃) :=
        hstep.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hinner a b) (by positivity))
    _ = (∑ a ∈ Finset.range J, q ^ a) * (∑ b ∈ Finset.range J, q ^ b) * (M₁ * M₂ * M₃) := by
        calc (∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J, q ^ a * q ^ b * (M₁ * M₂ * M₃))
            = ∑ a ∈ Finset.range J, q ^ a * ((∑ b ∈ Finset.range J, q ^ b) * (M₁ * M₂ * M₃)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
          _ = (∑ a ∈ Finset.range J, q ^ a) * ((∑ b ∈ Finset.range J, q ^ b) * (M₁ * M₂ * M₃)) :=
              (Finset.sum_mul _ _ _).symm
          _ = (∑ a ∈ Finset.range J, q ^ a) * (∑ b ∈ Finset.range J, q ^ b) * (M₁ * M₂ * M₃) := by ring
    _ ≤ (1 / (1 - q)) * (1 / (1 - q)) * (M₁ * M₂ * M₃) := by
        have hprod : (∑ a ∈ Finset.range J, q ^ a) * (∑ b ∈ Finset.range J, q ^ b) ≤
            (1 / (1 - q)) * (1 / (1 - q)) :=
          mul_le_mul hgeom hgeom (Finset.sum_nonneg fun _ _ => pow_nonneg hq_nn _) (by positivity)
        exact mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = (1 / (1 - q) ^ 2) * M₁ * M₂ * M₃ := by
        field_simp [h1q_pos.ne']
private lemma shell_L2_sq (S : Finset ℤ) (c : ℤ → ℝ) :
    (∫ x in (0 : ℝ)..1, ‖∑ n ∈ S, (c n : ℂ) * eM n x‖ ^ 2) = S.sum (fun n => c n ^ 2) := by
  have hpt : ∀ x : ℝ, ‖∑ n ∈ S, (c n : ℂ) * eM n x‖ ^ 2 =
      (∑ n ∈ S, ∑ m ∈ S, ((c n * c m : ℝ) : ℂ) * eM (n - m) x).re := by
    intro x
    have hns : ((‖∑ n ∈ S, (c n : ℂ) * eM n x‖ ^ 2 : ℝ) : ℂ) =
        (starRingEnd ℂ (∑ n ∈ S, (c n : ℂ) * eM n x)) * (∑ n ∈ S, (c n : ℂ) * eM n x) := by
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    have hmul : (starRingEnd ℂ (∑ n ∈ S, (c n : ℂ) * eM n x)) * (∑ n ∈ S, (c n : ℂ) * eM n x) =
        ∑ m ∈ S, ∑ n ∈ S, ((c m * c n : ℝ) : ℂ) * eM (n - m) x := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_ofReal, eM_conj]
      have he : eM (-m) x * eM n x = eM (n - m) x := by
        rw [mul_comm, sub_eq_add_neg, eM_add]
      calc (c m : ℂ) * eM (-m) x * ((c n : ℂ) * eM n x)
          = ((c m * c n : ℝ) : ℂ) * (eM (-m) x * eM n x) := by push_cast; ring
        _ = ((c m * c n : ℝ) : ℂ) * eM (n - m) x := by rw [he]
    have hre := congrArg Complex.re (hns.trans hmul)
    rw [Complex.ofReal_re] at hre
    rw [hre, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by
      congr 2; ring
  simp_rw [hpt]
  have hcont_sum : ∀ n ∈ S, Continuous (fun x => ∑ m ∈ S, ((c n * c m : ℝ) : ℂ) * eM (n - m) x) := fun n _ =>
    continuous_finsetSum S fun m _ => continuous_const.mul (cont_eM (n - m))
  have hint_all : IntervalIntegrable (fun x => ∑ n ∈ S, ∑ m ∈ S, ((c n * c m : ℝ) : ℂ) * eM (n - m) x)
      volume 0 1 :=
    (continuous_finsetSum S hcont_sum).intervalIntegrable _ _
  have hre_int : (∫ x in (0 : ℝ)..1, (∑ n ∈ S, ∑ m ∈ S, ((c n * c m : ℝ) : ℂ) * eM (n - m) x).re) =
      (∫ x in (0 : ℝ)..1, ∑ n ∈ S, ∑ m ∈ S, ((c n * c m : ℝ) : ℂ) * eM (n - m) x).re := by
    have h1 := Complex.reCLM.intervalIntegral_comp_comm hint_all
    simpa [Complex.reCLM_apply] using h1
  rw [hre_int, intervalIntegral.integral_finsetSum fun n hn => (hcont_sum n hn).intervalIntegrable _ _]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hint_m : ∀ m ∈ S, IntervalIntegrable (fun x => ((c n * c m : ℝ) : ℂ) * eM (n - m) x) volume 0 1 :=
    fun m _ => (continuous_const.mul (cont_eM (n - m))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint_m]
  have heach : ∀ m ∈ S, (∫ x in (0 : ℝ)..1, ((c n * c m : ℝ) : ℂ) * eM (n - m) x) =
      if m = n then ((c n ^ 2 : ℝ) : ℂ) else 0 := by
    intro m _
    rw [intervalIntegral.integral_const_mul, int_eM]
    by_cases hmn : m = n
    · subst hmn; simp [sq]
    · have : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
      simp [hmn, this]
  rw [Finset.sum_congr rfl heach, Finset.sum_ite_eq' S n, if_pos hn, Complex.ofReal_re]
private lemma shell_Linf_le (Q j : ℕ) {c : ℤ → ℝ} (hc : ∀ n, 0 ≤ c n) (x : ℝ) :
    ‖∑ n ∈ dSh Q j, (c n : ℂ) * eM n x‖ ≤
      Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) * Real.sqrt ((dSh Q j).sum (fun n => c n ^ 2)) := by
  have h1 : ‖∑ n ∈ dSh Q j, (c n : ℂ) * eM n x‖ ≤ (dSh Q j).sum (fun n => 1 * c n) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc n), eM_norm, mul_one, one_mul]
  have hcs := finset_sum_mul_le_sqrt_mul_sqrt (dSh Q j) (fun _ => (1 : ℝ)) c
  have hcard : Real.sqrt ((dSh Q j).sum (fun _ => (1 : ℝ) ^ 2)) ≤ Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle : ((dSh Q j).card : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast dSh_card Q j
    calc Real.sqrt ((dSh Q j).card : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (j + 1)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (2 * (2 : ℝ) ^ j) := by rw [pow_succ, mul_comm]
      _ = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ j) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
  exact (h1.trans hcs).trans (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _))
private lemma dyadic_cone_L2_le (Q : ℕ) {A B C : ℤ → ℝ} {M₁ M₂ M₃ : ℝ}
    (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n) (hC : ∀ n, 0 ≤ C n)
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hM3 : 0 ≤ M₃)
    (hbA : ∀ F : Finset ℤ, F.sum (fun n => wb n ^ (2 / 3 : ℝ) * A n ^ 2) ≤ M₁ ^ 2)
    (hbB : ∀ F : Finset ℤ, F.sum (fun n => wb n ^ (2 / 3 : ℝ) * B n ^ 2) ≤ M₂ ^ 2)
    (hbC : ∀ F : Finset ℤ, F.sum (fun n => wb n ^ (2 / 3 : ℝ) * C n ^ 2) ≤ M₃ ^ 2) :
    let J := Q + 2
    let fA := fun j x => ∑ n ∈ dSh Q j, (A n : ℂ) * eM n x
    let fB := fun j x => ∑ n ∈ dSh Q j, (B n : ℂ) * eM n x
    let fC := fun j x => ∑ n ∈ dSh Q j, (C n : ℂ) * eM n x
    Real.sqrt (∫ x in (0 : ℝ)..1,
      (∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
        ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2) ≤
      (2 / (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2) * M₁ * M₂ * M₃ := by
  dsimp only
  set J := Q + 2
  let fA := fun j x => ∑ n ∈ dSh Q j, (A n : ℂ) * eM n x
  let fB := fun j x => ∑ n ∈ dSh Q j, (B n : ℂ) * eM n x
  let fC := fun j x => ∑ n ∈ dSh Q j, (C n : ℂ) * eM n x
  have hcfA : ∀ j, Continuous (fun x => ‖fA j x‖) := fun j =>
    (continuous_finsetSum _ fun n _ => continuous_const.mul (cont_eM n)).norm
  have hcfB : ∀ j, Continuous (fun x => ‖fB j x‖) := fun j =>
    (continuous_finsetSum _ fun n _ => continuous_const.mul (cont_eM n)).norm
  have hcfC : ∀ j, Continuous (fun x => ‖fC j x‖) := fun j =>
    (continuous_finsetSum _ fun n _ => continuous_const.mul (cont_eM n)).norm
  let cA := fun j => Real.sqrt ((dSh Q j).sum (fun n => A n ^ 2))
  let cB := fun j => Real.sqrt ((dSh Q j).sum (fun n => B n ^ 2))
  let cC := fun j => Real.sqrt ((dSh Q j).sum (fun n => C n ^ 2))
  let dA := fun (j : ℕ) => (2 : ℝ) ^ ((j : ℝ) / 3) * cA j
  let dB := fun (j : ℕ) => (2 : ℝ) ^ ((j : ℝ) / 3) * cB j
  let dC := fun (j : ℕ) => (2 : ℝ) ^ ((j : ℝ) / 3) * cC j
  have hd_sum : ∀ {X : ℤ → ℝ} {M : ℝ},
      (∀ F : Finset ℤ, F.sum (fun n => wb n ^ (2 / 3 : ℝ) * X n ^ 2) ≤ M ^ 2) →
      (Finset.range J).sum (fun j => ((2 : ℝ) ^ ((j : ℝ) / 3) * Real.sqrt ((dSh Q j).sum (fun n => X n ^ 2))) ^ 2) ≤
        M ^ 2 := by
    intro X M hbX
    have heach : ∀ j ∈ Finset.range J,
        ((2 : ℝ) ^ ((j : ℝ) / 3) * Real.sqrt ((dSh Q j).sum (fun n => X n ^ 2))) ^ 2 ≤
          (dSh Q j).sum (fun n => wb n ^ (2 / 3 : ℝ) * X n ^ 2) := by
      intro j _
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hrw : ((2 : ℝ) ^ ((j : ℝ) / 3)) ^ 2 = ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((j : ℝ) / 3)) 2, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hrw]
      exact Real.rpow_le_rpow (by positivity) (dSh_wb Q j hn) (by norm_num)
    calc (Finset.range J).sum _ ≤ (Finset.range J).sum (fun j => (dSh Q j).sum
            (fun n => wb n ^ (2 / 3 : ℝ) * X n ^ 2)) :=
          Finset.sum_le_sum heach
      _ = ((Finset.range J).biUnion (dSh Q)).sum
            (fun n => wb n ^ (2 / 3 : ℝ) * X n ^ 2) :=
          (Finset.sum_biUnion fun i _ j _ hij => dSh_disj Q hij).symm
      _ ≤ M ^ 2 := hbX _
  have htri1 := l2_finsetSum_triangle (Finset.range J)
    (g := fun j₁ x => ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1), ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖)
    (fun j₁ _ => continuous_finsetSum _ fun j₂ _ => continuous_finsetSum _ fun j₃ _ =>
      ((hcfA j₁).mul (hcfB j₂)).mul (hcfC j₃))
  have htri2 : ∀ j₁, Real.sqrt (∫ x in (0 : ℝ)..1,
      (∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1), ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2) ≤
      ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
        Real.sqrt (∫ x in (0 : ℝ)..1, (‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2) := by
    intro j₁
    refine (l2_finsetSum_triangle (Finset.range (j₁ + 1))
      (g := fun j₂ x => ∑ j₃ ∈ Finset.range (j₁ + 1), ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖)
      (fun j₂ _ => continuous_finsetSum _ fun j₃ _ => ((hcfA j₁).mul (hcfB j₂)).mul (hcfC j₃))).trans ?_
    refine Finset.sum_le_sum fun j₂ _ =>
      l2_finsetSum_triangle (Finset.range (j₁ + 1))
        (g := fun j₃ x => ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖)
        (fun j₃ _ => ((hcfA j₁).mul (hcfB j₂)).mul (hcfC j₃))
  have hterm : ∀ j₁ j₂ j₃, j₂ ≤ j₁ → j₃ ≤ j₁ →
      Real.sqrt (∫ x in (0 : ℝ)..1, (‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2) ≤
        2 * ((2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
          dA j₁ * dB j₂ * dC j₃) := by
    intro j₁ j₂ j₃ h21 h31
    set KB := Real.sqrt 2 * (2 : ℝ) ^ ((j₂ : ℝ) / 2) * cB j₂
    set KC := Real.sqrt 2 * (2 : ℝ) ^ ((j₃ : ℝ) / 2) * cC j₃
    have hKB : 0 ≤ KB := by positivity
    have hKC : 0 ≤ KC := by positivity
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, (‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2 ≤ (KB * KC) ^ 2 * ‖fA j₁ x‖ ^ 2 := by
      intro x _
      have hb2 := shell_Linf_le Q j₂ hB x
      have hb3 := shell_Linf_le Q j₃ hC x
      have h1 : ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ ≤ (KB * KC) * ‖fA j₁ x‖ := by
        have h23 : ‖fB j₂ x‖ * ‖fC j₃ x‖ ≤ KB * KC := mul_le_mul hb2 hb3 (norm_nonneg _) hKB
        calc ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ = (‖fB j₂ x‖ * ‖fC j₃ x‖) * ‖fA j₁ x‖ := by ring
          _ ≤ (KB * KC) * ‖fA j₁ x‖ := mul_le_mul_of_nonneg_right h23 (norm_nonneg _)
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow (KB * KC)] at hsq
      exact hsq
    have hint : (∫ x in (0 : ℝ)..1, (‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2) ≤ (KB * KC * cA j₁) ^ 2 := by
      have hi_lhs : IntervalIntegrable (fun x => (‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2) volume 0 1 :=
        ((((hcfA j₁).mul (hcfB j₂)).mul (hcfC j₃)).pow 2).intervalIntegrable _ _
      have hi_rhs : IntervalIntegrable (fun x => (KB * KC) ^ 2 * ‖fA j₁ x‖ ^ 2) volume 0 1 :=
        (continuous_const.mul ((hcfA j₁).pow 2)).intervalIntegrable _ _
      have hi1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi_lhs hi_rhs hpt
      rw [intervalIntegral.integral_const_mul, shell_L2_sq] at hi1
      have hcA2 : (dSh Q j₁).sum (fun n => A n ^ 2) = cA j₁ ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [hcA2] at hi1
      exact hi1.trans_eq (by ring)
    have hsqrt : Real.sqrt (∫ x in (0 : ℝ)..1, (‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2) ≤ KB * KC * cA j₁ :=
      (Real.sqrt_le_sqrt hint).trans_eq (Real.sqrt_sq (by positivity))
    refine hsqrt.trans_eq ?_
    have hcast2 : ((j₁ - j₂ : ℕ) : ℝ) = (j₁ : ℝ) - (j₂ : ℝ) := Nat.cast_sub h21
    have hcast3 : ((j₁ - j₃ : ℕ) : ℝ) = (j₁ : ℝ) - (j₃ : ℝ) := Nat.cast_sub h31
    have hpow_eq : (2 : ℝ) ^ ((j₂ : ℝ) / 2) * (2 : ℝ) ^ ((j₃ : ℝ) / 2) =
        (2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
          ((2 : ℝ) ^ ((j₁ : ℝ) / 3) * (2 : ℝ) ^ ((j₂ : ℝ) / 3) * (2 : ℝ) ^ ((j₃ : ℝ) / 3)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hcast2, hcast3]
      congr 1; ring
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc KB * KC * cA j₁
        = (Real.sqrt 2 * Real.sqrt 2) * ((2 : ℝ) ^ ((j₂ : ℝ) / 2) * (2 : ℝ) ^ ((j₃ : ℝ) / 2)) *
            (cA j₁ * cB j₂ * cC j₃) := by dsimp only [KB, KC]; ring
      _ = 2 * ((2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
            ((2 : ℝ) ^ ((j₁ : ℝ) / 3) * (2 : ℝ) ^ ((j₂ : ℝ) / 3) * (2 : ℝ) ^ ((j₃ : ℝ) / 3))) *
            (cA j₁ * cB j₂ * cC j₃) := by rw [hsq2, hpow_eq]
      _ = 2 * ((2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
            dA j₁ * dB j₂ * dC j₃) := by dsimp only [dA, dB, dC]; ring
  have hcone := dyadic_cone_sum_le (J := J) (d₁ := dA) (d₂ := dB) (d₃ := dC)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    hM1 hM2 hM3 (hd_sum hbA) (hd_sum hbB) (hd_sum hbC)
  calc Real.sqrt (∫ x in (0 : ℝ)..1,
        (∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
          ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2)
      ≤ ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
          Real.sqrt (∫ x in (0 : ℝ)..1, (‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖) ^ 2) :=
        htri1.trans (Finset.sum_le_sum fun j₁ _ => htri2 j₁)
    _ ≤ ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
          2 * ((2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
            dA j₁ * dB j₂ * dC j₃) := by
        refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ hj₂ => Finset.sum_le_sum fun j₃ hj₃ => ?_
        simp only [Finset.mem_range] at hj₂ hj₃
        exact hterm j₁ j₂ j₃ (by omega) (by omega)
    _ = 2 * ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
          (2 : ℝ) ^ (-(((j₁ - j₂ : ℕ) : ℝ) / 6)) * (2 : ℝ) ^ (-(((j₁ - j₃ : ℕ) : ℝ) / 6)) *
            dA j₁ * dB j₂ * dC j₃ := by
        simp_rw [← Finset.mul_sum]
    _ ≤ 2 * ((1 / (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2) * M₁ * M₂ * M₃) :=
        mul_le_mul_of_nonneg_left hcone (by norm_num)
    _ = (2 / (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2) * M₁ * M₂ * M₃ := by ring
private lemma d_tri_f (Q : ℕ) {A B C : ℤ → ℝ} {M₁ M₂ M₃ : ℝ}
    (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n) (hC : ∀ n, 0 ≤ C n)
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hM3 : 0 ≤ M₃)
    (hbA : ∀ F : Finset ℤ, F.sum (fun n => wb n ^ (2 / 3 : ℝ) * A n ^ 2) ≤ M₁ ^ 2)
    (hbB : ∀ F : Finset ℤ, F.sum (fun n => wb n ^ (2 / 3 : ℝ) * B n ^ 2) ≤ M₂ ^ 2)
    (hbC : ∀ F : Finset ℤ, F.sum (fun n => wb n ^ (2 / 3 : ℝ) * C n ^ 2) ≤ M₃ ^ 2)
    (F : Finset ℤ) :
    F.sum (fun n => (∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
      if (n - a - b).natAbs ≤ Q then A a * B b * C (n - a - b) else 0) ^ 2) ≤
      (C_tri * M₁ * M₂ * M₃) ^ 2 := by
  set J := Q + 2
  let fA := fun j x => ∑ n ∈ dSh Q j, (A n : ℂ) * eM n x
  let fB := fun j x => ∑ n ∈ dSh Q j, (B n : ℂ) * eM n x
  let fC := fun j x => ∑ n ∈ dSh Q j, (C n : ℂ) * eM n x
  let FA := fun x => ∑ n ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (A n : ℂ) * eM n x
  let FB := fun x => ∑ n ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (B n : ℂ) * eM n x
  let FC := fun x => ∑ n ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (C n : ℂ) * eM n x
  have hFA_eq : ∀ x, FA x = ∑ j ∈ Finset.range J, fA j x := fun x => by
    dsimp only [FA, fA]
    rw [← dSh_biU Q, Finset.sum_biUnion fun i _ j _ hij => dSh_disj Q hij]
  have hFB_eq : ∀ x, FB x = ∑ j ∈ Finset.range J, fB j x := fun x => by
    dsimp only [FB, fB]
    rw [← dSh_biU Q, Finset.sum_biUnion fun i _ j _ hij => dSh_disj Q hij]
  have hFC_eq : ∀ x, FC x = ∑ j ∈ Finset.range J, fC j x := fun x => by
    dsimp only [FC, fC]
    rw [← dSh_biU Q, Finset.sum_biUnion fun i _ j _ hij => dSh_disj Q hij]
  let g₁ : ℝ → ℝ := fun x => ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range (j₁ + 1), ∑ j₃ ∈ Finset.range (j₁ + 1),
    ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖
  let g₂ : ℝ → ℝ := fun x => ∑ j₂ ∈ Finset.range J, ∑ j₁ ∈ Finset.range (j₂ + 1), ∑ j₃ ∈ Finset.range (j₂ + 1),
    ‖fB j₂ x‖ * ‖fA j₁ x‖ * ‖fC j₃ x‖
  let g₃ : ℝ → ℝ := fun x => ∑ j₃ ∈ Finset.range J, ∑ j₁ ∈ Finset.range (j₃ + 1), ∑ j₂ ∈ Finset.range (j₃ + 1),
    ‖fC j₃ x‖ * ‖fA j₁ x‖ * ‖fB j₂ x‖
  have hcfA : ∀ j, Continuous (fun x => ‖fA j x‖) := fun j =>
    (continuous_finsetSum _ fun n _ => continuous_const.mul (cont_eM n)).norm
  have hcfB : ∀ j, Continuous (fun x => ‖fB j x‖) := fun j =>
    (continuous_finsetSum _ fun n _ => continuous_const.mul (cont_eM n)).norm
  have hcfC : ∀ j, Continuous (fun x => ‖fC j x‖) := fun j =>
    (continuous_finsetSum _ fun n _ => continuous_const.mul (cont_eM n)).norm
  have hg1_c : Continuous g₁ := continuous_finsetSum _ fun j₁ _ => continuous_finsetSum _ fun j₂ _ =>
    continuous_finsetSum _ fun j₃ _ => ((hcfA j₁).mul (hcfB j₂)).mul (hcfC j₃)
  have hg2_c : Continuous g₂ := continuous_finsetSum _ fun j₂ _ => continuous_finsetSum _ fun j₁ _ =>
    continuous_finsetSum _ fun j₃ _ => ((hcfB j₂).mul (hcfA j₁)).mul (hcfC j₃)
  have hg3_c : Continuous g₃ := continuous_finsetSum _ fun j₃ _ => continuous_finsetSum _ fun j₁ _ =>
    continuous_finsetSum _ fun j₂ _ => ((hcfC j₃).mul (hcfA j₁)).mul (hcfB j₂)
  have hpt_le : ∀ x : ℝ, ‖FA x * FB x * FC x‖ ≤ g₁ x + g₂ x + g₃ x := by
    intro x
    rw [norm_mul, norm_mul, hFA_eq x, hFB_eq x, hFC_eq x]
    have hprod : ‖∑ j ∈ Finset.range J, fA j x‖ * ‖∑ j ∈ Finset.range J, fB j x‖ *
        ‖∑ j ∈ Finset.range J, fC j x‖ ≤
        (∑ j ∈ Finset.range J, ‖fA j x‖) * (∑ j ∈ Finset.range J, ‖fB j x‖) *
        (∑ j ∈ Finset.range J, ‖fC j x‖) :=
      mul_le_mul (mul_le_mul (norm_sum_le _ _) (norm_sum_le _ _) (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        (norm_sum_le _ _) (norm_nonneg _)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    refine hprod.trans ?_
    have hexp : (∑ j ∈ Finset.range J, ‖fA j x‖) * (∑ j ∈ Finset.range J, ‖fB j x‖) *
        (∑ j ∈ Finset.range J, ‖fC j x‖) =
        ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, ∑ j₃ ∈ Finset.range J,
          ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ := by
      calc (∑ j ∈ Finset.range J, ‖fA j x‖) * (∑ j ∈ Finset.range J, ‖fB j x‖) *
            (∑ j ∈ Finset.range J, ‖fC j x‖)
          = ∑ j₁ ∈ Finset.range J, (‖fA j₁ x‖ * ∑ j₂ ∈ Finset.range J, ‖fB j₂ x‖) *
              (∑ j₃ ∈ Finset.range J, ‖fC j₃ x‖) := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, ∑ j₃ ∈ Finset.range J,
              ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            have h1 : ‖fA j₁ x‖ * ∑ j₂ ∈ Finset.range J, ‖fB j₂ x‖ =
                ∑ j₂ ∈ Finset.range J, ‖fA j₁ x‖ * ‖fB j₂ x‖ := Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₂ _ => Finset.mul_sum _ _ _
    have hcone1 : g₁ x = ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, ∑ j₃ ∈ Finset.range J,
        if j₂ ≤ j₁ ∧ j₃ ≤ j₁ then ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ else 0 := by
      dsimp only [g₁]
      refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
      simp only [Finset.mem_range] at hj₁
      rw [← Finset.sum_subset (Finset.range_mono (by omega : j₁ + 1 ≤ J)) (fun j₂ hj₂ hnj => by
        simp only [Finset.mem_range] at hj₂ hnj
        exact Finset.sum_eq_zero fun j₃ _ => by rw [if_neg (by omega)])]
      refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
      simp only [Finset.mem_range] at hj₂
      rw [← Finset.sum_subset (Finset.range_mono (by omega : j₁ + 1 ≤ J)) (fun j₃ hj₃ hnj => by
        simp only [Finset.mem_range] at hj₃ hnj; rw [if_neg (by omega)])]
      refine Finset.sum_congr rfl fun j₃ hj₃ => ?_
      simp only [Finset.mem_range] at hj₃; rw [if_pos ⟨by omega, by omega⟩]
    have hcone2 : g₂ x = ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, ∑ j₃ ∈ Finset.range J,
        if j₁ ≤ j₂ ∧ j₃ ≤ j₂ then ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ else 0 := by
      have htmp : g₂ x = ∑ j₂ ∈ Finset.range J, ∑ j₁ ∈ Finset.range J, ∑ j₃ ∈ Finset.range J,
          if j₁ ≤ j₂ ∧ j₃ ≤ j₂ then ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ else 0 := by
        dsimp only [g₂]
        refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
        simp only [Finset.mem_range] at hj₂
        rw [← Finset.sum_subset (Finset.range_mono (by omega : j₂ + 1 ≤ J)) (fun j₁ hj₁ hnj => by
          simp only [Finset.mem_range] at hj₁ hnj
          exact Finset.sum_eq_zero fun j₃ _ => by rw [if_neg (by omega)])]
        refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
        simp only [Finset.mem_range] at hj₁
        rw [← Finset.sum_subset (Finset.range_mono (by omega : j₂ + 1 ≤ J)) (fun j₃ hj₃ hnj => by
          simp only [Finset.mem_range] at hj₃ hnj; rw [if_neg (by omega)])]
        refine Finset.sum_congr rfl fun j₃ hj₃ => ?_
        simp only [Finset.mem_range] at hj₃; rw [if_pos ⟨by omega, by omega⟩]; ring
      rw [htmp, Finset.sum_comm]
    have hcone3 : g₃ x = ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, ∑ j₃ ∈ Finset.range J,
        if j₁ ≤ j₃ ∧ j₂ ≤ j₃ then ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ else 0 := by
      have htmp : g₃ x = ∑ j₃ ∈ Finset.range J, ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J,
          if j₁ ≤ j₃ ∧ j₂ ≤ j₃ then ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ else 0 := by
        dsimp only [g₃]
        refine Finset.sum_congr rfl fun j₃ hj₃ => ?_
        simp only [Finset.mem_range] at hj₃
        rw [← Finset.sum_subset (Finset.range_mono (by omega : j₃ + 1 ≤ J)) (fun j₁ hj₁ hnj => by
          simp only [Finset.mem_range] at hj₁ hnj
          exact Finset.sum_eq_zero fun j₂ _ => by rw [if_neg (by omega)])]
        refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
        simp only [Finset.mem_range] at hj₁
        rw [← Finset.sum_subset (Finset.range_mono (by omega : j₃ + 1 ≤ J)) (fun j₂ hj₂ hnj => by
          simp only [Finset.mem_range] at hj₂ hnj; rw [if_neg (by omega)])]
        refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
        simp only [Finset.mem_range] at hj₂; rw [if_pos ⟨by omega, by omega⟩]; ring
      rw [htmp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hexp, hcone1, hcone2, hcone3]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => Finset.sum_le_sum fun j₃ _ => ?_
    have hnn : 0 ≤ ‖fA j₁ x‖ * ‖fB j₂ x‖ * ‖fC j₃ x‖ := by positivity
    split_ifs <;> first | omega | linarith
  have hc_prod : Continuous (fun x => FA x * FB x * FC x) :=
    ((continuous_finsetSum _ fun n _ => continuous_const.mul (cont_eM n)).mul
      (continuous_finsetSum _ fun n _ => continuous_const.mul (cont_eM n))).mul
      (continuous_finsetSum _ fun n _ => continuous_const.mul (cont_eM n))
  have hL2_prod : (∫ x in (0 : ℝ)..1, ‖FA x * FB x * FC x‖ ^ 2) ≤ (C_tri * M₁ * M₂ * M₃) ^ 2 := by
    let gs : Fin 3 → ℝ → ℝ := ![g₁, g₂, g₃]
    have hgs_sum : ∀ x, (∑ i ∈ (Finset.univ : Finset (Fin 3)), gs i x) = g₁ x + g₂ x + g₃ x := fun x => by
      simp [Fin.sum_univ_three, gs, add_assoc]
    have hgs_c : Continuous (fun x => ∑ i ∈ (Finset.univ : Finset (Fin 3)), gs i x) :=
      continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => by fin_cases i <;> assumption
    have hle1 : (∫ x in (0 : ℝ)..1, ‖FA x * FB x * FC x‖ ^ 2) ≤
        ∫ x in (0 : ℝ)..1, (∑ i ∈ (Finset.univ : Finset (Fin 3)), gs i x) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hc_prod.norm.pow 2).intervalIntegrable _ _)
        ((hgs_c.pow 2).intervalIntegrable _ _)
        fun x _ => ?_
      rw [hgs_sum x]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpt_le x) 2
    have htri3 := l2_finsetSum_triangle (Finset.univ : Finset (Fin 3)) (g := gs)
      (fun i _ => by fin_cases i <;> assumption)
    rw [Fin.sum_univ_three] at htri3
    simp only [gs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at htri3
    have hb1 := dyadic_cone_L2_le Q hA hB hC hM1 hM2 hM3 hbA hbB hbC
    have hb2 := dyadic_cone_L2_le Q hB hA hC hM2 hM1 hM3 hbB hbA hbC
    have hb3 := dyadic_cone_L2_le Q hC hA hB hM3 hM1 hM2 hbC hbA hbB
    have hsqrt_le : Real.sqrt (∫ x in (0 : ℝ)..1, ‖FA x * FB x * FC x‖ ^ 2) ≤ C_tri * M₁ * M₂ * M₃ := by
      calc Real.sqrt (∫ x in (0 : ℝ)..1, ‖FA x * FB x * FC x‖ ^ 2)
          ≤ Real.sqrt (∫ x in (0 : ℝ)..1, (∑ i ∈ (Finset.univ : Finset (Fin 3)), gs i x) ^ 2) :=
            Real.sqrt_le_sqrt hle1
        _ ≤ Real.sqrt (∫ x in (0 : ℝ)..1, g₁ x ^ 2) +
              Real.sqrt (∫ x in (0 : ℝ)..1, g₂ x ^ 2) +
              Real.sqrt (∫ x in (0 : ℝ)..1, g₃ x ^ 2) := htri3
        _ ≤ (2 / (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2) * M₁ * M₂ * M₃ +
              (2 / (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2) * M₂ * M₁ * M₃ +
              (2 / (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2) * M₃ * M₁ * M₂ :=
            add_le_add (add_le_add hb1 hb2) hb3
        _ = C_tri * M₁ * M₂ * M₃ := by unfold C_tri; ring
    have hnn_int : 0 ≤ ∫ x in (0 : ℝ)..1, ‖FA x * FB x * FC x‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hnn_int] at hsq
  have hcoeff : ∀ n : ℤ,
      ‖∫ x in (0 : ℝ)..1, (FA x * FB x * FC x) * eM (-n) x‖ =
        ∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          if (n - a - b).natAbs ≤ Q then A a * B b * C (n - a - b) else 0 := by
    intro n
    have hpt : (fun x => (FA x * FB x * FC x) * eM (-n) x) =
        fun x => ∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          ∑ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ((A a * B b * C c : ℝ) : ℂ) * eM (a + b + c - n) x := by
      ext x
      dsimp only [FA, FB, FC]
      calc (∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (A a : ℂ) * eM a x) *
            (∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (B b : ℂ) * eM b x) *
            (∑ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (C c : ℂ) * eM c x) * eM (-n) x
          = ∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
              ((A a : ℂ) * eM a x * ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (B b : ℂ) * eM b x) *
              (∑ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (C c : ℂ) * eM c x) * eM (-n) x := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        _ = ∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
              ∑ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ((A a * B b * C c : ℝ) : ℂ) * eM (a + b + c - n) x := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have h1 : (A a : ℂ) * eM a x * ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (B b : ℂ) * eM b x =
                ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (A a : ℂ) * eM a x * ((B b : ℂ) * eM b x) :=
              Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            have h2 : (A a : ℂ) * eM a x * ((B b : ℂ) * eM b x) *
                ∑ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (C c : ℂ) * eM c x =
                ∑ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
                  (A a : ℂ) * eM a x * ((B b : ℂ) * eM b x) * ((C c : ℂ) * eM c x) :=
              Finset.mul_sum _ _ _
            rw [h2, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            have he : eM a x * eM b x * eM c x * eM (-n) x = eM (a + b + c - n) x := by
              rw [sub_eq_add_neg, eM_add, eM_add, eM_add]
            calc (A a : ℂ) * eM a x * ((B b : ℂ) * eM b x) * ((C c : ℂ) * eM c x) * eM (-n) x
                = ((A a * B b * C c : ℝ) : ℂ) * (eM a x * eM b x * eM c x * eM (-n) x) := by
                    push_cast; ring
              _ = ((A a * B b * C c : ℝ) : ℂ) * eM (a + b + c - n) x := by rw [he]
    have hint_a : ∀ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
        IntervalIntegrable (fun x => ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          ∑ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ((A a * B b * C c : ℝ) : ℂ) * eM (a + b + c - n) x)
          volume 0 1 := fun a _ =>
      (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
        continuous_const.mul (cont_eM _)).intervalIntegrable _ _
    rw [hpt, intervalIntegral.integral_finsetSum hint_a]
    have heq_val : (∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∫ x in (0 : ℝ)..1,
        ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          ((A a * B b * C c : ℝ) : ℂ) * eM (a + b + c - n) x) =
        ((∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          if (n - a - b).natAbs ≤ Q then A a * B b * C (n - a - b) else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_sum]
      have hint_b : ∀ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          IntervalIntegrable (fun x => ∑ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
            ((A a * B b * C c : ℝ) : ℂ) * eM (a + b + c - n) x) volume 0 1 := fun b _ =>
        (continuous_finsetSum _ fun c _ => continuous_const.mul (cont_eM _)).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_b]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hint_c : ∀ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          IntervalIntegrable (fun x => ((A a * B b * C c : ℝ) : ℂ) * eM (a + b + c - n) x) volume 0 1 :=
        fun c _ => (continuous_const.mul (cont_eM _)).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_c]
      have hinner : ∀ c ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          (∫ x in (0 : ℝ)..1, ((A a * B b * C c : ℝ) : ℂ) * eM (a + b + c - n) x) =
            if c = n - a - b then ((A a * B b * C (n - a - b) : ℝ) : ℂ) else 0 := by
        intro c _
        rw [intervalIntegral.integral_const_mul, int_eM]
        by_cases hcn : c = n - a - b
        · subst hcn
          have h0 : a + b + (n - a - b) - n = 0 := by ring
          simp [h0]
        · have : a + b + c - n ≠ 0 := by omega
          simp [hcn, this]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      by_cases hmem : n - a - b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ)
      · have hle : (n - a - b).natAbs ≤ Q := by simp only [Finset.mem_Icc] at hmem; omega
        simp [hmem, hle]
      · have hgt : ¬ (n - a - b).natAbs ≤ Q := by simp only [Finset.mem_Icc] at hmem; omega
        simp [hmem, hgt]
    rw [heq_val, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hA a) (hB b)) (hC _)
      · exact le_rfl
  calc F.sum (fun n => (∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          if (n - a - b).natAbs ≤ Q then A a * B b * C (n - a - b) else 0) ^ 2)
      = F.sum (fun n => ‖∫ x in (0 : ℝ)..1, (FA x * FB x * FC x) * eM (-n) x‖ ^ 2) :=
        Finset.sum_congr rfl fun n _ => by rw [hcoeff n]
    _ ≤ ∫ x in (0 : ℝ)..1, ‖FA x * FB x * FC x‖ ^ 2 := pars_fin hc_prod F
    _ ≤ (C_tri * M₁ * M₂ * M₃) ^ 2 := hL2_prod
private def conv3 (p q r : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' ab : ℤ × ℤ, p ab.1 * q ab.2 * r (n - ab.1 - ab.2)
private lemma conv3_summable_norm {M₁ M₂ M₃ : ℝ} {p q r : ℤ → ℂ}
    (hp : SB (1 / 3) M₁ p) (hq : SB (1 / 3) M₂ q) (hr : SB (1 / 3) M₃ r)
    (n : ℤ) :
    Summable (fun ab : ℤ × ℤ => ‖p ab.1 * q ab.2 * r (n - ab.1 - ab.2)‖) := by
  refine summable_of_sum_le (fun _ => norm_nonneg _) (c := C_tri * M₁ * M₂ * M₃) fun S => ?_
  let Q : ℕ := max (S.sup (fun ab => max ab.1.natAbs (max ab.2.natAbs (n - ab.1 - ab.2).natAbs))) 0
  have h23 : (2 : ℝ) * (1 / 3 : ℝ) = 2 / 3 := by norm_num
  have hle_tri := d_tri_f Q (A := fun k => ‖p k‖) (B := fun k => ‖q k‖) (C := fun k => ‖r k‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hp.1 hq.1 hr.1
    (fun F => by rw [← h23]; exact hp.2 F)
    (fun F => by rw [← h23]; exact hq.2 F)
    (fun F => by rw [← h23]; exact hr.2 F) {n}
  simp only [Finset.sum_singleton] at hle_tri
  have hQ_le : (∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
      if (n - a - b).natAbs ≤ Q then ‖p a‖ * ‖q b‖ * ‖r (n - a - b)‖ else 0) ≤ C_tri * M₁ * M₂ * M₃ := by
    have hnn : 0 ≤ ∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
        if (n - a - b).natAbs ≤ Q then ‖p a‖ * ‖q b‖ * ‖r (n - a - b)‖ else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have := Real.sqrt_le_sqrt hle_tri
    rwa [Real.sqrt_sq hnn, Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg C_tri_pos.le hp.1) hq.1) hr.1)] at this
  have hS_sub : S ⊆ Finset.Icc (-(Q : ℤ)) (Q : ℤ) ×ˢ Finset.Icc (-(Q : ℤ)) (Q : ℤ) := by
    intro ab hab
    have hsup : max ab.1.natAbs (max ab.2.natAbs (n - ab.1 - ab.2).natAbs) ≤ Q :=
      (Finset.le_sup (f := fun xy : ℤ × ℤ => max xy.1.natAbs (max xy.2.natAbs (n - xy.1 - xy.2).natAbs)) hab).trans
        (le_max_left _ _)
    simp only [Finset.mem_product, Finset.mem_Icc]
    have h1 : ab.1.natAbs ≤ Q := (le_max_left _ _).trans hsup
    have h2 : ab.2.natAbs ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hsup
    omega
  have hS_le : S.sum (fun ab => ‖p ab.1 * q ab.2 * r (n - ab.1 - ab.2)‖) ≤
      (Finset.Icc (-(Q : ℤ)) (Q : ℤ) ×ˢ Finset.Icc (-(Q : ℤ)) (Q : ℤ)).sum
        (fun ab => if (n - ab.1 - ab.2).natAbs ≤ Q then ‖p ab.1‖ * ‖q ab.2‖ * ‖r (n - ab.1 - ab.2)‖ else 0) := by
    have h1 : S.sum (fun ab => ‖p ab.1 * q ab.2 * r (n - ab.1 - ab.2)‖) =
        S.sum (fun ab => if (n - ab.1 - ab.2).natAbs ≤ Q then ‖p ab.1‖ * ‖q ab.2‖ * ‖r (n - ab.1 - ab.2)‖ else 0) := by
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hsup : max ab.1.natAbs (max ab.2.natAbs (n - ab.1 - ab.2).natAbs) ≤ Q :=
        (Finset.le_sup (f := fun xy : ℤ × ℤ => max xy.1.natAbs (max xy.2.natAbs (n - xy.1 - xy.2).natAbs)) hab).trans
          (le_max_left _ _)
      have h3 : (n - ab.1 - ab.2).natAbs ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hsup
      rw [if_pos h3, norm_mul, norm_mul]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by split_ifs <;> positivity
  rw [Finset.sum_product] at hS_le
  exact hS_le.trans hQ_le
private lemma conv3_summable {M₁ M₂ M₃ : ℝ} {p q r : ℤ → ℂ}
    (hp : SB (1 / 3) M₁ p) (hq : SB (1 / 3) M₂ q) (hr : SB (1 / 3) M₃ r)
    (n : ℤ) :
    Summable (fun ab : ℤ × ℤ => p ab.1 * q ab.2 * r (n - ab.1 - ab.2)) :=
  (conv3_summable_norm hp hq hr n).of_norm
private lemma c3_sb {M₁ M₂ M₃ : ℝ} {p q r : ℤ → ℂ}
    (hp : SB (1 / 3) M₁ p) (hq : SB (1 / 3) M₂ q) (hr : SB (1 / 3) M₃ r) :
    SB 0 (C_tri * M₁ * M₂ * M₃) (conv3 p q r) := by
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg C_tri_pos.le hp.1) hq.1) hr.1, fun F => ?_⟩
  simp only [mul_zero, Real.rpow_zero, one_mul]
  have hbox_tend : ∀ n : ℤ,
      Tendsto (fun Q : ℕ => ∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          if (n - a - b).natAbs ≤ Q then ‖p a‖ * ‖q b‖ * ‖r (n - a - b)‖ else 0)
        atTop (𝓝 (∑' ab : ℤ × ℤ, ‖p ab.1 * q ab.2 * r (n - ab.1 - ab.2)‖)) := by
    intro n
    have hsum := conv3_summable_norm hp hq hr n
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S, hS⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsum.hasSum ε hε)
    let Q₀ : ℕ := S.sup (fun ab => max ab.1.natAbs (max ab.2.natAbs (n - ab.1 - ab.2).natAbs))
    refine eventually_atTop.mpr ⟨Q₀, fun Q hQ => ?_⟩
    let T : Finset (ℤ × ℤ) :=
      (Finset.Icc (-(Q : ℤ)) (Q : ℤ) ×ˢ Finset.Icc (-(Q : ℤ)) (Q : ℤ)).filter (fun ab => (n - ab.1 - ab.2).natAbs ≤ Q)
    have hST : S ⊆ T := by
      intro ab hab
      have hsup : max ab.1.natAbs (max ab.2.natAbs (n - ab.1 - ab.2).natAbs) ≤ Q :=
        (Finset.le_sup (f := fun xy : ℤ × ℤ => max xy.1.natAbs (max xy.2.natAbs (n - xy.1 - xy.2).natAbs)) hab).trans hQ
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have h1 : ab.1.natAbs ≤ Q := (le_max_left _ _).trans hsup
      have h2 : ab.2.natAbs ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hsup
      have h3 : (n - ab.1 - ab.2).natAbs ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hsup
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h3⟩
    have hTeq : (∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
        if (n - a - b).natAbs ≤ Q then ‖p a‖ * ‖q b‖ * ‖r (n - a - b)‖ else 0) =
        T.sum (fun ab => ‖p ab.1 * q ab.2 * r (n - ab.1 - ab.2)‖) := by
      have h1 : (Finset.Icc (-(Q : ℤ)) (Q : ℤ) ×ˢ Finset.Icc (-(Q : ℤ)) (Q : ℤ)).sum
          (fun ab : ℤ × ℤ => if (n - ab.1 - ab.2).natAbs ≤ Q then ‖p ab.1‖ * ‖q ab.2‖ * ‖r (n - ab.1 - ab.2)‖ else 0) =
          ∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
            if (n - a - b).natAbs ≤ Q then ‖p a‖ * ‖q b‖ * ‖r (n - a - b)‖ else 0 := Finset.sum_product _ _ _
      rw [← h1, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun ab _ => by rw [norm_mul, norm_mul]
    rw [hTeq]
    exact hS T hST
  have hsum_tend : Tendsto (fun Q : ℕ => F.sum (fun n => (∑ a ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
        ∑ b ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
          if (n - a - b).natAbs ≤ Q then ‖p a‖ * ‖q b‖ * ‖r (n - a - b)‖ else 0) ^ 2))
      atTop (𝓝 (F.sum (fun n => (∑' ab : ℤ × ℤ, ‖p ab.1 * q ab.2 * r (n - ab.1 - ab.2)‖) ^ 2))) :=
    tendsto_finsetSum F fun n _ => (hbox_tend n).pow 2
  have h23 : (2 : ℝ) * (1 / 3 : ℝ) = 2 / 3 := by norm_num
  have htsum_le : F.sum (fun n => (∑' ab : ℤ × ℤ, ‖p ab.1 * q ab.2 * r (n - ab.1 - ab.2)‖) ^ 2) ≤
      (C_tri * M₁ * M₂ * M₃) ^ 2 :=
    le_of_tendsto hsum_tend (Eventually.of_forall fun Q =>
      d_tri_f Q (A := fun k => ‖p k‖) (B := fun k => ‖q k‖) (C := fun k => ‖r k‖)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        hp.1 hq.1 hr.1
        (fun F' => by rw [← h23]; exact hp.2 F')
        (fun F' => by rw [← h23]; exact hq.2 F')
        (fun F' => by rw [← h23]; exact hr.2 F') F)
  refine (Finset.sum_le_sum fun n _ => ?_).trans htsum_le
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm (conv3_summable_norm hp hq hr n)) 2
private lemma conv3_sub_left {M₁ M₁' M₂ M₃ : ℝ} {p₁ p₂ q r : ℤ → ℂ}
    (hp1 : SB (1 / 3) M₁ p₁) (hp2 : SB (1 / 3) M₁' p₂)
    (hq : SB (1 / 3) M₂ q) (hr : SB (1 / 3) M₃ r) (n : ℤ) :
    conv3 (fun k => p₁ k - p₂ k) q r n = conv3 p₁ q r n - conv3 p₂ q r n := by
  unfold conv3
  have hpt : (fun ab : ℤ × ℤ => (p₁ ab.1 - p₂ ab.1) * q ab.2 * r (n - ab.1 - ab.2)) =
      fun ab => p₁ ab.1 * q ab.2 * r (n - ab.1 - ab.2) - p₂ ab.1 * q ab.2 * r (n - ab.1 - ab.2) := by
    ext ab; ring
  rw [hpt]
  exact (conv3_summable hp1 hq hr n).tsum_sub (conv3_summable hp2 hq hr n)
private lemma conv3_comm12 (p q r : ℤ → ℂ) (n : ℤ) : conv3 p q r n = conv3 q p r n := by
  unfold conv3
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (fun ab : ℤ × ℤ => q ab.1 * p ab.2 * r (n - ab.1 - ab.2))]
  congr 1; ext ab; simp [Equiv.prodComm]; ring_nf
private lemma conv3_comm23 (p q r : ℤ → ℂ) (n : ℤ) : conv3 p q r n = conv3 p r q n := by
  unfold conv3
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun ab => (ab.1, n - ab.1 - ab.2)
      invFun := fun ab => (ab.1, n - ab.1 - ab.2)
      left_inv := fun ab => by ext <;> dsimp <;> ring
      right_inv := fun ab => by ext <;> dsimp <;> ring }
  rw [← e.tsum_eq (fun ab : ℤ × ℤ => p ab.1 * r ab.2 * q (n - ab.1 - ab.2))]
  congr 1; ext ab
  have heq : n - ab.1 - (n - ab.1 - ab.2) = ab.2 := by ring
  simp only [e, Equiv.coe_fn_mk, heq]; ring
private lemma conv3_conj {M₁ M₂ M₃ : ℝ} {p q r : ℤ → ℂ}
    (hp : SB (1 / 3) M₁ p) (hq : SB (1 / 3) M₂ q) (hr : SB (1 / 3) M₃ r)
    (hp_c : ∀ k, p (-k) = starRingEnd ℂ (p k)) (hq_c : ∀ k, q (-k) = starRingEnd ℂ (q k))
    (hr_c : ∀ k, r (-k) = starRingEnd ℂ (r k)) (n : ℤ) :
    conv3 p q r (-n) = starRingEnd ℂ (conv3 p q r n) := by
  unfold conv3
  have hhs := (conv3_summable hp hq hr n).hasSum
  have hconj_eq : starRingEnd ℂ (∑' ab : ℤ × ℤ, p ab.1 * q ab.2 * r (n - ab.1 - ab.2)) =
      ∑' ab : ℤ × ℤ, starRingEnd ℂ (p ab.1 * q ab.2 * r (n - ab.1 - ab.2)) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hhs).tsum_eq.symm
  rw [hconj_eq]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun ab => (-ab.1, -ab.2)
      invFun := fun ab => (-ab.1, -ab.2)
      left_inv := fun ab => by ext <;> dsimp <;> ring
      right_inv := fun ab => by ext <;> dsimp <;> ring }
  rw [← e.tsum_eq (fun ab : ℤ × ℤ => p ab.1 * q ab.2 * r (-n - ab.1 - ab.2))]
  congr 1; ext ab
  have hneg : -n - -ab.1 - -ab.2 = -(n - ab.1 - ab.2) := by ring
  simp only [e, Equiv.coe_fn_mk, hneg, hp_c, hq_c, hr_c, map_mul]
private lemma conv3_cube_sub_eq {M₁ M₂ : ℝ} {p q : ℤ → ℂ}
    (hp : SB (1 / 3) M₁ p) (hq : SB (1 / 3) M₂ q) (n : ℤ) :
    conv3 p p p n - conv3 q q q n =
      conv3 (fun k => p k - q k) p p n + conv3 (fun k => p k - q k) p q n + conv3 (fun k => p k - q k) q q n := by
  have h1 := conv3_sub_left hp hq hp hp n
  have h2 := conv3_sub_left hp hq hp hq n
  have h3 := conv3_sub_left hp hq hq hq n
  have hc1 : conv3 q p p n = conv3 p p q n := by rw [conv3_comm12, conv3_comm23]
  have hc2 : conv3 q p q n = conv3 p q q n := by rw [conv3_comm12]
  linear_combination -h1 - h2 - h3 + hc1 + hc2
private lemma c3_sub {β M D : ℝ} (hβ : 1 / 3 ≤ β) {p q : ℤ → ℂ}
    (hp : SB β M p) (hq : SB β M q)
    (hdiff : SB β D (fun k => p k - q k)) :
    SB 0 (3 * C_tri * M ^ 2 * D) (fun n => conv3 p p p n - conv3 q q q n) := by
  have hp' := hp.mono_σ hβ
  have hq' := hq.mono_σ hβ
  have hd' := hdiff.mono_σ hβ
  have h1 := c3_sb hd' hp' hp'
  have h2 := c3_sb hd' hp' hq'
  have h3 := c3_sb hd' hq' hq'
  have hsum := (h1.add h2).add h3
  have heq : (fun n => conv3 p p p n - conv3 q q q n) =
      fun n => (conv3 (fun k => p k - q k) p p n + conv3 (fun k => p k - q k) p q n) +
        conv3 (fun k => p k - q k) q q n := funext (conv3_cube_sub_eq hp' hq')
  rw [heq]
  have hconst : C_tri * D * M * M + C_tri * D * M * M + C_tri * D * M * M = 3 * C_tri * M ^ 2 * D := by ring
  rwa [hconst] at hsum
private lemma waveBracket_add3_le (a b c : ℤ) :
    wb (a + b + c) ≤
      3 * max (wb a)
        (max (wb b) (wb c)) := by
  set M := max (wb a)
    (max (wb b) (wb c))
  have hMa : wb a ≤ M := le_max_left _ _
  have hMb : wb b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMc : wb c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM1 : 1 ≤ M := (wb_ge1 a).trans hMa
  have hpi : ∀ x : ℤ, |2 * Real.pi * (x : ℝ)| ≤ wb x := fun x => by
    unfold wb waveBracket
    rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]; linarith
  have hsum_abs : |2 * Real.pi * ((a + b + c : ℤ) : ℝ)| ≤ 3 * M := by
    have heq : 2 * Real.pi * ((a + b + c : ℤ) : ℝ) =
        2 * Real.pi * (a : ℝ) + 2 * Real.pi * (b : ℝ) + 2 * Real.pi * (c : ℝ) := by push_cast; ring
    rw [heq]
    calc |2 * Real.pi * (a : ℝ) + 2 * Real.pi * (b : ℝ) + 2 * Real.pi * (c : ℝ)|
        ≤ |2 * Real.pi * (a : ℝ)| + |2 * Real.pi * (b : ℝ)| + |2 * Real.pi * (c : ℝ)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M + M + M := by linarith [hpi a, hpi b, hpi c]
      _ = 3 * M := by ring
  unfold wb waveBracket
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * Real.pi * ((a + b + c : ℤ) : ℝ)) ^ 2 ≤ (3 * M) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
  have hsq_x : ∀ x : ℤ, wb x ≤ M → (2 * Real.pi * (x : ℝ)) ^ 2 ≤ M ^ 2 - 1 := by
    intro x hx
    unfold wb waveBracket at hx
    have h1 := (Real.sqrt_le_iff.mp hx).2
    linarith
  have habs_x : ∀ x : ℤ, wb x ≤ M →
      |2 * Real.pi * (x : ℝ)| ≤ Real.sqrt (M ^ 2 - 1) := fun x hx => by
    rw [Real.le_sqrt (abs_nonneg _) (by nlinarith), sq_abs]; exact hsq_x x hx
  have hsum2 : |2 * Real.pi * ((a + b + c : ℤ) : ℝ)| ≤ 3 * Real.sqrt (M ^ 2 - 1) := by
    have heq : 2 * Real.pi * ((a + b + c : ℤ) : ℝ) =
        2 * Real.pi * (a : ℝ) + 2 * Real.pi * (b : ℝ) + 2 * Real.pi * (c : ℝ) := by push_cast; ring
    rw [heq]
    calc |2 * Real.pi * (a : ℝ) + 2 * Real.pi * (b : ℝ) + 2 * Real.pi * (c : ℝ)|
        ≤ |2 * Real.pi * (a : ℝ)| + |2 * Real.pi * (b : ℝ)| + |2 * Real.pi * (c : ℝ)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 3 * Real.sqrt (M ^ 2 - 1) := by linarith [habs_x a hMa, habs_x b hMb, habs_x c hMc]
  have hsq2 : (2 * Real.pi * ((a + b + c : ℤ) : ℝ)) ^ 2 ≤ 9 * (M ^ 2 - 1) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hsum2 2
    rw [sq_abs, mul_pow 3, Real.sq_sqrt (by nlinarith)] at this
    linarith
  linarith
private lemma c3_tame (k : ℕ) {M₁ M₂ M₃ L₁ L₂ L₃ : ℝ} {p q r : ℤ → ℂ}
    (hp : SB (1 / 3) M₁ p) (hq : SB (1 / 3) M₂ q) (hr : SB (1 / 3) M₃ r)
    (hpL : SB ((k : ℝ) + 1 / 3) L₁ p) (hqL : SB ((k : ℝ) + 1 / 3) L₂ q)
    (hrL : SB ((k : ℝ) + 1 / 3) L₃ r) :
    SB (k : ℝ) ((3 : ℝ) ^ k * C_tri * (L₁ * M₂ * M₃ + M₁ * L₂ * M₃ + M₁ * M₂ * L₃)) (conv3 p q r) := by
  let pK : ℤ → ℂ := fun a => ((wb a ^ k * ‖p a‖ : ℝ) : ℂ)
  let qK : ℤ → ℂ := fun a => ((wb a ^ k * ‖q a‖ : ℝ) : ℂ)
  let rK : ℤ → ℂ := fun a => ((wb a ^ k * ‖r a‖ : ℝ) : ℂ)
  let pA : ℤ → ℂ := fun a => ((‖p a‖ : ℝ) : ℂ)
  let qA : ℤ → ℂ := fun a => ((‖q a‖ : ℝ) : ℂ)
  let rA : ℤ → ℂ := fun a => ((‖r a‖ : ℝ) : ℂ)
  have hlift : ∀ {L : ℝ} {f : ℤ → ℂ}, SB ((k : ℝ) + 1 / 3) L f →
      SB (1 / 3) L (fun a => ((wb a ^ k * ‖f a‖ : ℝ) : ℂ)) := by
    intro L f hf
    refine ⟨hf.1, fun F => ?_⟩
    refine (Finset.sum_congr rfl fun a _ => ?_).trans_le (hf.2 F)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (wb_pos a).le k) (norm_nonneg _)),
      mul_pow, ← mul_assoc, ← Real.rpow_natCast (wb a ^ k) 2,
      ← Real.rpow_natCast (wb a) k,
      ← Real.rpow_mul (wb_pos a).le, ← Real.rpow_add (wb_pos a)]
    congr 2; push_cast; ring
  have habs_b : ∀ {M : ℝ} {f : ℤ → ℂ}, SB (1 / 3) M f →
      SB (1 / 3) M (fun a => ((‖f a‖ : ℝ) : ℂ)) := fun hf =>
    ⟨hf.1, fun F => by simpa [Complex.norm_real, Real.norm_eq_abs] using hf.2 F⟩
  have hb1 := c3_sb (hlift hpL) (habs_b hq) (habs_b hr)
  have hb2 := c3_sb (habs_b hp) (hlift hqL) (habs_b hr)
  have hb3 := c3_sb (habs_b hp) (habs_b hq) (hlift hrL)
  have hsum := ((hb1.add hb2).add hb3).smul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k)
  have hconst : (3 : ℝ) ^ k * (C_tri * L₁ * M₂ * M₃ + C_tri * M₁ * L₂ * M₃ + C_tri * M₁ * M₂ * L₃) =
      (3 : ℝ) ^ k * C_tri * (L₁ * M₂ * M₃ + M₁ * L₂ * M₃ + M₁ * M₂ * L₃) := by ring
  rw [hconst] at hsum
  refine ⟨hsum.1, fun F => (Finset.sum_le_sum fun n _ => ?_).trans (hsum.2 F)⟩
  simp only [mul_zero, Real.rpow_zero, one_mul]
  have hdom : wb n ^ k * ‖conv3 p q r n‖ ≤
      ‖(((3 : ℝ) ^ k : ℝ) : ℂ) * (conv3 pK qA rA n + conv3 pA qK rA n + conv3 pA qA rK n)‖ := by
    have hnn_c : ∀ {X Y Z : ℤ → ℂ}, (∀ a, (X a).im = 0 ∧ 0 ≤ (X a).re) →
        (∀ a, (Y a).im = 0 ∧ 0 ≤ (Y a).re) → (∀ a, (Z a).im = 0 ∧ 0 ≤ (Z a).re) →
        ∀ {MX MY MZ : ℝ}, SB (1 / 3) MX X → SB (1 / 3) MY Y →
        SB (1 / 3) MZ Z →
        (conv3 X Y Z n).im = 0 ∧ (conv3 X Y Z n).re =
          ∑' ab : ℤ × ℤ, (X ab.1).re * (Y ab.2).re * (Z (n - ab.1 - ab.2)).re := by
      intro X Y Z hX hY hZ MX MY MZ hXb hYb hZb
      have hhs := (conv3_summable hXb hYb hZb n).hasSum
      have him : (conv3 X Y Z n).im = ∑' ab : ℤ × ℤ, (X ab.1 * Y ab.2 * Z (n - ab.1 - ab.2)).im :=
        (Complex.imCLM.hasSum hhs).tsum_eq.symm
      have hre : (conv3 X Y Z n).re = ∑' ab : ℤ × ℤ, (X ab.1 * Y ab.2 * Z (n - ab.1 - ab.2)).re :=
        (Complex.reCLM.hasSum hhs).tsum_eq.symm
      constructor
      · rw [him]
        have hzero : ∀ ab : ℤ × ℤ, (X ab.1 * Y ab.2 * Z (n - ab.1 - ab.2)).im = 0 := fun ab => by
          simp [(hX ab.1).1, (hY ab.2).1, (hZ (n - ab.1 - ab.2)).1]
        simp [hzero]
      · rw [hre]
        congr 1; ext ab
        simp [(hX ab.1).1, (hY ab.2).1, (hZ (n - ab.1 - ab.2)).1]
    have h1 := hnn_c (X := pK) (Y := qA) (Z := rA)
      (fun a => ⟨Complex.ofReal_im _, mul_nonneg (pow_nonneg (wb_pos a).le k) (norm_nonneg _)⟩)
      (fun a => ⟨Complex.ofReal_im _, norm_nonneg _⟩)
      (fun a => ⟨Complex.ofReal_im _, norm_nonneg _⟩)
      (hlift hpL) (habs_b hq) (habs_b hr)
    have h2 := hnn_c (X := pA) (Y := qK) (Z := rA)
      (fun a => ⟨Complex.ofReal_im _, norm_nonneg _⟩)
      (fun a => ⟨Complex.ofReal_im _, mul_nonneg (pow_nonneg (wb_pos a).le k) (norm_nonneg _)⟩)
      (fun a => ⟨Complex.ofReal_im _, norm_nonneg _⟩)
      (habs_b hp) (hlift hqL) (habs_b hr)
    have h3 := hnn_c (X := pA) (Y := qA) (Z := rK)
      (fun a => ⟨Complex.ofReal_im _, norm_nonneg _⟩)
      (fun a => ⟨Complex.ofReal_im _, norm_nonneg _⟩)
      (fun a => ⟨Complex.ofReal_im _, mul_nonneg (pow_nonneg (wb_pos a).le k) (norm_nonneg _)⟩)
      (habs_b hp) (habs_b hq) (hlift hrL)
    have hsum1 : Summable (fun ab : ℤ × ℤ => wb ab.1 ^ k * ‖p ab.1‖ * ‖q ab.2‖ * ‖r (n - ab.1 - ab.2)‖) := by
      refine (conv3_summable_norm (hlift hpL) (habs_b hq) (habs_b hr) n).congr fun ab => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg (wb_pos _).le k) (norm_nonneg _)),
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    have hsum2 : Summable (fun ab : ℤ × ℤ => ‖p ab.1‖ * (wb ab.2 ^ k * ‖q ab.2‖) * ‖r (n - ab.1 - ab.2)‖) := by
      refine (conv3_summable_norm (habs_b hp) (hlift hqL) (habs_b hr) n).congr fun ab => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg (wb_pos _).le k) (norm_nonneg _)),
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    have hsum3 : Summable (fun ab : ℤ × ℤ => ‖p ab.1‖ * ‖q ab.2‖ * (wb (n - ab.1 - ab.2) ^ k * ‖r (n - ab.1 - ab.2)‖)) := by
      refine (conv3_summable_norm (habs_b hp) (habs_b hq) (hlift hrL) n).congr fun ab => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg (wb_pos _).le k) (norm_nonneg _)),
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    have hle_tsum : wb n ^ k * ‖conv3 p q r n‖ ≤
        (3 : ℝ) ^ k * ((conv3 pK qA rA n).re + (conv3 pA qK rA n).re + (conv3 pA qA rK n).re) := by
      calc wb n ^ k * ‖conv3 p q r n‖
          ≤ wb n ^ k * ∑' ab : ℤ × ℤ, ‖p ab.1 * q ab.2 * r (n - ab.1 - ab.2)‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (conv3_summable_norm hp hq hr n))
              (pow_nonneg (wb_pos n).le k)
        _ = ∑' ab : ℤ × ℤ, wb n ^ k * ‖p ab.1 * q ab.2 * r (n - ab.1 - ab.2)‖ :=
            tsum_mul_left.symm
        _ ≤ ∑' ab : ℤ × ℤ, (3 : ℝ) ^ k *
              (wb ab.1 ^ k * ‖p ab.1‖ * ‖q ab.2‖ * ‖r (n - ab.1 - ab.2)‖ +
               ‖p ab.1‖ * (wb ab.2 ^ k * ‖q ab.2‖) * ‖r (n - ab.1 - ab.2)‖ +
               ‖p ab.1‖ * ‖q ab.2‖ * (wb (n - ab.1 - ab.2) ^ k * ‖r (n - ab.1 - ab.2)‖)) := by
            refine Summable.tsum_le_tsum (fun ab => ?_)
              ((conv3_summable_norm hp hq hr n).mul_left _)
              (((hsum1.add hsum2).add hsum3).mul_left _)
            have hbr := waveBracket_add3_le ab.1 ab.2 (n - ab.1 - ab.2)
            have hadd_eq : ab.1 + ab.2 + (n - ab.1 - ab.2) = n := by ring
            rw [hadd_eq] at hbr
            have hpow : wb n ^ k ≤
                (3 : ℝ) ^ k * (wb ab.1 ^ k +
                  wb ab.2 ^ k +
                  wb (n - ab.1 - ab.2) ^ k) := by
              have h1' := pow_le_pow_left₀ (wb_pos n).le hbr k
              rw [mul_pow] at h1'
              refine h1'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              have hmax : max (wb ab.1)
                  (max (wb ab.2)
                    (wb (n - ab.1 - ab.2))) ^ k ≤
                  wb ab.1 ^ k +
                  wb ab.2 ^ k +
                  wb (n - ab.1 - ab.2) ^ k := by
                rcases le_total (wb ab.2)
                    (wb (n - ab.1 - ab.2)) with h23 | h32
                · rw [max_eq_right h23]
                  rcases le_total (wb ab.1)
                      (wb (n - ab.1 - ab.2)) with h13 | h31
                  · rw [max_eq_right h13]
                    linarith [pow_nonneg (wb_pos ab.1).le k, pow_nonneg (wb_pos ab.2).le k]
                  · rw [max_eq_left h31]
                    linarith [pow_nonneg (wb_pos ab.2).le k,
                      pow_nonneg (wb_pos (n - ab.1 - ab.2)).le k]
                · rw [max_eq_left h32]
                  rcases le_total (wb ab.1)
                      (wb ab.2) with h12 | h21
                  · rw [max_eq_right h12]
                    linarith [pow_nonneg (wb_pos ab.1).le k,
                      pow_nonneg (wb_pos (n - ab.1 - ab.2)).le k]
                  · rw [max_eq_left h21]
                    linarith [pow_nonneg (wb_pos ab.2).le k,
                      pow_nonneg (wb_pos (n - ab.1 - ab.2)).le k]
              exact hmax
            rw [norm_mul, norm_mul]
            exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (by ring)
        _ = (3 : ℝ) ^ k * ((conv3 pK qA rA n).re + (conv3 pA qK rA n).re + (conv3 pA qA rK n).re) := by
            rw [tsum_mul_left, (hsum1.add hsum2).tsum_add hsum3, hsum1.tsum_add hsum2, h1.2, h2.2, h3.2]
            rfl
    refine hle_tsum.trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (conv3 pK qA rA n).re + (conv3 pA qK rA n).re + (conv3 pA qA rK n).re
        = (conv3 pK qA rA n + conv3 pA qK rA n + conv3 pA qA rK n).re := by simp
      _ ≤ ‖conv3 pK qA rA n + conv3 pA qK rA n + conv3 pA qA rK n‖ := Complex.re_le_norm _
  have hsq := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (wb_pos n).le k) (norm_nonneg _)) hdom 2
  rw [mul_pow, ← Real.rpow_natCast (wb n ^ k) 2,
    ← Real.rpow_natCast (wb n) k, ← Real.rpow_mul (wb_pos n).le] at hsq
  have hk2 : (k : ℝ) * ((2 : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hk2] at hsq
  exact hsq
private lemma hs_sf {g : ℝ → ℝ} (hg : Continuous g) (hper : Function.Periodic g 1)
    (hsum : Summable (fun n : ℤ => sf g n)) (x : ℝ) :
    HasSum (fun n : ℤ => sf g n * eM n x) (g x : ℂ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hperC : Function.Periodic (fun y : ℝ => (g y : ℂ)) 1 := fun y => by simp [hper y]
  let gC : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hperC.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (Complex.continuous_ofReal.comp hg)⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff gC n = sf g n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral gC n 0, zero_add, div_one, one_smul, sf_eM]
    refine intervalIntegral.integral_congr fun y _ => ?_
    change fourier (-n) (y : AddCircle (1 : ℝ)) • (g y : ℂ) = (g y : ℂ) * eM (-n) y
    rw [fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 1
    simp only [eM]
    congr 1; push_cast; ring
  have hsum_g : Summable (fourierCoeff gC) := by
    simpa only [funext hcoeff] using hsum
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_g (x : AddCircle (1 : ℝ))
  have hval : gC (x : AddCircle (1 : ℝ)) = (g x : ℂ) := rfl
  rw [hval] at hpt
  refine hpt.congr_fun fun n => ?_
  rw [hcoeff n, smul_eq_mul, fourier_coe_apply]
  congr 1
  simp only [eM]
  congr 1; push_cast; ring
private lemma sf_mul3 {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfp : Function.Periodic f 1) (hgp : Function.Periodic g 1) (hhp : Function.Periodic h 1)
    (hfs : Summable (fun n : ℤ => ‖sf f n‖))
    (hgs : Summable (fun n : ℤ => ‖sf g n‖))
    (hhs : Summable (fun n : ℤ => ‖sf h n‖)) (n : ℤ) :
    sf (fun x => f x * g x * h x) n =
      conv3 (sf f) (sf g)
        (sf h) n := by
  let cf := sf f
  let cg := sf g
  let ch := sf h
  have hf_eq : ∀ x, (f x : ℂ) = ∑' a : ℤ, cf a * eM a x := fun x =>
    (hs_sf hf hfp hfs.of_norm x).tsum_eq.symm
  have hg_eq : ∀ x, (g x : ℂ) = ∑' b : ℤ, cg b * eM b x := fun x =>
    (hs_sf hg hgp hgs.of_norm x).tsum_eq.symm
  have hh_eq : ∀ x, (h x : ℂ) = ∑' c : ℤ, ch c * eM c x := fun x =>
    (hs_sf hh hhp hhs.of_norm x).tsum_eq.symm
  have hfs' : Summable (fun a : ℤ => ‖cf a‖) := hfs
  have hgs' : Summable (fun b : ℤ => ‖cg b‖) := hgs
  have hhs' : Summable (fun c : ℤ => ‖ch c‖) := hhs
  have h12 : Summable (fun ab : ℤ × ℤ => ‖cf ab.1‖ * ‖cg ab.2‖) :=
    hfs'.mul_of_nonneg hgs' (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod_sum : Summable (fun abc : (ℤ × ℤ) × ℤ => ‖cf abc.1.1‖ * ‖cg abc.1.2‖ * ‖ch abc.2‖) :=
    h12.mul_of_nonneg hhs' (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun _ => norm_nonneg _)
  have hpt : ∀ x : ℝ, ((f x * g x * h x : ℝ) : ℂ) * eM (-n) x =
      ∑' abc : (ℤ × ℤ) × ℤ, cf abc.1.1 * cg abc.1.2 * ch abc.2 * eM (abc.1.1 + abc.1.2 + abc.2 - n) x := by
    intro x
    have hsf_n : Summable (fun a : ℤ => ‖cf a * eM a x‖) :=
      hfs'.congr fun a => by rw [norm_mul, eM_norm, mul_one]
    have hsg_n : Summable (fun b : ℤ => ‖cg b * eM b x‖) :=
      hgs'.congr fun b => by rw [norm_mul, eM_norm, mul_one]
    have hsh_n : Summable (fun c : ℤ => ‖ch c * eM c x‖) :=
      hhs'.congr fun c => by rw [norm_mul, eM_norm, mul_one]
    have hfg_n : Summable (fun ab : ℤ × ℤ => ‖(cf ab.1 * eM ab.1 x) * (cg ab.2 * eM ab.2 x)‖) :=
      h12.congr fun ab => by rw [norm_mul, norm_mul, norm_mul, eM_norm, eM_norm, mul_one, mul_one]
    have hfg : (f x : ℂ) * (g x : ℂ) = ∑' ab : ℤ × ℤ, (cf ab.1 * eM ab.1 x) * (cg ab.2 * eM ab.2 x) := by
      rw [hf_eq x, hg_eq x]
      exact tsum_mul_tsum_of_summable_norm hsf_n hsg_n
    have hfgh : ((f x * g x * h x : ℝ) : ℂ) =
        ∑' abc : (ℤ × ℤ) × ℤ,
          ((cf abc.1.1 * eM abc.1.1 x) * (cg abc.1.2 * eM abc.1.2 x)) * (ch abc.2 * eM abc.2 x) := by
      push_cast; rw [hfg, hh_eq x]
      exact tsum_mul_tsum_of_summable_norm hfg_n hsh_n
    rw [hfgh, ← tsum_mul_right]
    congr 1; ext abc
    have he : eM abc.1.1 x * eM abc.1.2 x * eM abc.2 x * eM (-n) x =
        eM (abc.1.1 + abc.1.2 + abc.2 - n) x := by
      rw [sub_eq_add_neg, eM_add, eM_add, eM_add]
    calc cf abc.1.1 * eM abc.1.1 x * (cg abc.1.2 * eM abc.1.2 x) * (ch abc.2 * eM abc.2 x) *
          eM (-n) x
        = cf abc.1.1 * cg abc.1.2 * ch abc.2 *
            (eM abc.1.1 x * eM abc.1.2 x * eM abc.2 x * eM (-n) x) := by ring
      _ = cf abc.1.1 * cg abc.1.2 * ch abc.2 * eM (abc.1.1 + abc.1.2 + abc.2 - n) x := by rw [he]
  rw [sf_eM]
  simp_rw [hpt, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint : ∀ abc : (ℤ × ℤ) × ℤ,
      Integrable (fun x => cf abc.1.1 * cg abc.1.2 * ch abc.2 * eM (abc.1.1 + abc.1.2 + abc.2 - n) x)
        (volume.restrict (Ioc (0 : ℝ) 1)) := fun abc =>
    (continuous_const.mul (cont_eM _)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm_sum : Summable (fun abc : (ℤ × ℤ) × ℤ =>
      ∫ x in Ioc (0 : ℝ) 1, ‖cf abc.1.1 * cg abc.1.2 * ch abc.2 * eM (abc.1.1 + abc.1.2 + abc.2 - n) x‖) := by
    refine hprod_sum.congr fun abc => ?_
    simp only [norm_mul, eM_norm, mul_one, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero, one_mul]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum]
  have heach : ∀ abc : (ℤ × ℤ) × ℤ,
      (∫ x in Ioc (0 : ℝ) 1, cf abc.1.1 * cg abc.1.2 * ch abc.2 * eM (abc.1.1 + abc.1.2 + abc.2 - n) x) =
        if abc.2 = n - abc.1.1 - abc.1.2 then cf abc.1.1 * cg abc.1.2 * ch (n - abc.1.1 - abc.1.2) else 0 := by
    intro abc
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, int_eM]
    by_cases hc : abc.2 = n - abc.1.1 - abc.1.2
    · rw [hc]; have h0 : abc.1.1 + abc.1.2 + (n - abc.1.1 - abc.1.2) - n = 0 := by ring
      simp [h0]
    · have hne : abc.1.1 + abc.1.2 + abc.2 - n ≠ 0 := by omega
      simp [hc, hne]
  simp_rw [heach]
  have hsum_ite : Summable (fun abc : (ℤ × ℤ) × ℤ =>
      if abc.2 = n - abc.1.1 - abc.1.2 then cf abc.1.1 * cg abc.1.2 * ch (n - abc.1.1 - abc.1.2) else 0) := by
    refine Summable.of_norm_bounded hprod_sum fun abc => ?_
    split_ifs with hc
    · rw [hc, norm_mul, norm_mul]
    · simp; positivity
  rw [hsum_ite.tsum_prod]
  unfold conv3
  refine tsum_congr fun ab => ?_
  dsimp only
  rw [tsum_ite_eq]
private lemma tri_L2 {M₁ M₂ M₃ : ℝ} {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfp : Function.Periodic f 1) (hgp : Function.Periodic g 1) (hhp : Function.Periodic h 1)
    (hfs : Summable (fun n : ℤ => ‖sf f n‖))
    (hgs : Summable (fun n : ℤ => ‖sf g n‖))
    (hhs : Summable (fun n : ℤ => ‖sf h n‖))
    (hfb : SB (1 / 3) M₁ (sf f))
    (hgb : SB (1 / 3) M₂ (sf g))
    (hhb : SB (1 / 3) M₃ (sf h)) :
    (∫ x in (0 : ℝ)..1, |f x * g x * h x| ^ 2) ≤ (C_tri * M₁ * M₂ * M₃) ^ 2 := by
  have hp := pars_tsum (show Continuous (fun x => f x * g x * h x) from (hf.mul hg).mul hh)
  rw [← hp.tsum_eq]
  have hconv := c3_sb hfb hgb hhb
  have heq : (fun n : ℤ => ‖sf (fun x => f x * g x * h x) n‖ ^ 2) =
      fun n => wb n ^ (2 * (0 : ℝ)) *
        ‖conv3 (sf f) (sf g)
          (sf h) n‖ ^ 2 := by
    ext n
    simp only [mul_zero, Real.rpow_zero, one_mul]
    rw [sf_mul3 hf hg hh hfp hgp hhp hfs hgs hhs n]
  rw [heq]
  exact hconv.ts_sq
private lemma bi_L2 {M₁ M₂ : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfp : Function.Periodic f 1) (hgp : Function.Periodic g 1)
    (hfs : Summable (fun n : ℤ => ‖sf f n‖))
    (hgs : Summable (fun n : ℤ => ‖sf g n‖))
    (hfb : SB (1 / 3) M₁ (sf f))
    (hgb : SB (1 / 3) M₂ (sf g)) :
    (∫ x in (0 : ℝ)..1, |f x * g x| ^ 2) ≤ (C_tri * M₁ * M₂) ^ 2 := by
  have hsf1 : ∀ n : ℤ, sf (fun _ => (1 : ℝ)) n = if n = 0 then 1 else 0 := by
    intro n
    rw [sf_eM]
    simp only [Complex.ofReal_one, one_mul, int_eM, neg_eq_zero]
  have h1s : Summable (fun n : ℤ => ‖sf (fun _ => (1 : ℝ)) n‖) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [hsf1 n, hn]
  have h1b : SB (1 / 3) 1 (sf (fun _ => (1 : ℝ))) := by
    refine ⟨zero_le_one, fun F => ?_⟩
    have hpt : ∀ n, wb n ^ (2 * (1 / 3 : ℝ)) *
        ‖sf (fun _ => (1 : ℝ)) n‖ ^ 2 = if n = 0 then 1 else 0 := by
      intro n
      rw [hsf1 n]
      split_ifs with h
      · subst h; simp [wb_0]
      · simp
    simp_rw [hpt, Finset.sum_ite_eq']
    split_ifs <;> norm_num
  have htri := tri_L2 hf hg continuous_const hfp hgp (fun _ => rfl) hfs hgs h1s hfb hgb h1b
  simpa only [mul_one] using htri
private lemma gr_d {a b t₀ C : ℝ} (ht0 : t₀ ∈ Icc a b) (hC : 0 ≤ C)
    {E E' : ℝ → ℝ} (hEc : ContinuousOn E (Icc a b))
    (hEd : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hEnn : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hEb : ∀ t ∈ Ioo a b, |E' t| ≤ C * (1 + E t)) :
    ∀ t ∈ Icc a b, 1 + E t ≤ (1 + E t₀) * Real.exp (C * |t - t₀|) := by
  intro t ht
  rcases le_total t₀ t with hge | hle
  · -- Forward direction `t₀ ≤ t`: `g s = (1 + E s) * exp (-C * (s - t₀))` is antitone on `[t₀, t]`
    let g : ℝ → ℝ := fun s => (1 + E s) * Real.exp (-C * (s - t₀))
    have hsub : Icc t₀ t ⊆ Icc a b := fun s hs => ⟨ht0.1.trans hs.1, hs.2.trans ht.2⟩
    have hgc : ContinuousOn g (Icc t₀ t) :=
      (continuousOn_const.add (hEc.mono hsub)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hgd : ∀ s ∈ Ioo t₀ t, HasDerivAt g
        ((E' s - C * (1 + E s)) * Real.exp (-C * (s - t₀))) s := by
      intro s hs
      have hs_ab : s ∈ Ioo a b := ⟨lt_of_le_of_lt ht0.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      have h1 : HasDerivAt (fun u => 1 + E u) (E' s) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hEd s hs_ab)
      have h2 : HasDerivAt (fun u => Real.exp (-C * (u - t₀))) (Real.exp (-C * (s - t₀)) * (-C)) s := by
        have hlin : HasDerivAt (fun u => -C * (u - t₀)) (-C) s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (-C)
        exact hlin.exp
      have h3 := h1.mul h2
      have hval : E' s * Real.exp (-C * (s - t₀)) + (1 + E s) * (Real.exp (-C * (s - t₀)) * -C) =
          (E' s - C * (1 + E s)) * Real.exp (-C * (s - t₀)) := by ring
      rwa [hval] at h3
    have hanti : AntitoneOn g (Icc t₀ t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hgc
        (fun s hs => (hgd s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Ioo t₀ t := by simpa [interior_Icc] using hs
          have hs_ab : s ∈ Ioo a b := ⟨lt_of_le_of_lt ht0.1 hs'.1, lt_of_lt_of_le hs'.2 ht.2⟩
          rw [(hgd s hs').deriv]
          have hle0 : E' s - C * (1 + E s) ≤ 0 := by linarith [(abs_le.mp (hEb s hs_ab)).2]
          exact mul_nonpos_of_nonpos_of_nonneg hle0 (Real.exp_pos _).le)
    have hle_g := hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    simp only [g, sub_self, mul_zero, Real.exp_zero, mul_one] at hle_g
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hmul := mul_le_mul_of_nonneg_right hle_g (Real.exp_pos (C * (t - t₀))).le
    have hexp_inv : Real.exp (-C * (t - t₀)) * Real.exp (C * (t - t₀)) = 1 := by
      rw [← Real.exp_add]; simp
    calc 1 + E t = (1 + E t) * (Real.exp (-C * (t - t₀)) * Real.exp (C * (t - t₀))) := by rw [hexp_inv, mul_one]
      _ = (1 + E t) * Real.exp (-C * (t - t₀)) * Real.exp (C * (t - t₀)) := by ring
      _ ≤ (1 + E t₀) * Real.exp (C * (t - t₀)) := hmul
  · -- Backward direction `t ≤ t₀`: `g s = (1 + E s) * exp (C * (s - t₀))` is monotone on `[t, t₀]`
    let g : ℝ → ℝ := fun s => (1 + E s) * Real.exp (C * (s - t₀))
    have hsub : Icc t t₀ ⊆ Icc a b := fun s hs => ⟨ht.1.trans hs.1, hs.2.trans ht0.2⟩
    have hgc : ContinuousOn g (Icc t t₀) :=
      (continuousOn_const.add (hEc.mono hsub)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hgd : ∀ s ∈ Ioo t t₀, HasDerivAt g
        ((E' s + C * (1 + E s)) * Real.exp (C * (s - t₀))) s := by
      intro s hs
      have hs_ab : s ∈ Ioo a b := ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 ht0.2⟩
      have h1 : HasDerivAt (fun u => 1 + E u) (E' s) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hEd s hs_ab)
      have h2 : HasDerivAt (fun u => Real.exp (C * (u - t₀))) (Real.exp (C * (s - t₀)) * C) s := by
        have hlin : HasDerivAt (fun u => C * (u - t₀)) C s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul C
        exact hlin.exp
      have h3 := h1.mul h2
      have hval : E' s * Real.exp (C * (s - t₀)) + (1 + E s) * (Real.exp (C * (s - t₀)) * C) =
          (E' s + C * (1 + E s)) * Real.exp (C * (s - t₀)) := by ring
      rwa [hval] at h3
    have hmono : MonotoneOn g (Icc t t₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t t₀) hgc
        (fun s hs => (hgd s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Ioo t t₀ := by simpa [interior_Icc] using hs
          have hs_ab : s ∈ Ioo a b := ⟨lt_of_le_of_lt ht.1 hs'.1, lt_of_lt_of_le hs'.2 ht0.2⟩
          rw [(hgd s hs').deriv]
          have hge0 : 0 ≤ E' s + C * (1 + E s) := by linarith [(abs_le.mp (hEb s hs_ab)).1]
          exact mul_nonneg hge0 (Real.exp_pos _).le)
    have hle_g := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    simp only [g, sub_self, mul_zero, Real.exp_zero, mul_one] at hle_g
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have hmul := mul_le_mul_of_nonneg_right hle_g (Real.exp_pos (C * -(t - t₀))).le
    have hexp_inv : Real.exp (C * (t - t₀)) * Real.exp (C * -(t - t₀)) = 1 := by
      rw [← Real.exp_add, show C * (t - t₀) + C * -(t - t₀) = 0 by ring, Real.exp_zero]
    calc 1 + E t = (1 + E t) * (Real.exp (C * (t - t₀)) * Real.exp (C * -(t - t₀))) := by rw [hexp_inv, mul_one]
      _ = (1 + E t) * Real.exp (C * (t - t₀)) * Real.exp (C * -(t - t₀)) := by ring
      _ ≤ (1 + E t₀) * Real.exp (C * -(t - t₀)) := hmul
private lemma gr_i {a b t₀ A K : ℝ} (ht0 : t₀ ∈ Icc a b) (hA : 0 ≤ A) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Icc a b)) (hφnn : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hφb : ∀ t ∈ Icc a b, φ t ≤ A + K * |∫ τ in t₀..t, φ τ|) :
    ∀ t ∈ Icc a b, φ t ≤ A * Real.exp (K * |t - t₀|) := by
  intro t ht
  rcases le_total t₀ t with hge | hle
  · -- Forward `t₀ ≤ t`: let `Ψ s = A + K * ∫ τ in t₀..s, φ τ`
    let Ψ : ℝ → ℝ := fun s => A + K * ∫ τ in t₀..s, φ τ
    have hsub : Icc t₀ t ⊆ Icc a b := fun s hs => ⟨ht0.1.trans hs.1, hs.2.trans ht.2⟩
    have hφ_int : ∀ s ∈ Icc t₀ t, IntervalIntegrable φ volume t₀ s := fun s hs =>
      (hφc.mono (by rw [uIcc_of_le hs.1]; exact fun τ hτ => hsub ⟨hτ.1, hτ.2.trans hs.2⟩)).intervalIntegrable
    have hΨ_nn : ∀ s ∈ Icc t₀ t, φ s ≤ Ψ s := fun s hs => by
      have h1 := hφb s (hsub hs)
      have hint_nn : 0 ≤ ∫ τ in t₀..s, φ τ :=
        intervalIntegral.integral_nonneg hs.1 fun τ hτ => hφnn τ (hsub ⟨hτ.1, hτ.2.trans hs.2⟩)
      rwa [abs_of_nonneg hint_nn] at h1
    have hΨc : ContinuousOn Ψ (Icc t₀ t) := by
      have h1 : ContinuousOn (fun s => ∫ τ in t₀..s, φ τ) (Icc t₀ t) := by
        refine intervalIntegral.continuousOn_primitive_interval (a := t₀) (b := t) ?_ |>.mono
          (by rw [uIcc_of_le hge])
        rw [uIcc_of_le hge]; exact (hφc.mono hsub).integrableOn_Icc
      exact continuousOn_const.add (continuousOn_const.mul h1)
    have hΨd : ∀ s ∈ Ioo t₀ t, HasDerivAt Ψ (K * φ s) s := by
      intro s hs
      have hs_ab : s ∈ Ioo a b := ⟨lt_of_le_of_lt ht0.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      have hmeas : StronglyMeasurableAtFilter φ (𝓝 s) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hφc.mono Ioo_subset_Icc_self) s hs_ab
      have hcont_at : ContinuousAt φ s := hφc.continuousAt (Icc_mem_nhds hs_ab.1 hs_ab.2)
      have h1 := intervalIntegral.integral_hasDerivAt_right (hφ_int s (Ioo_subset_Icc_self hs)) hmeas hcont_at
      have h2 := (hasDerivAt_const s A).fun_add (h1.const_mul K)
      simpa only [zero_add] using h2
    let g : ℝ → ℝ := fun s => Ψ s * Real.exp (-K * (s - t₀))
    have hgc : ContinuousOn g (Icc t₀ t) :=
      hΨc.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hgd : ∀ s ∈ Ioo t₀ t, HasDerivAt g (K * (φ s - Ψ s) * Real.exp (-K * (s - t₀))) s := by
      intro s hs
      have h2 : HasDerivAt (fun u => Real.exp (-K * (u - t₀))) (Real.exp (-K * (s - t₀)) * (-K)) s := by
        have hlin : HasDerivAt (fun u => -K * (u - t₀)) (-K) s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (-K)
        exact hlin.exp
      have h3 := (hΨd s hs).mul h2
      have hval : K * φ s * Real.exp (-K * (s - t₀)) + Ψ s * (Real.exp (-K * (s - t₀)) * -K) =
          K * (φ s - Ψ s) * Real.exp (-K * (s - t₀)) := by ring
      rwa [hval] at h3
    have hanti : AntitoneOn g (Icc t₀ t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hgc
        (fun s hs => (hgd s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Ioo t₀ t := by simpa [interior_Icc] using hs
          rw [(hgd s hs').deriv]
          have hle0 : K * (φ s - Ψ s) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr (hΨ_nn s (Ioo_subset_Icc_self hs')))
          exact mul_nonpos_of_nonpos_of_nonneg hle0 (Real.exp_pos _).le)
    have hle_g := hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    simp only [g, Ψ, intervalIntegral.integral_same, mul_zero, add_zero, sub_self, Real.exp_zero, mul_one] at hle_g
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hmul := mul_le_mul_of_nonneg_right hle_g (Real.exp_pos (K * (t - t₀))).le
    have hexp_inv : Real.exp (-K * (t - t₀)) * Real.exp (K * (t - t₀)) = 1 := by
      rw [← Real.exp_add]; simp
    have hΨt : Ψ t ≤ A * Real.exp (K * (t - t₀)) := by
      calc Ψ t = Ψ t * (Real.exp (-K * (t - t₀)) * Real.exp (K * (t - t₀))) := by rw [hexp_inv, mul_one]
        _ = (A + K * ∫ τ in t₀..t, φ τ) * Real.exp (-K * (t - t₀)) * Real.exp (K * (t - t₀)) := by dsimp [Ψ]; ring
        _ ≤ A * Real.exp (K * (t - t₀)) := hmul
    exact (hΨ_nn t ⟨hge, le_rfl⟩).trans hΨt
  · -- Backward `t ≤ t₀`: let `Ψ s = A + K * ∫ τ in s..t₀, φ τ`
    let Ψ : ℝ → ℝ := fun s => A + K * ∫ τ in s..t₀, φ τ
    have hsub : Icc t t₀ ⊆ Icc a b := fun s hs => ⟨ht.1.trans hs.1, hs.2.trans ht0.2⟩
    have hφ_int : ∀ s ∈ Icc t t₀, IntervalIntegrable φ volume s t₀ := fun s hs =>
      (hφc.mono (by rw [uIcc_of_le hs.2]; exact fun τ hτ => hsub ⟨hs.1.trans hτ.1, hτ.2⟩)).intervalIntegrable
    have hΨ_nn : ∀ s ∈ Icc t t₀, φ s ≤ Ψ s := fun s hs => by
      have h1 := hφb s (hsub hs)
      rw [intervalIntegral.integral_symm, abs_neg] at h1
      have hint_nn : 0 ≤ ∫ τ in s..t₀, φ τ :=
        intervalIntegral.integral_nonneg hs.2 fun τ hτ => hφnn τ (hsub ⟨hs.1.trans hτ.1, hτ.2⟩)
      rwa [abs_of_nonneg hint_nn] at h1
    have hΨc : ContinuousOn Ψ (Icc t t₀) := by
      have h1 : ContinuousOn (fun s => ∫ τ in t₀..s, φ τ) (Icc t t₀) := by
        refine intervalIntegral.continuousOn_primitive_interval (a := t₀) (b := t) ?_ |>.mono
          (by rw [uIcc_of_ge hle])
        rw [uIcc_of_ge hle]; exact (hφc.mono hsub).integrableOn_Icc
      have hΨeq : Ψ = fun s => A + K * (-(∫ τ in t₀..s, φ τ)) := by
        ext s; dsimp only [Ψ]; rw [intervalIntegral.integral_symm t₀ s]
      rw [hΨeq]
      exact continuousOn_const.add (continuousOn_const.mul h1.neg)
    have hΨd : ∀ s ∈ Ioo t t₀, HasDerivAt Ψ (-(K * φ s)) s := by
      intro s hs
      have hs_ab : s ∈ Ioo a b := ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 ht0.2⟩
      have hmeas : StronglyMeasurableAtFilter φ (𝓝 s) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hφc.mono Ioo_subset_Icc_self) s hs_ab
      have hcont_at : ContinuousAt φ s := hφc.continuousAt (Icc_mem_nhds hs_ab.1 hs_ab.2)
      have h1 := intervalIntegral.integral_hasDerivAt_right (hφ_int s (Ioo_subset_Icc_self hs)).symm hmeas hcont_at
      have h2 : HasDerivAt (fun u => A + K * -(∫ τ in t₀..u, φ τ)) (-(K * φ s)) s := by
        simpa [mul_neg] using (hasDerivAt_const s A).fun_add ((h1.neg).const_mul K)
      have heq : (fun u => A + K * -(∫ τ in t₀..u, φ τ)) = Ψ := by
        ext u; dsimp only [Ψ]; rw [intervalIntegral.integral_symm t₀ u]
      rwa [heq] at h2
    let g : ℝ → ℝ := fun s => Ψ s * Real.exp (K * (s - t₀))
    have hgc : ContinuousOn g (Icc t t₀) :=
      hΨc.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hgd : ∀ s ∈ Ioo t t₀, HasDerivAt g (K * (Ψ s - φ s) * Real.exp (K * (s - t₀))) s := by
      intro s hs
      have h2 : HasDerivAt (fun u => Real.exp (K * (u - t₀))) (Real.exp (K * (s - t₀)) * K) s := by
        have hlin : HasDerivAt (fun u => K * (u - t₀)) K s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul K
        exact hlin.exp
      have h3 := (hΨd s hs).mul h2
      have hval : -(K * φ s) * Real.exp (K * (s - t₀)) + Ψ s * (Real.exp (K * (s - t₀)) * K) =
          K * (Ψ s - φ s) * Real.exp (K * (s - t₀)) := by ring
      rwa [hval] at h3
    have hmono : MonotoneOn g (Icc t t₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t t₀) hgc
        (fun s hs => (hgd s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Ioo t t₀ := by simpa [interior_Icc] using hs
          rw [(hgd s hs').deriv]
          have hge0 : 0 ≤ K * (Ψ s - φ s) :=
            mul_nonneg hK (sub_nonneg.mpr (hΨ_nn s (Ioo_subset_Icc_self hs')))
          exact mul_nonneg hge0 (Real.exp_pos _).le)
    have hle_g := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    simp only [g, Ψ, intervalIntegral.integral_same, mul_zero, add_zero, sub_self, Real.exp_zero, mul_one] at hle_g
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have hmul := mul_le_mul_of_nonneg_right hle_g (Real.exp_pos (K * -(t - t₀))).le
    have hexp_inv : Real.exp (K * (t - t₀)) * Real.exp (K * -(t - t₀)) = 1 := by
      rw [← Real.exp_add, show K * (t - t₀) + K * -(t - t₀) = 0 by ring, Real.exp_zero]
    have hΨt : Ψ t ≤ A * Real.exp (K * -(t - t₀)) := by
      calc Ψ t = Ψ t * (Real.exp (K * (t - t₀)) * Real.exp (K * -(t - t₀))) := by rw [hexp_inv, mul_one]
        _ = (A + K * ∫ τ in t..t₀, φ τ) * Real.exp (K * (t - t₀)) * Real.exp (K * -(t - t₀)) := by dsimp [Ψ]; ring
        _ ≤ A * Real.exp (K * -(t - t₀)) := hmul
    exact (hΨ_nn t ⟨le_rfl, hle⟩).trans hΨt
private def SC (σ a b : ℝ) (p : ℝ → ℤ → ℂ) : Prop :=
  ∀ t ∈ Icc a b, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ t' ∈ Icc a b, |t' - t| < η → SB σ ε (fun n => p t' n - p t n)
private lemma SC.add {σ a b : ℝ} {p q : ℝ → ℤ → ℂ}
    (hp : SC σ a b p) (hq : SC σ a b q) :
    SC σ a b (fun t n => p t n + q t n) := by
  intro t ht ε hε
  obtain ⟨η₁, hη1, h1⟩ := hp t ht (ε / 2) (by positivity)
  obtain ⟨η₂, hη2, h2⟩ := hq t ht (ε / 2) (by positivity)
  refine ⟨min η₁ η₂, lt_min hη1 hη2, fun t' ht' hdt => ?_⟩
  have hb := (h1 t' ht' (lt_of_lt_of_le hdt (min_le_left _ _))).add
    (h2 t' ht' (lt_of_lt_of_le hdt (min_le_right _ _)))
  have heq : (fun n => (p t' n + q t' n) - (p t n + q t n)) =
      fun n => (p t' n - p t n) + (q t' n - q t n) := by ext n; ring
  rw [heq]
  rwa [show ε / 2 + ε / 2 = ε by ring] at hb
private lemma SC.sub {σ a b : ℝ} {p q : ℝ → ℤ → ℂ}
    (hp : SC σ a b p) (hq : SC σ a b q) :
    SC σ a b (fun t n => p t n - q t n) := by
  intro t ht ε hε
  obtain ⟨η₁, hη1, h1⟩ := hp t ht (ε / 2) (by positivity)
  obtain ⟨η₂, hη2, h2⟩ := hq t ht (ε / 2) (by positivity)
  refine ⟨min η₁ η₂, lt_min hη1 hη2, fun t' ht' hdt => ?_⟩
  have hb := (h1 t' ht' (lt_of_lt_of_le hdt (min_le_left _ _))).sub
    (h2 t' ht' (lt_of_lt_of_le hdt (min_le_right _ _)))
  have heq : (fun n => (p t' n - q t' n) - (p t n - q t n)) =
      fun n => (p t' n - p t n) - (q t' n - q t n) := by ext n; ring
  rw [heq]
  rwa [show ε / 2 + ε / 2 = ε by ring] at hb
private lemma SC.co_md {σ a b : ℝ} {p : ℝ → ℤ → ℂ}
    (hp : SC σ a b p) (n : ℤ) : ContinuousOn (fun t => p t n) (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hwpos : 0 < wb n ^ σ := Real.rpow_pos_of_pos (wb_pos n) σ
  obtain ⟨η, hη, h⟩ := hp t ht ((ε / 2) * wb n ^ σ) (by positivity)
  refine ⟨η, hη, fun t' ht' hdt => ?_⟩
  rw [Real.dist_eq] at hdt
  have hn := (h t' ht' hdt).norm_le n
  rw [dist_eq_norm]
  calc ‖p t' n - p t n‖ ≤ ((ε / 2) * wb n ^ σ) /
          wb n ^ σ := hn
    _ = ε / 2 := mul_div_cancel_right₀ _ hwpos.ne'
    _ < ε := by linarith
private lemma SC.co_sqn {σ a b M : ℝ} {p : ℝ → ℤ → ℂ}
    (hp : SC σ a b p) (hb : ∀ t ∈ Icc a b, SB σ M (p t)) :
    ContinuousOn (fun t => ∑' n : ℤ, wb n ^ (2 * σ) * ‖p t n‖ ^ 2)
      (Icc a b) := by
  let N : ℝ → ℝ := fun t => Real.sqrt (∑' n : ℤ, wb n ^ (2 * σ) * ‖p t n‖ ^ 2)
  have hN_cont : ContinuousOn N (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨η, hη, h⟩ := hp t ht (ε / 2) (by positivity)
    refine ⟨η, hη, fun t' ht' hdt => ?_⟩
    rw [Real.dist_eq] at hdt ⊢
    have hdiff := h t' ht' hdt
    have hle1 : N t' ≤ N t + ε / 2 := by
      have hpt : SB σ (N t) (p t) := ⟨Real.sqrt_nonneg _, fun F => by
        rw [Real.sq_sqrt (tsum_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _))]
        exact (hb t ht).sum_sq.sum_le_tsum F fun _ _ =>
          mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _)⟩
      have hsum := hpt.add hdiff
      have heq : (fun n => p t n + (p t' n - p t n)) = p t' := by ext n; ring
      rw [heq] at hsum
      exact (Real.sqrt_le_sqrt hsum.ts_sq).trans_eq (Real.sqrt_sq (by positivity))
    have hle2 : N t ≤ N t' + ε / 2 := by
      have hpt' : SB σ (N t') (p t') := ⟨Real.sqrt_nonneg _, fun F => by
        rw [Real.sq_sqrt (tsum_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _))]
        exact (hb t' ht').sum_sq.sum_le_tsum F fun _ _ =>
          mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _)⟩
      have hsum := hpt'.add hdiff.neg
      have heq : (fun n => p t' n + -(p t' n - p t n)) = p t := by ext n; ring
      rw [heq] at hsum
      exact (Real.sqrt_le_sqrt hsum.ts_sq).trans_eq (Real.sqrt_sq (by positivity))
    rw [abs_lt]; constructor <;> linarith
  exact (hN_cont.pow 2).congr fun t _ => by
    dsimp only [N]
    exact (Real.sq_sqrt (tsum_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _))).symm
private lemma SC.c3_cont {β a b M : ℝ} (hβ : 1 / 3 ≤ β) {p : ℝ → ℤ → ℂ}
    (hp : SC β a b p) (hb : ∀ t ∈ Icc a b, SB β M (p t)) (n : ℤ) :
    ContinuousOn (fun t => conv3 (p t) (p t) (p t) n) (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hM0 : 0 ≤ M := (hb t ht).1
  set K : ℝ := 3 * C_tri * M ^ 2 + 1
  have hKpos : 0 < K := by have := C_tri_pos; positivity
  obtain ⟨η, hη, h⟩ := hp t ht (ε / (2 * K)) (by positivity)
  refine ⟨η, hη, fun t' ht' hdt => ?_⟩
  rw [Real.dist_eq] at hdt
  rw [dist_eq_norm]
  have hd := c3_sub hβ (hb t' ht') (hb t ht) (h t' ht' hdt)
  have hn := hd.norm_le n
  simp only [Real.rpow_zero, div_one] at hn
  calc ‖conv3 (p t') (p t') (p t') n - conv3 (p t) (p t) (p t) n‖
      ≤ 3 * C_tri * M ^ 2 * (ε / (2 * K)) := hn
    _ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
    _ = ε / 2 := by field_simp [hKpos.ne']
    _ < ε := by linarith
private def lHat (β t₀ : ℝ) (a b : ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  ((Real.cos ((t - t₀) * freq β n) : ℝ) : ℂ) * a n + ((sM β (t - t₀) n : ℝ) : ℂ) * b n
private def lHat' (β t₀ : ℝ) (a b : ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  -((freq β n : ℝ) : ℂ) * ((Real.sin ((t - t₀) * freq β n) : ℝ) : ℂ) * a n +
    ((Real.cos ((t - t₀) * freq β n) : ℝ) : ℂ) * b n
private def dHat (β t₀ : ℝ) (H : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  -(∫ τ in t₀..t, ((sM β (t - τ) n : ℝ) : ℂ) * H τ n)
private def dHat' (β t₀ : ℝ) (H : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  -(∫ τ in t₀..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * H τ n)
private lemma linWaveHat_conj (β t₀ : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ n, a (-n) = starRingEnd ℂ (a n)) (hb : ∀ n, b (-n) = starRingEnd ℂ (b n))
    (t : ℝ) (n : ℤ) :
    lHat β t₀ a b t (-n) = starRingEnd ℂ (lHat β t₀ a b t n) := by
  unfold lHat
  rw [f_neg, sinMult_neg, ha, hb]
  simp only [map_add, map_mul, Complex.conj_ofReal]
private lemma lHat'_conj (β t₀ : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ n, a (-n) = starRingEnd ℂ (a n)) (hb : ∀ n, b (-n) = starRingEnd ℂ (b n))
    (t : ℝ) (n : ℤ) :
    lHat' β t₀ a b t (-n) = starRingEnd ℂ (lHat' β t₀ a b t n) := by
  unfold lHat'
  rw [f_neg, ha, hb]
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal]
private lemma lH_sb {β t₀ δ σ Ma Mb : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ1 : δ ≤ 1) {a b : ℤ → ℂ}
    (ha : SB σ Ma a) (hb : SB (σ - β) Mb b)
    {t : ℝ} (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) :
    SB σ (Ma + 2 * Mb) (lHat β t₀ a b t) := by
  have hdt : |t - t₀| ≤ 1 := (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans hδ1
  have h1 : SB σ Ma (fun n => ((Real.cos ((t - t₀) * freq β n) : ℝ) : ℂ) * a n) := by
    refine ⟨ha.1, fun F => (Finset.sum_le_sum fun n _ => ?_).trans (ha.2 F)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (wb_pos n).le _)
    have hcos : |Real.cos ((t - t₀) * freq β n)| ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2
    calc |Real.cos ((t - t₀) * freq β n)| ^ 2 * ‖a n‖ ^ 2 ≤ 1 * ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcos (sq_nonneg _)
      _ = ‖a n‖ ^ 2 := one_mul _
  have h2 : SB σ (2 * Mb) (fun n => ((sM β (t - t₀) n : ℝ) : ℂ) * b n) := by
    refine ⟨by linarith [hb.1], fun F => ?_⟩
    have hpt : ∀ n ∈ F, wb n ^ (2 * σ) *
        ‖((sM β (t - t₀) n : ℝ) : ℂ) * b n‖ ^ 2 ≤
        4 * (wb n ^ (2 * (σ - β)) * ‖b n‖ ^ 2) := by
      intro n _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hbr : wb n ^ (2 * σ) =
          wb n ^ (2 * (σ - β)) * (wb n ^ β) ^ 2 := by
        rw [← Real.rpow_natCast (wb n ^ β) 2,
          ← Real.rpow_mul (wb_pos n).le, ← Real.rpow_add (wb_pos n)]
        congr 1; push_cast; ring
      rw [hbr]
      have hsm := asm_le hβ0 hβ1 hdt n
      have hsm2 : (wb n ^ β) ^ 2 * |sM β (t - t₀) n| ^ 2 ≤ 4 := by
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (abs_nonneg _)) hsm 2).trans_eq
          (by norm_num)
      calc wb n ^ (2 * (σ - β)) * (wb n ^ β) ^ 2 *
            (|sM β (t - t₀) n| ^ 2 * ‖b n‖ ^ 2)
          = ((wb n ^ β) ^ 2 * |sM β (t - t₀) n| ^ 2) *
              (wb n ^ (2 * (σ - β)) * ‖b n‖ ^ 2) := by ring
        _ ≤ 4 * (wb n ^ (2 * (σ - β)) * ‖b n‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsm2 (mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (sq_nonneg _))
    calc F.sum _ ≤ F.sum (fun n => 4 * (wb n ^ (2 * (σ - β)) * ‖b n‖ ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = 4 * F.sum (fun n => wb n ^ (2 * (σ - β)) * ‖b n‖ ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * Mb ^ 2 := mul_le_mul_of_nonneg_left (hb.2 F) (by norm_num)
      _ = (2 * Mb) ^ 2 := by ring
  exact h1.add h2
private lemma lHat'_sobolev_bound {β t₀ σ Ma Mb : ℝ} (hβ0 : 0 < β)
    {a b : ℤ → ℂ} (ha : SB σ Ma a) (hb : SB (σ - β) Mb b) (t : ℝ) :
    SB (σ - β) (Ma + Mb) (lHat' β t₀ a b t) := by
  have h1 : SB (σ - β) Ma
      (fun n => -((freq β n : ℝ) : ℂ) * ((Real.sin ((t - t₀) * freq β n) : ℝ) : ℂ) * a n) := by
    refine ⟨ha.1, fun F => (Finset.sum_le_sum fun n _ => ?_).trans (ha.2 F)⟩
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ freq β n from Real.rpow_nonneg (abs_nonneg _) β), mul_pow, mul_pow]
    have hbr : wb n ^ (2 * σ) =
        wb n ^ (2 * (σ - β)) * (wb n ^ β) ^ 2 := by
      rw [← Real.rpow_natCast (wb n ^ β) 2,
        ← Real.rpow_mul (wb_pos n).le, ← Real.rpow_add (wb_pos n)]
      congr 1; push_cast; ring
    rw [hbr]
    have hfsq : freq β n ^ 2 * |Real.sin ((t - t₀) * freq β n)| ^ 2 ≤
        (wb n ^ β) ^ 2 := by
      have hf := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) β) (freq_le_waveBracket hβ0 n) 2
      have hs : |Real.sin ((t - t₀) * freq β n)| ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
      calc freq β n ^ 2 * |Real.sin ((t - t₀) * freq β n)| ^ 2
          ≤ (wb n ^ β) ^ 2 * 1 :=
            mul_le_mul hf hs (sq_nonneg _) (sq_nonneg _)
        _ = (wb n ^ β) ^ 2 := mul_one _
    calc wb n ^ (2 * (σ - β)) *
          (freq β n ^ 2 * |Real.sin ((t - t₀) * freq β n)| ^ 2 * ‖a n‖ ^ 2)
        = (freq β n ^ 2 * |Real.sin ((t - t₀) * freq β n)| ^ 2) *
            (wb n ^ (2 * (σ - β)) * ‖a n‖ ^ 2) := by ring
      _ ≤ (wb n ^ β) ^ 2 *
            (wb n ^ (2 * (σ - β)) * ‖a n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hfsq (mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (sq_nonneg _))
      _ = wb n ^ (2 * (σ - β)) *
            (wb n ^ β) ^ 2 * ‖a n‖ ^ 2 := by ring
  have h2 : SB (σ - β) Mb (fun n => ((Real.cos ((t - t₀) * freq β n) : ℝ) : ℂ) * b n) := by
    refine ⟨hb.1, fun F => (Finset.sum_le_sum fun n _ => ?_).trans (hb.2 F)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (wb_pos n).le _)
    have hcos : |Real.cos ((t - t₀) * freq β n)| ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2
    calc |Real.cos ((t - t₀) * freq β n)| ^ 2 * ‖b n‖ ^ 2 ≤ 1 * ‖b n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcos (sq_nonneg _)
      _ = ‖b n‖ ^ 2 := one_mul _
  exact h1.add h2
private lemma lH_cont {β t₀ δ Ma Mb : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {a b : ℤ → ℂ}
    (ha : SB β Ma a) (hb : SB 0 Mb b) :
    SC β (t₀ - δ) (t₀ + δ) (lHat β t₀ a b) := by
  intro t ht ε hε
  let w : ℤ → ℝ := fun n => wb n ^ (2 * β) * ‖a n‖ ^ 2 + ‖b n‖ ^ 2
  have hw_nn : ∀ n, 0 ≤ w n := fun n =>
    add_nonneg (mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (sq_nonneg _)) (sq_nonneg _)
  have hw_sum : Summable w := ha.sum_sq.add (by simpa using hb.sum_sq)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hw_sum.hasSum (ε ^ 2 / 64) (by positivity))
  have htail : ∀ F' : Finset ℤ, Disjoint F' S → F'.sum w ≤ ε ^ 2 / 64 := by
    intro F' hdisj
    have h1 := hS S le_rfl
    rw [Real.dist_eq] at h1
    have h2 : (∑' n, w n) - S.sum w < ε ^ 2 / 64 := by linarith [(abs_lt.mp h1).1]
    have h3 : (S ∪ F').sum w ≤ ∑' n, w n := hw_sum.sum_le_tsum (S ∪ F') fun n _ => hw_nn n
    rw [Finset.sum_union hdisj.symm] at h3
    linarith
  have hfin_cont : Continuous (fun s : ℝ => S.sum (fun n => wb n ^ (2 * β) *
      ‖lHat β t₀ a b s n - lHat β t₀ a b t n‖ ^ 2)) := by
    refine continuous_finsetSum S fun n _ => continuous_const.mul ((Continuous.sub ?_ continuous_const).norm.pow 2)
    unfold lHat
    have hc1 : Continuous (fun s : ℝ => ((Real.cos ((s - t₀) * freq β n) : ℝ) : ℂ) * a n) :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        ((continuous_id.sub continuous_const).mul continuous_const))).mul continuous_const
    have hc2 : Continuous (fun s : ℝ => ((sM β (s - t₀) n : ℝ) : ℂ) * b n) := by
      by_cases hn : n = 0
      · subst hn
        have heq : (fun s : ℝ => ((sM β (s - t₀) 0 : ℝ) : ℂ) * b 0) =
            fun s => (((s - t₀ : ℝ) : ℂ) * b 0) := by ext s; simp [sM]
        rw [heq]
        exact (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const
      · have heq : (fun s : ℝ => ((sM β (s - t₀) n : ℝ) : ℂ) * b n) =
            fun s => (((Real.sin ((s - t₀) * freq β n) / freq β n : ℝ) : ℂ) * b n) := by
          ext s; simp [sM, if_neg hn]
        rw [heq]
        exact (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
          ((continuous_id.sub continuous_const).mul continuous_const)).div_const _)).mul continuous_const
    exact hc1.add hc2
  obtain ⟨η, hη, hfin⟩ := Metric.continuousAt_iff.mp hfin_cont.continuousAt (ε ^ 2 / 2) (by positivity)
  refine ⟨η, hη, fun t' ht' hdt => ⟨hε.le, fun F => ?_⟩⟩
  have hdt1 : |t - t₀| ≤ 1 := (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans hδ1
  have hdt2 : |t' - t₀| ≤ 1 := (abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩).trans hδ1
  have hsplit : F.sum (fun n => wb n ^ (2 * β) *
        ‖lHat β t₀ a b t' n - lHat β t₀ a b t n‖ ^ 2) =
      (F ∩ S).sum (fun n => wb n ^ (2 * β) *
        ‖lHat β t₀ a b t' n - lHat β t₀ a b t n‖ ^ 2) +
      (F \ S).sum (fun n => wb n ^ (2 * β) *
        ‖lHat β t₀ a b t' n - lHat β t₀ a b t n‖ ^ 2) := by
    rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter F S), Finset.sdiff_union_inter]
  rw [hsplit]
  have hpart1 : (F ∩ S).sum (fun n => wb n ^ (2 * β) *
      ‖lHat β t₀ a b t' n - lHat β t₀ a b t n‖ ^ 2) ≤ ε ^ 2 / 2 := by
    have hsub_le : (F ∩ S).sum (fun n => wb n ^ (2 * β) *
        ‖lHat β t₀ a b t' n - lHat β t₀ a b t n‖ ^ 2) ≤
        S.sum (fun n => wb n ^ (2 * β) *
          ‖lHat β t₀ a b t' n - lHat β t₀ a b t n‖ ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
        mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _)
    have hlt := hfin (by rwa [Real.dist_eq])
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _))] at hlt
    exact hsub_le.trans hlt.le
  have hpart2 : (F \ S).sum (fun n => wb n ^ (2 * β) *
      ‖lHat β t₀ a b t' n - lHat β t₀ a b t n‖ ^ 2) ≤ 32 * (F \ S).sum w := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 : ‖lHat β t₀ a b t' n - lHat β t₀ a b t n‖ ≤
        2 * ‖a n‖ + 4 / wb n ^ β * ‖b n‖ := by
      have heq : lHat β t₀ a b t' n - lHat β t₀ a b t n =
          ((Real.cos ((t' - t₀) * freq β n) - Real.cos ((t - t₀) * freq β n) : ℝ) : ℂ) * a n +
          ((sM β (t' - t₀) n - sM β (t - t₀) n : ℝ) : ℂ) * b n := by
        unfold lHat; push_cast; ring
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hc1 := Real.abs_cos_le_one ((t' - t₀) * freq β n)
        have hc2 := Real.abs_cos_le_one ((t - t₀) * freq β n)
        have hcos : |Real.cos ((t' - t₀) * freq β n) - Real.cos ((t - t₀) * freq β n)| ≤ 2 :=
          (abs_sub _ _).trans (by linarith)
        exact mul_le_mul_of_nonneg_right hcos (norm_nonneg _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hwbpos : 0 < wb n ^ β := Real.rpow_pos_of_pos (wb_pos n) β
        have hsm : |sM β (t' - t₀) n - sM β (t - t₀) n| ≤ 4 / wb n ^ β := by
          rw [le_div_iff₀ hwbpos]
          calc |sM β (t' - t₀) n - sM β (t - t₀) n| * wb n ^ β
              ≤ (|sM β (t' - t₀) n| + |sM β (t - t₀) n|) * wb n ^ β :=
                mul_le_mul_of_nonneg_right (abs_sub _ _) hwbpos.le
            _ = wb n ^ β * |sM β (t' - t₀) n| +
                  wb n ^ β * |sM β (t - t₀) n| := by ring
            _ ≤ 2 + 2 := add_le_add (asm_le hβ0 hβ1 hdt2 n)
                  (asm_le hβ0 hβ1 hdt1 n)
            _ = 4 := by norm_num
        exact mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2 : (2 * ‖a n‖ + 4 / wb n ^ β * ‖b n‖) ^ 2 ≤
        8 * ‖a n‖ ^ 2 + 32 / (wb n ^ β) ^ 2 * ‖b n‖ ^ 2 := by
      have := sq_nonneg (2 * ‖a n‖ - 4 / wb n ^ β * ‖b n‖)
      ring_nf at this ⊢; linarith
    have hwpos : 0 < wb n ^ (2 * β) := Real.rpow_pos_of_pos (wb_pos n) _
    have hbr2 : wb n ^ (2 * β) = (wb n ^ β) ^ 2 := by
      rw [← Real.rpow_natCast (wb n ^ β) 2, ← Real.rpow_mul (wb_pos n).le]
      congr 1; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left (hsq.trans h2) hwpos.le
    rw [hbr2] at hmul ⊢
    have hne0 : wb n ^ β ≠ 0 := (Real.rpow_pos_of_pos (wb_pos n) β).ne'
    have hrew : (wb n ^ β) ^ 2 *
        (8 * ‖a n‖ ^ 2 + 32 / (wb n ^ β) ^ 2 * ‖b n‖ ^ 2) =
        8 * ((wb n ^ β) ^ 2 * ‖a n‖ ^ 2) + 32 * ‖b n‖ ^ 2 := by
      field_simp [hne0]
    rw [hrew] at hmul
    have hnn : 0 ≤ (wb n ^ β) ^ 2 * ‖a n‖ ^ 2 := by positivity
    linarith
  have htail2 : 32 * (F \ S).sum w ≤ ε ^ 2 / 2 := by
    have := htail (F \ S) Finset.sdiff_disjoint
    nlinarith [sq_nonneg ε]
  linarith
private lemma dH_sq {β a b t₀ R σ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht0 : t₀ ∈ Icc a b) (hR1 : 1 ≤ R) (hRba : b - a ≤ R)
    {H : ℝ → ℤ → ℂ} (hHc : ∀ n : ℤ, ContinuousOn (fun τ => H τ n) (Icc a b))
    {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc a b))
    (hHb : ∀ τ ∈ Icc a b, SB (σ - β) (g τ) (H τ))
    {t : ℝ} (ht : t ∈ Icc a b) (F : Finset ℤ) :
    F.sum (fun n => wb n ^ (2 * σ) * ‖dHat β t₀ H t n‖ ^ 2) ≤
      4 * R ^ 2 * |t - t₀| * |∫ τ in t₀..t, g τ ^ 2| := by
  have hsub : uIcc t₀ t ⊆ Icc a b := by
    intro τ hτ
    rcases le_total t₀ t with hle | hge
    · rw [uIcc_of_le hle] at hτ; exact ⟨ht0.1.trans hτ.1, hτ.2.trans ht.2⟩
    · rw [uIcc_of_ge hge] at hτ; exact ⟨ht.1.trans hτ.1, hτ.2.trans ht0.2⟩
  have hmode : ∀ n : ℤ, wb n ^ (2 * σ) * ‖dHat β t₀ H t n‖ ^ 2 ≤
      4 * R ^ 2 * |t - t₀| *
        |∫ τ in t₀..t, wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2| := by
    intro n
    unfold dHat
    rw [norm_neg]
    have hsm_cont : ContinuousOn (fun τ => ((sM β (t - τ) n : ℝ) : ℂ)) (Icc a b) := by
      by_cases hn : n = 0
      · subst hn
        have heq : (fun τ : ℝ => ((sM β (t - τ) 0 : ℝ) : ℂ)) = fun τ => ((t - τ : ℝ) : ℂ) := by
          ext τ; simp [sM]
        rw [heq]; exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
      · have heq : (fun τ : ℝ => ((sM β (t - τ) n : ℝ) : ℂ)) =
            fun τ => ((Real.sin ((t - τ) * freq β n) / freq β n : ℝ) : ℂ) := by
          ext τ; simp [sM, if_neg hn]
        rw [heq]
        exact (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
          ((continuous_const.sub continuous_id).mul continuous_const)).div_const _)).continuousOn
    have hsm_bd : ∀ τ ∈ uIcc t₀ t, wb n ^ β * |sM β (t - τ) n| ≤ 2 * R := by
      intro τ hτ
      have hτm := hsub hτ
      have habs : |t - τ| ≤ R := abs_le.mpr ⟨by linarith [ht.1, hτm.2, hRba], by linarith [ht.2, hτm.1, hRba]⟩
      exact asm_lel hβ0 hβ1 hR1 habs n
    have hbr : wb n ^ (2 * σ) =
        wb n ^ (2 * (σ - β)) * (wb n ^ β) ^ 2 := by
      rw [← Real.rpow_natCast (wb n ^ β) 2,
        ← Real.rpow_mul (wb_pos n).le, ← Real.rpow_add (wb_pos n)]
      congr 1; push_cast; ring
    have hcore : ∀ (p q : ℝ), p ≤ q → Icc p q ⊆ Icc a b →
        (∀ τ ∈ Icc p q, wb n ^ β * |sM β (t - τ) n| ≤ 2 * R) →
        wb n ^ (2 * σ) *
          ‖∫ τ in p..q, ((sM β (t - τ) n : ℝ) : ℂ) * H τ n‖ ^ 2 ≤
          4 * R ^ 2 * (q - p) * ∫ τ in p..q, wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2 := by
      intro p q hpq hpq_sub hbd_pq
      have hsub_u : uIcc p q ⊆ Icc a b := by rwa [uIcc_of_le hpq]
      have hnorm_le : wb n ^ β *
          ‖∫ τ in p..q, ((sM β (t - τ) n : ℝ) : ℂ) * H τ n‖ ≤
          2 * R * ∫ τ in p..q, ‖H τ n‖ := by
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun τ => ((sM β (t - τ) n : ℝ) : ℂ) * H τ n) hpq
        have hprod_c : ContinuousOn (fun τ => ((sM β (t - τ) n : ℝ) : ℂ) * H τ n) (Icc a b) :=
          hsm_cont.mul (hHc n)
        have hnorm_c : ContinuousOn (fun τ => ‖((sM β (t - τ) n : ℝ) : ℂ) * H τ n‖) (Icc a b) :=
          hprod_c.norm
        have hrhs_c : ContinuousOn (fun τ => (2 * R / wb n ^ β) * ‖H τ n‖) (Icc a b) :=
          continuousOn_const.mul (hHc n).norm
        have h2 : ∫ τ in p..q, ‖((sM β (t - τ) n : ℝ) : ℂ) * H τ n‖ ≤
            ∫ τ in p..q, (2 * R / wb n ^ β) * ‖H τ n‖ := by
          refine intervalIntegral.integral_mono_on hpq
            (hnorm_c.mono hsub_u).intervalIntegrable
            (hrhs_c.mono hsub_u).intervalIntegrable fun τ hτ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hwbp : 0 < wb n ^ β := Real.rpow_pos_of_pos (wb_pos n) β
          have hle : |sM β (t - τ) n| ≤ 2 * R / wb n ^ β :=
            (le_div_iff₀ hwbp).mpr (by linarith [hbd_pq τ hτ])
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        rw [intervalIntegral.integral_const_mul] at h2
        have hwbp : 0 < wb n ^ β := Real.rpow_pos_of_pos (wb_pos n) β
        have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) hwbp.le
        have hrew : wb n ^ β *
            (2 * R / wb n ^ β * ∫ τ in p..q, ‖H τ n‖) =
            2 * R * ∫ τ in p..q, ‖H τ n‖ := by field_simp [hwbp.ne']
        rwa [hrew] at hmul
      have hcs := int_cs hpq
        (f := fun _ => (1 : ℝ)) (g := fun τ => ‖H τ n‖) continuousOn_const ((hHc n).norm.mono hsub_u)
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
      have hcs_sq : (∫ τ in p..q, ‖H τ n‖) ^ 2 ≤ (q - p) * ∫ τ in p..q, ‖H τ n‖ ^ 2 := by
        have hint_nn : 0 ≤ ∫ τ in p..q, ‖H τ n‖ ^ 2 := intervalIntegral.integral_nonneg hpq fun _ _ => sq_nonneg _
        have h1 := pow_le_pow_left₀ (intervalIntegral.integral_nonneg hpq fun _ _ => norm_nonneg _) hcs 2
        rwa [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hpq), Real.sq_sqrt hint_nn] at h1
      have hsq1 := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (norm_nonneg _)) hnorm_le 2
      rw [mul_pow, mul_pow] at hsq1
      rw [hbr, intervalIntegral.integral_const_mul]
      have hw_nn : 0 ≤ wb n ^ (2 * (σ - β)) := Real.rpow_nonneg (wb_pos n).le _
      calc wb n ^ (2 * (σ - β)) * (wb n ^ β) ^ 2 *
            ‖∫ τ in p..q, ((sM β (t - τ) n : ℝ) : ℂ) * H τ n‖ ^ 2
          = wb n ^ (2 * (σ - β)) *
              ((wb n ^ β) ^ 2 *
                ‖∫ τ in p..q, ((sM β (t - τ) n : ℝ) : ℂ) * H τ n‖ ^ 2) := by ring
        _ ≤ wb n ^ (2 * (σ - β)) * ((2 * R) ^ 2 * (∫ τ in p..q, ‖H τ n‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq1 hw_nn
        _ ≤ wb n ^ (2 * (σ - β)) * ((2 * R) ^ 2 * ((q - p) * ∫ τ in p..q, ‖H τ n‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs_sq (by positivity)) hw_nn
        _ = 4 * R ^ 2 * (q - p) * (wb n ^ (2 * (σ - β)) * ∫ τ in p..q, ‖H τ n‖ ^ 2) := by ring
    rcases le_total t₀ t with hle | hge
    · have h1 := hcore t₀ t hle (by rwa [uIcc_of_le hle] at hsub) (fun τ hτ => hsm_bd τ (by rwa [uIcc_of_le hle]))
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ =>
        mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _))]
      exact h1
    · have h1 := hcore t t₀ hge (by rwa [uIcc_of_ge hge] at hsub) (fun τ hτ => hsm_bd τ (by rwa [uIcc_of_ge hge]))
      rw [intervalIntegral.integral_symm t t₀, norm_neg]
      rw [intervalIntegral.integral_symm t t₀, abs_neg, abs_of_nonpos (sub_nonpos.mpr hge),
        abs_of_nonneg (intervalIntegral.integral_nonneg hge fun _ _ =>
          mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _))]
      simpa [neg_sub] using h1
  rcases le_total t₀ t with hle | hge
  · have hsub_Icc : Icc t₀ t ⊆ Icc a b := by rwa [uIcc_of_le hle] at hsub
    have hnn_each : ∀ n : ℤ, 0 ≤ ∫ τ in t₀..t, wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2 :=
      fun n => intervalIntegral.integral_nonneg hle fun _ _ =>
        mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (sq_nonneg _)
    calc F.sum (fun n => wb n ^ (2 * σ) * ‖dHat β t₀ H t n‖ ^ 2)
        ≤ F.sum (fun n => 4 * R ^ 2 * |t - t₀| *
            ∫ τ in t₀..t, wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ => by
            have hm := hmode n
            rwa [abs_of_nonneg (hnn_each n)] at hm
      _ = 4 * R ^ 2 * |t - t₀| *
            F.sum (fun n => ∫ τ in t₀..t, wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = 4 * R ^ 2 * |t - t₀| *
            ∫ τ in t₀..t, F.sum (fun n => wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) := by
          congr 1
          have hint : ∀ n ∈ F, IntervalIntegrable
              (fun τ => wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) volume t₀ t := fun n _ =>
            ((continuousOn_const.mul ((hHc n).norm.pow 2)).mono hsub).intervalIntegrable
          exact (intervalIntegral.integral_finsetSum hint).symm
      _ ≤ 4 * R ^ 2 * |t - t₀| * ∫ τ in t₀..t, g τ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsc : ContinuousOn (fun τ => F.sum (fun n => wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2))
              (Icc a b) := continuousOn_finsetSum F fun n _ =>
            show ContinuousOn (fun τ => wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) (Icc a b) from
              continuousOn_const.mul ((hHc n).norm.pow 2)
          refine intervalIntegral.integral_mono_on hle
            (hsc.mono hsub).intervalIntegrable
            ((hgc.pow 2).mono hsub).intervalIntegrable fun τ hτ => (hHb τ (hsub_Icc hτ)).2 F
      _ = 4 * R ^ 2 * |t - t₀| * |∫ τ in t₀..t, g τ ^ 2| := by
          rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _)]
  · have hsub_Icc : Icc t t₀ ⊆ Icc a b := by rwa [uIcc_of_ge hge] at hsub
    have hnn_each : ∀ n : ℤ, 0 ≤ ∫ τ in t..t₀, wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2 :=
      fun n => intervalIntegral.integral_nonneg hge fun _ _ =>
        mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (sq_nonneg _)
    calc F.sum (fun n => wb n ^ (2 * σ) * ‖dHat β t₀ H t n‖ ^ 2)
        ≤ F.sum (fun n => 4 * R ^ 2 * |t - t₀| *
            ∫ τ in t..t₀, wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ => by
            have hm := hmode n
            rw [intervalIntegral.integral_symm t t₀, abs_neg, abs_of_nonneg (hnn_each n)] at hm
            exact hm
      _ = 4 * R ^ 2 * |t - t₀| *
            F.sum (fun n => ∫ τ in t..t₀, wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = 4 * R ^ 2 * |t - t₀| *
            ∫ τ in t..t₀, F.sum (fun n => wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) := by
          congr 1
          have hint : ∀ n ∈ F, IntervalIntegrable
              (fun τ => wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) volume t t₀ := fun n _ =>
            ((continuousOn_const.mul ((hHc n).norm.pow 2)).mono (by rw [uIcc_comm]; exact hsub)).intervalIntegrable
          exact (intervalIntegral.integral_finsetSum hint).symm
      _ ≤ 4 * R ^ 2 * |t - t₀| * ∫ τ in t..t₀, g τ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsc : ContinuousOn (fun τ => F.sum (fun n => wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2))
              (Icc a b) := continuousOn_finsetSum F fun n _ =>
            show ContinuousOn (fun τ => wb n ^ (2 * (σ - β)) * ‖H τ n‖ ^ 2) (Icc a b) from
              continuousOn_const.mul ((hHc n).norm.pow 2)
          refine intervalIntegral.integral_mono_on hge
            (hsc.mono (by rw [uIcc_comm]; exact hsub)).intervalIntegrable
            ((hgc.pow 2).mono (by rw [uIcc_comm]; exact hsub)).intervalIntegrable
            fun τ hτ => (hHb τ (hsub_Icc hτ)).2 F
      _ = 4 * R ^ 2 * |t - t₀| * |∫ τ in t₀..t, g τ ^ 2| := by
          rw [intervalIntegral.integral_symm t t₀, abs_neg,
            abs_of_nonneg (intervalIntegral.integral_nonneg hge fun _ _ => sq_nonneg _)]
private lemma dH_c {β t₀ δ σ M : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hM : 0 ≤ M)
    {H : ℝ → ℤ → ℂ} (hHc : ∀ n : ℤ, ContinuousOn (fun τ => H τ n) (Icc (t₀ - δ) (t₀ + δ)))
    (hHb : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB (σ - β) M (H τ))
    {t : ℝ} (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) :
    SB σ (2 * δ * M) (dHat β t₀ H t) := by
  refine ⟨by positivity, fun F => ?_⟩
  have h1 := dH_sq (a := t₀ - δ) (b := t₀ + δ) (t₀ := t₀) hβ0 hβ1 ⟨by linarith, by linarith⟩ (R := 1) le_rfl (by linarith)
    hHc (g := fun _ => M) continuousOn_const hHb ht F
  simp only [one_pow, mul_one, intervalIntegral.integral_const, smul_eq_mul] at h1
  have habs : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  calc F.sum _ ≤ 4 * |t - t₀| * |(t - t₀) * M ^ 2| := h1
    _ = 4 * |t - t₀| ^ 2 * M ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg M)]; ring
    _ ≤ 4 * δ ^ 2 * M ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2
        nlinarith [sq_nonneg M]
    _ = (2 * δ * M) ^ 2 := by ring
private lemma dHat'_sobolev_const {β t₀ δ σ M : ℝ}
    (hδ0 : 0 < δ) (hM : 0 ≤ M)
    {H : ℝ → ℤ → ℂ} (hHc : ∀ n : ℤ, ContinuousOn (fun τ => H τ n) (Icc (t₀ - δ) (t₀ + δ)))
    (hHb : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB σ M (H τ))
    {t : ℝ} (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) :
    SB σ (δ * M) (dHat' β t₀ H t) := by
  refine ⟨by positivity, fun F => ?_⟩
  have hsub : uIcc t₀ t ⊆ Icc (t₀ - δ) (t₀ + δ) := by
    intro τ hτ
    rcases le_total t₀ t with hle | hge
    · rw [uIcc_of_le hle] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
    · rw [uIcc_of_ge hge] at hτ; exact ⟨ht.1.trans hτ.1, by linarith [hτ.2]⟩
  have hmode : ∀ n : ℤ, ‖dHat' β t₀ H t n‖ ^ 2 ≤ |t - t₀| * |∫ τ in t₀..t, ‖H τ n‖ ^ 2| := by
    intro n
    unfold dHat'
    rw [norm_neg]
    have hcos_c : ContinuousOn (fun τ => ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ)) (Icc (t₀ - δ) (t₀ + δ)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn
    have hcore : ∀ (p q : ℝ), p ≤ q → uIcc p q ⊆ Icc (t₀ - δ) (t₀ + δ) →
        ‖∫ τ in p..q, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * H τ n‖ ^ 2 ≤
          (q - p) * ∫ τ in p..q, ‖H τ n‖ ^ 2 := by
      intro p q hpq hsub_pq
      have h1 : ‖∫ τ in p..q, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * H τ n‖ ≤ ∫ τ in p..q, ‖H τ n‖ := by
        refine (intervalIntegral.norm_integral_le_integral_norm hpq).trans
          (intervalIntegral.integral_mono_on hpq
            (((hcos_c.mul (hHc n)).norm).mono hsub_pq).intervalIntegrable
            ((hHc n).norm.mono hsub_pq).intervalIntegrable fun τ _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
      have hcs := int_cs hpq
        (f := fun _ => (1 : ℝ)) (g := fun τ => ‖H τ n‖) continuousOn_const ((hHc n).norm.mono hsub_pq)
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
      have hcs_sq : (∫ τ in p..q, ‖H τ n‖) ^ 2 ≤ (q - p) * ∫ τ in p..q, ‖H τ n‖ ^ 2 := by
        have hint_nn : 0 ≤ ∫ τ in p..q, ‖H τ n‖ ^ 2 := intervalIntegral.integral_nonneg hpq fun _ _ => sq_nonneg _
        have hsq := pow_le_pow_left₀ (intervalIntegral.integral_nonneg hpq fun _ _ => norm_nonneg _) hcs 2
        rwa [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hpq), Real.sq_sqrt hint_nn] at hsq
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs_sq
    rcases le_total t₀ t with hle | hge
    · rw [abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _)]
      exact hcore t₀ t hle hsub
    · rw [intervalIntegral.integral_symm t t₀, norm_neg, intervalIntegral.integral_symm t t₀, abs_neg,
        abs_of_nonpos (sub_nonpos.mpr hge),
        abs_of_nonneg (intervalIntegral.integral_nonneg hge fun _ _ => sq_nonneg _)]
      simpa [neg_sub] using hcore t t₀ hge (by rw [uIcc_comm]; exact hsub)
  have habs : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases le_total t₀ t with hle | hge
  · have hsub_Icc : Icc t₀ t ⊆ Icc (t₀ - δ) (t₀ + δ) := by rwa [uIcc_of_le hle] at hsub
    calc F.sum (fun n => wb n ^ (2 * σ) * ‖dHat' β t₀ H t n‖ ^ 2)
        ≤ F.sum (fun n => |t - t₀| *
            ∫ τ in t₀..t, wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ => by
            rw [intervalIntegral.integral_const_mul]
            have hm := hmode n
            rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _)] at hm
            have hmul := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (wb_pos n).le (2 * σ))
            exact hmul.trans_eq (by ring)
      _ = |t - t₀| * F.sum (fun n => ∫ τ in t₀..t, wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = |t - t₀| * ∫ τ in t₀..t, F.sum (fun n => wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) := by
          congr 1
          have hint : ∀ n ∈ F, IntervalIntegrable
              (fun τ => wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) volume t₀ t := fun n _ =>
            ((continuousOn_const.mul ((hHc n).norm.pow 2)).mono hsub).intervalIntegrable
          exact (intervalIntegral.integral_finsetSum hint).symm
      _ ≤ |t - t₀| * ∫ _ in t₀..t, M ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hsc : ContinuousOn (fun τ => F.sum (fun n => wb n ^ (2 * σ) * ‖H τ n‖ ^ 2))
              (Icc (t₀ - δ) (t₀ + δ)) := continuousOn_finsetSum F fun n _ =>
            show ContinuousOn (fun τ => wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) (Icc (t₀ - δ) (t₀ + δ)) from
              continuousOn_const.mul ((hHc n).norm.pow 2)
          exact intervalIntegral.integral_mono_on hle
            (hsc.mono hsub).intervalIntegrable
            intervalIntegrable_const fun τ hτ => (hHb τ (hsub_Icc hτ)).2 F
      _ = |t - t₀| ^ 2 * M ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      _ ≤ (δ * M) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg M)
  · have hsub_Icc : Icc t t₀ ⊆ Icc (t₀ - δ) (t₀ + δ) := by rwa [uIcc_of_ge hge] at hsub
    calc F.sum (fun n => wb n ^ (2 * σ) * ‖dHat' β t₀ H t n‖ ^ 2)
        ≤ F.sum (fun n => |t - t₀| *
            ∫ τ in t..t₀, wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ => by
            rw [intervalIntegral.integral_const_mul]
            have hm := hmode n
            rw [intervalIntegral.integral_symm t t₀, abs_neg,
              abs_of_nonneg (intervalIntegral.integral_nonneg hge fun _ _ => sq_nonneg _)] at hm
            have hmul := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (wb_pos n).le (2 * σ))
            exact hmul.trans_eq (by ring)
      _ = |t - t₀| * F.sum (fun n => ∫ τ in t..t₀, wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = |t - t₀| * ∫ τ in t..t₀, F.sum (fun n => wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) := by
          congr 1
          have hint : ∀ n ∈ F, IntervalIntegrable
              (fun τ => wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) volume t t₀ := fun n _ =>
            ((continuousOn_const.mul ((hHc n).norm.pow 2)).mono (by rw [uIcc_comm]; exact hsub)).intervalIntegrable
          exact (intervalIntegral.integral_finsetSum hint).symm
      _ ≤ |t - t₀| * ∫ _ in t..t₀, M ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hsc : ContinuousOn (fun τ => F.sum (fun n => wb n ^ (2 * σ) * ‖H τ n‖ ^ 2))
              (Icc (t₀ - δ) (t₀ + δ)) := continuousOn_finsetSum F fun n _ =>
            show ContinuousOn (fun τ => wb n ^ (2 * σ) * ‖H τ n‖ ^ 2) (Icc (t₀ - δ) (t₀ + δ)) from
              continuousOn_const.mul ((hHc n).norm.pow 2)
          exact intervalIntegral.integral_mono_on hge
            (hsc.mono (by rw [uIcc_comm]; exact hsub)).intervalIntegrable
            intervalIntegrable_const fun τ hτ => (hHb τ (hsub_Icc hτ)).2 F
      _ = |t - t₀| ^ 2 * M ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonpos (sub_nonpos.mpr hge)]; ring
      _ ≤ (δ * M) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg M)
private lemma dH_b {β t₀ δ σ M Λ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hM : 0 ≤ M) (hΛ : 0 < Λ)
    {H : ℝ → ℤ → ℂ} (hHc : ∀ n : ℤ, ContinuousOn (fun τ => H τ n) (Icc (t₀ - δ) (t₀ + δ)))
    (hHb : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB (σ - β) (M * Real.exp (Λ * |τ - t₀|)) (H τ))
    {t : ℝ} (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) :
    SB σ (Real.sqrt (2 * δ / Λ) * M * Real.exp (Λ * |t - t₀|)) (dHat β t₀ H t) := by
  refine ⟨by positivity, fun F => ?_⟩
  let g : ℝ → ℝ := fun τ => M * Real.exp (Λ * |τ - t₀|)
  have hgc : ContinuousOn g (Icc (t₀ - δ) (t₀ + δ)) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const).abs))).continuousOn
  have h1 := dH_sq (a := t₀ - δ) (b := t₀ + δ) (t₀ := t₀) hβ0 hβ1 ⟨by linarith, by linarith⟩ (R := 1) le_rfl (by linarith)
    hHc hgc hHb ht F
  have habs : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint_le : |∫ τ in t₀..t, g τ ^ 2| ≤ M ^ 2 * Real.exp (2 * Λ * |t - t₀|) / (2 * Λ) := by
    rcases le_total t₀ t with hle | hge
    · have heq : ∀ τ ∈ uIcc t₀ t, g τ ^ 2 = M ^ 2 * Real.exp (2 * Λ * (τ - t₀)) := by
        intro τ hτ
        rw [uIcc_of_le hle] at hτ
        dsimp only [g]
        rw [mul_pow, ← Real.exp_nat_mul, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        congr 2; push_cast; ring
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hd : ∀ τ ∈ uIcc t₀ t, HasDerivAt (fun u => Real.exp (2 * Λ * (u - t₀)) / (2 * Λ))
          (Real.exp (2 * Λ * (τ - t₀))) τ := by
        intro τ _
        have hlin : HasDerivAt (fun u => 2 * Λ * (u - t₀)) (2 * Λ) τ := by
          simpa using ((hasDerivAt_id τ).sub_const t₀).const_mul (2 * Λ)
        have h2 := hlin.exp.div_const (2 * Λ)
        have hval : Real.exp (2 * Λ * (τ - t₀)) * (2 * Λ) / (2 * Λ) = Real.exp (2 * Λ * (τ - t₀)) :=
          mul_div_cancel_right₀ _ (by positivity)
        rwa [hval] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
      rw [sub_self, mul_zero, Real.exp_zero, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hpos_int : 0 ≤ M ^ 2 * (Real.exp (2 * Λ * (t - t₀)) / (2 * Λ) - 1 / (2 * Λ)) := by
        have hge1 : 1 ≤ Real.exp (2 * Λ * (t - t₀)) := Real.one_le_exp (by nlinarith)
        have : 0 ≤ Real.exp (2 * Λ * (t - t₀)) / (2 * Λ) - 1 / (2 * Λ) := by
          rw [← sub_div]; exact div_nonneg (by linarith) (by positivity)
        exact mul_nonneg (sq_nonneg M) this
      rw [abs_of_nonneg hpos_int]
      have : Real.exp (2 * Λ * (t - t₀)) / (2 * Λ) - 1 / (2 * Λ) ≤ Real.exp (2 * Λ * (t - t₀)) / (2 * Λ) := by
        have : (0 : ℝ) < 1 / (2 * Λ) := by positivity
        linarith
      calc M ^ 2 * (Real.exp (2 * Λ * (t - t₀)) / (2 * Λ) - 1 / (2 * Λ))
          ≤ M ^ 2 * (Real.exp (2 * Λ * (t - t₀)) / (2 * Λ)) := mul_le_mul_of_nonneg_left this (sq_nonneg M)
        _ = M ^ 2 * Real.exp (2 * Λ * (t - t₀)) / (2 * Λ) := by ring
    · rw [intervalIntegral.integral_symm t t₀, abs_neg]
      have heq : ∀ τ ∈ uIcc t t₀, g τ ^ 2 = M ^ 2 * Real.exp (2 * Λ * (t₀ - τ)) := by
        intro τ hτ
        rw [uIcc_of_le hge] at hτ
        dsimp only [g]
        rw [mul_pow, ← Real.exp_nat_mul, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
        congr 2; push_cast; ring
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hd : ∀ τ ∈ uIcc t t₀, HasDerivAt (fun u => -(Real.exp (2 * Λ * (t₀ - u)) / (2 * Λ)))
          (Real.exp (2 * Λ * (t₀ - τ))) τ := by
        intro τ _
        have hlin : HasDerivAt (fun u => 2 * Λ * (t₀ - u)) (-(2 * Λ)) τ := by
          simpa using ((hasDerivAt_const τ t₀).sub (hasDerivAt_id τ)).const_mul (2 * Λ)
        have h2 := (hlin.exp.div_const (2 * Λ)).neg
        have hval : -(Real.exp (2 * Λ * (t₀ - τ)) * -(2 * Λ) / (2 * Λ)) = Real.exp (2 * Λ * (t₀ - τ)) := by
          have hne : (2 * Λ : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        rwa [hval] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
      rw [sub_self, mul_zero, Real.exp_zero, abs_of_nonpos (sub_nonpos.mpr hge)]
      have hge1 : 1 ≤ Real.exp (2 * Λ * (t₀ - t)) := Real.one_le_exp (by nlinarith)
      have hsub_eq : -(1 / (2 * Λ)) - -(Real.exp (2 * Λ * (t₀ - t)) / (2 * Λ)) =
          Real.exp (2 * Λ * (t₀ - t)) / (2 * Λ) - 1 / (2 * Λ) := by ring
      rw [hsub_eq]
      have hpos_int : 0 ≤ M ^ 2 * (Real.exp (2 * Λ * (t₀ - t)) / (2 * Λ) - 1 / (2 * Λ)) := by
        have : 0 ≤ Real.exp (2 * Λ * (t₀ - t)) / (2 * Λ) - 1 / (2 * Λ) := by
          rw [← sub_div]; exact div_nonneg (by linarith) (by positivity)
        exact mul_nonneg (sq_nonneg M) this
      rw [abs_of_nonneg hpos_int, show -(t - t₀) = t₀ - t by ring]
      have : Real.exp (2 * Λ * (t₀ - t)) / (2 * Λ) - 1 / (2 * Λ) ≤ Real.exp (2 * Λ * (t₀ - t)) / (2 * Λ) := by
        have : (0 : ℝ) < 1 / (2 * Λ) := by positivity
        linarith
      calc M ^ 2 * (Real.exp (2 * Λ * (t₀ - t)) / (2 * Λ) - 1 / (2 * Λ))
          ≤ M ^ 2 * (Real.exp (2 * Λ * (t₀ - t)) / (2 * Λ)) := mul_le_mul_of_nonneg_left this (sq_nonneg M)
        _ = M ^ 2 * Real.exp (2 * Λ * (t₀ - t)) / (2 * Λ) := by ring
  calc F.sum _ ≤ 4 * (1 : ℝ) ^ 2 * |t - t₀| * |∫ τ in t₀..t, g τ ^ 2| := h1
    _ ≤ 4 * 1 ^ 2 * δ * (M ^ 2 * Real.exp (2 * Λ * |t - t₀|) / (2 * Λ)) :=
        mul_le_mul (by linarith) hint_le (abs_nonneg _) (by positivity)
    _ = (2 * δ / Λ) * M ^ 2 * Real.exp (2 * Λ * |t - t₀|) := by field_simp [hΛ.ne']; ring
    _ = (Real.sqrt (2 * δ / Λ) * M * Real.exp (Λ * |t - t₀|)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        congr 2; push_cast; ring
private lemma dH_sub {β t₀ a b : ℝ} (ht0 : t₀ ∈ Icc a b)
    {H₁ H₂ : ℝ → ℤ → ℂ} (h1 : ∀ n, ContinuousOn (fun τ => H₁ τ n) (Icc a b))
    (h2 : ∀ n, ContinuousOn (fun τ => H₂ τ n) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) (n : ℤ) :
    dHat β t₀ H₁ t n - dHat β t₀ H₂ t n =
      dHat β t₀ (fun τ k => H₁ τ k - H₂ τ k) t n := by
  have hsub : uIcc t₀ t ⊆ Icc a b := by
    intro τ hτ
    rcases le_total t₀ t with hle | hge
    · rw [uIcc_of_le hle] at hτ; exact ⟨ht0.1.trans hτ.1, hτ.2.trans ht.2⟩
    · rw [uIcc_of_ge hge] at hτ; exact ⟨ht.1.trans hτ.1, hτ.2.trans ht0.2⟩
  have hsm_cont : ContinuousOn (fun τ => ((sM β (t - τ) n : ℝ) : ℂ)) (Icc a b) := by
    by_cases hn : n = 0
    · subst hn
      have heq : (fun τ : ℝ => ((sM β (t - τ) 0 : ℝ) : ℂ)) = fun τ => ((t - τ : ℝ) : ℂ) := by
        ext τ; simp [sM]
      rw [heq]; exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
    · have heq : (fun τ : ℝ => ((sM β (t - τ) n : ℝ) : ℂ)) =
          fun τ => ((Real.sin ((t - τ) * freq β n) / freq β n : ℝ) : ℂ) := by
        ext τ; simp [sM, if_neg hn]
      rw [heq]
      exact (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
        ((continuous_const.sub continuous_id).mul continuous_const)).div_const _)).continuousOn
  have hi1 : IntervalIntegrable (fun τ => ((sM β (t - τ) n : ℝ) : ℂ) * H₁ τ n) volume t₀ t :=
    ((hsm_cont.mul (h1 n)).mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable (fun τ => ((sM β (t - τ) n : ℝ) : ℂ) * H₂ τ n) volume t₀ t :=
    ((hsm_cont.mul (h2 n)).mono hsub).intervalIntegrable
  unfold dHat
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub, ← intervalIntegral.integral_sub hi1 hi2]
  congr 1
  exact intervalIntegral.integral_congr fun τ _ => by ring
private lemma dH_conj {β t₀ a b : ℝ} (ht0 : t₀ ∈ Icc a b)
    {H : ℝ → ℤ → ℂ} (hHc : ∀ n, ContinuousOn (fun τ => H τ n) (Icc a b))
    (hconj : ∀ τ ∈ Icc a b, ∀ n, H τ (-n) = starRingEnd ℂ (H τ n))
    {t : ℝ} (ht : t ∈ Icc a b) (n : ℤ) :
    dHat β t₀ H t (-n) = starRingEnd ℂ (dHat β t₀ H t n) := by
  have hsub : uIcc t₀ t ⊆ Icc a b := by
    intro τ hτ
    rcases le_total t₀ t with hle | hge
    · rw [uIcc_of_le hle] at hτ; exact ⟨ht0.1.trans hτ.1, hτ.2.trans ht.2⟩
    · rw [uIcc_of_ge hge] at hτ; exact ⟨ht.1.trans hτ.1, hτ.2.trans ht0.2⟩
  have hsm_cont : ContinuousOn (fun τ => ((sM β (t - τ) n : ℝ) : ℂ)) (Icc a b) := by
    by_cases hn : n = 0
    · subst hn
      have heq : (fun τ : ℝ => ((sM β (t - τ) 0 : ℝ) : ℂ)) = fun τ => ((t - τ : ℝ) : ℂ) := by
        ext τ; simp [sM]
      rw [heq]; exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
    · have heq : (fun τ : ℝ => ((sM β (t - τ) n : ℝ) : ℂ)) =
          fun τ => ((Real.sin ((t - τ) * freq β n) / freq β n : ℝ) : ℂ) := by
        ext τ; simp [sM, if_neg hn]
      rw [heq]
      exact (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
        ((continuous_const.sub continuous_id).mul continuous_const)).div_const _)).continuousOn
  unfold dHat
  rw [map_neg]
  congr 1
  have hint : IntervalIntegrable (fun τ => ((sM β (t - τ) n : ℝ) : ℂ) * H τ n) volume t₀ t :=
    ((hsm_cont.mul (hHc n)).mono hsub).intervalIntegrable
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
  dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [sinMult_neg, hconj τ (hsub hτ) n, map_mul, Complex.conj_ofReal]
private lemma dH_cont {β t₀ δ MH : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hMH : 0 ≤ MH)
    {H : ℝ → ℤ → ℂ} (hHc : ∀ n : ℤ, ContinuousOn (fun τ => H τ n) (Icc (t₀ - δ) (t₀ + δ)))
    (hHb : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB 0 MH (H τ)) :
    SC β (t₀ - δ) (t₀ + δ) (dHat β t₀ H) := by
  let c : ℤ → ℝ := fun n => ∫ τ in (t₀ - δ)..(t₀ + δ), ‖H τ n‖ ^ 2
  have hc_nn : ∀ n, 0 ≤ c n := fun n =>
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hc_sum : Summable c := by
    refine summable_of_sum_le hc_nn (c := 2 * δ * MH ^ 2) fun F => ?_
    have hnorm_sq : ∀ n, ContinuousOn (fun τ => ‖H τ n‖ ^ 2) (Icc (t₀ - δ) (t₀ + δ)) :=
      fun n => (hHc n).norm.pow 2
    have hu_eq : uIcc (t₀ - δ) (t₀ + δ) = Icc (t₀ - δ) (t₀ + δ) := uIcc_of_le (by linarith)
    have hint : ∀ n ∈ F, IntervalIntegrable (fun τ => ‖H τ n‖ ^ 2) volume (t₀ - δ) (t₀ + δ) := fun n _ =>
      ((hnorm_sq n).mono (by rw [hu_eq])).intervalIntegrable
    have hsum_c : ContinuousOn (fun τ => F.sum (fun n => ‖H τ n‖ ^ 2)) (Icc (t₀ - δ) (t₀ + δ)) :=
      continuousOn_finsetSum F fun n _ => hnorm_sq n
    rw [← intervalIntegral.integral_finsetSum hint]
    calc ∫ τ in (t₀ - δ)..(t₀ + δ), F.sum (fun n => ‖H τ n‖ ^ 2)
        ≤ ∫ _ in (t₀ - δ)..(t₀ + δ), MH ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith)
            (hsum_c.mono (by rw [hu_eq])).intervalIntegrable
            intervalIntegrable_const fun τ hτ => by simpa [mul_zero, Real.rpow_zero, one_mul] using (hHb τ hτ).2 F
      _ = 2 * δ * MH ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  intro t ht ε hε
  obtain ⟨S, hS⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc_sum.hasSum (ε ^ 2 / 128) (by positivity))
  have htail : ∀ F' : Finset ℤ, Disjoint F' S → F'.sum c ≤ ε ^ 2 / 128 := by
    intro F' hdisj
    have h1 := hS S le_rfl
    rw [Real.dist_eq] at h1
    have h2 : (∑' n, c n) - S.sum c < ε ^ 2 / 128 := by linarith [(abs_lt.mp h1).1]
    have h3 : (S ∪ F').sum c ≤ ∑' n, c n := hc_sum.sum_le_tsum (S ∪ F') fun n _ => hc_nn n
    rw [Finset.sum_union hdisj.symm] at h3
    linarith
  have hsinMult_lip : ∀ (s₁ s₂ : ℝ) (n : ℤ), |sM β s₁ n - sM β s₂ n| ≤ |s₁ - s₂| := by
    intro s₁ s₂ n
    by_cases hn : n = 0
    · subst hn; simp [sM]
    · simp only [sM, if_neg hn]
      have hfp : 0 < freq β n := f_pos hn
      rw [← sub_div, abs_div, abs_of_pos hfp, div_le_iff₀ hfp]
      rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
      have h1 : |Real.sin ((s₁ * freq β n - s₂ * freq β n) / 2)| ≤ |(s₁ * freq β n - s₂ * freq β n) / 2| :=
        Real.abs_sin_le_abs
      have h2 : |Real.cos ((s₁ * freq β n + s₂ * freq β n) / 2)| ≤ 1 := Real.abs_cos_le_one _
      calc 2 * |Real.sin ((s₁ * freq β n - s₂ * freq β n) / 2)| *
              |Real.cos ((s₁ * freq β n + s₂ * freq β n) / 2)|
          ≤ 2 * |(s₁ * freq β n - s₂ * freq β n) / 2| * 1 := by
            have h12 : 2 * |Real.sin ((s₁ * freq β n - s₂ * freq β n) / 2)| ≤
                2 * |(s₁ * freq β n - s₂ * freq β n) / 2| := by linarith
            exact mul_le_mul h12 h2 (abs_nonneg _) (by positivity)
        _ = |s₁ * freq β n - s₂ * freq β n| := by rw [mul_one, abs_div, abs_two]; ring
        _ = |s₁ - s₂| * freq β n := by
            rw [show s₁ * freq β n - s₂ * freq β n = (s₁ - s₂) * freq β n by ring, abs_mul, abs_of_pos hfp]
  have hsinMult_abs : ∀ (s : ℝ) (n : ℤ), |sM β s n| ≤ |s| := by
    intro s n
    simpa [sM] using hsinMult_lip s 0 n
  have hsm_cont : ∀ (s : ℝ) (n : ℤ), ContinuousOn (fun τ => ((sM β (s - τ) n : ℝ) : ℂ)) (Icc (t₀ - δ) (t₀ + δ)) := by
    intro s n
    by_cases hn : n = 0
    · subst hn
      have heq : (fun τ : ℝ => ((sM β (s - τ) 0 : ℝ) : ℂ)) = fun τ => ((s - τ : ℝ) : ℂ) := by
        ext τ; simp [sM]
      rw [heq]; exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
    · have heq : (fun τ : ℝ => ((sM β (s - τ) n : ℝ) : ℂ)) =
          fun τ => ((Real.sin ((s - τ) * freq β n) / freq β n : ℝ) : ℂ) := by
        ext τ; simp [sM, if_neg hn]
      rw [heq]
      exact (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
        ((continuous_const.sub continuous_id).mul continuous_const)).div_const _)).continuousOn
  have hmode_lip : ∀ (t' : ℝ), t' ∈ Icc (t₀ - δ) (t₀ + δ) → ∀ n : ℤ,
      ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ≤ 2 * MH * |t' - t| := by
    intro t' ht' n
    have hsub_t0t : uIcc t₀ t ⊆ Icc (t₀ - δ) (t₀ + δ) := by
      intro τ hτ
      rcases le_total t₀ t with hle | hge
      · rw [uIcc_of_le hle] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
      · rw [uIcc_of_ge hge] at hτ; exact ⟨ht.1.trans hτ.1, by linarith [hτ.2]⟩
    have hsub_t0t' : uIcc t₀ t' ⊆ Icc (t₀ - δ) (t₀ + δ) := by
      intro τ hτ
      rcases le_total t₀ t' with hle | hge
      · rw [uIcc_of_le hle] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht'.2⟩
      · rw [uIcc_of_ge hge] at hτ; exact ⟨ht'.1.trans hτ.1, by linarith [hτ.2]⟩
    have hsub_tt' : uIcc t t' ⊆ Icc (t₀ - δ) (t₀ + δ) := by
      intro τ hτ
      rcases le_total t t' with hle | hge
      · rw [uIcc_of_le hle] at hτ; exact ⟨ht.1.trans hτ.1, hτ.2.trans ht'.2⟩
      · rw [uIcc_of_ge hge] at hτ; exact ⟨ht'.1.trans hτ.1, hτ.2.trans ht.2⟩
    have hint1 : IntervalIntegrable (fun τ => ((sM β (t' - τ) n : ℝ) : ℂ) * H τ n) volume t₀ t :=
      (((hsm_cont t' n).mul (hHc n)).mono hsub_t0t).intervalIntegrable
    have hint2 : IntervalIntegrable (fun τ => ((sM β (t' - τ) n : ℝ) : ℂ) * H τ n) volume t t' :=
      (((hsm_cont t' n).mul (hHc n)).mono hsub_tt').intervalIntegrable
    have hint3 : IntervalIntegrable (fun τ => ((sM β (t - τ) n : ℝ) : ℂ) * H τ n) volume t₀ t :=
      (((hsm_cont t n).mul (hHc n)).mono hsub_t0t).intervalIntegrable
    have hsplit_int : dHat β t₀ H t' n - dHat β t₀ H t n =
        -(∫ τ in t₀..t, (((sM β (t' - τ) n - sM β (t - τ) n : ℝ) : ℂ) * H τ n)) -
          (∫ τ in t..t', ((sM β (t' - τ) n : ℝ) : ℂ) * H τ n) := by
      unfold dHat
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hsub_eq : (∫ τ in t₀..t, ((sM β (t' - τ) n : ℝ) : ℂ) * H τ n) -
            (∫ τ in t₀..t, ((sM β (t - τ) n : ℝ) : ℂ) * H τ n) =
          ∫ τ in t₀..t, (((sM β (t' - τ) n - sM β (t - τ) n : ℝ) : ℂ) * H τ n) := by
        rw [← intervalIntegral.integral_sub hint1 hint3]
        exact intervalIntegral.integral_congr fun τ _ => by push_cast; ring
      linear_combination -hsub_eq
    rw [hsplit_int]
    have hH_norm : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), ‖H τ n‖ ≤ MH := fun τ hτ => by
      simpa [Real.rpow_zero] using (hHb τ hτ).norm_le n
    have hterm1 : ‖∫ τ in t₀..t, (((sM β (t' - τ) n - sM β (t - τ) n : ℝ) : ℂ) * H τ n)‖ ≤
        MH * |t' - t| := by
      have hbd : ∀ τ ∈ uIcc t₀ t,
          ‖(((sM β (t' - τ) n - sM β (t - τ) n : ℝ) : ℂ) * H τ n)‖ ≤ |t' - t| * MH := by
        intro τ hτ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlip := hsinMult_lip (t' - τ) (t - τ) n
        rw [show (t' - τ) - (t - τ) = t' - t by ring] at hlip
        exact mul_le_mul hlip (hH_norm τ (hsub_t0t hτ)) (norm_nonneg _) (abs_nonneg _)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := |t' - t| * MH)
        fun τ hτ => hbd τ (Set.uIoc_subset_uIcc hτ)
      have hdt0 : |t - t₀| ≤ 1 := by
        have hle_δ : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith [hδ1]
      calc ‖∫ τ in t₀..t, (((sM β (t' - τ) n - sM β (t - τ) n : ℝ) : ℂ) * H τ n)‖
          ≤ |t' - t| * MH * |t - t₀| := hle
        _ ≤ |t' - t| * MH * 1 := mul_le_mul_of_nonneg_left hdt0 (by positivity)
        _ = MH * |t' - t| := by ring
    have hterm2 : ‖∫ τ in t..t', ((sM β (t' - τ) n : ℝ) : ℂ) * H τ n‖ ≤ MH * |t' - t| := by
      have hbd : ∀ τ ∈ uIcc t t', ‖((sM β (t' - τ) n : ℝ) : ℂ) * H τ n‖ ≤ MH := by
        intro τ hτ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hτm := hsub_tt' hτ
        have hlen : |t' - τ| ≤ 1 := abs_le.mpr ⟨by linarith [ht'.1, hτm.2, hδ1], by linarith [ht'.2, hτm.1, hδ1]⟩
        have hsm1 : |sM β (t' - τ) n| ≤ 1 := (hsinMult_abs (t' - τ) n).trans hlen
        exact (mul_le_mul hsm1 (hH_norm τ hτm) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := MH)
        fun τ hτ => hbd τ (Set.uIoc_subset_uIcc hτ)
      exact hle.trans_eq (by rw [abs_sub_comm])
    calc ‖-(∫ τ in t₀..t, (((sM β (t' - τ) n - sM β (t - τ) n : ℝ) : ℂ) * H τ n)) -
            (∫ τ in t..t', ((sM β (t' - τ) n : ℝ) : ℂ) * H τ n)‖
        ≤ ‖-(∫ τ in t₀..t, (((sM β (t' - τ) n - sM β (t - τ) n : ℝ) : ℂ) * H τ n))‖ +
            ‖∫ τ in t..t', ((sM β (t' - τ) n : ℝ) : ℂ) * H τ n‖ := norm_sub_le _ _
      _ = ‖∫ τ in t₀..t, (((sM β (t' - τ) n - sM β (t - τ) n : ℝ) : ℂ) * H τ n)‖ +
            ‖∫ τ in t..t', ((sM β (t' - τ) n : ℝ) : ℂ) * H τ n‖ := by rw [norm_neg]
      _ ≤ MH * |t' - t| + MH * |t' - t| := add_le_add hterm1 hterm2
      _ = 2 * MH * |t' - t| := by ring
  have hmode_tail : ∀ (s : ℝ), s ∈ Icc (t₀ - δ) (t₀ + δ) → ∀ n : ℤ,
      wb n ^ (2 * β) * ‖dHat β t₀ H s n‖ ^ 2 ≤ 4 * c n := by
    intro s hs n
    have hsub_s : uIcc t₀ s ⊆ Icc (t₀ - δ) (t₀ + δ) := by
      intro τ hτ
      rcases le_total t₀ s with hle | hge
      · rw [uIcc_of_le hle] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans hs.2⟩
      · rw [uIcc_of_ge hge] at hτ; exact ⟨hs.1.trans hτ.1, by linarith [hτ.2]⟩
    have hbr : wb n ^ (2 * β) = (wb n ^ β) ^ 2 := by
      rw [← Real.rpow_natCast (wb n ^ β) 2, ← Real.rpow_mul (wb_pos n).le]
      congr 1; push_cast; ring
    have hcore : ∀ (p q : ℝ), p ≤ q → Icc p q ⊆ Icc (t₀ - δ) (t₀ + δ) →
        wb n ^ (2 * β) *
          ‖∫ τ in p..q, ((sM β (s - τ) n : ℝ) : ℂ) * H τ n‖ ^ 2 ≤ 4 * c n := by
      intro p q hpq hpq_sub
      have hsub_u : uIcc p q ⊆ Icc (t₀ - δ) (t₀ + δ) := by rwa [uIcc_of_le hpq]
      have hwbp : 0 < wb n ^ β := Real.rpow_pos_of_pos (wb_pos n) β
      have hnorm : wb n ^ β *
          ‖∫ τ in p..q, ((sM β (s - τ) n : ℝ) : ℂ) * H τ n‖ ≤ 2 * ∫ τ in p..q, ‖H τ n‖ := by
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun τ => ((sM β (s - τ) n : ℝ) : ℂ) * H τ n) hpq
        have hprod_c : ContinuousOn (fun τ => ((sM β (s - τ) n : ℝ) : ℂ) * H τ n) (Icc (t₀ - δ) (t₀ + δ)) :=
          (hsm_cont s n).mul (hHc n)
        have hnorm_c : ContinuousOn (fun τ => ‖((sM β (s - τ) n : ℝ) : ℂ) * H τ n‖) (Icc (t₀ - δ) (t₀ + δ)) :=
          hprod_c.norm
        have hrhs_c : ContinuousOn (fun τ => (2 / wb n ^ β) * ‖H τ n‖)
            (Icc (t₀ - δ) (t₀ + δ)) := continuousOn_const.mul (hHc n).norm
        have h2 : ∫ τ in p..q, ‖((sM β (s - τ) n : ℝ) : ℂ) * H τ n‖ ≤
            ∫ τ in p..q, (2 / wb n ^ β) * ‖H τ n‖ := by
          refine intervalIntegral.integral_mono_on hpq
            (hnorm_c.mono hsub_u).intervalIntegrable
            (hrhs_c.mono hsub_u).intervalIntegrable fun τ hτ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hτm := hpq_sub hτ
          have hst : |s - τ| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, hτm.2, hδ1], by linarith [hs.2, hτm.1, hδ1]⟩
          have hsm := asm_le hβ0 hβ1 hst n
          have hle : |sM β (s - τ) n| ≤ 2 / wb n ^ β :=
            (le_div_iff₀ hwbp).mpr (by linarith)
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        rw [intervalIntegral.integral_const_mul] at h2
        have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) hwbp.le
        have hrew : wb n ^ β *
            (2 / wb n ^ β * ∫ τ in p..q, ‖H τ n‖) =
            2 * ∫ τ in p..q, ‖H τ n‖ := by field_simp [hwbp.ne']
        rwa [hrew] at hmul
      have hcs := int_cs hpq
        (f := fun _ => (1 : ℝ)) (g := fun τ => ‖H τ n‖) continuousOn_const ((hHc n).norm.mono hsub_u)
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
      have hint_nn : 0 ≤ ∫ τ in p..q, ‖H τ n‖ ^ 2 := intervalIntegral.integral_nonneg hpq fun _ _ => sq_nonneg _
      have hcs_sq : (∫ τ in p..q, ‖H τ n‖) ^ 2 ≤ (q - p) * ∫ τ in p..q, ‖H τ n‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (intervalIntegral.integral_nonneg hpq fun _ _ => norm_nonneg _) hcs 2
        rwa [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hpq), Real.sq_sqrt hint_nn] at h1
      have hqp_le : q - p ≤ 1 := by
        have hp_mem := hpq_sub ⟨le_rfl, hpq⟩
        have hq_mem := hpq_sub ⟨hpq, le_rfl⟩
        linarith [hp_mem.1, hq_mem.2, hδ1]
      have hnorm_sq : ContinuousOn (fun τ => ‖H τ n‖ ^ 2) (Icc (t₀ - δ) (t₀ + δ)) := (hHc n).norm.pow 2
      have hint_le_c : ∫ τ in p..q, ‖H τ n‖ ^ 2 ≤ c n := by
        dsimp only [c]
        have hp_mem := hpq_sub ⟨le_rfl, hpq⟩
        have hq_mem := hpq_sub ⟨hpq, le_rfl⟩
        have hi1 : IntervalIntegrable (fun τ => ‖H τ n‖ ^ 2) volume (t₀ - δ) p :=
          (hnorm_sq.mono (by
            rw [uIcc_of_le hp_mem.1]; exact fun τ hτ => ⟨hτ.1, hτ.2.trans hp_mem.2⟩)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun τ => ‖H τ n‖ ^ 2) volume p q :=
          (hnorm_sq.mono hsub_u).intervalIntegrable
        have hi3 : IntervalIntegrable (fun τ => ‖H τ n‖ ^ 2) volume q (t₀ + δ) :=
          (hnorm_sq.mono (by
            rw [uIcc_of_le hq_mem.2]; exact fun τ hτ => ⟨hq_mem.1.trans hτ.1, hτ.2⟩)).intervalIntegrable
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
        have hnn1 : 0 ≤ ∫ τ in (t₀ - δ)..p, ‖H τ n‖ ^ 2 := intervalIntegral.integral_nonneg hp_mem.1 fun _ _ => sq_nonneg _
        have hnn3 : 0 ≤ ∫ τ in q..(t₀ + δ), ‖H τ n‖ ^ 2 := intervalIntegral.integral_nonneg hq_mem.2 fun _ _ => sq_nonneg _
        linarith
      have hsq := pow_le_pow_left₀ (mul_nonneg hwbp.le (norm_nonneg _)) hnorm 2
      rw [mul_pow, mul_pow, ← hbr] at hsq
      calc wb n ^ (2 * β) *
            ‖∫ τ in p..q, ((sM β (s - τ) n : ℝ) : ℂ) * H τ n‖ ^ 2
          ≤ 2 ^ 2 * (∫ τ in p..q, ‖H τ n‖) ^ 2 := hsq
        _ ≤ 4 * ((q - p) * ∫ τ in p..q, ‖H τ n‖ ^ 2) := by linarith
        _ ≤ 4 * (1 * c n) := by nlinarith
        _ = 4 * c n := by ring
    unfold dHat
    rw [norm_neg]
    rcases le_total t₀ s with hle | hge
    · exact hcore t₀ s hle (by rwa [uIcc_of_le hle] at hsub_s)
    · rw [intervalIntegral.integral_symm s t₀, norm_neg]
      exact hcore s t₀ hge (by rwa [uIcc_of_ge hge] at hsub_s)
  set W : ℝ := S.sum (fun n => wb n ^ (2 * β)) + 1
  have hWpos : 0 < W := by
    have : 0 ≤ S.sum (fun n => wb n ^ (2 * β)) :=
      Finset.sum_nonneg fun n _ => Real.rpow_nonneg (wb_pos n).le _
    linarith
  let η : ℝ := ε / (2 * Real.sqrt W * (2 * MH + 1))
  have hηpos : 0 < η := by positivity
  refine ⟨η, hηpos, fun t' ht' hdt => ⟨hε.le, fun F => ?_⟩⟩
  have hsplit : F.sum (fun n => wb n ^ (2 * β) *
        ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ^ 2) =
      (F ∩ S).sum (fun n => wb n ^ (2 * β) *
        ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ^ 2) +
      (F \ S).sum (fun n => wb n ^ (2 * β) *
        ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ^ 2) := by
    rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter F S), Finset.sdiff_union_inter]
  rw [hsplit]
  have hpart1 : (F ∩ S).sum (fun n => wb n ^ (2 * β) *
      ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ^ 2) ≤ ε ^ 2 / 2 := by
    have hle1 : (F ∩ S).sum (fun n => wb n ^ (2 * β) *
          ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ^ 2) ≤
        (F ∩ S).sum (fun n => wb n ^ (2 * β) * (2 * MH * |t' - t|) ^ 2) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hmode_lip t' ht' n) 2) (Real.rpow_nonneg (wb_pos n).le _)
    have hle2 : (F ∩ S).sum (fun n => wb n ^ (2 * β)) ≤ W := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (s := F ∩ S) (t := S)
        (f := fun n => wb n ^ (2 * β))
        Finset.inter_subset_right fun n _ _ => Real.rpow_nonneg (wb_pos n).le _
      dsimp only [W]; linarith
    have hlip_le : 2 * MH * |t' - t| ≤ ε / (2 * Real.sqrt W) := by
      calc 2 * MH * |t' - t| ≤ (2 * MH + 1) * η := mul_le_mul (by linarith) hdt.le (abs_nonneg _) (by positivity)
        _ = ε / (2 * Real.sqrt W) := by
            dsimp only [η]
            have hne : (2 * MH + 1 : ℝ) ≠ 0 := by positivity
            have hne2 : Real.sqrt W ≠ 0 := by positivity
            field_simp [hne, hne2]
    calc (F ∩ S).sum (fun n => wb n ^ (2 * β) *
            ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ^ 2)
        ≤ (F ∩ S).sum (fun n => wb n ^ (2 * β)) * (2 * MH * |t' - t|) ^ 2 := by
          rwa [← Finset.sum_mul] at hle1
      _ ≤ W * (ε / (2 * Real.sqrt W)) ^ 2 :=
          mul_le_mul hle2 (pow_le_pow_left₀ (by positivity) hlip_le 2) (sq_nonneg _) hWpos.le
      _ = ε ^ 2 / 4 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hWpos.le]
          field_simp [hWpos.ne']; ring
      _ ≤ ε ^ 2 / 2 := by nlinarith
  have hpart2 : (F \ S).sum (fun n => wb n ^ (2 * β) *
      ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ^ 2) ≤ ε ^ 2 / 2 := by
    have hle1 : (F \ S).sum (fun n => wb n ^ (2 * β) *
          ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ^ 2) ≤ 16 * (F \ S).sum c := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hsq : ‖dHat β t₀ H t' n - dHat β t₀ H t n‖ ^ 2 ≤
          2 * ‖dHat β t₀ H t' n‖ ^ 2 + 2 * ‖dHat β t₀ H t n‖ ^ 2 := by
        have htri := norm_sub_le (dHat β t₀ H t' n) (dHat β t₀ H t n)
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 := sq_nonneg (‖dHat β t₀ H t' n‖ - ‖dHat β t₀ H t n‖)
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (wb_pos n).le (2 * β))
      have ht'c := hmode_tail t' ht' n
      have htc := hmode_tail t ht n
      linarith
    have := htail (F \ S) Finset.sdiff_disjoint
    nlinarith [sq_nonneg ε]
  linarith
private noncomputable def pHat (β t₀ : ℝ) (a b : ℤ → ℂ) (zHat : ℝ → ℤ → ℂ) : ℕ → ℝ → ℤ → ℂ
  | 0 => lHat β t₀ a b
  | m + 1 => fun t n =>
      lHat β t₀ a b t n +
        dHat β t₀ (fun τ k =>
          conv3 (fun j => zHat τ j + pHat β t₀ a b zHat m τ j)
            (fun j => zHat τ j + pHat β t₀ a b zHat m τ j)
            (fun j => zHat τ j + pHat β t₀ a b zHat m τ j) k) t n
private noncomputable def sHat (β t₀ : ℝ) (a b : ℤ → ℂ) (zHat : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  limUnder atTop (fun m => pHat β t₀ a b zHat m t n)
private lemma pH_inv {β t₀ δ Ma Mb Mz : ℝ} (hβ : 1 / 3 ≤ β) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_small : 12 * δ * C_tri * (Mz + (2 * (Ma + 2 * Mb) + 1)) ^ 3 ≤ 1)
    {a b : ℤ → ℂ} {zHat : ℝ → ℤ → ℂ}
    (ha : SB β Ma a) (hb : SB 0 Mb b)
    (haconj : ∀ n, a (-n) = starRingEnd ℂ (a n)) (hbconj : ∀ n, b (-n) = starRingEnd ℂ (b n))
    (hz_cont : SC β (t₀ - δ) (t₀ + δ) zHat)
    (hz_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), SB β Mz (zHat t))
    (hz_conj : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n, zHat t (-n) = starRingEnd ℂ (zHat t n)) :
    ∀ m : ℕ,
      SC β (t₀ - δ) (t₀ + δ) (pHat β t₀ a b zHat m) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        SB β (2 * (Ma + 2 * Mb) + 1) (pHat β t₀ a b zHat m t)) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n,
        pHat β t₀ a b zHat m t (-n) = starRingEnd ℂ (pHat β t₀ a b zHat m t n)) := by
  have hβ0 : 0 < β := by linarith
  have hMz0 : 0 ≤ Mz := (hz_bd t₀ ⟨by linarith, by linarith⟩).1
  set R_ball : ℝ := 2 * (Ma + 2 * Mb) + 1
  set R_tot : ℝ := Mz + R_ball
  have hRball1 : 1 ≤ R_ball := by have := ha.1; have := hb.1; dsimp [R_ball]; linarith
  have hRtot1 : 1 ≤ R_tot := by dsimp [R_tot]; linarith
  have hlin_cont : SC β (t₀ - δ) (t₀ + δ) (lHat β t₀ a b) :=
    lH_cont hβ0 hβ1 hδ0 (by linarith) ha hb
  have hlin_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), SB β (Ma + 2 * Mb) (lHat β t₀ a b t) :=
    fun t ht => lH_sb hβ0 hβ1 (by linarith) ha (by simpa using hb) ht
  intro m
  induction m with
  | zero =>
    refine ⟨hlin_cont, fun t ht => (hlin_bd t ht).mono_M (by have := ha.1; have := hb.1; dsimp [R_ball]; linarith),
      fun t _ n => linWaveHat_conj β t₀ haconj hbconj t n⟩
  | succ m ih =>
    rcases ih with ⟨hm_cont, hm_bd, hm_conj⟩
    let w : ℝ → ℤ → ℂ := fun τ j => zHat τ j + pHat β t₀ a b zHat m τ j
    let H : ℝ → ℤ → ℂ := fun τ k => conv3 (w τ) (w τ) (w τ) k
    have hw_cont : SC β (t₀ - δ) (t₀ + δ) w := hz_cont.add hm_cont
    have hw_bd : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB β R_tot (w τ) :=
      fun τ hτ => (hz_bd τ hτ).add (hm_bd τ hτ)
    have hHc : ∀ k, ContinuousOn (fun τ => H τ k) (Icc (t₀ - δ) (t₀ + δ)) :=
      fun k => hw_cont.c3_cont hβ hw_bd k
    have hHb : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB 0 (C_tri * R_tot ^ 3) (H τ) := by
      intro τ hτ
      have hw13 := (hw_bd τ hτ).mono_σ hβ
      have hc3 := c3_sb hw13 hw13 hw13
      have hpow : C_tri * R_tot * R_tot * R_tot = C_tri * R_tot ^ 3 := by ring
      rwa [hpow] at hc3
    have hHconj : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), ∀ k, H τ (-k) = starRingEnd ℂ (H τ k) := by
      intro τ hτ k
      have hw13 := (hw_bd τ hτ).mono_σ hβ
      have hw_c : ∀ j, w τ (-j) = starRingEnd ℂ (w τ j) := fun j => by
        dsimp only [w]; rw [hz_conj τ hτ j, hm_conj τ hτ j, map_add]
      exact conv3_conj hw13 hw13 hw13 hw_c hw_c hw_c k
    have hduh_cont : SC β (t₀ - δ) (t₀ + δ) (dHat β t₀ H) :=
      dH_cont hβ0 hβ1 hδ0 hδ1 (by have := C_tri_pos; positivity) hHc hHb
    have hduh_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        SB β (2 * δ * (C_tri * R_tot ^ 3)) (dHat β t₀ H t) := fun t ht =>
      dH_c (σ := β) (M := C_tri * R_tot ^ 3) hβ0 hβ1 hδ0 hδ1
        (by have := C_tri_pos; positivity) hHc (fun τ hτ => by simpa [sub_self] using hHb τ hτ) ht
    have htot_le : (Ma + 2 * Mb) + 2 * δ * (C_tri * R_tot ^ 3) ≤ R_ball := by
      have : 2 * δ * (C_tri * R_tot ^ 3) ≤ 1 / 6 := by linarith
      have := ha.1; have := hb.1
      dsimp [R_ball]; linarith
    refine ⟨hlin_cont.add hduh_cont, fun t ht => ((hlin_bd t ht).add (hduh_bd t ht)).mono_M htot_le, fun t ht n => ?_⟩
    change lHat β t₀ a b t (-n) + dHat β t₀ H t (-n) =
      starRingEnd ℂ (lHat β t₀ a b t n + dHat β t₀ H t n)
    rw [linWaveHat_conj β t₀ haconj hbconj t n, dH_conj ⟨by linarith, by linarith⟩ hHc hHconj ht n, map_add]
private lemma pH_step {β t₀ δ Ma Mb Mz : ℝ} (hβ : 1 / 3 ≤ β) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_small : 12 * δ * C_tri * (Mz + (2 * (Ma + 2 * Mb) + 1)) ^ 3 ≤ 1)
    {a b : ℤ → ℂ} {zHat : ℝ → ℤ → ℂ}
    (ha : SB β Ma a) (hb : SB 0 Mb b)
    (haconj : ∀ n, a (-n) = starRingEnd ℂ (a n)) (hbconj : ∀ n, b (-n) = starRingEnd ℂ (b n))
    (hz_cont : SC β (t₀ - δ) (t₀ + δ) zHat)
    (hz_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), SB β Mz (zHat t))
    (hz_conj : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n, zHat t (-n) = starRingEnd ℂ (zHat t n)) :
    ∀ m : ℕ, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB β ((1 / 2 : ℝ) ^ m * (2 * (Ma + 2 * Mb) + 1))
        (fun n => pHat β t₀ a b zHat (m + 1) t n - pHat β t₀ a b zHat m t n) := by
  have hβ0 : 0 < β := by linarith
  have hMz0 : 0 ≤ Mz := (hz_bd t₀ ⟨by linarith, by linarith⟩).1
  set R_ball : ℝ := 2 * (Ma + 2 * Mb) + 1
  set R_tot : ℝ := Mz + R_ball
  have hRball1 : 1 ≤ R_ball := by have := ha.1; have := hb.1; dsimp [R_ball]; linarith
  have hRtot1 : 1 ≤ R_tot := by dsimp [R_tot]; linarith
  have hinv := pH_inv hβ hβ1 hδ0 hδ1 hδ_small ha hb haconj hbconj hz_cont hz_bd hz_conj
  intro m
  induction m with
  | zero =>
    intro t ht
    let w0 : ℝ → ℤ → ℂ := fun τ j => zHat τ j + pHat β t₀ a b zHat 0 τ j
    let H0 : ℝ → ℤ → ℂ := fun τ k => conv3 (w0 τ) (w0 τ) (w0 τ) k
    have hw0_cont : SC β (t₀ - δ) (t₀ + δ) w0 := hz_cont.add (hinv 0).1
    have hw0_bd : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB β R_tot (w0 τ) :=
      fun τ hτ => (hz_bd τ hτ).add ((hinv 0).2.1 τ hτ)
    have hH0c : ∀ k, ContinuousOn (fun τ => H0 τ k) (Icc (t₀ - δ) (t₀ + δ)) :=
      fun k => hw0_cont.c3_cont hβ hw0_bd k
    have hH0b : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB 0 (C_tri * R_tot ^ 3) (H0 τ) := by
      intro τ hτ
      have hw13 := (hw0_bd τ hτ).mono_σ hβ
      have hc3 := c3_sb hw13 hw13 hw13
      rwa [show C_tri * R_tot * R_tot * R_tot = C_tri * R_tot ^ 3 by ring] at hc3
    have hduh := dH_c (σ := β) (M := C_tri * R_tot ^ 3) hβ0 hβ1 hδ0 hδ1
      (by have := C_tri_pos; positivity) hH0c (fun τ hτ => by simpa [sub_self] using hH0b τ hτ) ht
    have heq : (fun n => pHat β t₀ a b zHat 1 t n - pHat β t₀ a b zHat 0 t n) =
        dHat β t₀ H0 t := by
      ext n; simp [pHat, H0, w0]
    rw [heq]
    refine hduh.mono_M ?_
    simp only [pow_zero, one_mul]
    linarith
  | succ m ih =>
    intro t ht
    let w1 : ℝ → ℤ → ℂ := fun τ j => zHat τ j + pHat β t₀ a b zHat (m + 1) τ j
    let w0 : ℝ → ℤ → ℂ := fun τ j => zHat τ j + pHat β t₀ a b zHat m τ j
    let H1 : ℝ → ℤ → ℂ := fun τ k => conv3 (w1 τ) (w1 τ) (w1 τ) k
    let H0 : ℝ → ℤ → ℂ := fun τ k => conv3 (w0 τ) (w0 τ) (w0 τ) k
    have hw1_cont : SC β (t₀ - δ) (t₀ + δ) w1 := hz_cont.add (hinv (m + 1)).1
    have hw0_cont : SC β (t₀ - δ) (t₀ + δ) w0 := hz_cont.add (hinv m).1
    have hw1_bd : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB β R_tot (w1 τ) :=
      fun τ hτ => (hz_bd τ hτ).add ((hinv (m + 1)).2.1 τ hτ)
    have hw0_bd : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB β R_tot (w0 τ) :=
      fun τ hτ => (hz_bd τ hτ).add ((hinv m).2.1 τ hτ)
    have hH1c : ∀ k, ContinuousOn (fun τ => H1 τ k) (Icc (t₀ - δ) (t₀ + δ)) :=
      fun k => hw1_cont.c3_cont hβ hw1_bd k
    have hH0c : ∀ k, ContinuousOn (fun τ => H0 τ k) (Icc (t₀ - δ) (t₀ + δ)) :=
      fun k => hw0_cont.c3_cont hβ hw0_bd k
    have hdiff_c : ∀ k, ContinuousOn (fun τ => H1 τ k - H0 τ k) (Icc (t₀ - δ) (t₀ + δ)) :=
      fun k => (hH1c k).sub (hH0c k)
    have hdiff_b : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ),
        SB 0 (3 * C_tri * R_tot ^ 2 * ((1 / 2 : ℝ) ^ m * R_ball)) (fun k => H1 τ k - H0 τ k) := by
      intro τ hτ
      have hdw : SB β ((1 / 2 : ℝ) ^ m * R_ball) (fun j => w1 τ j - w0 τ j) := by
        have heq : (fun j => w1 τ j - w0 τ j) =
            fun j => pHat β t₀ a b zHat (m + 1) τ j - pHat β t₀ a b zHat m τ j := by
          ext j; dsimp only [w1, w0]; ring
        rw [heq]; exact ih τ hτ
      exact c3_sub hβ (hw1_bd τ hτ) (hw0_bd τ hτ) hdw
    have hduh := dH_c (σ := β) (M := 3 * C_tri * R_tot ^ 2 * ((1 / 2 : ℝ) ^ m * R_ball))
      hβ0 hβ1 hδ0 hδ1 (by have := C_tri_pos; positivity) hdiff_c (fun τ hτ => by simpa [sub_self] using hdiff_b τ hτ) ht
    have heq : (fun n => pHat β t₀ a b zHat (m + 2) t n - pHat β t₀ a b zHat (m + 1) t n) =
        dHat β t₀ (fun τ k => H1 τ k - H0 τ k) t := by
      ext n
      have hsub_d := dH_sub (β := β) (t₀ := t₀) ⟨by linarith, by linarith⟩ hH1c hH0c ht n
      change (lHat β t₀ a b t n + dHat β t₀ H1 t n) -
          (lHat β t₀ a b t n + dHat β t₀ H0 t n) = _
      rw [add_sub_add_left_eq_sub, hsub_d]
    rw [heq]
    refine hduh.mono_M ?_
    have hR23 : R_tot ^ 2 ≤ R_tot ^ 3 := by nlinarith
    have hfac : 2 * δ * (3 * C_tri * R_tot ^ 2) ≤ 1 / 2 := by
      have h1 : 6 * δ * C_tri * R_tot ^ 2 ≤ 6 * δ * C_tri * R_tot ^ 3 :=
        mul_le_mul_of_nonneg_left hR23 (by have := C_tri_pos; positivity)
      linarith
    have hpow : (1 / 2 : ℝ) ^ (m + 1) * R_ball = (1 / 2) * ((1 / 2 : ℝ) ^ m * R_ball) := by rw [pow_succ']; ring
    rw [hpow]
    calc 2 * δ * (3 * C_tri * R_tot ^ 2 * ((1 / 2 : ℝ) ^ m * R_ball))
        = (2 * δ * (3 * C_tri * R_tot ^ 2)) * ((1 / 2 : ℝ) ^ m * R_ball) := by ring
      _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ m * R_ball) := mul_le_mul_of_nonneg_right hfac (by positivity)
private lemma pH_sub {β t₀ δ Ma Mb Mz : ℝ} (hβ : 1 / 3 ≤ β) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_small : 12 * δ * C_tri * (Mz + (2 * (Ma + 2 * Mb) + 1)) ^ 3 ≤ 1)
    {a b : ℤ → ℂ} {zHat : ℝ → ℤ → ℂ}
    (ha : SB β Ma a) (hb : SB 0 Mb b)
    (haconj : ∀ n, a (-n) = starRingEnd ℂ (a n)) (hbconj : ∀ n, b (-n) = starRingEnd ℂ (b n))
    (hz_cont : SC β (t₀ - δ) (t₀ + δ) zHat)
    (hz_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), SB β Mz (zHat t))
    (hz_conj : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n, zHat t (-n) = starRingEnd ℂ (zHat t n))
    {m k : ℕ} (hmk : m ≤ k) {t : ℝ} (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) :
    SB β (2 * (1 / 2 : ℝ) ^ m * (2 * (Ma + 2 * Mb) + 1))
      (fun n => pHat β t₀ a b zHat k t n - pHat β t₀ a b zHat m t n) := by
  have hstep := pH_step hβ hβ1 hδ0 hδ1 hδ_small ha hb haconj hbconj hz_cont hz_bd hz_conj
  set R_ball : ℝ := 2 * (Ma + 2 * Mb) + 1
  have hRball0 : 0 ≤ R_ball := by have := ha.1; have := hb.1; dsimp [R_ball]; linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  have hgeom : ∀ d : ℕ, SB β ((2 - 2 * (1 / 2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ m * R_ball)
      (fun n => pHat β t₀ a b zHat (m + d) t n - pHat β t₀ a b zHat m t n) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero, pow_zero, mul_one, sub_self, zero_mul, sub_self]
      exact SB.zero (σ := β) le_rfl
    | succ d ih =>
      have hadd := ih.add (hstep (m + d) t ht)
      have heq : (fun n => (pHat β t₀ a b zHat (m + d) t n - pHat β t₀ a b zHat m t n) +
            (pHat β t₀ a b zHat (m + d + 1) t n - pHat β t₀ a b zHat (m + d) t n)) =
          fun n => pHat β t₀ a b zHat (m + (d + 1)) t n - pHat β t₀ a b zHat m t n := by
        ext n; rw [Nat.add_assoc]; ring
      rw [heq] at hadd
      refine hadd.mono_M ?_
      rw [pow_add, pow_succ]
      ring_nf; linarith
  refine (hgeom d).mono_M ?_
  have : 0 ≤ 2 * (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m * R_ball := by positivity
  linarith
private lemma sH_prop {β t₀ δ Ma Mb Mz : ℝ} (hβ : 1 / 3 ≤ β) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_small : 12 * δ * C_tri * (Mz + (2 * (Ma + 2 * Mb) + 1)) ^ 3 ≤ 1)
    {a b : ℤ → ℂ} {zHat : ℝ → ℤ → ℂ}
    (ha : SB β Ma a) (hb : SB 0 Mb b)
    (haconj : ∀ n, a (-n) = starRingEnd ℂ (a n)) (hbconj : ∀ n, b (-n) = starRingEnd ℂ (b n))
    (hz_cont : SC β (t₀ - δ) (t₀ + δ) zHat)
    (hz_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), SB β Mz (zHat t))
    (hz_conj : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n, zHat t (-n) = starRingEnd ℂ (zHat t n)) :
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n,
      Tendsto (fun m => pHat β t₀ a b zHat m t n) atTop
        (nhds (sHat β t₀ a b zHat t n))) ∧
    SC β (t₀ - δ) (t₀ + δ) (sHat β t₀ a b zHat) ∧
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB β (2 * (Ma + 2 * Mb) + 1) (sHat β t₀ a b zHat t)) ∧
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n,
      sHat β t₀ a b zHat t (-n) = starRingEnd ℂ (sHat β t₀ a b zHat t n)) ∧
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n,
      sHat β t₀ a b zHat t n = lHat β t₀ a b t n +
        dHat β t₀ (fun τ k =>
          conv3 (fun j => zHat τ j + sHat β t₀ a b zHat τ j)
            (fun j => zHat τ j + sHat β t₀ a b zHat τ j)
            (fun j => zHat τ j + sHat β t₀ a b zHat τ j) k) t n) := by
  have hβ0 : 0 < β := by linarith
  have hMz0 : 0 ≤ Mz := (hz_bd t₀ ⟨by linarith, by linarith⟩).1
  set R_ball : ℝ := 2 * (Ma + 2 * Mb) + 1
  set R_tot : ℝ := Mz + R_ball
  have hRball1 : 1 ≤ R_ball := by have := ha.1; have := hb.1; dsimp [R_ball]; linarith
  have hinv := pH_inv hβ hβ1 hδ0 hδ1 hδ_small ha hb haconj hbconj hz_cont hz_bd hz_conj
  have hsub_bd := fun {m k : ℕ} (hmk : m ≤ k) {t : ℝ} (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) =>
    pH_sub hβ hβ1 hδ0 hδ1 hδ_small ha hb haconj hbconj hz_cont hz_bd hz_conj hmk ht
  have htend : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n,
      Tendsto (fun m => pHat β t₀ a b zHat m t n) atTop
        (nhds (sHat β t₀ a b zHat t n)) := by
    intro t ht n
    have hcauchy : CauchySeq (fun m => pHat β t₀ a b zHat m t n) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hten : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m * R_ball) atTop (nhds 0) := by
        have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        simpa using (h0.const_mul 2).mul_const R_ball
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hten ε hε)
      refine ⟨N, fun k hk m hm => ?_⟩
      rw [dist_eq_norm]
      have hwb1 : 1 ≤ wb n ^ β :=
        Real.one_le_rpow (wb_ge1 n) hβ0.le
      rcases le_total m k with hmk | hkm
      · have h1 := (hsub_bd hmk ht).norm_le n
        have h2 : 2 * (1 / 2 : ℝ) ^ m * R_ball / wb n ^ β ≤
            2 * (1 / 2 : ℝ) ^ m * R_ball := div_le_self (by positivity) hwb1
        have h3 := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
        exact (h1.trans h2).trans_lt h3
      · rw [norm_sub_rev]
        have h1 := (hsub_bd hkm ht).norm_le n
        have h2 : 2 * (1 / 2 : ℝ) ^ k * R_ball / wb n ^ β ≤
            2 * (1 / 2 : ℝ) ^ k * R_ball := div_le_self (by positivity) hwb1
        have h3 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
        exact (h1.trans h2).trans_lt h3
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have heq : sHat β t₀ a b zHat t n = L := hL.limUnder_eq
    rwa [heq]
  have htail_bd : ∀ m : ℕ, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB β (2 * (1 / 2 : ℝ) ^ m * R_ball)
        (fun n => sHat β t₀ a b zHat t n - pHat β t₀ a b zHat m t n) := by
    intro m t ht
    refine SB.of_tendsto (M := 2 * (1 / 2 : ℝ) ^ m * R_ball)
      (p_seq := fun k n => pHat β t₀ a b zHat (k + m) t n - pHat β t₀ a b zHat m t n)
      (by positivity) (fun k => hsub_bd (Nat.le_add_left m k) ht) (fun n => ?_)
    have hshift := (htend t ht n).comp (Filter.tendsto_add_atTop_nat m)
    exact hshift.sub tendsto_const_nhds
  have hsol_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), SB β R_ball (sHat β t₀ a b zHat t) :=
    fun t ht => SB.of_tendsto (by positivity) (fun m => (hinv m).2.1 t ht) (fun n => htend t ht n)
  have hsol_cont : SC β (t₀ - δ) (t₀ + δ) (sHat β t₀ a b zHat) := by
    intro t ht ε hε
    have hten : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m * R_ball) atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using (h0.const_mul 2).mul_const R_ball
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hten (ε / 3) (by positivity))
    have hm_le : 2 * (1 / 2 : ℝ) ^ m * R_ball ≤ ε / 3 := by
      have := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le
    obtain ⟨η, hη, hmc⟩ := (hinv m).1 t ht (ε / 3) (by positivity)
    refine ⟨η, hη, fun t' ht' hdt => ?_⟩
    have h1 := (htail_bd m t' ht').mono_M hm_le
    have h2 := hmc t' ht' hdt
    have h3 := (htail_bd m t ht).neg.mono_M hm_le
    have hsum := (h1.add h2).add h3
    have heq : (fun n => (sHat β t₀ a b zHat t' n - pHat β t₀ a b zHat m t' n) +
          (pHat β t₀ a b zHat m t' n - pHat β t₀ a b zHat m t n) +
          -(sHat β t₀ a b zHat t n - pHat β t₀ a b zHat m t n)) =
        fun n => sHat β t₀ a b zHat t' n - sHat β t₀ a b zHat t n := by ext n; ring
    rw [heq] at hsum
    exact hsum.mono_M (by linarith)
  have hsol_conj : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n,
      sHat β t₀ a b zHat t (-n) = starRingEnd ℂ (sHat β t₀ a b zHat t n) := by
    intro t ht n
    have h1 := htend t ht (-n)
    have h2 : Tendsto (fun m => starRingEnd ℂ (pHat β t₀ a b zHat m t n)) atTop
        (nhds (starRingEnd ℂ (sHat β t₀ a b zHat t n))) :=
      (Complex.conjCLE.continuous.tendsto _).comp (htend t ht n)
    have heq : (fun m => pHat β t₀ a b zHat m t (-n)) =
        fun m => starRingEnd ℂ (pHat β t₀ a b zHat m t n) := by
      ext m; exact (hinv m).2.2 t ht n
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hsol_fp : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n,
      sHat β t₀ a b zHat t n = lHat β t₀ a b t n +
        dHat β t₀ (fun τ k =>
          conv3 (fun j => zHat τ j + sHat β t₀ a b zHat τ j)
            (fun j => zHat τ j + sHat β t₀ a b zHat τ j)
            (fun j => zHat τ j + sHat β t₀ a b zHat τ j) k) t n := by
    intro t ht n
    let wS : ℝ → ℤ → ℂ := fun τ j => zHat τ j + sHat β t₀ a b zHat τ j
    let HS : ℝ → ℤ → ℂ := fun τ k => conv3 (wS τ) (wS τ) (wS τ) k
    have hwS_cont : SC β (t₀ - δ) (t₀ + δ) wS := hz_cont.add hsol_cont
    have hwS_bd : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB β R_tot (wS τ) :=
      fun τ hτ => (hz_bd τ hτ).add (hsol_bd τ hτ)
    have hHSc : ∀ k, ContinuousOn (fun τ => HS τ k) (Icc (t₀ - δ) (t₀ + δ)) :=
      fun k => hwS_cont.c3_cont hβ hwS_bd k
    have h1 : Tendsto (fun m => pHat β t₀ a b zHat (m + 1) t n) atTop
        (nhds (sHat β t₀ a b zHat t n)) := (htend t ht n).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m => pHat β t₀ a b zHat (m + 1) t n) atTop
        (nhds (lHat β t₀ a b t n + dHat β t₀ HS t n)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hten : Tendsto (fun m : ℕ => 2 * δ * (3 * C_tri * R_tot ^ 2 * (2 * (1 / 2 : ℝ) ^ m * R_ball)))
          atTop (nhds 0) := by
        have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        have h1 := (((h0.const_mul 2).mul_const R_ball).const_mul (3 * C_tri * R_tot ^ 2)).const_mul (2 * δ)
        simp only [mul_zero, zero_mul] at h1
        exact h1
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hten ε hε
      refine ⟨N, fun m hm => ?_⟩
      let wm : ℝ → ℤ → ℂ := fun τ j => zHat τ j + pHat β t₀ a b zHat m τ j
      let Hm : ℝ → ℤ → ℂ := fun τ k => conv3 (wm τ) (wm τ) (wm τ) k
      have hwm_cont : SC β (t₀ - δ) (t₀ + δ) wm := hz_cont.add (hinv m).1
      have hwm_bd : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB β R_tot (wm τ) :=
        fun τ hτ => (hz_bd τ hτ).add ((hinv m).2.1 τ hτ)
      have hHmc : ∀ k, ContinuousOn (fun τ => Hm τ k) (Icc (t₀ - δ) (t₀ + δ)) :=
        fun k => hwm_cont.c3_cont hβ hwm_bd k
      have hdiff_c : ∀ k, ContinuousOn (fun τ => HS τ k - Hm τ k) (Icc (t₀ - δ) (t₀ + δ)) :=
        fun k => (hHSc k).sub (hHmc k)
      have hdiff_b : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ),
          SB 0 (3 * C_tri * R_tot ^ 2 * (2 * (1 / 2 : ℝ) ^ m * R_ball)) (fun k => HS τ k - Hm τ k) := by
        intro τ hτ
        have hdw : SB β (2 * (1 / 2 : ℝ) ^ m * R_ball) (fun j => wS τ j - wm τ j) := by
          have heq : (fun j => wS τ j - wm τ j) =
              fun j => sHat β t₀ a b zHat τ j - pHat β t₀ a b zHat m τ j := by
            ext j; dsimp only [wS, wm]; ring
          rw [heq]; exact htail_bd m τ hτ
        exact c3_sub hβ (hwS_bd τ hτ) (hwm_bd τ hτ) hdw
      have hduh := dH_c (σ := β) (M := 3 * C_tri * R_tot ^ 2 * (2 * (1 / 2 : ℝ) ^ m * R_ball))
        hβ0 hβ1 hδ0 hδ1 (by have := C_tri_pos; positivity) hdiff_c (fun τ hτ => by simpa [sub_self] using hdiff_b τ hτ) ht
      rw [dist_eq_norm, norm_sub_rev]
      have hsub_eq : (lHat β t₀ a b t n + dHat β t₀ HS t n) - pHat β t₀ a b zHat (m + 1) t n =
          dHat β t₀ (fun τ k => HS τ k - Hm τ k) t n := by
        change (lHat β t₀ a b t n + dHat β t₀ HS t n) -
            (lHat β t₀ a b t n + dHat β t₀ Hm t n) = _
        rw [add_sub_add_left_eq_sub, dH_sub ⟨by linarith, by linarith⟩ hHSc hHmc ht n]
      rw [hsub_eq]
      have hwb1 : 1 ≤ wb n ^ β := Real.one_le_rpow (wb_ge1 n) hβ0.le
      have hn := (hduh.norm_le n).trans (div_le_self (by have := C_tri_pos; positivity) hwb1)
      have hlt := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := C_tri_pos; positivity)] at hlt
      exact hn.trans_lt hlt
    exact tendsto_nhds_unique h1 h2
  exact ⟨htend, hsol_cont, hsol_bd, hsol_conj, hsol_fp⟩
private lemma sH_hi {β t₀ δ Ma Mb Mz Mak Mbk Mzk : ℝ} (k : ℕ)
    (hβ : 1 / 3 ≤ β) (hβ1 : β ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_small : 12 * δ * C_tri * (Mz + (2 * (Ma + 2 * Mb) + 1)) ^ 3 ≤ 1)
    {a b : ℤ → ℂ} {zHat : ℝ → ℤ → ℂ}
    (ha : SB β Ma a) (hb : SB 0 Mb b)
    (haconj : ∀ n, a (-n) = starRingEnd ℂ (a n)) (hbconj : ∀ n, b (-n) = starRingEnd ℂ (b n))
    (hz_cont : SC β (t₀ - δ) (t₀ + δ) zHat)
    (hz_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), SB β Mz (zHat t))
    (hz_conj : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n, zHat t (-n) = starRingEnd ℂ (zHat t n))
    (hak : SB ((k : ℝ) + β) Mak a) (hbk : SB (k : ℝ) Mbk b)
    (hzk : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), SB ((k : ℝ) + β) Mzk (zHat t)) :
    ∃ Bk : ℝ, 0 ≤ Bk ∧ ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB ((k : ℝ) + β) Bk (sHat β t₀ a b zHat t) := by
  have hβ0 : 0 < β := by linarith
  have hMz0 : 0 ≤ Mz := (hz_bd t₀ ⟨by linarith, by linarith⟩).1
  have hMzk0 : 0 ≤ Mzk := (hzk t₀ ⟨by linarith, by linarith⟩).1
  set R_ball : ℝ := 2 * (Ma + 2 * Mb) + 1
  set R_tot : ℝ := Mz + R_ball
  have hRball1 : 1 ≤ R_ball := by have := ha.1; have := hb.1; dsimp [R_ball]; linarith
  have hRtot1 : 1 ≤ R_tot := by dsimp [R_tot]; linarith
  have hinv := pH_inv hβ hβ1 hδ0 hδ1 hδ_small ha hb haconj hbconj hz_cont hz_bd hz_conj
  have hprops := sH_prop hβ hβ1 hδ0 hδ1 hδ_small ha hb haconj hbconj hz_cont hz_bd hz_conj
  set B : ℝ := 2 * (Mak + 2 * Mbk) + Mzk + 1
  have hBpos : 0 < B := by have := hak.1; have := hbk.1; dsimp [B]; linarith
  set Ck : ℝ := (3 : ℝ) ^ (k + 1) * C_tri * R_tot ^ 2
  have hCkpos : 0 < Ck := by have := C_tri_pos; positivity
  set Λ : ℝ := 32 * δ * Ck ^ 2 + 1
  have hΛpos : 0 < Λ := by positivity
  have hsqrt_le : Real.sqrt (2 * δ / Λ) * Ck ≤ 1 / 4 := by
    have hdiv : 2 * δ / Λ ≤ 1 / (16 * Ck ^ 2) := by
      rw [div_le_div_iff₀ hΛpos (by positivity)]
      dsimp only [Λ]
      nlinarith [hδ0]
    have hsq := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq hCkpos.le] at hsq
    calc Real.sqrt (2 * δ / Λ) * Ck ≤ (1 / (4 * Ck)) * Ck := mul_le_mul_of_nonneg_right hsq hCkpos.le
      _ = 1 / 4 := by field_simp [hCkpos.ne']
  have hlin_k : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB ((k : ℝ) + β) (Mak + 2 * Mbk) (lHat β t₀ a b t) := fun t ht =>
    lH_sb hβ0 hβ1 (by linarith) hak (by simpa [add_sub_cancel_right] using hbk) ht
  have hpic_k : ∀ m : ℕ, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB ((k : ℝ) + β) (B * Real.exp (Λ * |t - t₀|)) (pHat β t₀ a b zHat m t) := by
    intro m
    induction m with
    | zero =>
      intro t ht
      refine (hlin_k t ht).mono_M ?_
      have hexp1 : 1 ≤ Real.exp (Λ * |t - t₀|) := Real.one_le_exp (by positivity)
      have := hak.1; have := hbk.1
      calc Mak + 2 * Mbk ≤ B := by dsimp [B]; linarith
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * Real.exp (Λ * |t - t₀|) := mul_le_mul_of_nonneg_left hexp1 hBpos.le
    | succ m ih =>
      intro t ht
      let wm : ℝ → ℤ → ℂ := fun τ j => zHat τ j + pHat β t₀ a b zHat m τ j
      let Hm : ℝ → ℤ → ℂ := fun τ j => conv3 (wm τ) (wm τ) (wm τ) j
      have hwm_cont : SC β (t₀ - δ) (t₀ + δ) wm := hz_cont.add (hinv m).1
      have hwm_bd : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB β R_tot (wm τ) :=
        fun τ hτ => (hz_bd τ hτ).add ((hinv m).2.1 τ hτ)
      have hHmc : ∀ j, ContinuousOn (fun τ => Hm τ j) (Icc (t₀ - δ) (t₀ + δ)) :=
        fun j => hwm_cont.c3_cont hβ hwm_bd j
      have hHmb : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ),
          SB (k : ℝ) ((Ck * (Mzk + B)) * Real.exp (Λ * |τ - t₀|)) (Hm τ) := by
        intro τ hτ
        have hw13 := (hwm_bd τ hτ).mono_σ hβ
        have hexp1 : 1 ≤ Real.exp (Λ * |τ - t₀|) := Real.one_le_exp (by positivity)
        have hzk_e : SB ((k : ℝ) + β) (Mzk * Real.exp (Λ * |τ - t₀|)) (zHat τ) :=
          (hzk τ hτ).mono_M (le_mul_of_one_le_right hMzk0 hexp1)
        have hwk_e : SB ((k : ℝ) + 1 / 3) ((Mzk + B) * Real.exp (Λ * |τ - t₀|)) (wm τ) := by
          have h1 := (hzk_e.add (ih τ hτ)).mono_σ (by linarith : (k : ℝ) + 1 / 3 ≤ (k : ℝ) + β)
          rwa [← add_mul] at h1
        have htame := c3_tame k hw13 hw13 hw13 hwk_e hwk_e hwk_e
        refine htame.mono_M (le_of_eq ?_)
        dsimp only [Ck]; rw [pow_succ]; ring
      have hduh := dH_b (σ := (k : ℝ) + β) (M := Ck * (Mzk + B)) hβ0 hβ1 hδ0 hδ1
        (by positivity) hΛpos hHmc (fun τ hτ => by simpa [add_sub_cancel_right] using hHmb τ hτ) ht
      have hsum := (hlin_k t ht).add hduh
      refine hsum.mono_M ?_
      have hexp1 : 1 ≤ Real.exp (Λ * |t - t₀|) := Real.one_le_exp (by positivity)
      have hpart1 : Mak + 2 * Mbk ≤ (B / 2) * Real.exp (Λ * |t - t₀|) := by
        have := hak.1; have := hbk.1
        calc Mak + 2 * Mbk ≤ B / 2 := by dsimp [B]; linarith
          _ = (B / 2) * 1 := (mul_one _).symm
          _ ≤ (B / 2) * Real.exp (Λ * |t - t₀|) := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      have hpart2 : Real.sqrt (2 * δ / Λ) * (Ck * (Mzk + B)) * Real.exp (Λ * |t - t₀|) ≤
          (B / 2) * Real.exp (Λ * |t - t₀|) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hMzkB : Mzk + B ≤ 2 * B := by have := hak.1; have := hbk.1; dsimp [B]; linarith
        calc Real.sqrt (2 * δ / Λ) * (Ck * (Mzk + B))
            = (Real.sqrt (2 * δ / Λ) * Ck) * (Mzk + B) := by ring
          _ ≤ (1 / 4) * (2 * B) := mul_le_mul hsqrt_le hMzkB (by positivity) (by norm_num)
          _ = B / 2 := by ring
      linarith
  refine ⟨B * Real.exp (Λ * δ), by positivity, fun t ht => ?_⟩
  refine SB.of_tendsto (by positivity) (fun m => (hpic_k m t ht).mono_M ?_) (fun n => hprops.1 t ht n)
  have habs : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hΛpos.le)) hBpos.le
private lemma sH_uniq {β a b t₀ Mv Mz : ℝ} (hβ : 1 / 3 ≤ β) (hβ1 : β ≤ 1)
    (ht0 : t₀ ∈ Icc a b)
    {a₀ b₀ : ℤ → ℂ} {zHat v₁ v₂ : ℝ → ℤ → ℂ}
    (hz_cont : SC β a b zHat)
    (hz_bd : ∀ t ∈ Icc a b, SB β Mz (zHat t))
    (hv1_cont : SC β a b v₁) (hv2_cont : SC β a b v₂)
    (hv1_bd : ∀ t ∈ Icc a b, SB β Mv (v₁ t))
    (hv2_bd : ∀ t ∈ Icc a b, SB β Mv (v₂ t))
    (hv1_eq : ∀ t ∈ Icc a b, ∀ n, v₁ t n = lHat β t₀ a₀ b₀ t n +
      dHat β t₀ (fun τ k => conv3 (fun j => zHat τ j + v₁ τ j)
        (fun j => zHat τ j + v₁ τ j) (fun j => zHat τ j + v₁ τ j) k) t n)
    (hv2_eq : ∀ t ∈ Icc a b, ∀ n, v₂ t n = lHat β t₀ a₀ b₀ t n +
      dHat β t₀ (fun τ k => conv3 (fun j => zHat τ j + v₂ τ j)
        (fun j => zHat τ j + v₂ τ j) (fun j => zHat τ j + v₂ τ j) k) t n) :
    ∀ t ∈ Icc a b, ∀ n, v₁ t n = v₂ t n := by
  have hβ0 : 0 < β := by linarith
  have hMz0 : 0 ≤ Mz := (hz_bd t₀ ht0).1
  have hMv0 : 0 ≤ Mv := (hv1_bd t₀ ht0).1
  set R : ℝ := max 1 (b - a)
  have hR1 : 1 ≤ R := le_max_left 1 (b - a)
  have hRba : b - a ≤ R := le_max_right 1 (b - a)
  let φ : ℝ → ℝ := fun t => ∑' n : ℤ, wb n ^ (2 * β) * ‖v₁ t n - v₂ t n‖ ^ 2
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    (hv1_cont.sub hv2_cont).co_sqn (fun t ht => (hv1_bd t ht).sub (hv2_bd t ht))
  have hφ_nn : ∀ t ∈ Icc a b, 0 ≤ φ t := fun t _ =>
    tsum_nonneg fun n => mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (sq_nonneg _)
  let w₁ : ℝ → ℤ → ℂ := fun τ j => zHat τ j + v₁ τ j
  let w₂ : ℝ → ℤ → ℂ := fun τ j => zHat τ j + v₂ τ j
  let H₁ : ℝ → ℤ → ℂ := fun τ k => conv3 (w₁ τ) (w₁ τ) (w₁ τ) k
  let H₂ : ℝ → ℤ → ℂ := fun τ k => conv3 (w₂ τ) (w₂ τ) (w₂ τ) k
  have hw1_bd : ∀ τ ∈ Icc a b, SB β (Mz + Mv) (w₁ τ) :=
    fun τ hτ => (hz_bd τ hτ).add (hv1_bd τ hτ)
  have hw2_bd : ∀ τ ∈ Icc a b, SB β (Mz + Mv) (w₂ τ) :=
    fun τ hτ => (hz_bd τ hτ).add (hv2_bd τ hτ)
  have hH1c : ∀ k, ContinuousOn (fun τ => H₁ τ k) (Icc a b) :=
    fun k => (hz_cont.add hv1_cont).c3_cont hβ hw1_bd k
  have hH2c : ∀ k, ContinuousOn (fun τ => H₂ τ k) (Icc a b) :=
    fun k => (hz_cont.add hv2_cont).c3_cont hβ hw2_bd k
  have hdiff_c : ∀ k, ContinuousOn (fun τ => H₁ τ k - H₂ τ k) (Icc a b) :=
    fun k => (hH1c k).sub (hH2c k)
  set C₀ : ℝ := 3 * C_tri * (Mz + Mv) ^ 2
  have hC0 : 0 ≤ C₀ := by have := C_tri_pos; positivity
  let g : ℝ → ℝ := fun τ => C₀ * Real.sqrt (φ τ)
  have hgc : ContinuousOn g (Icc a b) := continuousOn_const.mul hφ_cont.sqrt
  have hdiff_b : ∀ τ ∈ Icc a b, SB 0 (g τ) (fun k => H₁ τ k - H₂ τ k) := by
    intro τ hτ
    have hdw : SB β (Real.sqrt (φ τ)) (fun j => w₁ τ j - w₂ τ j) := by
      refine ⟨Real.sqrt_nonneg _, fun F => ?_⟩
      rw [Real.sq_sqrt (hφ_nn τ hτ)]
      have heq : (fun j => w₁ τ j - w₂ τ j) = fun j => v₁ τ j - v₂ τ j := by ext j; dsimp only [w₁, w₂]; ring
      rw [heq]
      exact ((hv1_bd τ hτ).sub (hv2_bd τ hτ)).sum_sq.sum_le_tsum F fun _ _ =>
        mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _)
    exact c3_sub hβ (hw1_bd τ hτ) (hw2_bd τ hτ) hdw
  set K : ℝ := 4 * R ^ 3 * C₀ ^ 2
  have hK : 0 ≤ K := by positivity
  have hφ_ineq : ∀ t ∈ Icc a b, φ t ≤ 0 + K * |∫ τ in t₀..t, φ τ| := by
    intro t ht
    have hsb : SB β (Real.sqrt (K * |∫ τ in t₀..t, φ τ|)) (fun n => v₁ t n - v₂ t n) := by
      refine ⟨Real.sqrt_nonneg _, fun F => ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      have heq : (fun n => v₁ t n - v₂ t n) = dHat β t₀ (fun τ k => H₁ τ k - H₂ τ k) t := by
        ext n
        rw [hv1_eq t ht n, hv2_eq t ht n, add_sub_add_left_eq_sub, dH_sub ht0 hH1c hH2c ht n]
      rw [heq]
      have h1 := dH_sq (σ := β) hβ0 hβ1 ht0 hR1 hRba hdiff_c hgc
        (fun τ hτ => by simpa [sub_self] using hdiff_b τ hτ) ht F
      have hdt_le : |t - t₀| ≤ R := abs_le.mpr ⟨by linarith [ht.1, ht0.2, hRba], by linarith [ht.2, ht0.1, hRba]⟩
      have hgeq : ∫ τ in t₀..t, g τ ^ 2 = C₀ ^ 2 * ∫ τ in t₀..t, φ τ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        have hτm : τ ∈ Icc a b := by
          rcases le_total t₀ t with hle | hge
          · rw [uIcc_of_le hle] at hτ; exact ⟨ht0.1.trans hτ.1, hτ.2.trans ht.2⟩
          · rw [uIcc_of_ge hge] at hτ; exact ⟨ht.1.trans hτ.1, hτ.2.trans ht0.2⟩
        dsimp only [g]; rw [mul_pow, Real.sq_sqrt (hφ_nn τ hτm)]
      rw [hgeq, abs_mul, abs_of_nonneg (sq_nonneg C₀)] at h1
      calc F.sum _ ≤ 4 * R ^ 2 * |t - t₀| * (C₀ ^ 2 * |∫ τ in t₀..t, φ τ|) := h1
        _ ≤ 4 * R ^ 2 * R * (C₀ ^ 2 * |∫ τ in t₀..t, φ τ|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_le (by positivity)) (by positivity)
        _ = K * |∫ τ in t₀..t, φ τ| := by dsimp [K]; ring
    have hts := hsb.ts_sq
    rw [Real.sq_sqrt (by positivity)] at hts
    linarith
  have hgron := gr_i ht0 le_rfl hK hφ_cont hφ_nn hφ_ineq
  intro t ht n
  have hφ0 : φ t ≤ 0 := by simpa using hgron t ht
  have hterm : wb n ^ (2 * β) * ‖v₁ t n - v₂ t n‖ ^ 2 ≤ 0 := by
    have hle := ((hv1_bd t ht).sub (hv2_bd t ht)).sum_sq.le_tsum n fun _ _ =>
      mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _)
    exact hle.trans hφ0
  have hwbpos : 0 < wb n ^ (2 * β) := Real.rpow_pos_of_pos (wb_pos n) _
  have hsq0 : ‖v₁ t n - v₂ t n‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hterm hwbpos
  have hn0 : ‖v₁ t n - v₂ t n‖ = 0 := by nlinarith [norm_nonneg (v₁ t n - v₂ t n)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
private lemma wb_ge_n (n : ℤ) :
    1 + (n.natAbs : ℝ) ≤ wb n := by
  by_cases hn : n = 0
  · subst hn; simp [wb_0]
  · unfold wb waveBracket
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    have hsq : (2 * Real.pi * (n : ℝ)) ^ 2 = (2 * Real.pi) ^ 2 * (n.natAbs : ℝ) ^ 2 := by
      rw [mul_pow, ← sq_abs (n : ℝ), ← nAbs_eq]
    rw [hsq]
    have hpi : (3 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
private lemma SB.dec_1 {β M : ℝ} (m : ℕ) (hβ0 : 0 ≤ β) {p : ℤ → ℂ}
    (hp : SB ((m : ℝ) + β) M p) (n : ℤ) :
    ‖p n‖ ≤ M / (1 + (n.natAbs : ℝ)) ^ m := by
  have h1 := hp.norm_le n
  have hwb1 : 1 ≤ wb n := wb_ge1 n
  have hge1 : (1 + (n.natAbs : ℝ)) ^ m ≤ wb n ^ ((m : ℝ) + β) := by
    calc (1 + (n.natAbs : ℝ)) ^ m
        ≤ wb n ^ m :=
          pow_le_pow_left₀ (by positivity) (wb_ge_n n) m
      _ = wb n ^ (m : ℝ) := (Real.rpow_natCast _ m).symm
      _ ≤ wb n ^ ((m : ℝ) + β) :=
          Real.rpow_le_rpow_of_exponent_le hwb1 (by linarith)
  exact h1.trans (div_le_div_of_nonneg_left hp.1 (by positivity) hge1)
private lemma SB.dec_n {M : ℝ} (m : ℕ) {p : ℤ → ℂ}
    (hp : SB (m : ℝ) M p) (n : ℤ) :
    ‖p n‖ ≤ M / (1 + (n.natAbs : ℝ)) ^ m := by
  have hp' : SB ((m : ℝ) + 0) M p := by simpa using hp
  exact hp'.dec_1 m le_rfl n
private lemma sf_conj {f : ℝ → ℝ} (hf : Continuous f) (n : ℤ) :
    sf f (-n) = starRingEnd ℂ (sf f n) := by
  rw [sf_eM, sf_eM]
  have hint : IntervalIntegrable (fun x => (f x : ℂ) * eM (-n) x) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hf).mul (cont_eM (-n))).intervalIntegrable _ _
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
  dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, eM_conj, neg_neg]
private lemma cts_re {c : ℤ → ℂ} (hsum : Summable (fun n : ℤ => ‖c n‖))
    (hconj : ∀ n : ℤ, c (-n) = starRingEnd ℂ (c n)) (x : ℝ) :
    ((∑' n : ℤ, c n * eM n x).re : ℂ) = ∑' n : ℤ, c n * eM n x := by
  have hsum_c : Summable (fun n : ℤ => c n * eM n x) :=
    Summable.of_norm_bounded hsum fun n => by rw [norm_mul, eM_norm, mul_one]
  set S : ℂ := ∑' n : ℤ, c n * eM n x
  have hS : starRingEnd ℂ S = S := by
    have h1 := (Complex.conjCLE.toContinuousLinearMap.hasSum hsum_c.hasSum).tsum_eq.symm
    dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h1
    change starRingEnd ℂ (∑' n : ℤ, c n * eM n x) = ∑' n : ℤ, c n * eM n x
    rw [h1]
    have h2 : (fun n : ℤ => starRingEnd ℂ (c n * eM n x)) =
        fun n : ℤ => c (-n) * eM (-n) x := by
      ext n; rw [map_mul, hconj n, eM_conj]
    rw [h2]
    exact (Equiv.neg ℤ).tsum_eq (fun n => c n * eM n x)
  have him : S.im = 0 := by
    have := congrArg Complex.im hS
    simp only [Complex.conj_im] at this
    linarith
  apply Complex.ext
  · simp [S]
  · simp [S, him]
private lemma hasDerivAt_iteratedDeriv_of_contDiff {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1) f) (x : ℝ) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv' m x).hasDerivAt
private lemma contDiff_of_forall_hasDerivAt {m : ℕ} {f : ℝ → ℝ}
    (h0 : ContDiff ℝ m f)
    (hd : ∀ x, HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x)
    (hc : Continuous (iteratedDeriv (m + 1) f)) :
    ContDiff ℝ (m + 1) f := by
  induction m generalizing f with
  | zero =>
      simp only [Nat.cast_zero, zero_add]
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x => (hd x).differentiableAt, ?_⟩
      have heq : deriv f = iteratedDeriv 1 f := by
        ext x; rw [iteratedDeriv_one]
      rwa [heq]
  | succ m ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have h0' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f := by simpa [Nat.cast_succ] using h0
      refine ⟨(contDiff_succ_iff_deriv.mp h0').1, by simp, ?_⟩
      have hdm : ContDiff ℝ m (deriv f) := (contDiff_succ_iff_deriv.mp h0').2.2
      have hrew : ∀ k : ℕ, iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f := fun k =>
        (iteratedDeriv_succ' (n := k) (f := f)).symm
      apply ih hdm
      · intro x; rw [hrew m, hrew (m + 1)]; exact hd x
      · rw [hrew (m + 1)]; exact hc
private lemma iteratedDeriv_periodic {f : ℝ → ℝ} (hper : Function.Periodic f 1) (m : ℕ) :
    Function.Periodic (iteratedDeriv m f) 1 := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hper
  | succ m ih =>
      intro x
      rw [iteratedDeriv_succ]
      have heq : (fun y => iteratedDeriv m f (y + 1)) = iteratedDeriv m f := funext ih
      have hd := deriv_comp_add_const (iteratedDeriv m f) 1 x
      rw [heq] at hd
      exact hd.symm
private lemma sf_deriv {f f' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hper : Function.Periodic f 1) (n : ℤ) :
    sf f' n =
      ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I * sf f n := by
  rw [sf_eM, sf_eM]
  set c : ℂ := ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hu : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt (fun y : ℝ => (f y : ℂ)) (f' x : ℂ) x :=
    fun x _ => (hderiv x).ofReal_comp
  have hv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun y : ℝ => eM (-n) y) (-c * eM (-n) x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => -c * (y : ℂ)) (-c * 1) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
    have hexp := hlin.cexp
    have hfun : (fun y : ℝ => Complex.exp (-c * (y : ℂ))) = fun y => eM (-n) y := by
      ext y; simp only [eM, c]; congr 1; push_cast; ring
    have hpt : Complex.exp (-c * (x : ℂ)) = eM (-n) x := congrFun hfun x
    rw [hfun, hpt] at hexp
    have hval : eM (-n) x * (-c * 1) = -c * eM (-n) x := by ring
    rwa [hval] at hexp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (Complex.continuous_ofReal.comp hf_cont).continuousOn (cont_eM (-n)).continuousOn
    hu hv
    ((Complex.continuous_ofReal.comp hf').intervalIntegrable _ _)
    ((continuous_const.mul (cont_eM (-n))).intervalIntegrable _ _)
  dsimp only [Function.comp_def] at hibp
  have hbdry : (f 1 : ℂ) * eM (-n) 1 - (f 0 : ℂ) * eM (-n) 0 = 0 := by
    have h1 : f 1 = f 0 := by simpa using hper 0
    have h2 : eM (-n) 1 = eM (-n) 0 := by simpa using eM_per (-n) 0
    rw [h1, h2, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hrhs : (∫ x in (0 : ℝ)..1, (f x : ℂ) * (-c * eM (-n) x)) =
      -c * ∫ x in (0 : ℝ)..1, (f x : ℂ) * eM (-n) x := by
    have : (fun x => (f x : ℂ) * (-c * eM (-n) x)) = fun x => -c * ((f x : ℂ) * eM (-n) x) := by
      ext x; ring
    rw [this, intervalIntegral.integral_const_mul]
  rw [hrhs, neg_mul] at hibp
  exact (neg_inj.mp hibp).symm
private lemma sf_idv {f : ℝ → ℝ} (m : ℕ)
    (hf : ContDiff ℝ m f) (hper : Function.Periodic f 1) (n : ℤ) :
    sf (iteratedDeriv m f) n =
      (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * sf f n := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
      have hle : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
      have hprev := ih (hf.of_le hle)
      have hd : ∀ x, HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x :=
        hasDerivAt_iteratedDeriv_of_contDiff hf
      have hc : Continuous (iteratedDeriv (m + 1) f) :=
        hf.continuous_iteratedDeriv (m + 1) le_rfl
      rw [sf_deriv hd hc (iteratedDeriv_periodic hper m) n, hprev, pow_succ']; ring
private lemma norm_spatialFourier_le_bound {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ x, |f x| ≤ B) (n : ℤ) :
    ‖sf f n‖ ≤ B := by
  rw [sf_eM]
  have hb : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖(f x : ℂ) * eM (-n) x‖ ≤ B := fun x _ => by
    rw [norm_mul, eM_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hfB x
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using h
private lemma nsf_dec {f : ℝ → ℝ} (m : ℕ) (hf : ContDiff ℝ m f)
    (hper : Function.Periodic f 1) {B₀ Bm : ℝ} (hB₀ : 0 ≤ B₀) (hBm : 0 ≤ Bm)
    (hf0 : ∀ x, |f x| ≤ B₀) (hfm : ∀ x, |iteratedDeriv m f x| ≤ Bm) (n : ℤ) :
    ‖sf f n‖ ≤ (B₀ + Bm) / (1 + (n.natAbs : ℝ)) ^ m := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.natAbs_zero, Nat.cast_zero, add_zero, one_pow, div_one]
    exact (norm_spatialFourier_le_bound hf.continuous hB₀ hf0 0).trans (by linarith)
  · have hm_eq := sf_idv m hf hper n
    have hnorm_lhs : ‖sf (iteratedDeriv m f) n‖ ≤ Bm :=
      norm_spatialFourier_le_bound (hf.continuous_iteratedDeriv m le_rfl) hBm hfm n
    rw [hm_eq, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hnorm_lhs
    have hge : 1 + (n.natAbs : ℝ) ≤ |2 * Real.pi * (n : ℝ)| := by
      have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← nAbs_eq]
      nlinarith [Real.pi_gt_three]
    have hpow_ge : (1 + (n.natAbs : ℝ)) ^ m ≤ |2 * Real.pi * (n : ℝ)| ^ m :=
      pow_le_pow_left₀ (by positivity) hge m
    have hpos : (0 : ℝ) < (1 + (n.natAbs : ℝ)) ^ m := by positivity
    rw [le_div_iff₀' hpos]
    calc (1 + (n.natAbs : ℝ)) ^ m * ‖sf f n‖
        ≤ |2 * Real.pi * (n : ℝ)| ^ m * ‖sf f n‖ :=
          mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)
      _ ≤ Bm := hnorm_lhs
      _ ≤ B₀ + Bm := by linarith
private lemma contDiffOn_succ_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {p : ℕ} {f f' : ℝ → E}
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hf' : ContDiffOn ℝ p f' s) :
    ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) f s := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hf'.congr fun t ht => (hd t ht).deriv
private lemma iteratedDeriv_succ_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {f f' : ℝ → E}
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (j : ℕ) {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv (j + 1) f t = iteratedDeriv j f' t := by
  rw [iteratedDeriv_succ']
  exact Filter.EventuallyEq.iteratedDeriv_eq j (by
    filter_upwards [hs.mem_nhds ht] with τ hτ
    exact (hd τ hτ).deriv)
private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {p : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ p f s) {j : ℕ} (hj : j < p) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
  induction j generalizing f p with
  | zero =>
      rw [iteratedDeriv_zero, iteratedDeriv_one]
      have h1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) f s :=
        hf.of_le (show ((0 : WithTop ℕ∞) + 1) ≤ (p : WithTop ℕ∞) by exact_mod_cast hj)
      have hdiff := ((contDiffOn_succ_iff_deriv_of_isOpen hs).mp h1).1 t ht
      exact (hdiff.differentiableAt (hs.mem_nhds ht)).hasDerivAt
  | succ j ih =>
      rcases p with _ | p'
      · omega
      · have hderiv_cd : ContDiffOn ℝ p' (deriv f) s :=
          hf.deriv_of_isOpen hs (by exact_mod_cast le_rfl)
        have h := ih hderiv_cd (by omega)
        simpa only [← iteratedDeriv_succ'] using h
private lemma sf_tsum {g : ℝ → ℝ} {c : ℤ → ℂ}
    (hsum : Summable (fun n : ℤ => ‖c n‖))
    (hg : ∀ x : ℝ, (g x : ℂ) = ∑' n : ℤ, c n * eM n x) (m : ℤ) :
    sf g m = c m := by
  rw [sf_eM]
  have hpt : ∀ x : ℝ, (g x : ℂ) * eM (-m) x = ∑' n : ℤ, c n * eM (n - m) x := by
    intro x
    rw [hg x, ← tsum_mul_right]
    congr 1; ext n
    rw [mul_assoc, sub_eq_add_neg, eM_add]
  simp_rw [hpt, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint : ∀ n : ℤ, Integrable (fun x => c n * eM (n - m) x) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun n => (continuous_const.mul (cont_eM (n - m))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnorm_sum : Summable (fun n : ℤ => ∫ x in Ioc (0 : ℝ) 1, ‖c n * eM (n - m) x‖) := by
    refine hsum.congr fun n => ?_
    simp only [norm_mul, eM_norm, mul_one, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero, one_mul]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum]
  have heach : ∀ n : ℤ, (∫ x in Ioc (0 : ℝ) 1, c n * eM (n - m) x) =
      if n = m then c m else 0 := by
    intro n
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, int_eM]
    by_cases hnm : n = m
    · subst hnm; simp
    · have : n - m ≠ 0 := sub_ne_zero.mpr hnm
      simp [hnm, this]
  simp_rw [heach]
  rw [tsum_ite_eq]
private lemma nif_mp {k : ℕ} {a : ℝ → ℂ} (ha : ContDiff ℝ k a)
    (n : ℤ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => a q.1 * eM n q.2) p‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedDeriv i a p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i) := by
  let L1 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simp [L1, Prod.norm_def]
  have hL2 : ‖L2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simp [L2, Prod.norm_def]
  have hf1 : ContDiff ℝ k (a ∘ L1) := ha.comp L1.contDiff
  have hexp_cd : ContDiff ℝ ∞ (eM n) := cd_eM n
  have hf2 : ContDiff ℝ k (eM n ∘ L2) := (hexp_cd.of_le (nc_inf k)).comp L2.contDiff
  have hmul := norm_iteratedFDeriv_mul_le hf1 hf2 p (n := k) le_rfl
  refine hmul.trans (Finset.sum_le_sum fun i hi => ?_)
  simp only [Finset.mem_range] at hi
  have hi_le : (i : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast (show i ≤ k by omega)
  have hki_le : ((k - i : ℕ) : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast Nat.sub_le k i
  have hb1 : ‖iteratedFDeriv ℝ i (a ∘ L1) p‖ ≤ ‖iteratedDeriv i a p.1‖ := by
    rw [L1.iteratedFDeriv_comp_right ha p hi_le]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hprod : (∏ _ : Fin i, ‖L1‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL1)
    calc ‖iteratedDeriv i a p.1‖ * ∏ _ : Fin i, ‖L1‖ ≤ ‖iteratedDeriv i a p.1‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖iteratedDeriv i a p.1‖ := mul_one _
  have hexp_deriv : ∀ (j : ℕ) (x : ℝ),
      iteratedDeriv j (eM n) x = (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ j * eM n x := by
    intro j
    induction j with
    | zero => intro x; simp [iteratedDeriv_zero]
    | succ j ih =>
        intro x
        rw [iteratedDeriv_succ]
        have heq : iteratedDeriv j (eM n) =
            fun y => (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ j * eM n y := funext ih
        rw [heq]
        set c : ℂ := ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I
        have hlin : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        have hd : HasDerivAt (eM n) (c * eM n x) x := by
          have h1 := hlin.cexp
          have hfun : (fun y : ℝ => Complex.exp (c * (y : ℂ))) = eM n := by
            ext y; simp only [eM, c]; congr 1; push_cast; ring
          have hpt : Complex.exp (c * (x : ℂ)) = eM n x := congrFun hfun x
          rw [hfun, hpt] at h1
          have hmul1 : eM n x * (c * 1) = c * eM n x := by ring
          rwa [hmul1] at h1
        have hdp := hd.const_mul (c ^ j)
        rw [hdp.deriv, pow_succ]; ring
  have hb2 : ‖iteratedFDeriv ℝ (k - i) (eM n ∘ L2) p‖ ≤ |2 * Real.pi * (n : ℝ)| ^ (k - i) := by
    rw [L2.iteratedFDeriv_comp_right (hexp_cd.of_le (nc_inf k)) p hki_le]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, show L2 p = p.2 from rfl, hexp_deriv (k - i) p.2,
      norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      eM_norm, mul_one]
    have hprod : (∏ _ : Fin (k - i), ‖L2‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL2)
    calc |2 * Real.pi * (n : ℝ)| ^ (k - i) * ∏ _ : Fin (k - i), ‖L2‖
        ≤ |2 * Real.pi * (n : ℝ)| ^ (k - i) * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = |2 * Real.pi * (n : ℝ)| ^ (k - i) := mul_one _
  have h12 : ‖iteratedFDeriv ℝ i (a ∘ L1) p‖ * ‖iteratedFDeriv ℝ (k - i) (eM n ∘ L2) p‖ ≤
      ‖iteratedDeriv i a p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i) :=
    mul_le_mul hb1 hb2 (norm_nonneg _) (norm_nonneg _)
  have hc : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (a ∘ L1) p‖ * ‖iteratedFDeriv ℝ (k - i) (eM n ∘ L2) p‖
      = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i (a ∘ L1) p‖ * ‖iteratedFDeriv ℝ (k - i) (eM n ∘ L2) p‖) := by ring
    _ ≤ (k.choose i : ℝ) * (‖iteratedDeriv i a p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i)) :=
        mul_le_mul_of_nonneg_left h12 hc
    _ = (k.choose i : ℝ) * ‖iteratedDeriv i a p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i) := by ring
private lemma cd_mpb {a : ℤ → ℝ → ℂ} (ha_cd : ∀ n : ℤ, ContDiff ℝ ∞ (a n))
    (ha_dec : ∀ i m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (τ : ℝ) (n : ℤ),
      ‖iteratedDeriv i (a n) τ‖ ≤ A / (1 + (n.natAbs : ℝ)) ^ m) (k : ℕ) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (n : ℤ) (p : ℝ × ℝ),
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => a n q.1 * eM n q.2) p‖ ≤
        Ck * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
  obtain ⟨Ak, hAk⟩ := Classical.skolem.mp (fun i => ha_dec i (k + 2))
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Ak i * (2 * Real.pi) ^ (k - i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hAk i).1) (by positivity),
    fun n p => ?_⟩
  refine (nif_mp ((ha_cd n).of_le (nc_inf k)) n p).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have h1 := (hAk i).2 p.1 n
  have h2 : |2 * Real.pi * (n : ℝ)| ^ (k - i) ≤ (2 * Real.pi) ^ (k - i) * (1 + (n.natAbs : ℝ)) ^ k := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← nAbs_eq, mul_pow]
    have hle1 : (n.natAbs : ℝ) ^ (k - i) ≤ (1 + (n.natAbs : ℝ)) ^ (k - i) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    have hle2 : (1 + (n.natAbs : ℝ)) ^ (k - i) ≤ (1 + (n.natAbs : ℝ)) ^ k :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n.natAbs]) (Nat.sub_le k i)
    exact mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)
  have hpos : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
  calc (k.choose i : ℝ) * ‖iteratedDeriv i (a n) p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i)
      ≤ (k.choose i : ℝ) * (Ak i / (1 + (n.natAbs : ℝ)) ^ (k + 2)) *
          ((2 * Real.pi) ^ (k - i) * (1 + (n.natAbs : ℝ)) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (by positivity)
          (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hAk i).1 (by positivity)))
    _ = (k.choose i : ℝ) * Ak i * (2 * Real.pi) ^ (k - i) * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
        rw [pow_add]; field_simp [hpos.ne']
private lemma cd_mp {a : ℤ → ℝ → ℂ} (ha_cd : ∀ n : ℤ, ContDiff ℝ ∞ (a n))
    (ha_dec : ∀ i m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (τ : ℝ) (n : ℤ),
      ‖iteratedDeriv i (a n) τ‖ ≤ A / (1 + (n.natAbs : ℝ)) ^ m) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => ∑' n : ℤ, a n q.1 * eM n q.2) := by
  obtain ⟨Ck, hCk⟩ := Classical.skolem.mp (cd_mpb ha_cd ha_dec)
  let v : ℕ → ℤ → ℝ := fun k n => Ck k * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2)
  have hv : ∀ k : ℕ, Summable (v k) := fun k => sum_inv2.mul_left (Ck k)
  refine contDiff_tsum (N := (⊤ : ℕ∞)) (v := v) ?_ (fun k _ => hv k) (fun k n p _ => (hCk k).2 n p)
  intro n
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => a n q.1) := (ha_cd n).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => eM n q.2) := (cd_eM n).comp contDiff_snd
  exact h1.mul h2
private lemma mlw_d {β : ℝ} (hβ0 : 0 < β) (t₀ : ℝ) (a b : ℤ → ℂ) (n : ℤ) :
    lHat β t₀ a b t₀ n = a n ∧
    lHat' β t₀ a b t₀ n = b n ∧
    (∀ t : ℝ, HasDerivAt (fun s => lHat β t₀ a b s n) (lHat' β t₀ a b t n) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => lHat' β t₀ a b s n)
      (-((freq β n ^ 2 : ℝ) : ℂ) * lHat β t₀ a b t n) t) := by
  have h0 : lHat β t₀ a b t₀ n = a n := by simp [lHat, sinMult_zero]
  have h0' : lHat' β t₀ a b t₀ n = b n := by simp [lHat']
  refine ⟨h0, h0', ?_, ?_⟩
  · intro t
    by_cases hn : n = 0
    · subst hn
      have hf0 : freq β 0 = 0 := by simp [freq, Real.zero_rpow hβ0.ne']
      have hfun : (fun s : ℝ => lHat β t₀ a b s 0) = fun s => a 0 + ((s - t₀ : ℝ) : ℂ) * b 0 := by
        ext s; simp [lHat, sM, hf0]
      rw [hfun]
      have hd1 : HasDerivAt (fun s : ℝ => ((s - t₀ : ℝ) : ℂ)) (1 : ℂ) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).ofReal_comp
      have hd := (hasDerivAt_const t (a 0)).fun_add (hd1.mul_const (b 0))
      have hval : (0 : ℂ) + 1 * b 0 = lHat' β t₀ a b t 0 := by simp [lHat', hf0]
      rwa [hval] at hd
    · set om := freq β n
      have hom : 0 < om := f_pos hn
      have hcos : HasDerivAt (fun s : ℝ => ((Real.cos ((s - t₀) * om) : ℝ) : ℂ))
          (-(om : ℂ) * ((Real.sin ((t - t₀) * om) : ℝ) : ℂ)) t := by
        have h1 : HasDerivAt (fun s => Real.cos ((s - t₀) * om)) (-Real.sin ((t - t₀) * om) * om) t := by
          simpa only [Function.comp_def] using
            (Real.hasDerivAt_cos ((t - t₀) * om)).comp t (by simpa using ((hasDerivAt_id t).sub_const t₀).mul_const om)
        have h2 := h1.ofReal_comp
        have heq : ((-Real.sin ((t - t₀) * om) * om : ℝ) : ℂ) = -(om : ℂ) * ((Real.sin ((t - t₀) * om) : ℝ) : ℂ) := by
          push_cast; ring
        rwa [heq] at h2
      have hsin : HasDerivAt (fun s : ℝ => ((Real.sin ((s - t₀) * om) : ℝ) : ℂ))
          ((om : ℂ) * ((Real.cos ((t - t₀) * om) : ℝ) : ℂ)) t := by
        have h1 : HasDerivAt (fun s => Real.sin ((s - t₀) * om)) (Real.cos ((t - t₀) * om) * om) t := by
          simpa only [Function.comp_def] using
            (Real.hasDerivAt_sin ((t - t₀) * om)).comp t (by simpa using ((hasDerivAt_id t).sub_const t₀).mul_const om)
        have h2 := h1.ofReal_comp
        have heq : ((Real.cos ((t - t₀) * om) * om : ℝ) : ℂ) = (om : ℂ) * ((Real.cos ((t - t₀) * om) : ℝ) : ℂ) := by
          push_cast; ring
        rwa [heq] at h2
      have hsm : HasDerivAt (fun s : ℝ => ((sM β (s - t₀) n : ℝ) : ℂ))
          ((Real.cos ((t - t₀) * om) : ℝ) : ℂ) t := by
        have hfun : (fun s : ℝ => ((sM β (s - t₀) n : ℝ) : ℂ)) =
            fun s => ((Real.sin ((s - t₀) * om) : ℝ) : ℂ) / (om : ℂ) := by
          ext s; simp [sM, if_neg hn, om]
        rw [hfun]
        have hd := hsin.div_const (om : ℂ)
        have homC : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
        have hval : (om : ℂ) * ((Real.cos ((t - t₀) * om) : ℝ) : ℂ) / (om : ℂ) =
            ((Real.cos ((t - t₀) * om) : ℝ) : ℂ) := by field_simp [homC]
        rwa [hval] at hd
      have hd := (hcos.mul_const (a n)).fun_add (hsm.mul_const (b n))
      have hval : -(om : ℂ) * ((Real.sin ((t - t₀) * om) : ℝ) : ℂ) * a n +
          ((Real.cos ((t - t₀) * om) : ℝ) : ℂ) * b n = lHat' β t₀ a b t n := by
        simp [lHat', om]
      rwa [hval] at hd
  · intro t
    by_cases hn : n = 0
    · subst hn
      have hf0 : freq β 0 = 0 := by simp [freq, Real.zero_rpow hβ0.ne']
      have hfun : (fun s : ℝ => lHat' β t₀ a b s 0) = fun _ => b 0 := by
        ext s; simp [lHat', hf0]
      rw [hfun]
      simpa [hf0] using hasDerivAt_const t (b 0)
    · set om := freq β n
      have hom : 0 < om := f_pos hn
      have hcos : HasDerivAt (fun s : ℝ => ((Real.cos ((s - t₀) * om) : ℝ) : ℂ))
          (-(om : ℂ) * ((Real.sin ((t - t₀) * om) : ℝ) : ℂ)) t := by
        have h1 : HasDerivAt (fun s => Real.cos ((s - t₀) * om)) (-Real.sin ((t - t₀) * om) * om) t := by
          simpa only [Function.comp_def] using
            (Real.hasDerivAt_cos ((t - t₀) * om)).comp t (by simpa using ((hasDerivAt_id t).sub_const t₀).mul_const om)
        have h2 := h1.ofReal_comp
        have heq : ((-Real.sin ((t - t₀) * om) * om : ℝ) : ℂ) = -(om : ℂ) * ((Real.sin ((t - t₀) * om) : ℝ) : ℂ) := by
          push_cast; ring
        rwa [heq] at h2
      have hsin : HasDerivAt (fun s : ℝ => ((Real.sin ((s - t₀) * om) : ℝ) : ℂ))
          ((om : ℂ) * ((Real.cos ((t - t₀) * om) : ℝ) : ℂ)) t := by
        have h1 : HasDerivAt (fun s => Real.sin ((s - t₀) * om)) (Real.cos ((t - t₀) * om) * om) t := by
          simpa only [Function.comp_def] using
            (Real.hasDerivAt_sin ((t - t₀) * om)).comp t (by simpa using ((hasDerivAt_id t).sub_const t₀).mul_const om)
        have h2 := h1.ofReal_comp
        have heq : ((Real.cos ((t - t₀) * om) * om : ℝ) : ℂ) = (om : ℂ) * ((Real.cos ((t - t₀) * om) : ℝ) : ℂ) := by
          push_cast; ring
        rwa [heq] at h2
      have hd1 := (hsin.const_mul (-(om : ℂ))).mul_const (a n)
      have hd2 := hcos.mul_const (b n)
      have hd := hd1.fun_add hd2
      have hval : -(om : ℂ) * ((om : ℂ) * ((Real.cos ((t - t₀) * om) : ℝ) : ℂ)) * a n +
          (-(om : ℂ) * ((Real.sin ((t - t₀) * om) : ℝ) : ℂ)) * b n =
          -((om ^ 2 : ℝ) : ℂ) * lHat β t₀ a b t n := by
        have homC : ((freq β n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
        simp only [lHat, sM, if_neg hn, om, Complex.ofReal_div]
        push_cast; field_simp [homC]; ring
      rwa [hval] at hd
private lemma mdh_d {β a b t₀ : ℝ} (hβ0 : 0 < β) (ht0 : t₀ ∈ Ioo a b) (n : ℤ)
    {h : ℝ → ℂ} (hh : ContinuousOn h (Icc a b)) :
    let v : ℝ → ℂ := fun t => -(∫ τ in t₀..t, ((sM β (t - τ) n : ℝ) : ℂ) * h τ)
    let v1 : ℝ → ℂ := fun t => -(∫ τ in t₀..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * h τ)
    v t₀ = 0 ∧ v1 t₀ = 0 ∧
    (∀ t ∈ Ioo a b, HasDerivAt v (v1 t) t) ∧
    (∀ t ∈ Ioo a b, HasDerivAt v1 (-((freq β n ^ 2 : ℝ) : ℂ) * v t - h t) t) := by
  dsimp only
  set v : ℝ → ℂ := fun t => -(∫ τ in t₀..t, ((sM β (t - τ) n : ℝ) : ℂ) * h τ)
  set v1 : ℝ → ℂ := fun t => -(∫ τ in t₀..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * h τ)
  have hv0 : v t₀ = 0 := by simp [v]
  have hv10 : v1 t₀ = 0 := by simp [v1]
  have hsub : ∀ t ∈ Ioo a b, uIcc t₀ t ⊆ Icc a b := fun t ht τ hτ => by
    rcases le_total t₀ t with hle | hge
    · rw [uIcc_of_le hle] at hτ; exact ⟨ht0.1.le.trans hτ.1, hτ.2.trans ht.2.le⟩
    · rw [uIcc_of_ge hge] at hτ; exact ⟨ht.1.le.trans hτ.1, hτ.2.trans ht0.2.le⟩
  have hmem_nhds : ∀ t ∈ Ioo a b, Icc a b ∈ 𝓝 t := fun t ht =>
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have hint_fn : ∀ (g : ℝ → ℂ), Continuous g → ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => ∫ τ in t₀..s, g τ * h τ) (g t * h t) t := by
    intro g hg t ht
    have hcont : ContinuousOn (fun τ => g τ * h τ) (Icc a b) := hg.continuousOn.mul hh
    have hint : IntervalIntegrable (fun τ => g τ * h τ) volume t₀ t :=
      (hcont.mono (hsub t ht)).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter (fun τ => g τ * h τ) (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont.mono Ioo_subset_Icc_self) t ht
    have hca : ContinuousAt (fun τ => g τ * h τ) t := hcont.continuousAt (hmem_nhds t ht)
    exact intervalIntegral.integral_hasDerivAt_right hint hsm hca
  by_cases hn : n = 0
  · subst hn
    have hfreq0 : freq β 0 = 0 := by simp [freq, Real.zero_rpow hβ0.ne']
    have hv_eq : ∀ t ∈ Ioo a b,
        v t = -((t : ℂ) * (∫ τ in t₀..t, h τ) - (∫ τ in t₀..t, (τ : ℂ) * h τ)) := by
      intro t ht
      simp only [v, sM, ↓reduceIte]
      have h1 : (∫ τ in t₀..t, ((t - τ : ℝ) : ℂ) * h τ) =
          (∫ τ in t₀..t, (t : ℂ) * h τ) - (∫ τ in t₀..t, (τ : ℂ) * h τ) := by
        have hi1 : IntervalIntegrable (fun τ => (t : ℂ) * h τ) volume t₀ t :=
          ((continuousOn_const.mul hh).mono (hsub t ht)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun τ => (τ : ℂ) * h τ) volume t₀ t :=
          ((Complex.continuous_ofReal.continuousOn.mul hh).mono (hsub t ht)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun τ _ => by push_cast; ring
      rw [h1, intervalIntegral.integral_const_mul]
    have hv1_eq : ∀ t : ℝ, v1 t = -(∫ τ in t₀..t, h τ) := fun t => by simp [v1, hfreq0]
    refine ⟨hv0, hv10, ?_, ?_⟩
    · intro t ht
      have hI0 := hint_fn (fun _ => 1) continuous_const t ht
      simp only [one_mul] at hI0
      have hI1 := hint_fn (fun τ => (τ : ℂ)) Complex.continuous_ofReal t ht
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have hd := ((hof.mul hI0).sub hI1).neg
      have hval : -((1 : ℂ) * (∫ τ in t₀..t, h τ) + (t : ℂ) * h t - (t : ℂ) * h t) = v1 t := by
        rw [hv1_eq]; ring
      rw [hval] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hv_eq s hs
    · intro t ht
      have hI0 := hint_fn (fun _ => 1) continuous_const t ht
      simp only [one_mul] at hI0
      have hd := hI0.neg
      have hval : -h t = -((freq β 0 ^ 2 : ℝ) : ℂ) * v t - h t := by simp [hfreq0]
      rw [hval] at hd
      exact hd.congr_of_eventuallyEq (Eventually.of_forall hv1_eq)
  · set om := freq β n
    have hom : 0 < om := f_pos hn
    let Cfun : ℝ → ℂ := fun τ => ((Real.cos (τ * om) : ℝ) : ℂ)
    let Sfun : ℝ → ℂ := fun τ => ((Real.sin (τ * om) : ℝ) : ℂ)
    have hCcont : Continuous Cfun := Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    have hScont : Continuous Sfun := Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.mul continuous_const))
    have hCd : ∀ t, HasDerivAt Cfun (-(om : ℂ) * Sfun t) t := fun t => by
      have h1 : HasDerivAt (fun s => Real.cos (s * om)) (-Real.sin (t * om) * om) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_cos (t * om)).comp t (by simpa using (hasDerivAt_id t).mul_const om)
      have h2 := h1.ofReal_comp
      have heq : ((-Real.sin (t * om) * om : ℝ) : ℂ) = -(om : ℂ) * Sfun t := by simp [Sfun]; ring
      rwa [heq] at h2
    have hSd : ∀ t, HasDerivAt Sfun ((om : ℂ) * Cfun t) t := fun t => by
      have h1 : HasDerivAt (fun s => Real.sin (s * om)) (Real.cos (t * om) * om) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin (t * om)).comp t (by simpa using (hasDerivAt_id t).mul_const om)
      have h2 := h1.ofReal_comp
      have heq : ((Real.cos (t * om) * om : ℝ) : ℂ) = (om : ℂ) * Cfun t := by simp [Cfun]; ring
      rwa [heq] at h2
    let IC : ℝ → ℂ := fun t => ∫ τ in t₀..t, Cfun τ * h τ
    let IS : ℝ → ℂ := fun t => ∫ τ in t₀..t, Sfun τ * h τ
    have hv_eq : ∀ t ∈ Ioo a b,
        v t = -(Sfun t / (om : ℂ) * IC t - Cfun t / (om : ℂ) * IS t) := by
      intro t ht
      simp only [v, sM, if_neg hn]
      congr 1
      have h1 : (∫ τ in t₀..t, ((Real.sin ((t - τ) * om) / om : ℝ) : ℂ) * h τ) =
          (∫ τ in t₀..t, (Sfun t / (om : ℂ)) * (Cfun τ * h τ)) -
          (∫ τ in t₀..t, (Cfun t / (om : ℂ)) * (Sfun τ * h τ)) := by
        have hi1 : IntervalIntegrable (fun τ => (Sfun t / (om : ℂ)) * (Cfun τ * h τ)) volume t₀ t :=
          ((continuousOn_const.mul (hCcont.continuousOn.mul hh)).mono (hsub t ht)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun τ => (Cfun t / (om : ℂ)) * (Sfun τ * h τ)) volume t₀ t :=
          ((continuousOn_const.mul (hScont.continuousOn.mul hh)).mono (hsub t ht)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        have hsin : Real.sin ((t - τ) * om) = Real.sin (t * om) * Real.cos (τ * om) - Real.cos (t * om) * Real.sin (τ * om) := by
          rw [sub_mul, Real.sin_sub]
        rw [hsin]; simp only [Cfun, Sfun]; push_cast; ring
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hv1_eq : ∀ t ∈ Ioo a b,
        v1 t = -(Cfun t * IC t + Sfun t * IS t) := by
      intro t ht
      simp only [v1]
      congr 1
      have h1 : (∫ τ in t₀..t, ((Real.cos ((t - τ) * om) : ℝ) : ℂ) * h τ) =
          (∫ τ in t₀..t, Cfun t * (Cfun τ * h τ)) +
          (∫ τ in t₀..t, Sfun t * (Sfun τ * h τ)) := by
        have hi1 : IntervalIntegrable (fun τ => Cfun t * (Cfun τ * h τ)) volume t₀ t :=
          ((continuousOn_const.mul (hCcont.continuousOn.mul hh)).mono (hsub t ht)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun τ => Sfun t * (Sfun τ * h τ)) volume t₀ t :=
          ((continuousOn_const.mul (hScont.continuousOn.mul hh)).mono (hsub t ht)).intervalIntegrable
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        have hcos : Real.cos ((t - τ) * om) = Real.cos (t * om) * Real.cos (τ * om) + Real.sin (t * om) * Real.sin (τ * om) := by
          rw [sub_mul, Real.cos_sub]
        rw [hcos]; simp only [Cfun, Sfun]; push_cast; ring
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have homC : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
    refine ⟨hv0, hv10, ?_, ?_⟩
    · intro t ht
      have hIC := hint_fn Cfun hCcont t ht
      have hIS := hint_fn Sfun hScont t ht
      have hd1 := ((hSd t).div_const (om : ℂ)).mul hIC
      have hd2 := ((hCd t).div_const (om : ℂ)).mul hIS
      have hd := (hd1.sub hd2).neg
      have hval : -(((om : ℂ) * Cfun t / (om : ℂ) * IC t + Sfun t / (om : ℂ) * (Cfun t * h t)) -
          (-(om : ℂ) * Sfun t / (om : ℂ) * IS t + Cfun t / (om : ℂ) * (Sfun t * h t))) = v1 t := by
        rw [hv1_eq t ht]; field_simp [homC]; ring
      rw [hval] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hv_eq s hs
    · intro t ht
      have hIC := hint_fn Cfun hCcont t ht
      have hIS := hint_fn Sfun hScont t ht
      have hd1 := (hCd t).mul hIC
      have hd2 := (hSd t).mul hIS
      have hd := (hd1.add hd2).neg
      have hcs : Cfun t * Cfun t + Sfun t * Sfun t = 1 := by
        simp only [Cfun, Sfun]
        have h1 : Real.cos (t * om) * Real.cos (t * om) + Real.sin (t * om) * Real.sin (t * om) = 1 := by
          simpa [sq] using Real.cos_sq_add_sin_sq (t * om)
        exact_mod_cast h1
      have hval : -((-(om : ℂ) * Sfun t * IC t + Cfun t * (Cfun t * h t)) +
          ((om : ℂ) * Cfun t * IS t + Sfun t * (Sfun t * h t))) =
          -((om ^ 2 : ℝ) : ℂ) * v t - h t := by
        rw [hv_eq t ht]
        have hcs' : Cfun t * (Cfun t * h t) + Sfun t * (Sfun t * h t) = h t := by
          calc Cfun t * (Cfun t * h t) + Sfun t * (Sfun t * h t)
              = (Cfun t * Cfun t + Sfun t * Sfun t) * h t := by ring
            _ = 1 * h t := by rw [hcs]
            _ = h t := one_mul _
        have hsq : ((om ^ 2 : ℝ) : ℂ) = (om : ℂ) * (om : ℂ) := by push_cast; ring
        rw [hsq]; field_simp [homC]; linear_combination -hcs'
      rw [hval] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hv1_eq s hs
private lemma fs_st {a b t₀ : ℝ} (ht0 : t₀ ∈ Ioo a b) (r : ℕ)
    {v : ℝ → ℝ → ℝ} {hatV : ℝ → ℤ → ℂ}
    (hv_eq : ∀ t ∈ Ioo a b, ∀ x, (v t x : ℂ) = ∑' n : ℤ, hatV t n * eM n x)
    (hhat_cd : ∀ n : ℤ, ContDiffOn ℝ r (fun t => hatV t n) (Ioo a b))
    (hhat_dec : ∀ j ≤ r, ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ioo a b, ∀ n : ℤ, ‖iteratedDeriv j (fun τ => hatV τ n) t‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m) :
    ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => v τ x) (Ioo a b)) ∧
      (∀ t ∈ Ioo a b, ∀ x,
        ((iteratedDeriv j (fun τ => v τ x) t : ℝ) : ℂ) =
          ∑' n : ℤ, iteratedDeriv j (fun τ => hatV τ n) t * eM n x) ∧
      (∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => v τ x) t)) ∧
      (∀ t ∈ Ioo a b, Function.Periodic (fun x => iteratedDeriv j (fun τ => v τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => v τ x) p.1) p.2)
        (Ioo a b ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => v τ x) t) x| ≤ B := by
  let S2 : ℝ := ∑' n : ℤ, (1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun n => by positivity
  let W : ℕ → ℕ → ℝ → ℝ → ℂ := fun j m t x =>
    ∑' n : ℤ, iteratedDeriv j (fun τ => hatV τ n) t *
      ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * eM n x)
  have hterm_bound : ∀ j ≤ r, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioo a b, ∀ x (n : ℤ),
        ‖iteratedDeriv j (fun τ => hatV τ n) t *
          ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * eM n x)‖ ≤
          C * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
    intro j hj m
    obtain ⟨B, hB0, hB⟩ := hhat_dec j hj (m + 2)
    refine ⟨B * (2 * Real.pi) ^ m, by positivity, fun t ht x n => ?_⟩
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, eM_norm, mul_one]
    have h1 := hB t ht n
    have h2 : |2 * Real.pi * (n : ℝ)| ^ m ≤ (2 * Real.pi) ^ m * (1 + (n.natAbs : ℝ)) ^ m := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← nAbs_eq, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) m) (by positivity)
    have hpos1 : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
    calc ‖iteratedDeriv j (fun τ => hatV τ n) t‖ * |2 * Real.pi * (n : ℝ)| ^ m
        ≤ (B / (1 + (n.natAbs : ℝ)) ^ (m + 2)) * ((2 * Real.pi) ^ m * (1 + (n.natAbs : ℝ)) ^ m) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B * (2 * Real.pi) ^ m * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
          rw [pow_add]; field_simp [hpos1.ne']
  have htime : ∀ j ≤ r,
      (∀ x, ContDiffOn ℝ j (fun τ => v τ x) (Ioo a b)) ∧
      (∀ t ∈ Ioo a b, ∀ x, ((iteratedDeriv j (fun τ => v τ x) t : ℝ) : ℂ) = W j 0 t x) := by
    intro j
    induction j with
    | zero =>
        intro _
        have hW0_cont : ContinuousOn (Function.uncurry (W 0 0)) (Ioo a b ×ˢ univ) := by
          obtain ⟨C, hC0, hC⟩ := hterm_bound 0 (Nat.zero_le r) 0
          refine continuousOn_tsum (fun n => ?_) (sum_inv2.mul_left C)
            (fun n p hp => hC p.1 hp.1 p.2 n)
          have h1 : ContinuousOn (fun p : ℝ × ℝ => hatV p.1 n) (Ioo a b ×ˢ univ) :=
            ((hhat_cd n).of_le (show ((0 : ℕ) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) by exact_mod_cast Nat.zero_le r)).continuousOn.comp
              continuous_fst.continuousOn fun p hp => hp.1
          exact (h1.mul ((cont_eM n).comp continuous_snd).continuousOn).congr fun p _ => by
            simp [iteratedDeriv_zero]
        refine ⟨fun x => contDiffOn_zero.mpr ?_, fun t ht x => by simpa [W, iteratedDeriv_zero] using hv_eq t ht x⟩
        have hcomp : ContinuousOn (fun τ => (W 0 0 τ x).re) (Ioo a b) :=
          Complex.continuous_re.comp_continuousOn
            (hW0_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => ⟨hτ, trivial⟩)
        exact hcomp.congr fun τ hτ => by
          have := hv_eq τ hτ x
          simp only [W, iteratedDeriv_zero, pow_zero, one_mul]
          rw [← this, Complex.ofReal_re]
    | succ j ih =>
        intro hjr
        obtain ⟨hcd_j, heq_j⟩ := ih (Nat.le_of_succ_le hjr)
        obtain ⟨C, hC0, hC⟩ := hterm_bound (j + 1) hjr 0
        obtain ⟨C0, hC0', hC_prev⟩ := hterm_bound j (Nat.le_of_succ_le hjr) 0
        have hhd_W : ∀ x, ∀ t ∈ Ioo a b,
            HasDerivAt (fun τ => W j 0 τ x) (W (j + 1) 0 t x) t := by
          intro x t ht
          have hg : ∀ (n : ℤ) (y : ℝ), y ∈ Ioo a b →
              HasDerivAt (fun τ => iteratedDeriv j (fun s => hatV s n) τ * (1 * eM n x))
                (iteratedDeriv (j + 1) (fun s => hatV s n) y * (1 * eM n x)) y := fun n y hy =>
            (hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo (hhat_cd n) (by omega) hy).mul_const _
          have hg0 : Summable (fun n : ℤ => iteratedDeriv j (fun s => hatV s n) t₀ * (1 * eM n x)) :=
            Summable.of_norm_bounded (sum_inv2.mul_left C0) fun n => by
              simpa [pow_zero] using hC_prev t₀ ht0 x n
          have hts := hasDerivAt_tsum_of_isPreconnected
            (sum_inv2.mul_left C) isOpen_Ioo (convex_Ioo a b).isPreconnected
            hg (fun n y hy => by simpa [pow_zero] using hC y hy x n)
            ht0 hg0 ht
          simpa [W, pow_zero] using hts
        have hhd_real : ∀ x, ∀ t ∈ Ioo a b,
            HasDerivAt (iteratedDeriv j (fun τ => v τ x)) (W (j + 1) 0 t x).re t := by
          intro x t ht
          have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hhd_W x t ht)
          refine h1.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
          simp only [Function.comp_apply, Complex.reCLM_apply, ← heq_j τ hτ x, Complex.ofReal_re]
        have hre_eq : ∀ t ∈ Ioo a b, ∀ x,
            ((iteratedDeriv (j + 1) (fun τ => v τ x) t : ℝ) : ℂ) = W (j + 1) 0 t x := by
          intro t ht x
          have h1 : HasDerivAt (fun τ => ((iteratedDeriv j (fun s => v s x) τ : ℝ) : ℂ))
              ((iteratedDeriv (j + 1) (fun s => v s x) t : ℝ) : ℂ) t := by
            have hd := hhd_real x t ht
            have heq : iteratedDeriv (j + 1) (fun s => v s x) t = (W (j + 1) 0 t x).re := by
              rw [iteratedDeriv_succ]; exact hd.deriv
            rw [heq]; exact hd.ofReal_comp
          have h2 : HasDerivAt (fun τ => ((iteratedDeriv j (fun s => v s x) τ : ℝ) : ℂ)) (W (j + 1) 0 t x) t := by
            refine (hhd_W x t ht).congr_of_eventuallyEq ?_
            filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
            exact heq_j τ hτ x
          exact h1.unique h2
        have hW_succ_cont' : ContinuousOn (fun p : ℝ × ℝ => W (j + 1) 0 p.1 p.2) (Ioo a b ×ˢ univ) := by
          refine continuousOn_tsum (fun n => ?_) (sum_inv2.mul_left C)
            (fun n p hp => hC p.1 hp.1 p.2 n)
          have h1 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv (j + 1) (fun s => hatV s n) p.1)
              (Ioo a b ×ˢ univ) := by
            have hcd_n : ContDiffOn ℝ (j + 1) (fun s => hatV s n) (Ioo a b) :=
              (hhat_cd n).of_le (by exact_mod_cast hjr)
            have hcont_t : ContinuousOn (iteratedDeriv (j + 1) (fun s => hatV s n)) (Ioo a b) := by
              have hiter_cd : ∀ (k : ℕ) (f : ℝ → ℂ), ContDiffOn ℝ k f (Ioo a b) →
                  ContinuousOn (iteratedDeriv k f) (Ioo a b) := by
                intro k
                induction k with
                | zero => intro f hf; simpa [iteratedDeriv_zero] using hf.continuousOn
                | succ k ihk =>
                    intro f hf
                    rw [iteratedDeriv_succ']
                    exact ihk (deriv f) (hf.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl))
              exact hiter_cd (j + 1) _ hcd_n
            exact hcont_t.comp continuous_fst.continuousOn fun p hp => hp.1
          exact (h1.mul ((cont_eM n).comp continuous_snd).continuousOn).congr fun p _ => by
            simp [pow_zero]
        have hcd_succ : ∀ x, ContDiffOn ℝ (j + 1) (fun τ => v τ x) (Ioo a b) := by
          intro x
          have hlift : ∀ (k : ℕ) (g : ℝ → ℝ),
              ContDiffOn ℝ k g (Ioo a b) →
              (∀ t ∈ Ioo a b, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t) →
              ContinuousOn (iteratedDeriv (k + 1) g) (Ioo a b) →
              ContDiffOn ℝ (k + 1) g (Ioo a b) := by
            intro k
            induction k with
            | zero =>
                intro g _ hd hc
                have h0 : ContDiffOn ℝ (0 : ℕ) (iteratedDeriv 1 g) (Ioo a b) := contDiffOn_zero.mpr hc
                exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo (fun t ht => by simpa [iteratedDeriv_zero] using hd t ht) h0
            | succ k ihk =>
                intro g hg hd hc
                have hdg : ContDiffOn ℝ k (deriv g) (Ioo a b) :=
                  hg.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl)
                have hrew : ∀ m : ℕ, iteratedDeriv m (deriv g) = iteratedDeriv (m + 1) g := fun m =>
                  (iteratedDeriv_succ' (n := m) (f := g)).symm
                have hdg' : ContDiffOn ℝ (k + 1) (deriv g) (Ioo a b) :=
                  ihk (deriv g) hdg (fun t ht => by rw [hrew k, hrew (k + 1)]; exact hd t ht)
                    (by rw [hrew (k + 1)]; exact hc)
                exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo
                  (fun t ht => ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
                    (by simpa [Nat.cast_succ] using hg)).1 t ht |>.differentiableAt (isOpen_Ioo.mem_nhds ht) |>.hasDerivAt)
                  hdg'
          apply hlift j (fun τ => v τ x) (hcd_j x)
          · intro t ht
            have h1 := hhd_real x t ht
            have h2 := hre_eq t ht x
            have h3 : (W (j + 1) 0 t x).re = iteratedDeriv (j + 1) (fun τ => v τ x) t := by
              rw [← h2, Complex.ofReal_re]
            rwa [h3] at h1
          · have hcomp : ContinuousOn (fun τ => (W (j + 1) 0 τ x).re) (Ioo a b) :=
              (Complex.continuous_re.comp_continuousOn
                (hW_succ_cont'.comp (continuous_id.prodMk continuous_const).continuousOn
                  fun τ hτ => ⟨hτ, trivial⟩)).congr fun _ _ => rfl
            exact hcomp.congr fun τ hτ => by dsimp only; rw [← hre_eq τ hτ x, Complex.ofReal_re]
        exact ⟨hcd_succ, hre_eq⟩
  intro j hjr m
  obtain ⟨hcd_j, heq_j⟩ := htime j hjr
  have hspace : ∀ k : ℕ,
      (∀ t ∈ Ioo a b, ContDiff ℝ k (fun x => iteratedDeriv j (fun τ => v τ x) t)) ∧
      (∀ t ∈ Ioo a b, ∀ x,
        ((iteratedDeriv k (fun x => iteratedDeriv j (fun τ => v τ x) t) x : ℝ) : ℂ) = W j k t x) ∧
      ContinuousOn (Function.uncurry (W j k)) (Ioo a b ×ˢ univ) := by
    intro k
    induction k with
    | zero =>
        obtain ⟨C, hC0, hC⟩ := hterm_bound j hjr 0
        have hW_c : ContinuousOn (Function.uncurry (W j 0)) (Ioo a b ×ˢ univ) := by
          refine continuousOn_tsum (fun n => ?_) (sum_inv2.mul_left C)
            (fun n p hp => hC p.1 hp.1 p.2 n)
          have hiter_c : ContinuousOn (iteratedDeriv j (fun s => hatV s n)) (Ioo a b) := by
            have hiter_cd : ∀ (q : ℕ) (f : ℝ → ℂ), ContDiffOn ℝ q f (Ioo a b) →
                ContinuousOn (iteratedDeriv q f) (Ioo a b) := by
              intro q
              induction q with
              | zero => intro f hf; simpa [iteratedDeriv_zero] using hf.continuousOn
              | succ q ihq =>
                  intro f hf
                  rw [iteratedDeriv_succ']
                  exact ihq (deriv f) (hf.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl))
            exact hiter_cd j _ ((hhat_cd n).of_le (by exact_mod_cast hjr))
          exact ((hiter_c.comp continuous_fst.continuousOn fun p hp => hp.1).mul
            ((cont_eM n).comp continuous_snd).continuousOn).congr fun p _ => by
              simp [pow_zero]
        refine ⟨fun t ht => contDiff_zero.mpr ?_, fun t ht x => by simpa [iteratedDeriv_zero] using heq_j t ht x, hW_c⟩
        have hc : Continuous (fun x => (W j 0 t x).re) :=
          Complex.continuous_re.comp
            (hW_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, trivial⟩)
        exact hc.congr fun x => by rw [← heq_j t ht x, Complex.ofReal_re]
    | succ k ihk =>
        obtain ⟨hcd_k, heq_k, hWc_k⟩ := ihk
        obtain ⟨C, hC0, hC⟩ := hterm_bound j hjr (k + 1)
        obtain ⟨C0, hC0', hC_prev⟩ := hterm_bound j hjr k
        have hW_c : ContinuousOn (Function.uncurry (W j (k + 1))) (Ioo a b ×ˢ univ) := by
          refine continuousOn_tsum (fun n => ?_) (sum_inv2.mul_left C)
            (fun n p hp => hC p.1 hp.1 p.2 n)
          have hiter_c : ContinuousOn (iteratedDeriv j (fun s => hatV s n)) (Ioo a b) := by
            have hiter_cd : ∀ (q : ℕ) (f : ℝ → ℂ), ContDiffOn ℝ q f (Ioo a b) →
                ContinuousOn (iteratedDeriv q f) (Ioo a b) := by
              intro q
              induction q with
              | zero => intro f hf; simpa [iteratedDeriv_zero] using hf.continuousOn
              | succ q ihq =>
                  intro f hf
                  rw [iteratedDeriv_succ']
                  exact ihq (deriv f) (hf.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl))
            exact hiter_cd j _ ((hhat_cd n).of_le (by exact_mod_cast hjr))
          exact (hiter_c.comp continuous_fst.continuousOn fun p hp => hp.1).mul
            (continuous_const.mul ((cont_eM n).comp continuous_snd)).continuousOn
        have hhd_x : ∀ t ∈ Ioo a b, ∀ x,
            HasDerivAt (fun y => W j k t y) (W j (k + 1) t x) x := by
          intro t ht x
          have hg : ∀ (n : ℤ) (y : ℝ),
              HasDerivAt (fun z => iteratedDeriv j (fun τ => hatV τ n) t *
                ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ k * eM n z))
                (iteratedDeriv j (fun τ => hatV τ n) t *
                  ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ (k + 1) * eM n y)) y := by
            intro n y
            set c : ℂ := ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I
            have hlin : HasDerivAt (fun z : ℝ => c * (z : ℂ)) (c * 1) y := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
            have hexp : HasDerivAt (eM n) (c * eM n y) y := by
              have h1 := hlin.cexp
              have hfun : (fun z : ℝ => Complex.exp (c * (z : ℂ))) = eM n := by
                ext z; simp only [eM, c]; congr 1; push_cast; ring
              have hpt : Complex.exp (c * (y : ℂ)) = eM n y := congrFun hfun y
              rw [hfun, hpt] at h1
              have hval : eM n y * (c * 1) = c * eM n y := by ring
              rwa [hval] at h1
            have hd := (hexp.const_mul (c ^ k)).const_mul (iteratedDeriv j (fun τ => hatV τ n) t)
            have hval : iteratedDeriv j (fun τ => hatV τ n) t * (c ^ k * (c * eM n y)) =
                iteratedDeriv j (fun τ => hatV τ n) t * (c ^ (k + 1) * eM n y) := by
              rw [pow_succ]; ring
            rwa [hval] at hd
          have hg0 : Summable (fun n : ℤ => iteratedDeriv j (fun τ => hatV τ n) t *
              ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ k * eM n 0)) :=
            Summable.of_norm_bounded (sum_inv2.mul_left C0) fun n => hC_prev t ht 0 n
          exact hasDerivAt_tsum (sum_inv2.mul_left C) hg
            (fun n y => hC t ht y n) hg0 x
        have hhd_real : ∀ t ∈ Ioo a b, ∀ x,
            HasDerivAt (iteratedDeriv k (fun y => iteratedDeriv j (fun τ => v τ y) t))
              (W j (k + 1) t x).re x := by
          intro t ht x
          have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hhd_x t ht x)
          have hfun : (fun y => (W j k t y).re) =
              iteratedDeriv k (fun y => iteratedDeriv j (fun τ => v τ y) t) := by
            ext y; rw [← heq_k t ht y, Complex.ofReal_re]
          simpa only [Function.comp_def, Complex.reCLM_apply, hfun] using h1
        have heq_succ : ∀ t ∈ Ioo a b, ∀ x,
            ((iteratedDeriv (k + 1) (fun y => iteratedDeriv j (fun τ => v τ y) t) x : ℝ) : ℂ) = W j (k + 1) t x := by
          intro t ht x
          have h1 : HasDerivAt (fun y => ((iteratedDeriv k (fun z => iteratedDeriv j (fun τ => v τ z) t) y : ℝ) : ℂ))
              ((iteratedDeriv (k + 1) (fun z => iteratedDeriv j (fun τ => v τ z) t) x : ℝ) : ℂ) x := by
            have hd := hhd_real t ht x
            have heq : iteratedDeriv (k + 1) (fun z => iteratedDeriv j (fun τ => v τ z) t) x =
                (W j (k + 1) t x).re := by rw [iteratedDeriv_succ]; exact hd.deriv
            rw [heq]; exact hd.ofReal_comp
          have h2 : HasDerivAt (fun y => ((iteratedDeriv k (fun z => iteratedDeriv j (fun τ => v τ z) t) y : ℝ) : ℂ))
              (W j (k + 1) t x) x := by
            have hfun : (fun y => ((iteratedDeriv k (fun z => iteratedDeriv j (fun τ => v τ z) t) y : ℝ) : ℂ)) =
                fun y => W j k t y := by ext y; exact heq_k t ht y
            rw [hfun]; exact hhd_x t ht x
          exact h1.unique h2
        refine ⟨fun t ht => contDiff_of_forall_hasDerivAt (hcd_k t ht) ?_ ?_, heq_succ, hW_c⟩
        · intro x
          have h1 := hhd_real t ht x
          have h3 : (W j (k + 1) t x).re = iteratedDeriv (k + 1) (fun y => iteratedDeriv j (fun τ => v τ y) t) x := by
            rw [← heq_succ t ht x, Complex.ofReal_re]
          rwa [h3] at h1
        · have hc : Continuous (fun x => (W j (k + 1) t x).re) :=
            Complex.continuous_re.comp
              (hW_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, trivial⟩)
          exact hc.congr fun x => by rw [← heq_succ t ht x, Complex.ofReal_re]
  obtain ⟨hcd_m, heq_m, hWc_m⟩ := hspace m
  obtain ⟨Cm, hCm0, hCm⟩ := hterm_bound j hjr m
  refine ⟨hcd_j, fun t ht x => by simpa [W, pow_zero] using heq_j t ht x, hcd_m, ?_, ?_,
    ⟨Cm * S2, by positivity, ?_⟩⟩
  · intro t ht x
    have h1 := heq_j t ht (x + 1)
    have h2 := heq_j t ht x
    have hW_per : W j 0 t (x + 1) = W j 0 t x := by
      simp only [W]; congr 1; ext n; rw [eM_per n x]
    rw [hW_per, ← h2] at h1
    exact Complex.ofReal_injective h1
  · exact (Complex.continuous_re.comp_continuousOn hWc_m).congr fun p hp => by
      simp only [Function.comp_apply, Function.uncurry, ← heq_m p.1 hp.1 p.2, Complex.ofReal_re]
  · intro t ht x
    have hnorm : |iteratedDeriv m (fun y => iteratedDeriv j (fun τ => v τ y) t) x| = ‖W j m t x‖ := by
      rw [← heq_m t ht x, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hle := norm_tsum_le_tsum_norm ((Summable.of_norm_bounded
      (sum_inv2.mul_left Cm) fun n => hCm t ht x n).norm)
    refine hle.trans ?_
    calc ∑' n : ℤ, ‖iteratedDeriv j (fun τ => hatV τ n) t *
            ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * eM n x)‖
        ≤ ∑' n : ℤ, Cm * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) :=
          Summable.tsum_le_tsum (fun n => hCm t ht x n)
            (Summable.of_norm_bounded (sum_inv2.mul_left Cm) fun n => hCm t ht x n).norm
            (sum_inv2.mul_left Cm)
      _ = Cm * S2 := tsum_mul_left
private lemma sf_td {a b : ℝ} (r : ℕ) {H : ℝ → ℝ → ℝ}
    (hH : ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => H τ x) (Ioo a b)) ∧
      (∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => H τ x) t)) ∧
      (∀ t ∈ Ioo a b, Function.Periodic (fun x => iteratedDeriv j (fun τ => H τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => H τ x) p.1) p.2)
        (Ioo a b ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => H τ x) t) x| ≤ B) :
    (∀ n : ℤ, ContDiffOn ℝ r (fun t => sf (H t) n) (Ioo a b)) ∧
    (∀ j ≤ r, ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ioo a b, ∀ n : ℤ,
        ‖iteratedDeriv j (fun τ => sf (H τ) n) t‖ ≤
          B / (1 + (n.natAbs : ℝ)) ^ m) := by
  have hderiv_step : ∀ j < r, ∀ n : ℤ, ∀ t ∈ Ioo a b,
      HasDerivAt (fun τ => sf (fun x => iteratedDeriv j (fun s => H s x) τ) n)
        (sf (fun x => iteratedDeriv (j + 1) (fun s => H s x) t) n) t := by
    intro j hj n t ht
    obtain ⟨_, hcd_j, _, _, ⟨Bj, hBj0, hBj⟩⟩ := hH j (Nat.le_of_lt hj) 0
    obtain ⟨hcd_t, hcd_j1, _, _, ⟨Bj1, hBj10, hBj1⟩⟩ := hH (j + 1) hj 0
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := (0 : ℝ)) (b := 1)
      (F := fun τ x => ((iteratedDeriv j (fun s => H s x) τ : ℝ) : ℂ) * eM (-n) x)
      (F' := fun τ x => ((iteratedDeriv (j + 1) (fun s => H s x) τ : ℝ) : ℂ) * eM (-n) x)
      (bound := fun _ => Bj1)
      (s := Ioo a b) (x₀ := t) (isOpen_Ioo.mem_nhds ht)
      (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        exact ((Complex.continuous_ofReal.comp (hcd_j τ hτ).continuous).mul
          (cont_eM (-n))).aestronglyMeasurable)
      (((Complex.continuous_ofReal.comp (hcd_j t ht).continuous).mul
        (cont_eM (-n))).intervalIntegrable _ _)
      (((Complex.continuous_ofReal.comp (hcd_j1 t ht).continuous).mul
        (cont_eM (-n))).aestronglyMeasurable)
      (Eventually.of_forall fun x _ τ hτ => by
        rw [norm_mul, eM_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        simpa [iteratedDeriv_zero] using hBj1 τ hτ x)
      (intervalIntegrable_const)
      (Eventually.of_forall fun x _ τ hτ =>
        ((hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo (hcd_t x) (Nat.lt_succ_self j) hτ).ofReal_comp).mul_const _)
    simpa only [← sf_eM] using h.2
  have hiter_eq : ∀ j ≤ r, ∀ n : ℤ,
      ContDiffOn ℝ j (fun τ => sf (H τ) n) (Ioo a b) ∧
      ∀ t ∈ Ioo a b,
        iteratedDeriv j (fun τ => sf (H τ) n) t =
          sf (fun x => iteratedDeriv j (fun s => H s x) t) n := by
    intro j hj n
    induction j with
    | zero =>
        obtain ⟨_, _, _, hcont0, _⟩ := hH 0 (Nat.zero_le r) 0
        have hc : ContinuousOn (fun τ => sf (H τ) n) (Ioo a b) := by
          rw [continuousOn_iff_continuous_domRestrict]
          let g : (Ioo a b) → ℝ → ℂ := fun τ x => (H τ.1 x : ℂ) * eM (-n) x
          have hg : Continuous (Function.uncurry g) := by
            have h1 : Continuous (fun p : (Ioo a b) × ℝ => H p.1.1 p.2) := by
              have hc' : ContinuousOn (Function.uncurry H) (Ioo a b ×ˢ univ) :=
                hcont0.congr fun p _ => by simp [iteratedDeriv_zero, Function.uncurry]
              exact hc'.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
                fun p => ⟨p.1.2, trivial⟩
            exact ((Complex.continuous_ofReal.comp h1).mul ((cont_eM (-n)).comp continuous_snd)).congr fun _ => rfl
          have hint_c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 1
          exact hint_c.congr fun τ => (sf_eM (H τ.1) n).symm
        exact ⟨contDiffOn_zero.mpr hc, fun t _ => by simp [iteratedDeriv_zero]⟩
    | succ j ih =>
        obtain ⟨hcd_j, heq_j⟩ := ih (Nat.le_of_succ_le hj)
        have hhd : ∀ t ∈ Ioo a b,
            HasDerivAt (iteratedDeriv j (fun τ => sf (H τ) n))
              (sf (fun x => iteratedDeriv (j + 1) (fun s => H s x) t) n) t := by
          intro t ht
          refine (hderiv_step j hj n t ht).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
          exact heq_j τ hτ
        have heq_succ : ∀ t ∈ Ioo a b,
            iteratedDeriv (j + 1) (fun τ => sf (H τ) n) t =
              sf (fun x => iteratedDeriv (j + 1) (fun s => H s x) t) n := by
          intro t ht
          rw [iteratedDeriv_succ]
          exact (hhd t ht).deriv
        obtain ⟨_, _, _, hcont_j1, _⟩ := hH (j + 1) hj 0
        have hc_j1 : ContinuousOn (fun τ => sf
            (fun x => iteratedDeriv (j + 1) (fun s => H s x) τ) n) (Ioo a b) := by
          rw [continuousOn_iff_continuous_domRestrict]
          let g : (Ioo a b) → ℝ → ℂ := fun τ x =>
            ((iteratedDeriv (j + 1) (fun s => H s x) τ.1 : ℝ) : ℂ) * eM (-n) x
          have hg : Continuous (Function.uncurry g) := by
            have h1 : Continuous (fun p : (Ioo a b) × ℝ =>
                iteratedDeriv (j + 1) (fun s => H s p.2) p.1.1) := by
              have hc' : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv (j + 1) (fun s => H s p.2) p.1)
                  (Ioo a b ×ˢ univ) :=
                hcont_j1.congr fun p _ => by simp [iteratedDeriv_zero]
              exact (hc'.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
                fun p => ⟨p.1.2, trivial⟩).congr fun _ => rfl
            exact ((Complex.continuous_ofReal.comp h1).mul ((cont_eM (-n)).comp continuous_snd)).congr fun _ => rfl
          have hint_c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 1
          exact hint_c.congr fun τ => (sf_eM _ n).symm
        have hlift : ∀ (k : ℕ) (g : ℝ → ℂ),
            ContDiffOn ℝ k g (Ioo a b) →
            (∀ t ∈ Ioo a b, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t) →
            ContinuousOn (iteratedDeriv (k + 1) g) (Ioo a b) →
            ContDiffOn ℝ (k + 1) g (Ioo a b) := by
          intro k
          induction k with
          | zero =>
              intro g _ hd hc
              exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo
                (fun t ht => by simpa [iteratedDeriv_zero] using hd t ht) (contDiffOn_zero.mpr hc)
          | succ k ihk =>
              intro g hg hd hc
              have hdg : ContDiffOn ℝ k (deriv g) (Ioo a b) :=
                hg.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl)
              have hrew : ∀ m : ℕ, iteratedDeriv m (deriv g) = iteratedDeriv (m + 1) g := fun m =>
                (iteratedDeriv_succ' (n := m) (f := g)).symm
              have hdg' := ihk (deriv g) hdg (fun t ht => by rw [hrew k, hrew (k + 1)]; exact hd t ht)
                (by rw [hrew (k + 1)]; exact hc)
              exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo
                (fun t ht => ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
                  (by simpa [Nat.cast_succ] using hg)).1 t ht |>.differentiableAt (isOpen_Ioo.mem_nhds ht) |>.hasDerivAt)
                hdg'
        refine ⟨hlift j _ hcd_j (fun t ht => by rw [heq_succ t ht]; exact hhd t ht)
          (hc_j1.congr fun t ht => heq_succ t ht), heq_succ⟩
  refine ⟨fun n => (hiter_eq r le_rfl n).1, fun j hj m => ?_⟩
  obtain ⟨_, _, _, _, ⟨B0, hB0, hB0_le⟩⟩ := hH j hj 0
  obtain ⟨_, hcd_m, hper_j, _, ⟨Bm, hBm, hBm_le⟩⟩ := hH j hj m
  refine ⟨B0 + Bm, by positivity, fun t ht n => ?_⟩
  rw [(hiter_eq j hj n).2 t ht]
  exact nsf_dec m (hcd_m t ht) (hper_j t ht) hB0 hBm
    (fun x => by simpa [iteratedDeriv_zero] using hB0_le t ht x) (hBm_le t ht) n
private lemma st_ac {a b : ℝ} (r : ℕ) {z₀ v : ℝ → ℝ → ℝ}
    (hz : ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x) (Ioo a b)) ∧
      (∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t)) ∧
      (∀ t ∈ Ioo a b, Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) p.1) p.2)
        (Ioo a b ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) x| ≤ B)
    (hv : ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => v τ x) (Ioo a b)) ∧
      (∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => v τ x) t)) ∧
      (∀ t ∈ Ioo a b, Function.Periodic (fun x => iteratedDeriv j (fun τ => v τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => v τ x) p.1) p.2)
        (Ioo a b ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => v τ x) t) x| ≤ B) :
    let H : ℝ → ℝ → ℝ := fun t x => (z₀ t x + v t x) ^ 3
    ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => H τ x) (Ioo a b)) ∧
      (∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => H τ x) t)) ∧
      (∀ t ∈ Ioo a b, Function.Periodic (fun x => iteratedDeriv j (fun τ => H τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => H τ x) p.1) p.2)
        (Ioo a b ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => H τ x) t) x| ≤ B := by
  dsimp only
  have hmul : ∀ {f g : ℝ → ℝ → ℝ},
      (∀ j ≤ r, ∀ m : ℕ,
        (∀ x, ContDiffOn ℝ j (fun τ => f τ x) (Ioo a b)) ∧
        (∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => f τ x) t)) ∧
        (∀ t ∈ Ioo a b, Function.Periodic (fun x => iteratedDeriv j (fun τ => f τ x) t) 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => f τ x) p.1) p.2)
          (Ioo a b ×ˢ univ) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
          |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => f τ x) t) x| ≤ B) →
      (∀ j ≤ r, ∀ m : ℕ,
        (∀ x, ContDiffOn ℝ j (fun τ => g τ x) (Ioo a b)) ∧
        (∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => g τ x) t)) ∧
        (∀ t ∈ Ioo a b, Function.Periodic (fun x => iteratedDeriv j (fun τ => g τ x) t) 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => g τ x) p.1) p.2)
          (Ioo a b ×ˢ univ) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
          |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => g τ x) t) x| ≤ B) →
      ∀ j ≤ r, ∀ m : ℕ,
        (∀ x, ContDiffOn ℝ j (fun τ => f τ x * g τ x) (Ioo a b)) ∧
        (∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t)) ∧
        (∀ t ∈ Ioo a b, Function.Periodic (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) p.1) p.2)
          (Ioo a b ×ˢ univ) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
          |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) x| ≤ B := by
    intro f g hf hg j hj m
    have htime_cd : ∀ x, ContDiffOn ℝ j (fun τ => f τ x * g τ x) (Ioo a b) := fun x =>
      ((hf j hj 0).1 x).mul ((hg j hj 0).1 x)
    have hleib_t : ∀ t ∈ Ioo a b, ∀ x,
        iteratedDeriv j (fun τ => f τ x * g τ x) t =
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            iteratedDeriv i (fun τ => f τ x) t * iteratedDeriv (j - i) (fun τ => g τ x) t := by
      intro t ht x
      have hf1 : ContDiffAt ℝ j (fun τ => f τ x) t := ((hf j hj 0).1 x).contDiffAt (isOpen_Ioo.mem_nhds ht)
      have hg1 : ContDiffAt ℝ j (fun τ => g τ x) t := ((hg j hj 0).1 x).contDiffAt (isOpen_Ioo.mem_nhds ht)
      exact iteratedDeriv_fun_mul hf1 hg1
    have hsp_cd : ∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) := by
      intro t ht
      have hfun : (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) =
          fun x => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            iteratedDeriv i (fun τ => f τ x) t * iteratedDeriv (j - i) (fun τ => g τ x) t :=
        funext (hleib_t t ht)
      rw [hfun]
      exact ContDiff.sum fun i hi => by
        simp only [Finset.mem_range] at hi
        exact (contDiff_const.mul ((hf i (by omega) m).2.1 t ht)).mul ((hg (j - i) (by omega) m).2.1 t ht)
    have hper : ∀ t ∈ Ioo a b,
        Function.Periodic (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) 1 := by
      intro t ht x
      dsimp only
      rw [hleib_t t ht (x + 1), hleib_t t ht x]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have hfp := (hf i (by omega) 0).2.2.1 t ht x
      have hgp := (hg (j - i) (by omega) 0).2.2.1 t ht x
      dsimp only at hfp hgp
      rw [hfp, hgp]
    have hleib_xm : ∀ t ∈ Ioo a b, ∀ x,
        iteratedDeriv m (fun y => iteratedDeriv j (fun τ => f τ y * g τ y) t) x =
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
              iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x *
              iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x := by
      intro t ht x
      have hfun : (fun y => iteratedDeriv j (fun τ => f τ y * g τ y) t) =
          ∑ i ∈ Finset.range (j + 1), (fun y => (j.choose i : ℝ) *
            (iteratedDeriv i (fun τ => f τ y) t * iteratedDeriv (j - i) (fun τ => g τ y) t)) := by
        ext y; simp only [Finset.sum_apply]; rw [hleib_t t ht y]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfun, iteratedDeriv_sum (fun i hi => by
        simp only [Finset.mem_range] at hi
        exact (contDiff_const.mul (((hf i (by omega) m).2.1 t ht).mul ((hg (j - i) (by omega) m).2.1 t ht))).contDiffAt)]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [iteratedDeriv_const_mul_field]
      congr 1
      exact iteratedDeriv_fun_mul ((hf i (by omega) m).2.1 t ht).contDiffAt
        ((hg (j - i) (by omega) m).2.1 t ht).contDiffAt
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ => iteratedDeriv m (fun y => iteratedDeriv j (fun τ => f τ y * g τ y) p.1) p.2)
        (Ioo a b ×ˢ univ) := by
      have hsum_c : ContinuousOn (fun p : ℝ × ℝ =>
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
              iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) p.1) p.2 *
              iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) p.1) p.2)
          (Ioo a b ×ˢ univ) := by
        refine continuousOn_finsetSum _ fun i hi => continuousOn_const.mul ?_
        simp only [Finset.mem_range] at hi
        refine continuousOn_finsetSum _ fun l hl => ?_
        simp only [Finset.mem_range] at hl
        exact (continuousOn_const.mul (hf i (by omega) l).2.2.2.1).mul (hg (j - i) (by omega) (m - l)).2.2.2.1
      exact hsum_c.congr fun p hp => hleib_xm p.1 hp.1 p.2
    have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
        |iteratedDeriv m (fun y => iteratedDeriv j (fun τ => f τ y * g τ y) t) x| ≤ B := by
      have hterm_b : ∀ i l : ℕ,
          ∃ Bijl : ℝ, 0 ≤ Bijl ∧ ∀ (hi : i ∈ Finset.range (j + 1)) (hl : l ∈ Finset.range (m + 1)),
            ∀ t ∈ Ioo a b, ∀ x,
              |(j.choose i : ℝ) * ((m.choose l : ℝ) *
                iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x *
                iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x)| ≤ Bijl := by
        intro i l
        by_cases hi : i ∈ Finset.range (j + 1)
        · by_cases hl : l ∈ Finset.range (m + 1)
          · have hi' : i ≤ j := by simp only [Finset.mem_range] at hi; omega
            have hl' : l ≤ m := by simp only [Finset.mem_range] at hl; omega
            obtain ⟨Bf, hBf0, hBf⟩ := (hf i (by omega) l).2.2.2.2
            obtain ⟨Bg, hBg0, hBg⟩ := (hg (j - i) (by omega) (m - l)).2.2.2.2
            refine ⟨(j.choose i : ℝ) * ((m.choose l : ℝ) * Bf * Bg), by positivity, fun _ _ t ht x => ?_⟩
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 : (m.choose l : ℝ) * |iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x| *
                |iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x| ≤
                (m.choose l : ℝ) * Bf * Bg :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hBf t ht x) (Nat.cast_nonneg _))
                (hBg t ht x) (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          · exact ⟨0, le_rfl, fun _ hl' => (hl hl').elim⟩
        · exact ⟨0, le_rfl, fun hi' => (hi hi').elim⟩
      choose Bijl hBijl0 hBijl using hterm_b
      refine ⟨∑ i ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (m + 1), Bijl i l,
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hBijl0 i l, fun t ht x => ?_⟩
      rw [hleib_xm t ht x]
      calc |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
                iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x *
                iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x|
          ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) *
              ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
                iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x *
                iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (m + 1), Bijl i l := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mul_sum]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun l hl => hBijl i l hi hl t ht x)
    exact ⟨htime_cd, hsp_cd, hper, hcont, hbound⟩
  have hadd : ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x + v τ x) (Ioo a b)) ∧
      (∀ t ∈ Ioo a b, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x + v τ x) t)) ∧
      (∀ t ∈ Ioo a b, Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x + v τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x + v τ x) p.1) p.2)
        (Ioo a b ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x + v τ x) t) x| ≤ B := by
    intro j hj m
    have heq_t : ∀ t ∈ Ioo a b, ∀ x,
        iteratedDeriv j (fun τ => z₀ τ x + v τ x) t =
          iteratedDeriv j (fun τ => z₀ τ x) t + iteratedDeriv j (fun τ => v τ x) t := fun t ht x =>
      iteratedDeriv_fun_add (((hz j hj 0).1 x).contDiffAt (isOpen_Ioo.mem_nhds ht))
        (((hv j hj 0).1 x).contDiffAt (isOpen_Ioo.mem_nhds ht))
    have heq_xm : ∀ t ∈ Ioo a b, ∀ x,
        iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z₀ τ y + v τ y) t) x =
          iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z₀ τ y) t) x +
          iteratedDeriv m (fun y => iteratedDeriv j (fun τ => v τ y) t) x := by
      intro t ht x
      have hfun : (fun y => iteratedDeriv j (fun τ => z₀ τ y + v τ y) t) =
          fun y => iteratedDeriv j (fun τ => z₀ τ y) t + iteratedDeriv j (fun τ => v τ y) t :=
        funext (heq_t t ht)
      rw [hfun]
      exact iteratedDeriv_fun_add ((hz j hj m).2.1 t ht).contDiffAt ((hv j hj m).2.1 t ht).contDiffAt
    obtain ⟨Bz, hBz0, hBz⟩ := (hz j hj m).2.2.2.2
    obtain ⟨Bv, hBv0, hBv⟩ := (hv j hj m).2.2.2.2
    refine ⟨fun x => ((hz j hj 0).1 x).add ((hv j hj 0).1 x),
      fun t ht => by
        have hfun : (fun y => iteratedDeriv j (fun τ => z₀ τ y + v τ y) t) =
            fun y => iteratedDeriv j (fun τ => z₀ τ y) t + iteratedDeriv j (fun τ => v τ y) t :=
          funext (heq_t t ht)
        rw [hfun]; exact ((hz j hj m).2.1 t ht).add ((hv j hj m).2.1 t ht),
      fun t ht x => by
        dsimp only
        have hzp := (hz j hj 0).2.2.1 t ht x
        have hvp := (hv j hj 0).2.2.1 t ht x
        dsimp only at hzp hvp
        rw [heq_t t ht (x + 1), heq_t t ht x, hzp, hvp],
      ((hz j hj m).2.2.2.1.add (hv j hj m).2.2.2.1).congr fun p hp => heq_xm p.1 hp.1 p.2,
      ⟨Bz + Bv, by positivity, fun t ht x => by
        rw [heq_xm t ht x]; exact (abs_add_le _ _).trans (add_le_add (hBz t ht x) (hBv t ht x))⟩⟩
  have hcb := hmul hadd (hmul hadd hadd)
  intro j hj m
  have hfun : ∀ τ x, (z₀ τ x + v τ x) ^ 3 = (z₀ τ x + v τ x) * ((z₀ τ x + v τ x) * (z₀ τ x + v τ x)) :=
    fun τ x => by ring
  simpa only [hfun] using hcb j hj m
private noncomputable def sPhys (β t₀ : ℝ) (a b : ℤ → ℂ) (zHat : ℝ → ℤ → ℂ) (t x : ℝ) : ℝ :=
  (∑' n : ℤ, sHat β t₀ a b zHat t n * eM n x).re
set_option maxHeartbeats 800000 in
private lemma sP_boot {β t₀ δ Ma Mb Mz : ℝ} (hβ : 1 / 3 ≤ β) (hβ1 : β < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_small : 12 * δ * C_tri * (Mz + (2 * (Ma + 2 * Mb) + 1)) ^ 3 ≤ 1)
    {a b : ℤ → ℂ} {z₀ : ℝ → ℝ → ℝ}
    (ha : SB β Ma a) (hb : SB 0 Mb b)
    (haconj : ∀ n, a (-n) = starRingEnd ℂ (a n)) (hbconj : ∀ n, b (-n) = starRingEnd ℂ (b n))
    (hak_all : ∀ k : ℕ, ∃ Mak Mbk : ℝ, SB ((k : ℝ) + β) Mak a ∧ SB (k : ℝ) Mbk b)
    (hz_c0 : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Continuous (z₀ t) ∧ Function.Periodic (z₀ t) 1)
    (hz_cont : SC β (t₀ - δ) (t₀ + δ) (fun τ n => sf (z₀ τ) n))
    (hz_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB β Mz (fun n => sf (z₀ t) n))
    (hz_k_all : ∀ k : ℕ, ∃ Mzk : ℝ, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB ((k : ℝ) + β) Mzk (fun n => sf (z₀ t) n))
    (hz_ts : ∀ (j m : ℕ),
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t)) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) p.1) p.2)
        (Ioo (t₀ - δ) (t₀ + δ) ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) x| ≤ B) :
    let zHat : ℝ → ℤ → ℂ := fun τ n => sf (z₀ τ) n
    let v := sPhys β t₀ a b zHat
    let hatV := sHat β t₀ a b zHat
    let hatH : ℝ → ℤ → ℂ := fun τ n => sf (fun x => (z₀ τ x + v τ x) ^ 3) n
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x, (v t x : ℂ) = ∑' n : ℤ, hatV t n * eM n x) ∧
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Continuous (v t) ∧ Function.Periodic (v t) 1) ∧
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n, sf (v t) n = hatV t n) ∧
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n,
      hatH t n = conv3 (fun j => zHat t j + hatV t j) (fun j => zHat t j + hatV t j) (fun j => zHat t j + hatV t j) n) ∧
    (∀ n : ℤ, ContDiffOn ℝ ∞ (fun t => hatV t n) (Ioo (t₀ - δ) (t₀ + δ))) ∧
    (∀ p m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ n : ℤ, ‖iteratedDeriv p (fun τ => hatV τ n) t‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m) ∧
    (∀ n : ℤ, hatV t₀ n = a n ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun τ => hatV τ n) (lHat' β t₀ a b t n + dHat' β t₀ hatH t n) t) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun s => lHat' β t₀ a b s n + dHat' β t₀ hatH s n)
          (-((freq β n ^ 2 : ℝ) : ℂ) * hatV t n - hatH t n) t)) ∧
    (∀ k : ℕ, ∃ Bv Bv' : ℝ, 0 ≤ Bv ∧ 0 ≤ Bv' ∧ ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB ((k : ℝ) + β) Bv (hatV t) ∧
      SB (k : ℝ) Bv' (fun n => lHat' β t₀ a b t n + dHat' β t₀ hatH t n)) := by
  dsimp only
  have hβ0 : 0 < β := by linarith
  have hβle1 : β ≤ 1 := by linarith
  let zHat : ℝ → ℤ → ℂ := fun τ n => sf (z₀ τ) n
  let v := sPhys β t₀ a b zHat
  let hatV := sHat β t₀ a b zHat
  let hatH : ℝ → ℤ → ℂ := fun τ n => sf (fun x => (z₀ τ x + v τ x) ^ 3) n
  have hz_conj : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n, zHat t (-n) = starRingEnd ℂ (zHat t n) :=
    fun t ht n => sf_conj (hz_c0 t ht).1 n
  have hprops := sH_prop hβ hβle1 hδ0 hδ1 hδ_small ha hb haconj hbconj hz_cont hz_bd hz_conj
  have hhatV_sob : ∀ k : ℕ, ∃ Bk : ℝ, 0 ≤ Bk ∧ ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB ((k : ℝ) + β) Bk (hatV t) := by
    intro k
    obtain ⟨Mak, Mbk, hak, hbk⟩ := hak_all k
    obtain ⟨Mzk, hzk⟩ := hz_k_all k
    exact sH_hi k hβ hβle1 hδ0 hδ1 hδ_small ha hb haconj hbconj hz_cont hz_bd hz_conj hak hbk hzk
  have hdec0 : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n : ℤ,
      ‖hatV t n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m := by
    intro m
    obtain ⟨Bm, hBm0, hBm⟩ := hhatV_sob m
    exact ⟨Bm, hBm0, fun t ht n => (hBm t ht).dec_1 m hβ0.le n⟩
  have hhatV_sum : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Summable (fun n : ℤ => ‖hatV t n‖) := by
    intro t ht
    obtain ⟨B2, _, hB2⟩ := hdec0 2
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by simpa [div_eq_mul_inv, one_div] using hB2 t ht n)
      (sum_inv2.mul_left B2)
  have hv_eqC : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x, (v t x : ℂ) = ∑' n : ℤ, hatV t n * eM n x :=
    fun t ht x => cts_re (hhatV_sum t ht) (hprops.2.2.2.1 t ht) x
  have hv_cp : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Continuous (v t) ∧ Function.Periodic (v t) 1 := by
    intro t ht
    obtain ⟨B2, _, hB2⟩ := hdec0 2
    constructor
    · have hcC : Continuous (fun x => ∑' n : ℤ, hatV t n * eM n x) :=
        continuous_tsum (fun n => continuous_const.mul (cont_eM n))
          (sum_inv2.mul_left B2) fun n x => by
            rw [norm_mul, eM_norm, mul_one]; simpa [div_eq_mul_inv, one_div] using hB2 t ht n
      exact Complex.continuous_re.comp hcC
    · intro x
      apply Complex.ofReal_injective
      rw [hv_eqC t ht (x + 1), hv_eqC t ht x]
      congr 1; ext n; rw [eM_per n x]
  have hsf_v : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n, sf (v t) n = hatV t n :=
    fun t ht n => sf_tsum (hhatV_sum t ht) (hv_eqC t ht) n
  have hhatH_eq : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n,
      hatH t n = conv3 (fun j => zHat t j + hatV t j) (fun j => zHat t j + hatV t j) (fun j => zHat t j + hatV t j) n := by
    intro t ht n
    have hsf_add : ∀ k, sf (fun x => z₀ t x + v t x) k = zHat t k + hatV t k := by
      intro k
      dsimp only [zHat]
      rw [← hsf_v t ht k, sf_eM, sf_eM, sf_eM]
      have hi1 : IntervalIntegrable (fun x => (z₀ t x : ℂ) * eM (-k) x) volume 0 1 :=
        ((Complex.continuous_ofReal.comp (hz_c0 t ht).1).mul (cont_eM (-k))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => (v t x : ℂ) * eM (-k) x) volume 0 1 :=
        ((Complex.continuous_ofReal.comp (hv_cp t ht).1).mul (cont_eM (-k))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun x _ => by push_cast; ring
    obtain ⟨Mz2, hMz2⟩ := hz_k_all 2
    have hsum_z : Summable (fun k : ℤ => ‖zHat t k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by simpa [div_eq_mul_inv, one_div] using (hMz2 t ht).dec_1 2 hβ0.le k)
        (sum_inv2.mul_left Mz2)
    have hsum_zv : Summable (fun k : ℤ => ‖sf (fun x => z₀ t x + v t x) k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by rw [hsf_add k]; exact norm_add_le _ _) (hsum_z.add (hhatV_sum t ht))
    have hc_zv : Continuous (fun x => z₀ t x + v t x) := (hz_c0 t ht).1.add (hv_cp t ht).1
    have hp_zv : Function.Periodic (fun x => z₀ t x + v t x) 1 := fun x => by
      dsimp only; rw [(hz_c0 t ht).2 x, (hv_cp t ht).2 x]
    have hcb : (fun x => (z₀ t x + v t x) ^ 3) = fun x => (z₀ t x + v t x) * (z₀ t x + v t x) * (z₀ t x + v t x) := by
      ext x; ring
    dsimp only [hatH]
    rw [hcb, sf_mul3 hc_zv hc_zv hc_zv hp_zv hp_zv hp_zv hsum_zv hsum_zv hsum_zv n]
    simp only [funext hsf_add]
  have hR_tot_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB β (Mz + (2 * (Ma + 2 * Mb) + 1)) (fun j => zHat t j + hatV t j) :=
    fun t ht => (hz_bd t ht).add (hprops.2.2.1 t ht)
  have hhatH_cont : ∀ n : ℤ, ContinuousOn (fun τ => hatH τ n) (Icc (t₀ - δ) (t₀ + δ)) := by
    intro n
    have hc := (hz_cont.add hprops.2.1).c3_cont hβ hR_tot_bd n
    exact hc.congr fun τ hτ => hhatH_eq τ hτ n
  have hhatH_sob : ∀ k : ℕ, ∃ Bh : ℝ, 0 ≤ Bh ∧ ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB (k : ℝ) Bh (hatH t) := by
    intro k
    obtain ⟨Bv, hBv0, hBv⟩ := hhatV_sob k
    obtain ⟨Mzk, hzk⟩ := hz_k_all k
    set Rtot := Mz + (2 * (Ma + 2 * Mb) + 1)
    have hMz0 : 0 ≤ Mz := (hz_bd t₀ ⟨by linarith, by linarith⟩).1
    have hRtot0 : 0 ≤ Rtot := by have := ha.1; have := hb.1; dsimp [Rtot]; linarith
    have hMzk0 : 0 ≤ Mzk := (hzk t₀ ⟨by linarith, by linarith⟩).1
    refine ⟨(3 : ℝ) ^ (k + 1) * C_tri * (Mzk + Bv) * Rtot ^ 2, by have := C_tri_pos; positivity, fun t ht => ?_⟩
    have hw13 := (hR_tot_bd t ht).mono_σ hβ
    have hwk := ((hzk t ht).add (hBv t ht)).mono_σ (by linarith : (k : ℝ) + 1 / 3 ≤ (k : ℝ) + β)
    have htame := c3_tame k hw13 hw13 hw13 hwk hwk hwk
    have heq_fn : hatH t = conv3 (fun j => zHat t j + hatV t j) (fun j => zHat t j + hatV t j)
        (fun j => zHat t j + hatV t j) := funext (hhatH_eq t ht)
    rw [heq_fn]
    exact htame.mono_M (le_of_eq (by rw [pow_succ]; ring))
  have hsob_both : ∀ k : ℕ, ∃ Bv Bv' : ℝ, 0 ≤ Bv ∧ 0 ≤ Bv' ∧ ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB ((k : ℝ) + β) Bv (hatV t) ∧
      SB (k : ℝ) Bv' (fun n => lHat' β t₀ a b t n + dHat' β t₀ hatH t n) := by
    intro k
    obtain ⟨Bv, hBv0, hBv⟩ := hhatV_sob k
    obtain ⟨Mak, Mbk, hak, hbk⟩ := hak_all k
    obtain ⟨Bh, hBh0, hBh⟩ := hhatH_sob k
    refine ⟨Bv, (Mak + Mbk) + δ * Bh, hBv0, by have := hak.1; have := hbk.1; positivity, fun t ht => ⟨hBv t ht, ?_⟩⟩
    have h1 : SB (k : ℝ) (Mak + Mbk) (lHat' β t₀ a b t) := by
      have := lHat'_sobolev_bound (t₀ := t₀) hβ0 hak (by simpa [add_sub_cancel_right] using hbk) t
      simpa [add_sub_cancel_right] using this
    have h2 := dHat'_sobolev_const (β := β) hδ0 hBh0 hhatH_cont hBh ht
    exact h1.add h2
  have ht0_mem : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hmode : ∀ n : ℤ, hatV t₀ n = a n ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun τ => hatV τ n) (lHat' β t₀ a b t n + dHat' β t₀ hatH t n) t) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun s => lHat' β t₀ a b s n + dHat' β t₀ hatH s n)
          (-((freq β n ^ 2 : ℝ) : ℂ) * hatV t n - hatH t n) t) := by
    intro n
    have hlin := mlw_d hβ0 t₀ a b n
    have hduh := mdh_d hβ0 ht0_mem n (hhatH_cont n)
    dsimp only at hduh
    have hfp : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        hatV t n = lHat β t₀ a b t n + dHat β t₀ hatH t n := by
      intro t ht
      dsimp only [hatV]
      rw [hprops.2.2.2.2 t ht n]
      congr 1
      unfold dHat
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτm : τ ∈ Icc (t₀ - δ) (t₀ + δ) := by
        rcases le_total t₀ t with hle | hge
        · rw [uIcc_of_le hle] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
        · rw [uIcc_of_ge hge] at hτ; exact ⟨ht.1.trans hτ.1, by linarith [hτ.2]⟩
      rw [hhatH_eq τ hτm n]
    refine ⟨by rw [hfp t₀ ⟨by linarith, by linarith⟩, hlin.1]; simp [dHat], fun t ht => ?_, fun t ht => ?_⟩
    · have hd := (hlin.2.2.1 t).fun_add (hduh.2.2.1 t ht)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hfp s (Ioo_subset_Icc_self hs)
    · have hd := (hlin.2.2.2 t).fun_add (hduh.2.2.2 t ht)
      have hval : -((freq β n ^ 2 : ℝ) : ℂ) * lHat β t₀ a b t n +
          (-((freq β n ^ 2 : ℝ) : ℂ) * (-(∫ τ in t₀..t, ((sM β (t - τ) n : ℝ) : ℂ) * hatH τ n)) - hatH t n) =
          -((freq β n ^ 2 : ℝ) : ℂ) * hatV t n - hatH t n := by
        have hfp' := hfp t (Ioo_subset_Icc_self ht)
        dsimp only [dHat] at hfp'
        rw [hfp']; ring
      rwa [hval] at hd
  have hind : ∀ p : ℕ,
      (∀ n : ℤ, ContDiffOn ℝ p (fun t => hatV t n) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ j ≤ p, ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ n : ℤ,
          ‖iteratedDeriv j (fun τ => hatV τ n) t‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p IH =>
        match p with
        | 0 =>
            refine ⟨fun n => contDiffOn_zero.mpr fun t ht => ((hmode n).2.1 t ht).continuousAt.continuousWithinAt,
              fun j hj m => ?_⟩
            have hj0 : j = 0 := by omega
            subst hj0
            obtain ⟨B, hB0, hB⟩ := hdec0 m
            exact ⟨B, hB0, fun t ht n => by simpa [iteratedDeriv_zero] using hB t (Ioo_subset_Icc_self ht) n⟩
        | 1 =>
            refine ⟨fun n => contDiffOn_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.1
              (contDiffOn_zero.mpr fun t ht => ((hmode n).2.2 t ht).continuousAt.continuousWithinAt),
              fun j hj m => ?_⟩
            rcases Nat.eq_zero_or_pos j with rfl | hj1
            · obtain ⟨B, hB0, hB⟩ := hdec0 m
              exact ⟨B, hB0, fun t ht n => by simpa [iteratedDeriv_zero] using hB t (Ioo_subset_Icc_self ht) n⟩
            · have hj_eq : j = 1 := by omega
              subst hj_eq
              obtain ⟨_, Bv', _, hBv'0, hBv'⟩ := hsob_both m
              refine ⟨Bv', hBv'0, fun t ht n => ?_⟩
              rw [iteratedDeriv_one, ((hmode n).2.1 t ht).deriv]
              exact (hBv' t (Ioo_subset_Icc_self ht)).2.dec_n m n
        | r + 2 =>
            obtain ⟨hcd_r, hdec_r⟩ := IH r (by omega)
            obtain ⟨_, hdec_r1⟩ := IH (r + 1) (by omega)
            have hv_st := fs_st ht0_mem r
              (fun t ht x => hv_eqC t (Ioo_subset_Icc_self ht) x) hcd_r hdec_r
            have hH_st := st_ac r (fun j _ m => hz_ts j m)
              (fun j hj m => let h := hv_st j hj m; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
            obtain ⟨hhatH_cd, hhatH_dec⟩ := sf_td r hH_st
            have hcd_r2 : ∀ n : ℤ, ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (fun t => hatV t n) (Ioo (t₀ - δ) (t₀ + δ)) := by
              intro n
              have hrhs_cd : ContDiffOn ℝ r (fun t => -((freq β n ^ 2 : ℝ) : ℂ) * hatV t n - hatH t n)
                  (Ioo (t₀ - δ) (t₀ + δ)) :=
                (contDiffOn_const.mul (hcd_r n)).sub (hhatH_cd n)
              have hv1_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
                  (fun s => lHat' β t₀ a b s n + dHat' β t₀ hatH s n) (Ioo (t₀ - δ) (t₀ + δ)) :=
                contDiffOn_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.2 hrhs_cd
              exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.1 hv1_cd
            refine ⟨hcd_r2, fun j hj m => ?_⟩
            by_cases hjl : j ≤ r + 1
            · exact hdec_r1 j hjl m
            · have hj_eq : j = r + 2 := by omega
              subst hj_eq
              obtain ⟨Bv, hBv0, hBv⟩ := hdec_r r le_rfl (m + 1)
              obtain ⟨Bh, hBh0, hBh⟩ := hhatH_dec r le_rfl m
              refine ⟨2 * Real.pi * Bv + Bh, by positivity, fun t ht n => ?_⟩
              have h1 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.1 (r + 1) ht
              have h2 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.2 r ht
              rw [h1, h2]
              have hsub_id : iteratedDeriv r (fun τ => -((freq β n ^ 2 : ℝ) : ℂ) * hatV τ n - hatH τ n) t =
                  -((freq β n ^ 2 : ℝ) : ℂ) * iteratedDeriv r (fun τ => hatV τ n) t -
                  iteratedDeriv r (fun τ => hatH τ n) t := by
                have hcd1 : ContDiffAt ℝ r (fun τ => -((freq β n ^ 2 : ℝ) : ℂ) * hatV τ n) t :=
                  (contDiffOn_const.mul (hcd_r n)).contDiffAt (isOpen_Ioo.mem_nhds ht)
                have hcd2 : ContDiffAt ℝ r (fun τ => hatH τ n) t :=
                  (hhatH_cd n).contDiffAt (isOpen_Ioo.mem_nhds ht)
                rw [iteratedDeriv_fun_sub hcd1 hcd2, iteratedDeriv_const_mul_field]
              rw [hsub_id]
              have ht1 : ‖-((freq β n ^ 2 : ℝ) : ℂ) * iteratedDeriv r (fun τ => hatV τ n) t‖ ≤
                  2 * Real.pi * Bv / (1 + (n.natAbs : ℝ)) ^ m := by
                rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have hf2 := fsq_le hβ0 hβ1 n
                have hpos : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
                calc freq β n ^ 2 * ‖iteratedDeriv r (fun τ => hatV τ n) t‖
                    ≤ (2 * Real.pi * (1 + (n.natAbs : ℝ))) * (Bv / (1 + (n.natAbs : ℝ)) ^ (m + 1)) :=
                      mul_le_mul hf2 (hBv t ht n) (norm_nonneg _) (by positivity)
                  _ = 2 * Real.pi * Bv / (1 + (n.natAbs : ℝ)) ^ m := by
                      rw [pow_succ]; field_simp [hpos.ne']
              calc ‖-((freq β n ^ 2 : ℝ) : ℂ) * iteratedDeriv r (fun τ => hatV τ n) t -
                      iteratedDeriv r (fun τ => hatH τ n) t‖
                  ≤ ‖-((freq β n ^ 2 : ℝ) : ℂ) * iteratedDeriv r (fun τ => hatV τ n) t‖ +
                    ‖iteratedDeriv r (fun τ => hatH τ n) t‖ := norm_sub_le _ _
                _ ≤ 2 * Real.pi * Bv / (1 + (n.natAbs : ℝ)) ^ m + Bh / (1 + (n.natAbs : ℝ)) ^ m :=
                    add_le_add ht1 (hBh t ht n)
                _ = (2 * Real.pi * Bv + Bh) / (1 + (n.natAbs : ℝ)) ^ m := by ring
  exact ⟨hv_eqC, hv_cp, hsf_v, hhatH_eq, fun n => contDiffOn_infty.mpr fun p => (hind p).1 n,
    fun p m => (hind p).2 p le_rfl m, hmode, hsob_both⟩
set_option maxHeartbeats 800000 in
private lemma sP_pde {β t₀ δ Ma Mb Mz : ℝ} (hβ : 1 / 3 ≤ β) (hβ1 : β < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_small : 12 * δ * C_tri * (Mz + (2 * (Ma + 2 * Mb) + 1)) ^ 3 ≤ 1)
    {a b : ℤ → ℂ} {z₀ : ℝ → ℝ → ℝ}
    (ha : SB β Ma a) (hb : SB 0 Mb b)
    (haconj : ∀ n, a (-n) = starRingEnd ℂ (a n)) (hbconj : ∀ n, b (-n) = starRingEnd ℂ (b n))
    (hak_all : ∀ k : ℕ, ∃ Mak Mbk : ℝ, SB ((k : ℝ) + β) Mak a ∧ SB (k : ℝ) Mbk b)
    (hz_c0 : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Continuous (z₀ t) ∧ Function.Periodic (z₀ t) 1)
    (hz_cont : SC β (t₀ - δ) (t₀ + δ) (fun τ n => sf (z₀ τ) n))
    (hz_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB β Mz (fun n => sf (z₀ t) n))
    (hz_k_all : ∀ k : ℕ, ∃ Mzk : ℝ, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      SB ((k : ℝ) + β) Mzk (fun n => sf (z₀ t) n))
    (hz_ts : ∀ (j m : ℕ),
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t)) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) p.1) p.2)
        (Ioo (t₀ - δ) (t₀ + δ) ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) x| ≤ B) :
    let zHat : ℝ → ℤ → ℂ := fun τ n => sf (z₀ τ) n
    let v := sPhys β t₀ a b zHat
    let hatH : ℝ → ℤ → ℂ := fun τ n => sf (fun x => (z₀ τ x + v τ x) ^ 3) n
    (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x : ℝ, ContDiffAt ℝ ∞ (Function.uncurry v) (t, x)) ∧
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Continuous (v t) ∧ Function.Periodic (v t) 1) ∧
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ n : ℤ,
      sf (v t) n = sHat β t₀ a b zHat t n) ∧
    (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ n : ℤ,
      sf (wv v t) n =
        lHat' β t₀ a b t n + dHat' β t₀ hatH t n) ∧
    (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ n : ℤ,
      sf (fun x => iteratedDeriv 2 (fun τ => v τ x) t) n +
        ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * sf (v t) n +
        hatH t n = 0) ∧
    (∀ n : ℤ,
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun τ => sf (v τ) n)
          (sf (wv v t) n) t) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun τ => sf (wv v τ) n)
          (-((freq β n ^ 2 : ℝ) : ℂ) * sf (v t) n - hatH t n) t)) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ n : ℤ,
      ‖sf (v t) n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 3 ∧
      ‖sf (wv v t) n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 3 ∧
      ‖hatH t n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 3) ∧
    (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      Continuous (wv v t) ∧
      Function.Periodic (wv v t) 1 ∧
      Continuous (fun x => iteratedDeriv 2 (fun τ => v τ x) t)) ∧
    (∀ x, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ => v τ x) (wv v t x) t) ∧
    (∃ Bv : ℝ, 0 ≤ Bv ∧ ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x,
      |v t x| ≤ Bv ∧ |wv v t x| ≤ Bv) ∧
    (∀ k : ℕ, ∃ Bv Bv' : ℝ, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      SB ((k : ℝ) + β) Bv (sf (v t)) ∧
      SB (k : ℝ) Bv' (sf (wv v t))) := by
  dsimp only
  let zHat : ℝ → ℤ → ℂ := fun τ n => sf (z₀ τ) n
  let v := sPhys β t₀ a b zHat
  let hatV := sHat β t₀ a b zHat
  let hatH : ℝ → ℤ → ℂ := fun τ n => sf (fun x => (z₀ τ x + v τ x) ^ 3) n
  obtain ⟨hv_eqC, hv_cp, hsf_v, hhatH_eq, hhat_inf, hhat_dec, hmode, hsob_both⟩ :=
    sP_boot hβ hβ1 hδ0 hδ1 hδ_small ha hb haconj hbconj hak_all hz_c0 hz_cont hz_bd hz_k_all hz_ts
  have ht0_mem : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hjoint : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x : ℝ, ContDiffAt ℝ ∞ (Function.uncurry v) (t, x) := by
    intro t ht x
    set r : ℝ := min (t - (t₀ - δ)) ((t₀ + δ) - t) / 2
    have hrpos : 0 < r := by
      have h1 : 0 < t - (t₀ - δ) := by linarith [ht.1]
      have h2 : 0 < (t₀ + δ) - t := by linarith [ht.2]
      dsimp [r]; positivity
    have hr_sub : ∀ s : ℝ, |s - t| < 2 * r → s ∈ Ioo (t₀ - δ) (t₀ + δ) := by
      intro s hs
      have h1 : 2 * r ≤ t - (t₀ - δ) := by dsimp [r]; linarith [min_le_left (t - (t₀ - δ)) ((t₀ + δ) - t)]
      have h2 : 2 * r ≤ (t₀ + δ) - t := by dsimp [r]; linarith [min_le_right (t - (t₀ - δ)) ((t₀ + δ) - t)]
      have habs := abs_lt.mp hs
      exact ⟨by linarith, by linarith⟩
    let φ : ContDiffBump t := ⟨r / 2, r, by positivity, by linarith⟩
    let φC : ℝ → ℂ := fun τ => (φ τ : ℂ)
    have hφC_cd : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp φ.contDiff
    let aFun : ℤ → ℝ → ℂ := fun n τ => φC τ * hatV τ n
    have ha_zero_out : ∀ n : ℤ, ∀ τ : ℝ, r ≤ |τ - t| → aFun n τ = 0 := by
      intro n τ hτ
      have hnot : τ ∉ Function.support φ := by
        rw [φ.support_eq, Metric.mem_ball, Real.dist_eq]; exact not_lt.mpr hτ
      rw [Function.notMem_support] at hnot
      simp [aFun, φC, hnot]
    have ha_cd : ∀ n : ℤ, ContDiff ℝ ∞ (aFun n) := by
      intro n
      rw [contDiff_iff_contDiffAt]
      intro τ
      by_cases hτ : τ ∈ Ioo (t₀ - δ) (t₀ + δ)
      · exact hφC_cd.contDiffAt.mul ((hhat_inf n).contDiffAt (isOpen_Ioo.mem_nhds hτ))
      · have hge : 2 * r ≤ |τ - t| := by by_contra hlt; exact hτ (hr_sub τ (not_le.mp hlt))
        refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [Metric.ball_mem_nhds τ (show 0 < r / 2 by positivity)] with s hs
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_ge : r ≤ |s - t| := by
          have htri := abs_sub (τ - t) (τ - s)
          have hsub : (τ - t) - (τ - s) = s - t := by ring
          have hle1 : |τ - t| - |τ - s| ≤ |s - t| := by
            have := abs_sub_abs_le_abs_sub (τ - t) (τ - s)
            rwa [hsub] at this
          rw [abs_sub_comm] at hs
          linarith [(abs_lt.mp hs).2]
        exact ha_zero_out n s hs_ge
    have ha_dec : ∀ (i m : ℕ), ∃ A : ℝ, 0 ≤ A ∧
        ∀ (τ : ℝ) (n : ℤ), ‖iteratedDeriv i (aFun n) τ‖ ≤ A / (1 + (n.natAbs : ℝ)) ^ m := by
      intro i m
      have hφ_b : ∀ j : ℕ, ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ τ : ℝ, ‖iteratedDeriv j φC τ‖ ≤ Cφ := by
        intro j
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := t - 2 * r) (b := t + 2 * r)).exists_bound_of_continuousOn
          (hφC_cd.continuous_iteratedDeriv j (nc_inf j)).continuousOn
        refine ⟨max M 0, le_max_right _ _, fun τ => ?_⟩
        by_cases hτ : τ ∈ Icc (t - 2 * r) (t + 2 * r)
        · exact (hM τ hτ).trans (le_max_left _ _)
        · have hge : 2 * r < |τ - t| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hτ
            rcases hτ with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hev : φC =ᶠ[𝓝 τ] (0 : ℝ → ℂ) := by
            filter_upwards [Metric.ball_mem_nhds τ (show 0 < r / 2 by positivity)] with s hs
            rw [Metric.mem_ball, Real.dist_eq] at hs
            have hs_ge : r ≤ |s - t| := by
              have hle1 : |τ - t| - |τ - s| ≤ |s - t| := by
                have := abs_sub_abs_le_abs_sub (τ - t) (τ - s)
                rwa [show (τ - t) - (τ - s) = s - t by ring] at this
              rw [abs_sub_comm] at hs
              linarith [(abs_lt.mp hs).2]
            have hnot : s ∉ Function.support φ := by
              rw [φ.support_eq, Metric.mem_ball, Real.dist_eq]; exact not_lt.mpr hs_ge
            rw [Function.notMem_support] at hnot
            simp [φC, hnot]
          rw [hev.iteratedDeriv_eq j]
          have : iteratedDeriv j (0 : ℝ → ℂ) τ = 0 := by
            have : (0 : ℝ → ℂ) = fun _ => (0 : ℂ) := rfl
            rw [this, iteratedDeriv_const]; split_ifs <;> rfl
          rw [this, norm_zero]
          exact le_max_right _ _
      choose Cφ hCφ0 hCφ using hφ_b
      choose Bv hBv0 hBv using fun j => hhat_dec j m
      refine ⟨∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Cφ j * Bv (i - j),
        Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCφ0 j)) (hBv0 _),
        fun τ n => ?_⟩
      by_cases hτ : τ ∈ Ioo (t₀ - δ) (t₀ + δ)
      · have hleib : iteratedDeriv i (aFun n) τ = ∑ j ∈ Finset.range (i + 1),
            (i.choose j : ℝ) * iteratedDeriv j φC τ * iteratedDeriv (i - j) (fun s => hatV s n) τ := by
          have := iteratedDeriv_fun_mul (hφC_cd.contDiffAt.of_le (nc_inf i))
            (((hhat_inf n).contDiffAt (isOpen_Ioo.mem_nhds hτ)).of_le (nc_inf i)) (n := i)
          simpa [aFun] using this
        rw [hleib]
        calc ‖∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * iteratedDeriv j φC τ * iteratedDeriv (i - j) (fun s => hatV s n) τ‖
            ≤ ∑ j ∈ Finset.range (i + 1),
                ‖(i.choose j : ℝ) * iteratedDeriv j φC τ * iteratedDeriv (i - j) (fun s => hatV s n) τ‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * Cφ j * (Bv (i - j) / (1 + (n.natAbs : ℝ)) ^ m) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hCφ j τ) (Nat.cast_nonneg _))
                (hBv (i - j) τ hτ n) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hCφ0 j))
          _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Cφ j * Bv (i - j)) / (1 + (n.natAbs : ℝ)) ^ m := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
      · have hge : 2 * r ≤ |τ - t| := by by_contra hlt; exact hτ (hr_sub τ (not_le.mp hlt))
        have hev : aFun n =ᶠ[𝓝 τ] (0 : ℝ → ℂ) := by
          filter_upwards [Metric.ball_mem_nhds τ (show 0 < r / 2 by positivity)] with s hs
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hs_ge : r ≤ |s - t| := by
            have hle1 : |τ - t| - |τ - s| ≤ |s - t| := by
              have := abs_sub_abs_le_abs_sub (τ - t) (τ - s)
              rwa [show (τ - t) - (τ - s) = s - t by ring] at this
            rw [abs_sub_comm] at hs
            linarith [(abs_lt.mp hs).2]
          exact ha_zero_out n s hs_ge
        rw [hev.iteratedDeriv_eq i]
        have : iteratedDeriv i (0 : ℝ → ℂ) τ = 0 := by
          have : (0 : ℝ → ℂ) = fun _ => (0 : ℂ) := rfl
          rw [this, iteratedDeriv_const]; split_ifs <;> rfl
        rw [this, norm_zero]
        exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCφ0 j)) (hBv0 _)) (by positivity)
    have hF_cd := cd_mp ha_cd ha_dec
    have hFre_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (∑' n : ℤ, aFun n q.1 * eM n q.2).re) :=
      Complex.reCLM.contDiff.comp hF_cd
    refine hFre_cd.contDiffAt.congr_of_eventuallyEq ?_
    have hU : IsOpen (Ioo (t - r / 2) (t + r / 2) ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have htU : (t, x) ∈ Ioo (t - r / 2) (t + r / 2) ×ˢ (univ : Set ℝ) := ⟨⟨by linarith, by linarith⟩, trivial⟩
    filter_upwards [hU.mem_nhds htU] with q hq
    have hq_cb : q.1 ∈ Metric.closedBall t φ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq]; dsimp only [φ]
      exact abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hφ1 : φ q.1 = 1 := φ.one_of_mem_closedBall hq_cb
    have ha_eq : ∀ n : ℤ, aFun n q.1 = hatV q.1 n := fun n => by simp [aFun, φC, hφ1]
    have hq_Ioo : q.1 ∈ Ioo (t₀ - δ) (t₀ + δ) := hr_sub q.1 (abs_lt.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
    simp only [Function.uncurry, ha_eq]
    rw [← hv_eqC q.1 (Ioo_subset_Icc_self hq_Ioo) q.2, Complex.ofReal_re]
  have hst2 := fs_st ht0_mem 2
    (fun t ht x => hv_eqC t (Ioo_subset_Icc_self ht) x)
    (fun n => (hhat_inf n).of_le (nc_inf 2)) (fun j _ m => hhat_dec j m)
  have hvel_sf : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ n : ℤ,
      sf (wv v t) n =
        lHat' β t₀ a b t n + dHat' β t₀ hatH t n := by
    intro t ht n
    obtain ⟨B2, _, hB2⟩ := hhat_dec 1 2
    have hsum : Summable (fun k : ℤ => ‖iteratedDeriv 1 (fun τ => hatV τ k) t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by simpa [div_eq_mul_inv, one_div] using hB2 t ht k)
        (sum_inv2.mul_left B2)
    have hpt := (hst2 1 (by norm_num) 0).2.1 t ht
    have hvel_eq : ∀ x, (wv v t x : ℂ) =
        ∑' k : ℤ, iteratedDeriv 1 (fun τ => hatV τ k) t * eM k x := fun x => by
      simpa [wv, waveVelocity, iteratedDeriv_one] using hpt x
    rw [sf_tsum hsum hvel_eq n, iteratedDeriv_one, ((hmode n).2.1 t ht).deriv]
  have hpde_sf : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ n : ℤ,
      sf (fun x => iteratedDeriv 2 (fun τ => v τ x) t) n +
        ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * sf (v t) n +
        hatH t n = 0 := by
    intro t ht n
    obtain ⟨B2, _, hB2⟩ := hhat_dec 2 2
    have hsum : Summable (fun k : ℤ => ‖iteratedDeriv 2 (fun τ => hatV τ k) t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by simpa [div_eq_mul_inv, one_div] using hB2 t ht k)
        (sum_inv2.mul_left B2)
    have hpt := (hst2 2 le_rfl 0).2.1 t ht
    rw [sf_tsum hsum hpt n, hsf_v t (Ioo_subset_Icc_self ht) n]
    have h1 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.1 1 ht
    have h2 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.2 0 ht
    rw [h1, h2, iteratedDeriv_zero, ← fsq_rp n]
    ring
  have hode_sf : ∀ n : ℤ,
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun τ => sf (v τ) n)
          (sf (wv v t) n) t) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun τ => sf (wv v τ) n)
          (-((freq β n ^ 2 : ℝ) : ℂ) * sf (v t) n - hatH t n) t) := by
    intro n
    constructor
    · intro t ht
      rw [hvel_sf t ht n]
      refine ((hmode n).2.1 t ht).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hsf_v s (Ioo_subset_Icc_self hs) n
    · intro t ht
      rw [hsf_v t (Ioo_subset_Icc_self ht) n]
      refine ((hmode n).2.2 t ht).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hvel_sf s hs n
  have hdec3 : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ n : ℤ,
      ‖sf (v t) n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 3 ∧
      ‖sf (wv v t) n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 3 ∧
      ‖hatH t n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 3 := by
    obtain ⟨B0, hB0, hB0_le⟩ := hhat_dec 0 3
    obtain ⟨B1, hB1, hB1_le⟩ := hhat_dec 1 3
    obtain ⟨B2, hB2, hB2_le⟩ := hhat_dec 2 3
    obtain ⟨B0_4, hB04, hB04_le⟩ := hhat_dec 0 4
    refine ⟨max (max B0 B1) (B2 + 2 * Real.pi * B0_4), by positivity, fun t ht n => ?_⟩
    have hv0 : ‖sf (v t) n‖ ≤ B0 / (1 + (n.natAbs : ℝ)) ^ 3 := by
      rw [hsf_v t (Ioo_subset_Icc_self ht) n]
      simpa [iteratedDeriv_zero] using hB0_le t ht n
    have hv1 : ‖sf (wv v t) n‖ ≤
        B1 / (1 + (n.natAbs : ℝ)) ^ 3 := by
      rw [hvel_sf t ht n, ← ((hmode n).2.1 t ht).deriv, ← iteratedDeriv_one]
      exact hB1_le t ht n
    have hH_le : ‖hatH t n‖ ≤ (B2 + 2 * Real.pi * B0_4) / (1 + (n.natAbs : ℝ)) ^ 3 := by
      have heq : hatH t n = -(iteratedDeriv 2 (fun τ => hatV τ n) t +
          ((freq β n ^ 2 : ℝ) : ℂ) * hatV t n) := by
        have h1 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.1 1 ht
        have h2 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.2 0 ht
        rw [h1, h2, iteratedDeriv_zero]; ring
      rw [heq, norm_neg]
      have hf2 := fsq_le (by linarith : 0 < β) hβ1 n
      have hpos : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
      have ht2 : ‖((freq β n ^ 2 : ℝ) : ℂ) * hatV t n‖ ≤ 2 * Real.pi * B0_4 / (1 + (n.natAbs : ℝ)) ^ 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h4 := hB04_le t ht n
        simp only [iteratedDeriv_zero] at h4
        calc freq β n ^ 2 * ‖hatV t n‖
            ≤ (2 * Real.pi * (1 + (n.natAbs : ℝ))) * (B0_4 / (1 + (n.natAbs : ℝ)) ^ 4) :=
              mul_le_mul hf2 h4 (norm_nonneg _) (by positivity)
          _ = 2 * Real.pi * B0_4 / (1 + (n.natAbs : ℝ)) ^ 3 := by
              rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ]; field_simp [hpos.ne']
      calc ‖iteratedDeriv 2 (fun τ => hatV τ n) t + ((freq β n ^ 2 : ℝ) : ℂ) * hatV t n‖
          ≤ ‖iteratedDeriv 2 (fun τ => hatV τ n) t‖ + ‖((freq β n ^ 2 : ℝ) : ℂ) * hatV t n‖ := norm_add_le _ _
        _ ≤ B2 / (1 + (n.natAbs : ℝ)) ^ 3 + 2 * Real.pi * B0_4 / (1 + (n.natAbs : ℝ)) ^ 3 :=
            add_le_add (hB2_le t ht n) ht2
        _ = (B2 + 2 * Real.pi * B0_4) / (1 + (n.natAbs : ℝ)) ^ 3 := by ring
    refine ⟨hv0.trans (div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)),
      hv1.trans (div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)),
      hH_le.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  obtain ⟨Bv0, hBv0_nn, hBv0⟩ := (hst2 0 (by norm_num) 0).2.2.2.2.2
  obtain ⟨Bv1, hBv1_nn, hBv1⟩ := (hst2 1 (by norm_num) 0).2.2.2.2.2
  refine ⟨hjoint, hv_cp, hsf_v, hvel_sf, hpde_sf, hode_sf, hdec3, fun t ht => ?_, fun x t ht => ?_,
    ⟨max Bv0 Bv1, le_max_of_le_left hBv0_nn, fun t ht x => ?_⟩, fun k => ?_⟩
  · refine ⟨((hst2 1 (by norm_num) 0).2.2.1 t ht).continuous.congr fun x => by
        simp [wv, waveVelocity, iteratedDeriv_one],
      fun x => by
        have hp := (hst2 1 (by norm_num) 0).2.2.2.1 t ht x
        simpa [wv, waveVelocity, iteratedDeriv_one] using hp,
      ((hst2 2 le_rfl 0).2.2.1 t ht).continuous⟩
  · have h1 := hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo ((hst2 2 le_rfl 0).1 x) (j := 0) (by norm_num) ht
    simpa [iteratedDeriv_zero, iteratedDeriv_one, wv, waveVelocity] using h1
  · constructor
    · have h0 : |v t x| ≤ Bv0 := by simpa [iteratedDeriv_zero] using hBv0 t ht x
      exact h0.trans (le_max_left _ _)
    · have h1 : |wv v t x| ≤ Bv1 := by
        simpa [iteratedDeriv_zero, iteratedDeriv_one, wv, waveVelocity] using hBv1 t ht x
      exact h1.trans (le_max_right _ _)
  · obtain ⟨Bv, Bv', _, _, hB⟩ := hsob_both k
    refine ⟨Bv, Bv', fun t ht => ?_⟩
    rw [show sf (v t) = hatV t from funext (hsf_v t (Ioo_subset_Icc_self ht)),
      show sf (wv v t) =
        fun n => lHat' β t₀ a b t n + dHat' β t₀ hatH t n from funext (hvel_sf t ht)]
    exact hB t (Ioo_subset_Icc_self ht)
private lemma pars_in {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfp : Function.Periodic f 1)
    (hfs : Summable (fun n : ℤ => ‖sf f n‖)) :
    ∑' n : ℤ, (starRingEnd ℂ (sf f n) *
      sf g n).re =
      ∫ x in (0 : ℝ)..1, f x * g x := by
  let cf := sf f
  let cg := sf g
  have hf_conj : ∀ x : ℝ, (f x : ℂ) = ∑' n : ℤ, starRingEnd ℂ (cf n) * eM (-n) x := by
    intro x
    have hhs := (hs_sf hf hfp hfs.of_norm x)
    have h1 := (Complex.conjCLE.toContinuousLinearMap.hasSum hhs).tsum_eq
    dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h1
    rw [Complex.conj_ofReal] at h1
    rw [← h1]
    congr 1; ext n; rw [map_mul, eM_conj]
  have hpt : ∀ x : ℝ, ((f x * g x : ℝ) : ℂ) =
      ∑' n : ℤ, starRingEnd ℂ (cf n) * ((g x : ℂ) * eM (-n) x) := by
    intro x
    push_cast
    rw [hf_conj x, ← tsum_mul_right]
    congr 1; ext n; ring
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hMg_nn : 0 ≤ max Mg 0 := le_max_right _ _
  have hint : ∀ n : ℤ, Integrable (fun x => starRingEnd ℂ (cf n) * ((g x : ℂ) * eM (-n) x))
      (volume.restrict (Ioc (0 : ℝ) 1)) := fun n =>
    (continuous_const.mul ((Complex.continuous_ofReal.comp hg).mul (cont_eM (-n)))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnorm_sum : Summable (fun n : ℤ => ∫ x in Ioc (0 : ℝ) 1,
      ‖starRingEnd ℂ (cf n) * ((g x : ℂ) * eM (-n) x)‖) := by
    refine Summable.of_nonneg_of_le (fun n => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
      (fun n => ?_) (hfs.mul_right (max Mg 0))
    have hle : ∫ x in Ioc (0 : ℝ) 1, ‖starRingEnd ℂ (cf n) * ((g x : ℂ) * eM (-n) x)‖ ≤
        ∫ _ in Ioc (0 : ℝ) 1, ‖cf n‖ * max Mg 0 := by
      refine setIntegral_mono_on (hint n).norm (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, eM_norm, mul_one, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left ((hMg x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _)) (norm_nonneg _)
    simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hle
  have hC : ((∫ x in (0 : ℝ)..1, f x * g x : ℝ) : ℂ) = ∑' n : ℤ, starRingEnd ℂ (cf n) * cg n := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp_rw [hpt]
    rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum]
    congr 1; ext n
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), intervalIntegral.integral_const_mul,
      ← sf_eM]
  have hsum_term : Summable (fun n : ℤ => starRingEnd ℂ (cf n) * cg n) := by
    refine Summable.of_norm_bounded (hfs.mul_right (max Mg 0)) fun n => ?_
    rw [norm_mul, Complex.norm_conj]
    have hcg : ‖cg n‖ ≤ max Mg 0 := by
      dsimp only [cg]
      rw [sf_eM]
      have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖(g x : ℂ) * eM (-n) x‖ ≤ max Mg 0 := fun x hx => by
        rw [norm_mul, eM_norm, mul_one, Complex.norm_real]
        have hx' : x ∈ Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
          exact Ioc_subset_Icc_self hx
        exact (hMg x hx').trans (le_max_left _ _)
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    exact mul_le_mul_of_nonneg_left hcg (norm_nonneg _)
  have hre := (Complex.reCLM.hasSum hsum_term.hasSum).tsum_eq
  have hreC := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hreC
  dsimp only [cf, cg, Complex.reCLM_apply] at hre hreC
  exact hre.trans hreC.symm
private lemma hd_nsq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ => ‖f τ‖ ^ 2) (2 * (starRingEnd ℂ (f t) * f').re) t := by
  have hre : HasDerivAt (fun τ => (f τ).re) f'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun τ => (f τ).im) f'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsum := (hre.fun_pow 2).fun_add (him.fun_pow 2)
  have hfun : (fun τ => (f τ).re ^ 2 + (f τ).im ^ 2) = fun τ => ‖f τ‖ ^ 2 := by
    ext τ; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hval : ((2 : ℕ) : ℝ) * (f t).re ^ (2 - 1) * f'.re + ((2 : ℕ) : ℝ) * (f t).im ^ (2 - 1) * f'.im =
      2 * (starRingEnd ℂ (f t) * f').re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; norm_num; ring
  rw [hfun, hval] at hsum
  exact hsum
private noncomputable def wEn (β : ℝ) (v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (∑' n : ℤ, ‖sf (wv v t) n‖ ^ 2) +
  (1 / 2) * (∑' n : ℤ, freq β n ^ 2 * ‖sf (v t) n‖ ^ 2) +
  (1 / 4) * ∫ x in (0 : ℝ)..1, v t x ^ 4
private lemma wEn_nn (β : ℝ) (v : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ wEn β v t := by
  unfold wEn
  have h1 : 0 ≤ ∑' n : ℤ, ‖sf (wv v t) n‖ ^ 2 :=
    tsum_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∑' n : ℤ, freq β n ^ 2 * ‖sf (v t) n‖ ^ 2 :=
    tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ ∫ x in (0 : ℝ)..1, v t x ^ 4 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity
  linarith
set_option maxHeartbeats 800000 in
private lemma wEn_bd {β a b t₀ Mz : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (ht0 : t₀ ∈ Ioo a b) (hMz1 : 1 ≤ Mz) {v z₀ : ℝ → ℝ → ℝ}
    (hz_sup : ∀ t ∈ Ioo a b, ∀ x, |z₀ t x| ≤ Mz)
    (hz_c : ∀ t ∈ Ioo a b, Continuous (z₀ t) ∧ Function.Periodic (z₀ t) 1)
    (hv_ode : ∀ n : ℤ,
      (∀ t ∈ Ioo a b,
        HasDerivAt (fun τ => sf (v τ) n)
          (sf (wv v t) n) t) ∧
      (∀ t ∈ Ioo a b,
        HasDerivAt (fun τ => sf (wv v τ) n)
          (-((freq β n ^ 2 : ℝ) : ℂ) * sf (v t) n -
            sf (fun x => (z₀ t x + v t x) ^ 3) n) t))
    (hv_dec : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, ∀ n : ℤ,
      ‖sf (v t) n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 3 ∧
      ‖sf (wv v t) n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 3 ∧
      ‖sf (fun x => (z₀ t x + v t x) ^ 3) n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 3)
    (hv_phys : (∀ t ∈ Ioo a b, Continuous (v t) ∧ Function.Periodic (v t) 1 ∧
        Continuous (wv v t) ∧
        Function.Periodic (wv v t) 1) ∧
      (∀ x, ∀ t ∈ Ioo a b, HasDerivAt (fun τ => v τ x) (wv v t x) t) ∧
      (∃ Bv : ℝ, 0 ≤ Bv ∧ ∀ t ∈ Ioo a b, ∀ x,
        |v t x| ≤ Bv ∧ |wv v t x| ≤ Bv)) :
    ∀ t ∈ Ioo a b,
      1 + wEn β v t ≤ (1 + wEn β v t₀) * Real.exp (22 * Mz ^ 3 * |t - t₀|) := by
  obtain ⟨B, hB0, hB⟩ := hv_dec
  obtain ⟨hphys_c, hphys_d, ⟨Bv, hBv0, hBv⟩⟩ := hv_phys
  let hatV : ℝ → ℤ → ℂ := fun t n => sf (v t) n
  let hatV' : ℝ → ℤ → ℂ := fun t n => sf (wv v t) n
  let hatH : ℝ → ℤ → ℂ := fun t n => sf (fun x => (z₀ t x + v t x) ^ 3) n
  let E' : ℝ → ℝ := fun t => -(∫ x in (0 : ℝ)..1, wv v t x *
      (3 * v t x ^ 2 * z₀ t x + 3 * v t x * z₀ t x ^ 2 + z₀ t x ^ 3))
  have hinv_ge1 : ∀ n : ℤ, (1 : ℝ) ≤ 1 + (n.natAbs : ℝ) := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n.natAbs]
  have hEd : ∀ t ∈ Ioo a b, HasDerivAt (wEn β v) (E' t) t := by
    intro t ht
    let f1 : ℤ → ℝ → ℝ := fun n τ => ‖hatV' τ n‖ ^ 2
    let f1' : ℤ → ℝ → ℝ := fun n τ =>
      2 * (starRingEnd ℂ (hatV' τ n) * (-((freq β n ^ 2 : ℝ) : ℂ) * hatV τ n - hatH τ n)).re
    have hf1_d : ∀ n : ℤ, ∀ τ ∈ Ioo a b, HasDerivAt (f1 n) (f1' n τ) τ :=
      fun n τ hτ => hd_nsq ((hv_ode n).2 τ hτ)
    have hf1'_bd : ∀ n : ℤ, ∀ τ ∈ Ioo a b,
        ‖f1' n τ‖ ≤ (2 * B ^ 2 * (2 * Real.pi + 1)) * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
      intro n τ hτ
      have h1 := (hB τ hτ n).1
      have h2 := (hB τ hτ n).2.1
      have h3 := (hB τ hτ n).2.2
      have hge1 := hinv_ge1 n
      have hpos : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
      have hf2 := fsq_le hβ0 hβ1 n
      dsimp only [f1']
      rw [Real.norm_eq_abs, abs_mul, abs_two]
      have hre_le : |(starRingEnd ℂ (hatV' τ n) * (-((freq β n ^ 2 : ℝ) : ℂ) * hatV τ n - hatH τ n)).re| ≤
          ‖hatV' τ n‖ * (freq β n ^ 2 * ‖hatV τ n‖ + ‖hatH τ n‖) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) (norm_nonneg _)
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hpartA : freq β n ^ 2 * ‖hatV τ n‖ ≤ 2 * Real.pi * B / (1 + (n.natAbs : ℝ)) ^ 2 := by
        calc freq β n ^ 2 * ‖hatV τ n‖
            ≤ (2 * Real.pi * (1 + (n.natAbs : ℝ))) * (B / (1 + (n.natAbs : ℝ)) ^ 3) :=
              mul_le_mul hf2 h1 (norm_nonneg _) (by positivity)
          _ = 2 * Real.pi * B / (1 + (n.natAbs : ℝ)) ^ 2 := by
              rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ]; field_simp [hpos.ne']
      have hpartB : ‖hatH τ n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ 2 :=
        h3.trans (div_le_div_of_nonneg_left hB0 (by positivity) (pow_le_pow_right₀ hge1 (by norm_num)))
      have hpartC : ‖hatV' τ n‖ ≤ B :=
        h2.trans (div_le_self hB0 (one_le_pow₀ hge1))
      calc 2 * |(starRingEnd ℂ (hatV' τ n) * (-((freq β n ^ 2 : ℝ) : ℂ) * hatV τ n - hatH τ n)).re|
          ≤ 2 * (‖hatV' τ n‖ * (freq β n ^ 2 * ‖hatV τ n‖ + ‖hatH τ n‖)) := by linarith
        _ ≤ 2 * (B * (2 * Real.pi * B / (1 + (n.natAbs : ℝ)) ^ 2 + B / (1 + (n.natAbs : ℝ)) ^ 2)) := by
            have hsum_nn : 0 ≤ freq β n ^ 2 * ‖hatV τ n‖ + ‖hatH τ n‖ := by positivity
            have := mul_le_mul hpartC (add_le_add hpartA hpartB) hsum_nn hB0
            linarith
        _ = (2 * B ^ 2 * (2 * Real.pi + 1)) * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by ring
    have hf1_t0 : Summable (fun n : ℤ => f1 n t₀) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun n => by
          have h2 := (hB t₀ ht0 n).2.1
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
          have hpow : (1 + (n.natAbs : ℝ)) ^ 2 ≤ ((1 + (n.natAbs : ℝ)) ^ 3) ^ 2 := by
            rw [← pow_mul]; exact pow_le_pow_right₀ (hinv_ge1 n) (by norm_num)
          exact hsq.trans (by rw [div_pow]; exact (div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) hpow).trans_eq (by ring)))
        (sum_inv2.mul_left (B ^ 2))
    have hE1d : HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑' n : ℤ, f1 n τ) ((1 / 2 : ℝ) * ∑' n : ℤ, f1' n t) t :=
      (hasDerivAt_tsum_of_isPreconnected (sum_inv2.mul_left _) isOpen_Ioo
        (convex_Ioo a b).isPreconnected hf1_d hf1'_bd ht0 hf1_t0 ht).const_mul (1 / 2)
    let f2 : ℤ → ℝ → ℝ := fun n τ => freq β n ^ 2 * ‖hatV τ n‖ ^ 2
    let f2' : ℤ → ℝ → ℝ := fun n τ => 2 * freq β n ^ 2 * (starRingEnd ℂ (hatV τ n) * hatV' τ n).re
    have hf2_d : ∀ n : ℤ, ∀ τ ∈ Ioo a b, HasDerivAt (f2 n) (f2' n τ) τ := fun n τ hτ => by
      have hd := (hd_nsq ((hv_ode n).1 τ hτ)).const_mul (freq β n ^ 2)
      have hval : freq β n ^ 2 * (2 * (starRingEnd ℂ (hatV τ n) * hatV' τ n).re) = f2' n τ := by
        dsimp only [f2']; ring
      rwa [hval] at hd
    have hf2'_bd : ∀ n : ℤ, ∀ τ ∈ Ioo a b,
        ‖f2' n τ‖ ≤ (4 * Real.pi * B ^ 2) * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
      intro n τ hτ
      have h1 := (hB τ hτ n).1
      have h2 := (hB τ hτ n).2.1
      have hge1 := hinv_ge1 n
      have hpos : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
      have hf2 := fsq_le hβ0 hβ1 n
      dsimp only [f2']
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * freq β n ^ 2)]
      have hre_le : |(starRingEnd ℂ (hatV τ n) * hatV' τ n).re| ≤ ‖hatV τ n‖ * ‖hatV' τ n‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, Complex.norm_conj]
      have hpartA : freq β n ^ 2 * ‖hatV τ n‖ ≤ 2 * Real.pi * B / (1 + (n.natAbs : ℝ)) ^ 2 := by
        calc freq β n ^ 2 * ‖hatV τ n‖
            ≤ (2 * Real.pi * (1 + (n.natAbs : ℝ))) * (B / (1 + (n.natAbs : ℝ)) ^ 3) :=
              mul_le_mul hf2 h1 (norm_nonneg _) (by positivity)
          _ = 2 * Real.pi * B / (1 + (n.natAbs : ℝ)) ^ 2 := by
              rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ]; field_simp [hpos.ne']
      have hpartC : ‖hatV' τ n‖ ≤ B := h2.trans (div_le_self hB0 (one_le_pow₀ hge1))
      calc 2 * freq β n ^ 2 * |(starRingEnd ℂ (hatV τ n) * hatV' τ n).re|
          ≤ 2 * ((freq β n ^ 2 * ‖hatV τ n‖) * ‖hatV' τ n‖) := by
            have := mul_le_mul_of_nonneg_left hre_le (by positivity : (0 : ℝ) ≤ 2 * freq β n ^ 2)
            linarith
        _ ≤ 2 * ((2 * Real.pi * B / (1 + (n.natAbs : ℝ)) ^ 2) * B) := by
            have := mul_le_mul hpartA hpartC (norm_nonneg _) (by positivity)
            linarith
        _ = (4 * Real.pi * B ^ 2) * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by ring
    have hf2_t0 : Summable (fun n : ℤ => f2 n t₀) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun n => by
          have h1 := (hB t₀ ht0 n).1
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hf2 := fsq_le hβ0 hβ1 n
          have hge1 := hinv_ge1 n
          have hpos : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
          calc freq β n ^ 2 * ‖hatV t₀ n‖ ^ 2
              ≤ (2 * Real.pi * (1 + (n.natAbs : ℝ))) * (B / (1 + (n.natAbs : ℝ)) ^ 3) ^ 2 :=
                mul_le_mul hf2 hsq (sq_nonneg _) (by positivity)
            _ = (2 * Real.pi * B ^ 2) * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 5) := by
                rw [div_pow, ← pow_mul]; field_simp [hpos.ne']; ring
            _ ≤ (2 * Real.pi * B ^ 2) * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hge1 (by norm_num))) (by positivity))
        (sum_inv2.mul_left (2 * Real.pi * B ^ 2))
    have hE2d : HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑' n : ℤ, f2 n τ) ((1 / 2 : ℝ) * ∑' n : ℤ, f2' n t) t :=
      (hasDerivAt_tsum_of_isPreconnected (sum_inv2.mul_left _) isOpen_Ioo
        (convex_Ioo a b).isPreconnected hf2_d hf2'_bd ht0 hf2_t0 ht).const_mul (1 / 2)
    have hE3d : HasDerivAt (fun τ => (1 / 4 : ℝ) * ∫ x in (0 : ℝ)..1, v τ x ^ 4)
        (∫ x in (0 : ℝ)..1, wv v t x * v t x ^ 3) t := by
      have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := (0 : ℝ)) (b := 1)
        (F := fun τ x => v τ x ^ 4)
        (F' := fun τ x => 4 * v τ x ^ 3 * wv v τ x)
        (bound := fun _ => 4 * Bv ^ 4)
        (s := Ioo a b) (x₀ := t) (isOpen_Ioo.mem_nhds ht)
        (by filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ; exact ((hphys_c τ hτ).1.pow 4).aestronglyMeasurable)
        (((hphys_c t ht).1.pow 4).intervalIntegrable _ _)
        (((continuous_const.mul ((hphys_c t ht).1.pow 3)).mul (hphys_c t ht).2.2.1).aestronglyMeasurable)
        (Eventually.of_forall fun x _ τ hτ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hBv τ hτ x).1 3
          have h2 := (hBv τ hτ x).2
          have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          nlinarith)
        intervalIntegrable_const
        (Eventually.of_forall fun x _ τ hτ => by
          have hd := (hphys_d x τ hτ).fun_pow 4
          simpa [show (4 : ℕ) - 1 = 3 by norm_num] using hd)
      have hmul := h.2.const_mul (1 / 4 : ℝ)
      have hval : (1 / 4 : ℝ) * ∫ x in (0 : ℝ)..1, 4 * v t x ^ 3 * wv v t x =
          ∫ x in (0 : ℝ)..1, wv v t x * v t x ^ 3 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ => by ring
      rwa [hval] at hmul
    have hsum_f1' : Summable (fun n : ℤ => f1' n t) :=
      Summable.of_norm_bounded (sum_inv2.mul_left _) fun n => hf1'_bd n t ht
    have hsum_f2' : Summable (fun n : ℤ => f2' n t) :=
      Summable.of_norm_bounded (sum_inv2.mul_left _) fun n => hf2'_bd n t ht
    have hE12_val : (1 / 2 : ℝ) * (∑' n : ℤ, f1' n t) + (1 / 2 : ℝ) * (∑' n : ℤ, f2' n t) =
        -(∑' n : ℤ, (starRingEnd ℂ (hatV' t n) * hatH t n).re) := by
      rw [← mul_add, ← hsum_f1'.tsum_add hsum_f2']
      have hpt : ∀ n : ℤ, f1' n t + f2' n t = -(2 * (starRingEnd ℂ (hatV' t n) * hatH t n).re) := by
        intro n
        dsimp only [f1', f2']
        have hsymm : (starRingEnd ℂ (hatV t n) * hatV' t n).re = (starRingEnd ℂ (hatV' t n) * hatV t n).re := by
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        have hlin : (starRingEnd ℂ (hatV' t n) * (-((freq β n ^ 2 : ℝ) : ℂ) * hatV t n - hatH t n)).re =
            -(freq β n ^ 2) * (starRingEnd ℂ (hatV' t n) * hatV t n).re - (starRingEnd ℂ (hatV' t n) * hatH t n).re := by
          simp only [mul_sub, Complex.sub_re]
          have h1 : (starRingEnd ℂ (hatV' t n) * (-((freq β n ^ 2 : ℝ) : ℂ) * hatV t n)).re =
              -(freq β n ^ 2) * (starRingEnd ℂ (hatV' t n) * hatV t n).re := by
            rw [show starRingEnd ℂ (hatV' t n) * (-((freq β n ^ 2 : ℝ) : ℂ) * hatV t n) =
              ((-(freq β n ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ (hatV' t n) * hatV t n) by push_cast; ring,
              Complex.re_ofReal_mul]
          rw [h1]
        rw [hlin, hsymm]; ring
      simp_rw [hpt, tsum_neg, tsum_mul_left]; ring
    have hsum_v' : Summable (fun n : ℤ => ‖hatV' t n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => ((hB t ht n).2.1).trans (by
          have hge1 := hinv_ge1 n
          have hpow : (1 + (n.natAbs : ℝ)) ^ 2 ≤ (1 + (n.natAbs : ℝ)) ^ 3 :=
            pow_le_pow_right₀ hge1 (by norm_num)
          exact (div_le_div_of_nonneg_left hB0 (by positivity) hpow).trans_eq (by ring)))
        (sum_inv2.mul_left B)
    have hcb_c : Continuous (fun x => (z₀ t x + v t x) ^ 3) := ((hz_c t ht).1.add (hphys_c t ht).1).pow 3
    have hpars := pars_in (hphys_c t ht).2.2.1 hcb_c (hphys_c t ht).2.2.2 hsum_v'
    have htot := (hE1d.fun_add hE2d).fun_add hE3d
    have hval_tot : (1 / 2 : ℝ) * (∑' n : ℤ, f1' n t) + (1 / 2 : ℝ) * (∑' n : ℤ, f2' n t) +
        (∫ x in (0 : ℝ)..1, wv v t x * v t x ^ 3) = E' t := by
      rw [hE12_val]
      dsimp only [hatV', hatH, E']
      rw [hpars]
      have hi1 : IntervalIntegrable (fun x => wv v t x * (z₀ t x + v t x) ^ 3) volume 0 1 :=
        ((hphys_c t ht).2.2.1.mul (((hz_c t ht).1.add (hphys_c t ht).1).pow 3)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => wv v t x * v t x ^ 3) volume 0 1 :=
        ((hphys_c t ht).2.2.1.mul ((hphys_c t ht).1.pow 3)).intervalIntegrable _ _
      have hsub := intervalIntegral.integral_sub hi1 hi2
      have hpt : (fun x => wv v t x * (z₀ t x + v t x) ^ 3 -
            wv v t x * v t x ^ 3) =
          fun x => wv v t x *
            (3 * v t x ^ 2 * z₀ t x + 3 * v t x * z₀ t x ^ 2 + z₀ t x ^ 3) := by ext x; ring
      rw [hpt] at hsub
      linarith
    rw [hval_tot] at htot
    exact htot
  have hEb : ∀ t ∈ Ioo a b, |E' t| ≤ 22 * Mz ^ 3 * (1 + wEn β v t) := by
    intro t ht
    dsimp only [E']
    rw [abs_neg]
    have hcont_lhs : Continuous (fun x => wv v t x *
        (3 * v t x ^ 2 * z₀ t x + 3 * v t x * z₀ t x ^ 2 + z₀ t x ^ 3)) := by
      have hv1 := (hphys_c t ht).2.2.1
      have hv0 := (hphys_c t ht).1
      have hz0 := (hz_c t ht).1
      fun_prop
    have hcont_rhs : Continuous (fun x => Mz ^ 3 * (5 * wv v t x ^ 2 +
        3 * v t x ^ 4 + 2)) := by
      have hv1 := (hphys_c t ht).2.2.1
      have hv0 := (hphys_c t ht).1
      fun_prop
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        |wv v t x *
          (3 * v t x ^ 2 * z₀ t x + 3 * v t x * z₀ t x ^ 2 + z₀ t x ^ 3)| ≤
        Mz ^ 3 * (5 * wv v t x ^ 2 + 3 * v t x ^ 4 + 2) := by
      intro x _
      set vt := wv v t x
      set vx := v t x
      set zx := z₀ t x
      have hzx : |zx| ≤ Mz := hz_sup t ht x
      have hMz2 : Mz ≤ Mz ^ 2 := by nlinarith
      have hMz3 : Mz ^ 2 ≤ Mz ^ 3 := by nlinarith
      have hpoly : |3 * vx ^ 2 * zx + 3 * vx * zx ^ 2 + zx ^ 3| ≤ Mz ^ 3 * (6 * vx ^ 2 + 4) := by
        have ht1 : |3 * vx ^ 2 * zx| ≤ 3 * Mz ^ 3 * vx ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg vx)]
          have : 3 * vx ^ 2 * |zx| ≤ 3 * vx ^ 2 * Mz ^ 3 :=
            mul_le_mul_of_nonneg_left (hzx.trans (hMz2.trans hMz3)) (by positivity)
          linarith
        have ht2 : |3 * vx * zx ^ 2| ≤ 3 * Mz ^ 3 * (1 + vx ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
          have hsqz : |zx| ^ 2 ≤ Mz ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hzx 2
          have hvx1 : |vx| ≤ 1 + vx ^ 2 := by nlinarith [sq_nonneg (|vx| - 1 / 2), sq_abs vx]
          calc 3 * |vx| * |zx| ^ 2 ≤ 3 * (1 + vx ^ 2) * Mz ^ 3 :=
                mul_le_mul (by linarith) (hsqz.trans hMz3) (sq_nonneg _) (by positivity)
            _ = 3 * Mz ^ 3 * (1 + vx ^ 2) := by ring
        have ht3 : |zx ^ 3| ≤ Mz ^ 3 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hzx 3
        have htri := (abs_add_le (3 * vx ^ 2 * zx + 3 * vx * zx ^ 2) (zx ^ 3)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      rw [abs_mul]
      have h1 : |vt| * |3 * vx ^ 2 * zx + 3 * vx * zx ^ 2 + zx ^ 3| ≤ Mz ^ 3 * (6 * |vt| * vx ^ 2 + 4 * |vt|) := by
        calc |vt| * |3 * vx ^ 2 * zx + 3 * vx * zx ^ 2 + zx ^ 3|
            ≤ |vt| * (Mz ^ 3 * (6 * vx ^ 2 + 4)) := mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)
          _ = Mz ^ 3 * (6 * |vt| * vx ^ 2 + 4 * |vt|) := by ring
      have h2 : 6 * |vt| * vx ^ 2 + 4 * |vt| ≤ 5 * vt ^ 2 + 3 * vx ^ 4 + 2 := by
        have hsq1 : 0 ≤ (|vt| - vx ^ 2) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (|vt| - 1) ^ 2 := sq_nonneg _
        have habs_sq : |vt| ^ 2 = vt ^ 2 := sq_abs vt
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hnorm_le : |∫ x in (0 : ℝ)..1, wv v t x *
          (3 * v t x ^ 2 * z₀ t x + 3 * v t x * z₀ t x ^ 2 + z₀ t x ^ 3)| ≤
        ∫ x in (0 : ℝ)..1, Mz ^ 3 * (5 * wv v t x ^ 2 + 3 * v t x ^ 4 + 2) := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun x => wv v t x *
          (3 * v t x ^ 2 * z₀ t x + 3 * v t x * z₀ t x ^ 2 + z₀ t x ^ 3)) (by norm_num : (0 : ℝ) ≤ 1)
      simp only [Real.norm_eq_abs] at h1
      exact h1.trans (intervalIntegral.integral_mono_on (by norm_num) (hcont_lhs.abs.intervalIntegrable _ _)
        (hcont_rhs.intervalIntegrable _ _) hpt)
    have hpars_v' : (∫ x in (0 : ℝ)..1, wv v t x ^ 2) =
        ∑' n : ℤ, ‖hatV' t n‖ ^ 2 := by
      have hp := (pars_tsum (hphys_c t ht).2.2.1).tsum_eq
      simp only [sq_abs] at hp
      exact hp.symm
    have hval_rhs : (∫ x in (0 : ℝ)..1, Mz ^ 3 * (5 * wv v t x ^ 2 + 3 * v t x ^ 4 + 2)) =
        Mz ^ 3 * (5 * (∑' n : ℤ, ‖hatV' t n‖ ^ 2) + 3 * (∫ x in (0 : ℝ)..1, v t x ^ 4) + 2) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hi1 : IntervalIntegrable (fun x => 5 * wv v t x ^ 2) volume 0 1 :=
        (continuous_const.mul ((hphys_c t ht).2.2.1.pow 2)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => 3 * v t x ^ 4) volume 0 1 :=
        (continuous_const.mul ((hphys_c t ht).1.pow 4)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) intervalIntegrable_const,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, hpars_v']
      simp
    have hE_ge1 : (∑' n : ℤ, ‖hatV' t n‖ ^ 2) ≤ 2 * wEn β v t := by
      unfold wEn
      have h2 : 0 ≤ ∑' n : ℤ, freq β n ^ 2 * ‖hatV t n‖ ^ 2 := tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h3 : 0 ≤ ∫ x in (0 : ℝ)..1, v t x ^ 4 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity
      linarith
    have hE_ge3 : (∫ x in (0 : ℝ)..1, v t x ^ 4) ≤ 4 * wEn β v t := by
      unfold wEn
      have h1 : 0 ≤ ∑' n : ℤ, ‖hatV' t n‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
      have h2 : 0 ≤ ∑' n : ℤ, freq β n ^ 2 * ‖hatV t n‖ ^ 2 := tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    rw [hval_rhs] at hnorm_le
    refine hnorm_le.trans ?_
    have hlin : 5 * (∑' n : ℤ, ‖hatV' t n‖ ^ 2) + 3 * (∫ x in (0 : ℝ)..1, v t x ^ 4) + 2 ≤
        22 * (1 + wEn β v t) := by linarith [wEn_nn β v t]
    calc Mz ^ 3 * (5 * (∑' n : ℤ, ‖hatV' t n‖ ^ 2) + 3 * (∫ x in (0 : ℝ)..1, v t x ^ 4) + 2)
        ≤ Mz ^ 3 * (22 * (1 + wEn β v t)) := mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = 22 * Mz ^ 3 * (1 + wEn β v t) := by ring
  intro t ht
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le (lt_min ht0.1 ht.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht0.2 ht.2)⟩
  have hgron := gr_d (a := min t₀ t) (b := max t₀ t) (t₀ := t₀) (C := 22 * Mz ^ 3)
    ⟨min_le_left _ _, le_max_left _ _⟩ (by positivity)
    (fun s hs => (hEd s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => hEd s (hsub (Ioo_subset_Icc_self hs)))
    (fun s _ => wEn_nn β v s)
    (fun s hs => hEb s (hsub (Ioo_subset_Icc_self hs)))
    t ⟨min_le_right _ _, le_max_right _ _⟩
  exact hgron
private lemma en_sb {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {v : ℝ → ℝ → ℝ} {t : ℝ} (hv_c : Continuous (v t)) (hv'_c : Continuous (wv v t))
    (hsum_v : Summable (fun n : ℤ => freq β n ^ 2 * ‖sf (v t) n‖ ^ 2)) :
    SB β (Real.sqrt (1 + 12 * wEn β v t)) (sf (v t)) ∧
    SB 0 (Real.sqrt (2 * wEn β v t))
      (sf (wv v t)) := by
  have hEnn : 0 ≤ wEn β v t := wEn_nn β v t
  constructor
  · refine ⟨Real.sqrt_nonneg _, fun F => ?_⟩
    rw [Real.sq_sqrt (by linarith)]
    have hzero_le : ‖sf (v t) 0‖ ^ 2 ≤ 1 + 4 * wEn β v t := by
      have hcs := int_cs (by norm_num : (0 : ℝ) ≤ 1)
        (f := fun _ => (1 : ℝ)) (g := fun x => |v t x|) continuousOn_const hv_c.abs.continuousOn
      simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        Real.sqrt_one, sq_abs] at hcs
      have hsf0 : ‖sf (v t) 0‖ ≤ ∫ x in (0 : ℝ)..1, |v t x| := by
        rw [sf_eM]
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun x => (v t x : ℂ) * eM (-0) x) (by norm_num : (0 : ℝ) ≤ 1)
        simpa [norm_mul, eM_norm, Complex.norm_real, Real.norm_eq_abs] using h1
      have hv2_le : ∫ x in (0 : ℝ)..1, v t x ^ 2 ≤ 1 + ∫ x in (0 : ℝ)..1, v t x ^ 4 := by
        have hc2 : Continuous (fun x => v t x ^ 2) := hv_c.pow 2
        have hc4 : Continuous (fun x => (1 : ℝ) + v t x ^ 4) := by fun_prop
        have h1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
          (hc2.intervalIntegrable (μ := volume) 0 1) (hc4.intervalIntegrable (μ := volume) 0 1)
          (fun x _ => by nlinarith [sq_nonneg (v t x ^ 2 - 1 / 2)])
        have hc4' : Continuous (fun x => v t x ^ 4) := hv_c.pow 4
        rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume)) (hc4'.intervalIntegrable _ _),
          intervalIntegral.integral_const] at h1
        simpa using h1
      have hint2_nn : 0 ≤ ∫ x in (0 : ℝ)..1, v t x ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hsf0.trans hcs) 2
      rw [Real.sq_sqrt hint2_nn] at hsq
      have hE3 : ∫ x in (0 : ℝ)..1, v t x ^ 4 ≤ 4 * wEn β v t := by
        unfold wEn
        have ha : 0 ≤ ∑' n : ℤ, ‖sf (wv v t) n‖ ^ 2 :=
          tsum_nonneg fun _ => sq_nonneg _
        have hb : 0 ≤ ∑' n : ℤ, freq β n ^ 2 * ‖sf (v t) n‖ ^ 2 :=
          tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith
      linarith
    have hE2 : ∑' n : ℤ, freq β n ^ 2 * ‖sf (v t) n‖ ^ 2 ≤ 2 * wEn β v t := by
      unfold wEn
      have ha : 0 ≤ ∑' n : ℤ, ‖sf (wv v t) n‖ ^ 2 :=
        tsum_nonneg fun _ => sq_nonneg _
      have hc : 0 ≤ ∫ x in (0 : ℝ)..1, v t x ^ 4 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity
      linarith
    have hpt : ∀ n ∈ F, wb n ^ (2 * β) *
        ‖sf (v t) n‖ ^ 2 ≤
        (if n = 0 then ‖sf (v t) 0‖ ^ 2 else 0) +
          4 * (freq β n ^ 2 * ‖sf (v t) n‖ ^ 2) := by
      intro n _
      by_cases hn : n = 0
      · subst hn
        simp only [wb_0, Real.one_rpow, one_mul, ↓reduceIte]
        have : 0 ≤ 4 * (freq β 0 ^ 2 * ‖sf (v t) 0‖ ^ 2) := by positivity
        linarith
      · simp only [if_neg hn, zero_add]
        have hbr : wb n ^ (2 * β) = (wb n ^ β) ^ 2 := by
          rw [← Real.rpow_natCast (wb n ^ β) 2, ← Real.rpow_mul (wb_pos n).le]
          congr 1; push_cast; ring
        have hle := pow_le_pow_left₀ (Real.rpow_nonneg (wb_pos n).le β)
          (wb_le_2f hβ0 hβ1 hn) 2
        rw [mul_pow, ← hbr] at hle
        calc wb n ^ (2 * β) * ‖sf (v t) n‖ ^ 2
            ≤ (2 ^ 2 * freq β n ^ 2) * ‖sf (v t) n‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = 4 * (freq β n ^ 2 * ‖sf (v t) n‖ ^ 2) := by ring
    have hsum_zero : F.sum (fun n => if n = 0 then ‖sf (v t) 0‖ ^ 2 else 0) ≤
        ‖sf (v t) 0‖ ^ 2 := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    have hsum_nz : F.sum (fun n => freq β n ^ 2 * ‖sf (v t) n‖ ^ 2) ≤
        ∑' n : ℤ, freq β n ^ 2 * ‖sf (v t) n‖ ^ 2 :=
      hsum_v.sum_le_tsum F fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc F.sum (fun n => wb n ^ (2 * β) *
            ‖sf (v t) n‖ ^ 2)
        ≤ F.sum (fun n => (if n = 0 then ‖sf (v t) 0‖ ^ 2 else 0) +
            4 * (freq β n ^ 2 * ‖sf (v t) n‖ ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = F.sum (fun n => if n = 0 then ‖sf (v t) 0‖ ^ 2 else 0) +
            4 * F.sum (fun n => freq β n ^ 2 * ‖sf (v t) n‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 + 4 * wEn β v t) + 4 * (2 * wEn β v t) := by linarith
      _ = 1 + 12 * wEn β v t := by ring
  · refine ⟨Real.sqrt_nonneg _, fun F => ?_⟩
    rw [Real.sq_sqrt (by linarith)]
    simp only [mul_zero, Real.rpow_zero, one_mul]
    have hsum_v' : Summable (fun n : ℤ => ‖sf (wv v t) n‖ ^ 2) :=
      (pars_tsum hv'_c).summable
    have hE1 : ∑' n : ℤ, ‖sf (wv v t) n‖ ^ 2 ≤
        2 * wEn β v t := by
      unfold wEn
      have hb : 0 ≤ ∑' n : ℤ, freq β n ^ 2 * ‖sf (v t) n‖ ^ 2 :=
        tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hc : 0 ≤ ∫ x in (0 : ℝ)..1, v t x ^ 4 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity
      linarith
    exact (hsum_v'.sum_le_tsum F fun _ _ => sq_nonneg _).trans hE1
private lemma SC.glue {σ a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) {p : ℝ → ℤ → ℂ}
    (h1 : SC σ a m p) (h2 : SC σ m b p) :
    SC σ a b p := by
  intro t ht ε hε
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · obtain ⟨η, hη, h⟩ := h1 t ⟨ht.1, hlt.le⟩ ε hε
    refine ⟨min η (m - t), lt_min hη (by linarith), fun t' ht' hdt => ?_⟩
    have hlt' : t' < m := by linarith [(abs_lt.mp (lt_of_lt_of_le hdt (min_le_right _ _))).2]
    exact h t' ⟨ht'.1, hlt'.le⟩ (lt_of_lt_of_le hdt (min_le_left _ _))
  · obtain ⟨η₁, hη1, hc1⟩ := h1 t ⟨ham, le_rfl⟩ ε hε
    obtain ⟨η₂, hη2, hc2⟩ := h2 t ⟨le_rfl, hmb⟩ ε hε
    refine ⟨min η₁ η₂, lt_min hη1 hη2, fun t' ht' hdt => ?_⟩
    rcases le_total t' t with hle | hge
    · exact hc1 t' ⟨ht'.1, hle⟩ (lt_of_lt_of_le hdt (min_le_left _ _))
    · exact hc2 t' ⟨hge, ht'.2⟩ (lt_of_lt_of_le hdt (min_le_right _ _))
  · obtain ⟨η, hη, h⟩ := h2 t ⟨hgt.le, ht.2⟩ ε hε
    refine ⟨min η (t - m), lt_min hη (by linarith), fun t' ht' hdt => ?_⟩
    have hgt' : m < t' := by linarith [(abs_lt.mp (lt_of_lt_of_le hdt (min_le_right _ _))).1]
    exact h t' ⟨hgt'.le, ht'.2⟩ (lt_of_lt_of_le hdt (min_le_left _ _))
private lemma SC.mono {σ a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) {p : ℝ → ℤ → ℂ}
    (hp : SC σ a b p) : SC σ a' b' p := by
  intro t ht ε hε
  obtain ⟨η, hη, h⟩ := hp t ⟨ha.trans ht.1, ht.2.trans hb⟩ ε hε
  exact ⟨η, hη, fun t' ht' hdt => h t' ⟨ha.trans ht'.1, ht'.2.trans hb⟩ hdt⟩
private lemma SC.congr {σ a b : ℝ} {p q : ℝ → ℤ → ℂ}
    (hp : SC σ a b p) (heq : ∀ t ∈ Icc a b, ∀ n, p t n = q t n) :
    SC σ a b q := by
  intro t ht ε hε
  obtain ⟨η, hη, h⟩ := hp t ht ε hε
  refine ⟨η, hη, fun t' ht' hdt => ?_⟩
  have heq' : (fun n => q t' n - q t n) = fun n => p t' n - p t n := by
    ext n; rw [heq t' ht' n, heq t ht n]
  rw [heq']; exact h t' ht' hdt
private lemma ode_duh {β a b t₀ : ℝ} (hβ0 : 0 < β) (ht0 : t₀ ∈ Ioo a b) (n : ℤ)
    {a₀ b₀ : ℂ} {h u u' : ℝ → ℂ} (hh : ContinuousOn h (Icc a b))
    (hu0 : u t₀ = a₀) (hu'0 : u' t₀ = b₀)
    (hd1 : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hd2 : ∀ t ∈ Ioo a b, HasDerivAt u' (-((freq β n ^ 2 : ℝ) : ℂ) * u t - h t) t) :
    ∀ t ∈ Ioo a b,
      u t = lHat β t₀ (fun _ => a₀) (fun _ => b₀) t n + dHat β t₀ (fun τ _ => h τ) t n ∧
      u' t = lHat' β t₀ (fun _ => a₀) (fun _ => b₀) t n + dHat' β t₀ (fun τ _ => h τ) t n := by
  have hlin := mlw_d hβ0 t₀ (fun _ => a₀) (fun _ => b₀) n
  have hduh := mdh_d hβ0 ht0 n hh
  dsimp only at hduh
  let w : ℝ → ℂ := fun t => u t - (lHat β t₀ (fun _ => a₀) (fun _ => b₀) t n + dHat β t₀ (fun τ _ => h τ) t n)
  let w' : ℝ → ℂ := fun t => u' t - (lHat' β t₀ (fun _ => a₀) (fun _ => b₀) t n + dHat' β t₀ (fun τ _ => h τ) t n)
  have hw0 : w t₀ = 0 := by simp [w, hu0, hlin.1, dHat]
  have hw'0 : w' t₀ = 0 := by simp [w', hu'0, hlin.2.1, dHat']
  have hwd1 : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t := fun t ht =>
    (hd1 t ht).fun_sub ((hlin.2.2.1 t).fun_add (hduh.2.2.1 t ht))
  have hwd2 : ∀ t ∈ Ioo a b, HasDerivAt w' (-((freq β n ^ 2 : ℝ) : ℂ) * w t) t := by
    intro t ht
    have h1 := (hd2 t ht).fun_sub ((hlin.2.2.2 t).fun_add (hduh.2.2.2 t ht))
    have hval : (-((freq β n ^ 2 : ℝ) : ℂ) * u t - h t) -
        (-((freq β n ^ 2 : ℝ) : ℂ) * lHat β t₀ (fun _ => a₀) (fun _ => b₀) t n +
          (-((freq β n ^ 2 : ℝ) : ℂ) * (-(∫ τ in t₀..t, ((sM β (t - τ) n : ℝ) : ℂ) * h τ)) - h t)) =
        -((freq β n ^ 2 : ℝ) : ℂ) * w t := by
      dsimp only [w, dHat]; ring
    rwa [hval] at h1
  intro t ht
  by_cases hn : n = 0
  · subst hn
    have hf0 : freq β 0 = 0 := by simp [freq, Real.zero_rpow hβ0.ne']
    have hw'_zero : ∀ s ∈ Ioo a b, w' s = 0 := by
      intro s hs
      have hsub : uIcc t₀ s ⊆ Ioo a b := fun τ hτ => by
        rcases le_total t₀ s with hle | hge
        · rw [uIcc_of_le hle] at hτ; exact ⟨lt_of_lt_of_le ht0.1 hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩
        · rw [uIcc_of_ge hge] at hτ; exact ⟨lt_of_lt_of_le hs.1 hτ.1, lt_of_le_of_lt hτ.2 ht0.2⟩
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w') (f' := fun _ => (0 : ℂ))
        (fun τ hτ => by have h := hwd2 τ (hsub hτ); simp only [hf0, zero_pow two_ne_zero, Complex.ofReal_zero, neg_zero, zero_mul] at h; exact h)
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero, hw'0, sub_zero] at hint
      exact hint.symm
    have hw_zero : w t = 0 := by
      have hsub : uIcc t₀ t ⊆ Ioo a b := fun τ hτ => by
        rcases le_total t₀ t with hle | hge
        · rw [uIcc_of_le hle] at hτ; exact ⟨lt_of_lt_of_le ht0.1 hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
        · rw [uIcc_of_ge hge] at hτ; exact ⟨lt_of_lt_of_le ht.1 hτ.1, lt_of_le_of_lt hτ.2 ht0.2⟩
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w) (f' := fun _ => (0 : ℂ))
        (fun τ hτ => by have h := hwd1 τ (hsub hτ); rwa [hw'_zero τ (hsub hτ)] at h)
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero, hw0, sub_zero] at hint
      exact hint.symm
    exact ⟨sub_eq_zero.mp hw_zero, sub_eq_zero.mp (hw'_zero t ht)⟩
  · have hfp : 0 < freq β n ^ 2 := sq_pos_of_pos (f_pos hn)
    let Φ : ℝ → ℝ := fun s => ‖w' s‖ ^ 2 + freq β n ^ 2 * ‖w s‖ ^ 2
    have hΦd : ∀ s ∈ Ioo a b, HasDerivAt Φ 0 s := by
      intro s hs
      have hdA := hd_nsq (hwd2 s hs)
      have hdB := (hd_nsq (hwd1 s hs)).const_mul (freq β n ^ 2)
      have hsum := hdA.fun_add hdB
      have hval : 2 * (starRingEnd ℂ (w' s) * (-((freq β n ^ 2 : ℝ) : ℂ) * w s)).re +
          freq β n ^ 2 * (2 * (starRingEnd ℂ (w s) * w' s).re) = 0 := by
        have h1 : (starRingEnd ℂ (w' s) * (-((freq β n ^ 2 : ℝ) : ℂ) * w s)).re =
            -(freq β n ^ 2) * (starRingEnd ℂ (w' s) * w s).re := by
          rw [show starRingEnd ℂ (w' s) * (-((freq β n ^ 2 : ℝ) : ℂ) * w s) =
            ((-(freq β n ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ (w' s) * w s) by push_cast; ring, Complex.re_ofReal_mul]
        have hsymm : (starRingEnd ℂ (w s) * w' s).re = (starRingEnd ℂ (w' s) * w s).re := by
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        rw [h1, hsymm]; ring
      rwa [hval] at hsum
    have hΦ0 : Φ t = 0 := by
      have hsub : uIcc t₀ t ⊆ Ioo a b := fun τ hτ => by
        rcases le_total t₀ t with hle | hge
        · rw [uIcc_of_le hle] at hτ; exact ⟨lt_of_lt_of_le ht0.1 hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
        · rw [uIcc_of_ge hge] at hτ; exact ⟨lt_of_lt_of_le ht.1 hτ.1, lt_of_le_of_lt hτ.2 ht0.2⟩
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ) (f' := fun _ => (0 : ℝ))
        (fun τ hτ => hΦd τ (hsub hτ)) intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hint
      have hΦt0 : Φ t₀ = 0 := by simp [Φ, hw0, hw'0]
      linarith
    have hw'_0 : ‖w' t‖ = 0 := by
      have h1 : ‖w' t‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w t‖, hfp]
      nlinarith [norm_nonneg (w' t)]
    have hw_0 : ‖w t‖ = 0 := by
      have h1 : freq β n ^ 2 * ‖w t‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w' t‖]
      have h2 : ‖w t‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hfp
      nlinarith [norm_nonneg (w t)]
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hw_0), sub_eq_zero.mp (norm_eq_zero.mp hw'_0)⟩
private def fMd (sample : WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) : ℂ :=
  tD sample 0 α N n * (Real.cos (t * freq β n) : ℂ) +
    tD sample 1 (α - β) N n * ((sM β t n : ℝ) : ℂ)
private def fMd' (sample : WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) : ℂ :=
  -((freq β n : ℝ) : ℂ) * tD sample 0 α N n * (Real.sin (t * freq β n) : ℂ) +
    tD sample 1 (α - β) N n * (Real.cos (t * freq β n) : ℂ)
private lemma fn_neg (sample : WaveNoise) (i : Fin 2) (n : ℤ) :
    fN sample i (-n) =
      starRingEnd ℂ (fN sample i n) := by
  by_cases hn : n = 0
  · subst hn; simp [fN, fourierNoise]
  · have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
    simp only [fN, fourierNoise, if_neg hn, if_neg hneg, Int.natAbs_neg]
    apply Complex.ext
    · simp
    · simp only [Complex.conj_im]
      by_cases hp : 0 < n
      · have hnp : ¬ (n < 0) := by omega
        simp [hp, hnp]
      · have hnp : n < 0 := by omega
        simp [hp, hnp]
private lemma td_neg (sample : WaveNoise) (i : Fin 2)
    (e : ℝ) (N : ℕ) (n : ℤ) :
    tD sample i e N (-n) =
      starRingEnd ℂ (tD sample i e N n) := by
  unfold tD truncatedData
  simp only [Int.natAbs_neg, wb_neg]
  split_ifs with h
  · rw [map_div₀, show fourierNoise sample i (-n) = starRingEnd ℂ (fourierNoise sample i n) from fn_neg sample i n, Complex.conj_ofReal]
  · simp
private lemma fm_neg (sample : WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) :
    fMd sample α β N (-n) t = starRingEnd ℂ (fMd sample α β N n t) := by
  unfold fMd
  rw [td_neg, td_neg, f_neg, sinMult_neg]
  simp only [map_add, map_mul, Complex.conj_ofReal]
private lemma fMd'_neg (sample : WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) :
    fMd' sample α β N (-n) t = starRingEnd ℂ (fMd' sample α β N n t) := by
  unfold fMd'
  rw [td_neg, td_neg, f_neg]
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal]
private lemma cs_re {N : ℕ} {c : ℤ → ℂ} (hconj : ∀ n : ℤ, c (-n) = starRingEnd ℂ (c n)) (x : ℝ) :
    ((∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * eM n x).re : ℂ) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * eM n x := by
  set S : ℂ := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * eM n x
  have hS : starRingEnd ℂ S = S := by
    simp only [S, map_sum]
    refine Finset.sum_bij (fun n _ => -n) (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun _ _ _ _ h => neg_inj.mp h)
      (fun m hm => ⟨-m, by simp only [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
      (fun n _ => by rw [map_mul, hconj n, eM_conj])
  have him : S.im = 0 := by
    have := congrArg Complex.im hS
    simp only [Complex.conj_im] at this
    linarith
  apply Complex.ext <;> simp [him]
private lemma fm_zgt (sample : WaveNoise) (α β : ℝ)
    (N : ℕ) {n : ℤ} (hn : N < n.natAbs) (t : ℝ) :
    fMd sample α β N n t = 0 ∧ fMd' sample α β N n t = 0 := by
  have hnot : ¬ n.natAbs ≤ N := not_le.mpr hn
  simp [fMd, fMd', tD, truncatedData, truncatedData, hnot]
private lemma fm_hd {β : ℝ} (hβ0 : 0 < β)
    (sample : WaveNoise) (α : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fMd sample α β N n) (fMd' sample α β N n t) t ∧
    HasDerivAt (fMd' sample α β N n)
      (-((freq β n ^ 2 : ℝ) : ℂ) * fMd sample α β N n t) t := by
  by_cases hn : n = 0
  · subst hn
    have hf0 : freq β 0 = 0 := by simp [freq, Real.zero_rpow hβ0.ne']
    have hfm : fMd sample α β N 0 = fun (s : ℝ) =>
        tD sample 0 α N 0 +
          tD sample 1 (α - β) N 0 * (s : ℂ) := by
      ext s; simp [fMd, sM, hf0]
    have hfm' : fMd' sample α β N 0 = fun _ =>
        tD sample 1 (α - β) N 0 := by
      ext s; simp [fMd', hf0]
    rw [hfm, hfm']
    constructor
    · have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by simpa using (hasDerivAt_id t).ofReal_comp
      simpa only [zero_add, mul_one] using
        (hasDerivAt_const t (tD sample 0 α N 0)).fun_add
          (h1.const_mul (tD sample 1 (α - β) N 0))
    · simpa [hf0] using hasDerivAt_const t (tD sample 1 (α - β) N 0)
  · set om := freq β n
    have hom : 0 < om := f_pos hn
    have hcos : HasDerivAt (fun s : ℝ => (Real.cos (s * om) : ℂ)) (-(om : ℂ) * (Real.sin (t * om) : ℂ)) t := by
      have h1 : HasDerivAt (fun s => Real.cos (s * om)) (-Real.sin (t * om) * om) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_cos (t * om)).comp t (by simpa using (hasDerivAt_id t).mul_const om)
      have h2 := h1.ofReal_comp
      have heq : ((-Real.sin (t * om) * om : ℝ) : ℂ) = -(om : ℂ) * (Real.sin (t * om) : ℂ) := by push_cast; ring
      rwa [heq] at h2
    have hsin : HasDerivAt (fun s : ℝ => (Real.sin (s * om) : ℂ)) ((om : ℂ) * (Real.cos (t * om) : ℂ)) t := by
      have h1 : HasDerivAt (fun s => Real.sin (s * om)) (Real.cos (t * om) * om) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin (t * om)).comp t (by simpa using (hasDerivAt_id t).mul_const om)
      have h2 := h1.ofReal_comp
      have heq : ((Real.cos (t * om) * om : ℝ) : ℂ) = (om : ℂ) * (Real.cos (t * om) : ℂ) := by push_cast; ring
      rwa [heq] at h2
    have hsm : HasDerivAt (fun s : ℝ => (sM β s n : ℂ)) (Real.cos (t * om) : ℂ) t := by
      have hfun : (fun s : ℝ => (sM β s n : ℂ)) = fun s => (Real.sin (s * om) : ℂ) / (om : ℂ) := by
        ext s; simp [sM, if_neg hn, om]
      rw [hfun]
      have hd := hsin.div_const (om : ℂ)
      have homC : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
      have hval : (om : ℂ) * (Real.cos (t * om) : ℂ) / (om : ℂ) = (Real.cos (t * om) : ℂ) := by field_simp [homC]
      rwa [hval] at hd
    constructor
    · have hd := (hcos.const_mul (tD sample 0 α N n)).fun_add
        (hsm.const_mul (tD sample 1 (α - β) N n))
      have hval : tD sample 0 α N n * (-(om : ℂ) * (Real.sin (t * om) : ℂ)) +
          tD sample 1 (α - β) N n * (Real.cos (t * om) : ℂ) =
          fMd' sample α β N n t := by simp [fMd', om]; ring
      rwa [hval] at hd
    · have hd := (hsin.const_mul (-((om : ℝ) : ℂ) * tD sample 0 α N n)).fun_add
        (hcos.const_mul (tD sample 1 (α - β) N n))
      have hval : -((om : ℝ) : ℂ) * tD sample 0 α N n *
            ((om : ℂ) * (Real.cos (t * om) : ℂ)) +
          tD sample 1 (α - β) N n *
            (-(om : ℂ) * (Real.sin (t * om) : ℂ)) =
          -((om ^ 2 : ℝ) : ℂ) * fMd sample α β N n t := by
        have homC : ((freq β n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
        simp only [fMd, sM, if_neg hn, om, Complex.ofReal_div]
        push_cast; field_simp [homC]; ring
      rwa [hval] at hd
private lemma fm_cd (sample : WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) :
    ContDiff ℝ ∞ (fMd sample α β N n) := by
  unfold fMd
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (Real.cos (t * freq β n) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (sM β t n : ℂ)) := by
    by_cases hn : n = 0
    · subst hn
      have : (fun t : ℝ => (sM β t 0 : ℂ)) = fun (t : ℝ) => (t : ℂ) := by ext t; simp [sM]
      rw [this]; exact Complex.ofRealCLM.contDiff
    · have : (fun t : ℝ => (sM β t n : ℂ)) =
          fun t => (Real.sin (t * freq β n) : ℂ) / (freq β n : ℂ) := by
        ext t; simp [sM, if_neg hn]
      rw [this]
      exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const))).div_const _
  exact (contDiff_const.mul h1).add (contDiff_const.mul h2)
private lemma fw_prop {β α : ℝ} (hβ0 : 0 < β)
    (sample : WaveNoise) (z : ℕ → ℝ → ℝ → ℝ)
    (hz : ∀ (N : ℕ) (t x : ℝ),
      z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
        let freq := |2 * Real.pi * (n : ℝ)| ^ β
        (tD sample 0 α N n * (Real.cos (t * freq) : ℂ) +
          tD sample 1 (α - β) N n *
            ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re)
    (N : ℕ) :
    (∀ t x, (z N t x : ℂ) = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd sample α β N n t * eM n x) ∧
    ContDiff ℝ ∞ (Function.uncurry (z N)) ∧
    (∀ t, Function.Periodic (z N t) 1) ∧
    (∀ t n, sf (z N t) n = fMd sample α β N n t) ∧
    (∀ t n, sf (wv (z N) t) n =
      fMd' sample α β N n t) ∧
    (∀ t n, sf (fun x => iteratedDeriv 2 (fun τ => z N τ x) t) n +
      ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * sf (z N t) n = 0) ∧
    (∀ n, sf (z N 0) n = tD sample 0 α N n) ∧
    (∀ n, sf (wv (z N) 0) n =
      tD sample 1 (α - β) N n) := by
  have hzC : ∀ t x, (z N t x : ℂ) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd sample α β N n t * eM n x := by
    intro t x
    rw [hz N t x]
    have hfun : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        let freq := |2 * Real.pi * (n : ℝ)| ^ β
        (tD sample 0 α N n * (Real.cos (t * freq) : ℂ) +
          tD sample 1 (α - β) N n *
            ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd sample α β N n t * eM n x :=
      Finset.sum_congr rfl fun n _ => by simp [fMd, freq, sM, eM]
    rw [hfun]
    exact cs_re (fun n => fm_neg sample α β N n t) x
  have hcd : ContDiff ℝ ∞ (Function.uncurry (z N)) := by
    have hfun : Function.uncurry (z N) =
        fun q : ℝ × ℝ => (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd sample α β N n q.1 * eM n q.2).re := by
      ext q; have := congrArg Complex.re (hzC q.1 q.2); simpa [Function.uncurry] using this
    rw [hfun]
    refine Complex.reCLM.contDiff.comp (ContDiff.sum fun n _ => ?_)
    exact ((fm_cd sample α β N n).comp contDiff_fst).mul ((cd_eM n).comp contDiff_snd)
  have hper : ∀ t, Function.Periodic (z N t) 1 := fun t x => by
    apply Complex.ofReal_injective; rw [hzC t (x + 1), hzC t x]
    exact Finset.sum_congr rfl fun n _ => by rw [eM_per n x]
  have hsf_fin : ∀ (g : ℝ → ℝ) (c : ℤ → ℂ),
      (∀ x, (g x : ℂ) = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * eM k x) →
      (∀ k, N < k.natAbs → c k = 0) →
      ∀ n : ℤ, sf g n = c n := by
    intro g c hg hcz n
    rw [sf_eM]
    simp_rw [hg, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · have heach : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (∫ x in (0 : ℝ)..1, c k * eM k x * eM (-n) x) = if k = n then c n else 0 := by
        intro k _
        have hrw : (fun x => c k * eM k x * eM (-n) x) = fun x => c k * eM (k - n) x := by
          ext x; rw [mul_assoc, sub_eq_add_neg, eM_add]
        rw [hrw, intervalIntegral.integral_const_mul, int_eM]
        by_cases hkn : k = n
        · subst hkn; simp
        · have : k - n ≠ 0 := sub_ne_zero.mpr hkn; simp [hkn, this]
      rw [Finset.sum_congr rfl heach, Finset.sum_ite_eq']
      by_cases hmem : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · simp [hmem]
      · simp only [if_neg hmem]
        exact (hcz n (by simp only [Finset.mem_Icc] at hmem; omega)).symm
    · intro k _
      exact (((continuous_const.mul (cont_eM k)).mul (cont_eM (-n))).intervalIntegrable _ _)
  have hsf_z : ∀ t n, sf (z N t) n = fMd sample α β N n t := fun t =>
    hsf_fin (z N t) (fun k => fMd sample α β N k t) (hzC t)
      (fun k hk => (fm_zgt sample α β N hk t).1)
  have hvel_C : ∀ t x, (wv (z N) t x : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd' sample α β N k t * eM k x := by
    intro t x
    have hd_sum : HasDerivAt (fun τ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd sample α β N k τ * eM k x)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd' sample α β N k t * eM k x) t :=
      HasDerivAt.fun_sum (u := Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun k _ => (fm_hd hβ0 sample α N k t).1.mul_const (eM k x))
    have hfun : (fun τ => (z N τ x : ℂ)) =
        fun τ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd sample α β N k τ * eM k x :=
      funext fun τ => hzC τ x
    rw [← hfun] at hd_sum
    have hd_real : HasDerivAt (fun τ => z N τ x)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd' sample α β N k t * eM k x).re t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_sum
      have hfun2 : (fun τ => ((z N τ x : ℂ)).re) = fun τ => z N τ x := by ext τ; simp
      simpa only [Function.comp_def, Complex.reCLM_apply, hfun2] using h1
    rw [show wv (z N) t x = _ from hd_real.deriv]
    exact cs_re (fun k => fMd'_neg sample α β N k t) x
  have hsf_vel : ∀ t n, sf (wv (z N) t) n =
      fMd' sample α β N n t := fun t =>
    hsf_fin (wv (z N) t) (fun k => fMd' sample α β N k t) (hvel_C t)
      (fun k hk => (fm_zgt sample α β N hk t).2)
  have hacc_C : ∀ t x, ((iteratedDeriv 2 (fun τ => z N τ x) t : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-((freq β k ^ 2 : ℝ) : ℂ) * fMd sample α β N k t) * eM k x := by
    intro t x
    have hd_sum : HasDerivAt
        (fun τ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd' sample α β N k τ * eM k x)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-((freq β k ^ 2 : ℝ) : ℂ) * fMd sample α β N k t) * eM k x) t :=
      HasDerivAt.fun_sum (u := Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun k _ => (fm_hd hβ0 sample α N k t).2.mul_const (eM k x))
    have hfun : (fun τ => (wv (z N) τ x : ℂ)) =
        fun τ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fMd' sample α β N k τ * eM k x :=
      funext fun τ => hvel_C τ x
    rw [← hfun] at hd_sum
    have hd_real : HasDerivAt (fun τ => wv (z N) τ x)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-((freq β k ^ 2 : ℝ) : ℂ) * fMd sample α β N k t) * eM k x).re t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_sum
      have hfun2 : (fun τ => ((wv (z N) τ x : ℂ)).re) =
          fun τ => wv (z N) τ x := by ext τ; simp
      simpa only [Function.comp_def, Complex.reCLM_apply, hfun2] using h1
    have hder : deriv (deriv fun τ => z N τ x) t =
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-((freq β k ^ 2 : ℝ) : ℂ) * fMd sample α β N k t) * eM k x).re := hd_real.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hder]
    refine cs_re (fun k => ?_) x
    rw [map_mul, map_neg, Complex.conj_ofReal, f_neg, fm_neg]
  have hpde : ∀ t n, sf (fun x => iteratedDeriv 2 (fun τ => z N τ x) t) n +
      ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * sf (z N t) n = 0 := by
    intro t n
    have hsf2 := hsf_fin (fun x => iteratedDeriv 2 (fun τ => z N τ x) t)
      (fun k => -((freq β k ^ 2 : ℝ) : ℂ) * fMd sample α β N k t) (hacc_C t)
      (fun k hk => by rw [(fm_zgt sample α β N hk t).1, mul_zero]) n
    rw [hsf2, hsf_z t n, ← fsq_rp n]; ring
  refine ⟨hzC, hcd, hper, hsf_z, hsf_vel, hpde, fun n => ?_, fun n => ?_⟩
  · rw [hsf_z 0 n]; by_cases hn : n = 0 <;> simp [fMd, sM, hn]
  · rw [hsf_vel 0 n]; simp [fMd']
private lemma fw_bds {β α : ℝ} (hβ0 : 0 < β)
    (sample : WaveNoise) (z : ℕ → ℝ → ℝ → ℝ)
    (hz : ∀ (N : ℕ) (t x : ℝ),
      z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
        let freq := |2 * Real.pi * (n : ℝ)| ^ β
        (tD sample 0 α N n * (Real.cos (t * freq) : ℂ) +
          tD sample 1 (α - β) N n *
            ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re)
    (N : ℕ) {R : ℝ} (hR : 0 < R) :
    SC β (-R) R (fun τ n => sf (z N τ) n) ∧
    (∀ k : ℕ, ∃ Mzk : ℝ, 0 ≤ Mzk ∧ ∀ t ∈ Icc (-R) R,
      SB ((k : ℝ) + β) Mzk (fun n => sf (z N t) n)) ∧
    (∀ j m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z N τ x) (Ioo (-R) R)) ∧
      (∀ t ∈ Ioo (-R) R, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z N τ x) t)) ∧
      (∀ t ∈ Ioo (-R) R, Function.Periodic (fun x => iteratedDeriv j (fun τ => z N τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z N τ x) p.1) p.2)
        (Ioo (-R) R ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo (-R) R, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z N τ x) t) x| ≤ B) := by
  obtain ⟨hzC, _, _, hsf_z, _, _, _, _⟩ := fw_prop hβ0 sample z hz N
  let SN : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hzero_out : ∀ t n, n ∉ SN → sf (z N t) n = 0 := fun t n hn => by
    rw [hsf_z t n]
    exact (fm_zgt sample α β N (by simp only [SN, Finset.mem_Icc] at hn; omega) t).1
  have hsc : SC β (-R) R (fun τ n => sf (z N τ) n) := by
    intro t _ ε hε
    have hcont : Continuous (fun s => SN.sum (fun n => wb n ^ (2 * β) *
        ‖fMd sample α β N n s - fMd sample α β N n t‖ ^ 2)) :=
      continuous_finsetSum SN fun n _ =>
        continuous_const.mul (((fm_cd sample α β N n).continuous.sub continuous_const).norm.pow 2)
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε ^ 2) (by positivity)
    refine ⟨η, hη, fun t' _ hdt => ⟨hε.le, fun F => ?_⟩⟩
    have hlt := h (by rwa [Real.dist_eq])
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _))] at hlt
    calc F.sum (fun n => wb n ^ (2 * β) *
            ‖sf (z N t') n - sf (z N t) n‖ ^ 2)
        = (F ∩ SN).sum (fun n => wb n ^ (2 * β) *
            ‖sf (z N t') n - sf (z N t) n‖ ^ 2) := by
          rw [← Finset.sum_subset Finset.inter_subset_left]
          intro n _ hn; have hnot : n ∉ SN := fun h => hn (Finset.mem_inter.mpr ⟨‹_›, h⟩)
          simp [hzero_out t' n hnot, hzero_out t n hnot]
      _ ≤ SN.sum (fun n => wb n ^ (2 * β) *
            ‖fMd sample α β N n t' - fMd sample α β N n t‖ ^ 2) := by
          simp_rw [hsf_z]
          exact Finset.sum_le_sum_of_subset_of_nonneg (s := F ∩ SN) (t := SN) Finset.inter_subset_right
            fun _ _ _ => mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _)
      _ ≤ ε ^ 2 := hlt.le
  have hsob : ∀ k : ℕ, ∃ Mzk : ℝ, 0 ≤ Mzk ∧ ∀ t ∈ Icc (-R) R,
      SB ((k : ℝ) + β) Mzk (fun n => sf (z N t) n) := by
    intro k
    have hcont : Continuous (fun s => SN.sum (fun n => wb n ^ (2 * ((k : ℝ) + β)) *
        ‖fMd sample α β N n s‖ ^ 2)) :=
      continuous_finsetSum SN fun n _ =>
        continuous_const.mul ((fm_cd sample α β N n).continuous.norm.pow 2)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨Real.sqrt (max M 0), Real.sqrt_nonneg _, fun t ht => ⟨Real.sqrt_nonneg _, fun F => ?_⟩⟩
    rw [Real.sq_sqrt (le_max_right _ _)]
    calc F.sum (fun n => wb n ^ (2 * ((k : ℝ) + β)) *
            ‖sf (z N t) n‖ ^ 2)
        = (F ∩ SN).sum (fun n => wb n ^ (2 * ((k : ℝ) + β)) *
            ‖sf (z N t) n‖ ^ 2) := by
          rw [← Finset.sum_subset Finset.inter_subset_left]
          intro n _ hn; have hnot : n ∉ SN := fun h => hn (Finset.mem_inter.mpr ⟨‹_›, h⟩)
          simp [hzero_out t n hnot]
      _ ≤ SN.sum (fun n => wb n ^ (2 * ((k : ℝ) + β)) *
            ‖fMd sample α β N n t‖ ^ 2) := by
          simp_rw [hsf_z]
          exact Finset.sum_le_sum_of_subset_of_nonneg (s := F ∩ SN) (t := SN) Finset.inter_subset_right
            fun _ _ _ => mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _)
      _ ≤ ‖SN.sum (fun n => wb n ^ (2 * ((k : ℝ) + β)) *
            ‖fMd sample α β N n t‖ ^ 2)‖ := le_abs_self _
      _ ≤ max M 0 := (hM t ht).trans (le_max_left _ _)
  have hts : ∀ j m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z N τ x) (Ioo (-R) R)) ∧
      (∀ t ∈ Ioo (-R) R, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z N τ x) t)) ∧
      (∀ t ∈ Ioo (-R) R, Function.Periodic (fun x => iteratedDeriv j (fun τ => z N τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z N τ x) p.1) p.2)
        (Ioo (-R) R ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo (-R) R, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z N τ x) t) x| ≤ B := by
    have hinv : ∀ t ∈ Ioo (-R) R, ∀ x, (z N t x : ℂ) = ∑' n : ℤ, fMd sample α β N n t * eM n x := by
      intro t _ x
      rw [hzC t x, tsum_eq_sum (s := SN)]
      intro n hn
      rw [(fm_zgt sample α β N (by simp only [SN, Finset.mem_Icc] at hn; omega) t).1, zero_mul]
    have hdec : ∀ (p m : ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo (-R) R, ∀ n : ℤ,
        ‖iteratedDeriv p (fMd sample α β N n) t‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m := by
      intro p m
      have hterm : ∀ n : ℤ, ∃ Mn : ℝ, 0 ≤ Mn ∧ ∀ t ∈ Icc (-R) R,
          ‖iteratedDeriv p (fMd sample α β N n) t‖ ≤ Mn := by
        intro n
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
          ((fm_cd sample α β N n).continuous_iteratedDeriv p (nc_inf p)).continuousOn
        exact ⟨max M 0, le_max_right _ _, fun t ht => (hM t ht).trans (le_max_left _ _)⟩
      choose Mn hMn0 hMn using hterm
      refine ⟨SN.sum (fun n => Mn n * (1 + (n.natAbs : ℝ)) ^ m),
        Finset.sum_nonneg fun n _ => mul_nonneg (hMn0 n) (by positivity), fun t ht n => ?_⟩
      by_cases hmem : n ∈ SN
      · rw [le_div_iff₀ (by positivity)]
        have h1 : ‖iteratedDeriv p (fMd sample α β N n) t‖ * (1 + (n.natAbs : ℝ)) ^ m ≤
            Mn n * (1 + (n.natAbs : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right (hMn n t (Ioo_subset_Icc_self ht)) (by positivity)
        exact h1.trans (Finset.single_le_sum (f := fun k => Mn k * (1 + (k.natAbs : ℝ)) ^ m)
          (fun k _ => mul_nonneg (hMn0 k) (by positivity)) hmem)
      · have hzero : fMd sample α β N n = fun _ => 0 :=
          funext fun τ => (fm_zgt sample α β N (by simp only [SN, Finset.mem_Icc] at hmem; omega) τ).1
        rw [hzero, iteratedDeriv_const]
        have h0 : ‖if p = 0 then (0 : ℂ) else 0‖ = 0 := by split_ifs <;> simp
        rw [h0]
        exact div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hMn0 k) (by positivity)) (by positivity)
    intro j m
    have hst := fs_st (t₀ := 0) ⟨by linarith, hR⟩ j hinv
      (fun n => ((fm_cd sample α β N n).of_le (nc_inf j)).contDiffOn)
      (fun p _ q => hdec p q) j le_rfl m
    exact ⟨hst.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  exact ⟨hsc, hsob, hts⟩
private lemma fw_sup {β α s : ℝ} (hβ0 : 0 < β)
    (sample : WaveNoise) (z : ℕ → ℝ → ℝ → ℝ)
    (hz : ∀ (N : ℕ) (t x : ℝ),
      z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
        let freq := |2 * Real.pi * (n : ℝ)| ^ β
        (tD sample 0 α N n * (Real.cos (t * freq) : ℂ) +
          tD sample 1 (α - β) N n *
            ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re)
    (hfree : ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N,
      ∀ t ∈ Icc (-R) R, ∀ x y : ℝ,
        let d : ℝ → ℝ := fun x => z M t x - z K t x
        |d x| ≤ ε ∧ |d x - d y| ≤ ε * |x - y| ^ ((s + α - 1 / 2) / 2))
    {R : ℝ} (hR : 0 < R) :
    ∃ Mz : ℝ, 1 ≤ Mz ∧ ∀ (N : ℕ), ∀ t ∈ Icc (-R) R, ∀ x : ℝ, |z N t x| ≤ Mz := by
  obtain ⟨N₀, hN₀⟩ := hfree R 1 hR zero_lt_one
  have hbd_each : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ t ∈ Icc (-R) R, ∀ x : ℝ, |z k t x| ≤ Mk := by
    intro k
    obtain ⟨_, hcd, hper, _, _, _, _, _⟩ := fw_prop hβ0 sample z hz k
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hcd.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
    let y : ℝ := x - (Int.floor x : ℝ)
    have hy : y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
    have hper_eq : z k t x = z k t y := by
      have hx : x = y + (Int.floor x : ℝ) * 1 := by change x = (x - (Int.floor x : ℝ)) + (Int.floor x : ℝ) * 1; ring
      rw [hx, (hper t).int_mul (Int.floor x) y]
    rw [hper_eq]
    have hle : |z k t y| ≤ M := by simpa [Function.uncurry, Real.norm_eq_abs] using hM (t, y) ⟨ht, hy⟩
    exact hle.trans (le_max_left M 0)
  choose Mk hMk0 hMk using hbd_each
  let M_fin : ℝ := (Finset.range (N₀ + 1)).sum Mk
  refine ⟨M_fin + 2, by
    have : 0 ≤ M_fin := Finset.sum_nonneg fun k _ => hMk0 k
    linarith, fun N t ht x => ?_⟩
  have hle_fin : ∀ k ≤ N₀, Mk k ≤ M_fin := fun k hk =>
    Finset.single_le_sum (fun i _ => hMk0 i) (Finset.mem_range.mpr (by omega))
  by_cases hN : N ≤ N₀
  · linarith [hMk N t ht x, hle_fin N hN]
  · have hge : N₀ ≤ N := by omega
    have hdiff := (hN₀ N hge N₀ le_rfl t ht x 0).1
    have hN0_bd := hMk N₀ t ht x
    have htri : |z N t x| ≤ |z N t x - z N₀ t x| + |z N₀ t x| := by
      simpa using abs_add_le (z N t x - z N₀ t x) (z N₀ t x)
    linarith [hle_fin N₀ le_rfl]
private lemma sf_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    sf (fun x => f x + g x) n = sf f n + sf g n := by
  rw [sf_eM, sf_eM, sf_eM]
  have hi1 : IntervalIntegrable (fun x => (f x : ℂ) * eM (-n) x) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hf).mul (cont_eM (-n))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => (g x : ℂ) * eM (-n) x) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hg).mul (cont_eM (-n))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_congr fun x _ => by push_cast; ring
private lemma sf_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    sf (fun x => f x - g x) n = sf f n - sf g n := by
  rw [sf_eM, sf_eM, sf_eM]
  have hi1 : IntervalIntegrable (fun x => (f x : ℂ) * eM (-n) x) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hf).mul (cont_eM (-n))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => (g x : ℂ) * eM (-n) x) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hg).mul (cont_eM (-n))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi2]
  exact intervalIntegral.integral_congr fun x _ => by push_cast; ring
private lemma SB.sf_sq {β M : ℝ} (hβ0 : 0 < β) {c : ℤ → ℂ}
    (hc : SB β M c) : Summable (fun n : ℤ => freq β n ^ 2 * ‖c n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun n => ?_) hc.sum_sq
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : freq β n ≤ wb n ^ β := by
    unfold freq wb waveBracket
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hβ0.le
    rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]; linarith
  have h2 := pow_le_pow_left₀ (by unfold freq; positivity) h1 2
  have h3 : (wb n ^ β) ^ 2 = wb n ^ (2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (wb_pos n).le]; congr 1; push_cast; ring
  rwa [h3] at h2
private lemma SB.sn_ge2 {σ M : ℝ} (hσ : 2 ≤ σ) {c : ℤ → ℂ}
    (hc : SB σ M c) : Summable (fun n : ℤ => ‖c n‖) := by
  have hc2 := hc.mono_σ hσ
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (sum_inv2.mul_left M)
  have hdec := hc2.dec_n 2 n
  simpa [div_eq_mul_inv, one_div] using hdec
private lemma co_glue {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) {f : ℝ → ℂ}
    (h1 : ContinuousOn f (Icc a m)) (h2 : ContinuousOn f (Icc m b)) :
    ContinuousOn f (Icc a b) := by
  have hu : Icc a m ∪ Icc m b = Icc a b := Icc_union_Icc_eq_Icc ham hmb
  rw [← hu]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
section GlobalSol
private structure SolIoo (β Mz : ℝ) (z₀ : ℝ → ℝ → ℝ) (A B : ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t ∈ Ioo A B, ∀ x : ℝ, ContDiffAt ℝ ∞ (Function.uncurry v) (t, x)
  cp : ∀ t ∈ Ioo A B, Continuous (v t) ∧ Function.Periodic (v t) 1 ∧
    Continuous (wv v t) ∧ Function.Periodic (wv v t) 1 ∧
    Continuous (fun x => iteratedDeriv 2 (fun τ => v τ x) t)
  init0 : ∀ n : ℤ, sf (v 0) n = 0 ∧ sf (wv v 0) n = 0
  pde : ∀ t ∈ Ioo A B, ∀ n : ℤ,
    sf (fun x => iteratedDeriv 2 (fun τ => v τ x) t) n +
      ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * sf (v t) n +
      sf (fun x => (z₀ t x + v t x) ^ 3) n = 0
  energy : ∀ t ∈ Ioo A B, 1 + wEn β v t ≤ Real.exp (22 * Mz ^ 3 * |t|)
  higher : ∀ t ∈ Ioo A B, ∀ k : ℕ, ∃ Bv Bv' : ℝ,
    SB ((k : ℝ) + β) Bv (sf (v t)) ∧
    SB (k : ℝ) Bv' (sf (wv v t))
  cont : ∀ a' b' : ℝ, A < a' → b' < B → SC β a' b' (fun τ n => sf (v τ) n)
  ode : ∀ n : ℤ,
    (∀ t ∈ Ioo A B,
      HasDerivAt (fun τ => sf (v τ) n) (sf (wv v t) n) t) ∧
    (∀ t ∈ Ioo A B,
      HasDerivAt (fun τ => sf (wv v τ) n)
        (-((freq β n ^ 2 : ℝ) : ℂ) * sf (v t) n -
          sf (fun x => (z₀ t x + v t x) ^ 3) n) t)
  hatH_cont : ∀ a' b' : ℝ, A < a' → b' < B → ∀ n : ℤ,
    ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v τ x) ^ 3) n) (Icc a' b')
private lemma sol_mono {β Mz A B A' B' : ℝ} {z₀ v : ℝ → ℝ → ℝ}
    (hA : A ≤ A') (hB : B' ≤ B) (hv : SolIoo β Mz z₀ A B v) :
    SolIoo β Mz z₀ A' B' v := by
  have hsub : Ioo A' B' ⊆ Ioo A B := fun t ht => ⟨lt_of_le_of_lt hA ht.1, lt_of_lt_of_le ht.2 hB⟩
  exact ⟨fun t ht => hv.smooth t (hsub ht), fun t ht => hv.cp t (hsub ht), hv.init0,
    fun t ht => hv.pde t (hsub ht), fun t ht => hv.energy t (hsub ht),
    fun t ht => hv.higher t (hsub ht),
    fun a' b' ha' hb' => hv.cont a' b' (lt_of_le_of_lt hA ha') (lt_of_lt_of_le hb' hB),
    fun n => ⟨fun t ht => (hv.ode n).1 t (hsub ht), fun t ht => (hv.ode n).2 t (hsub ht)⟩,
    fun a' b' ha' hb' => hv.hatH_cont a' b' (lt_of_le_of_lt hA ha') (lt_of_lt_of_le hb' hB)⟩
private lemma sol_ov {β p q t₀ : ℝ} (hβ : 1 / 3 ≤ β) (hβ1 : β < 1 / 2)
    (ht0 : t₀ ∈ Ioo p q) {z₀ v₁ v₂ : ℝ → ℝ → ℝ}
    (hz_cp : ∀ t ∈ Ioo p q, Continuous (z₀ t) ∧ Function.Periodic (z₀ t) 1)
    (hz_cont : ∀ a' b', p < a' → b' < q → SC β a' b' (fun τ n => sf (z₀ τ) n))
    (hz_bd : ∀ a' b', p < a' → b' < q → ∃ Az, ∀ t ∈ Icc a' b', SB β Az (sf (z₀ t)))
    (hz_sum : ∀ t ∈ Ioo p q, Summable (fun n : ℤ => ‖sf (z₀ t) n‖))
    (hv1_cp : ∀ t ∈ Ioo p q, Continuous (v₁ t) ∧ Function.Periodic (v₁ t) 1)
    (hv2_cp : ∀ t ∈ Ioo p q, Continuous (v₂ t) ∧ Function.Periodic (v₂ t) 1)
    (hv1_sum : ∀ t ∈ Ioo p q, Summable (fun n : ℤ => ‖sf (v₁ t) n‖))
    (hv2_sum : ∀ t ∈ Ioo p q, Summable (fun n : ℤ => ‖sf (v₂ t) n‖))
    (hv1_cont : ∀ a' b', p < a' → b' < q → SC β a' b' (fun τ n => sf (v₁ τ) n))
    (hv2_cont : ∀ a' b', p < a' → b' < q → SC β a' b' (fun τ n => sf (v₂ τ) n))
    (hv1_bd : ∀ a' b', p < a' → b' < q → ∃ M1, ∀ t ∈ Icc a' b', SB β M1 (sf (v₁ t)))
    (hv2_bd : ∀ a' b', p < a' → b' < q → ∃ M2, ∀ t ∈ Icc a' b', SB β M2 (sf (v₂ t)))
    (hv1_hc : ∀ a' b', p < a' → b' < q → ∀ n, ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v₁ τ x) ^ 3) n) (Icc a' b'))
    (hv2_hc : ∀ a' b', p < a' → b' < q → ∀ n, ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v₂ τ x) ^ 3) n) (Icc a' b'))
    (hv1_ode : ∀ n : ℤ,
      (∀ t ∈ Ioo p q, HasDerivAt (fun τ => sf (v₁ τ) n) (sf (wv v₁ t) n) t) ∧
      (∀ t ∈ Ioo p q, HasDerivAt (fun τ => sf (wv v₁ τ) n)
        (-((freq β n ^ 2 : ℝ) : ℂ) * sf (v₁ t) n - sf (fun x => (z₀ t x + v₁ t x) ^ 3) n) t))
    (hv2_ode : ∀ n : ℤ,
      (∀ t ∈ Ioo p q, HasDerivAt (fun τ => sf (v₂ τ) n) (sf (wv v₂ t) n) t) ∧
      (∀ t ∈ Ioo p q, HasDerivAt (fun τ => sf (wv v₂ τ) n)
        (-((freq β n ^ 2 : ℝ) : ℂ) * sf (v₂ t) n - sf (fun x => (z₀ t x + v₂ t x) ^ 3) n) t))
    (hinit : ∀ n : ℤ, sf (v₁ t₀) n = sf (v₂ t₀) n ∧
      sf (wv v₁ t₀) n = sf (wv v₂ t₀) n) :
    ∀ t ∈ Ioo p q, ∀ x : ℝ, v₁ t x = v₂ t x := by
  have hβ0 : 0 < β := by linarith
  intro t ht
  set a'' : ℝ := (p + min t₀ t) / 2
  set b'' : ℝ := (max t₀ t + q) / 2
  have ha'' : p < a'' := by have := lt_min ht0.1 ht.1; dsimp [a'']; linarith
  have hb'' : b'' < q := by have := max_lt ht0.2 ht.2; dsimp [b'']; linarith
  have ha''_lt : a'' < min t₀ t := by have := lt_min ht0.1 ht.1; dsimp [a'']; linarith
  have hb''_gt : max t₀ t < b'' := by have := max_lt ht0.2 ht.2; dsimp [b'']; linarith
  set a' : ℝ := min t₀ t
  set b' : ℝ := max t₀ t
  have hsub_oo : Ioo a'' b'' ⊆ Ioo p q := fun τ hτ => ⟨ha''.trans hτ.1, hτ.2.trans hb''⟩
  have hsub_cc : Icc a' b' ⊆ Ioo a'' b'' := fun τ hτ => ⟨lt_of_lt_of_le ha''_lt hτ.1, lt_of_le_of_lt hτ.2 hb''_gt⟩
  have hsub_pq : Icc a' b' ⊆ Ioo p q := hsub_cc.trans hsub_oo
  obtain ⟨Az, hAz⟩ := hz_bd a' b' (ha''.trans ha''_lt) (hb''_gt.trans hb'')
  obtain ⟨M1, hM1⟩ := hv1_bd a' b' (ha''.trans ha''_lt) (hb''_gt.trans hb'')
  obtain ⟨M2, hM2⟩ := hv2_bd a' b' (ha''.trans ha''_lt) (hb''_gt.trans hb'')
  let a₀ : ℤ → ℂ := sf (v₁ t₀)
  let b₀ : ℤ → ℂ := sf (wv v₁ t₀)
  have hconv_eq : ∀ (w : ℝ → ℝ → ℝ),
      (∀ τ ∈ Ioo p q, Continuous (w τ) ∧ Function.Periodic (w τ) 1) →
      (∀ τ ∈ Ioo p q, Summable (fun n : ℤ => ‖sf (w τ) n‖)) →
      ∀ τ ∈ Ioo p q, ∀ n : ℤ,
        sf (fun x => (z₀ τ x + w τ x) ^ 3) n =
          conv3 (fun j => sf (z₀ τ) j + sf (w τ) j)
            (fun j => sf (z₀ τ) j + sf (w τ) j)
            (fun j => sf (z₀ τ) j + sf (w τ) j) n := by
    intro w hw_cp hw_sum τ hτ n
    have hsum_c : Continuous (fun x => z₀ τ x + w τ x) := (hz_cp τ hτ).1.add (hw_cp τ hτ).1
    have hsum_p : Function.Periodic (fun x => z₀ τ x + w τ x) 1 := fun x => by
      dsimp only; rw [(hz_cp τ hτ).2 x, (hw_cp τ hτ).2 x]
    have hsf : ∀ j, sf (fun x => z₀ τ x + w τ x) j = sf (z₀ τ) j + sf (w τ) j :=
      fun j => sf_add (hz_cp τ hτ).1 (hw_cp τ hτ).1 j
    have hsum_s : Summable (fun j : ℤ => ‖sf (fun x => z₀ τ x + w τ x) j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => by rw [hsf j]; exact norm_add_le _ _) ((hz_sum τ hτ).add (hw_sum τ hτ))
    have hpow : (fun x => (z₀ τ x + w τ x) ^ 3) =
        fun x => (z₀ τ x + w τ x) * (z₀ τ x + w τ x) * (z₀ τ x + w τ x) := by ext x; ring
    rw [hpow, sf_mul3 hsum_c hsum_c hsum_c hsum_p hsum_p hsum_p hsum_s hsum_s hsum_s n]
    have hsf_eq : sf (fun x => z₀ τ x + w τ x) = fun j => sf (z₀ τ) j + sf (w τ) j := funext hsf
    rw [hsf_eq]
  have hduh1 : ∀ τ ∈ Icc a' b', ∀ n, sf (v₁ τ) n = lHat β t₀ a₀ b₀ τ n +
      dHat β t₀ (fun s k => conv3 (fun j => sf (z₀ s) j + sf (v₁ s) j)
        (fun j => sf (z₀ s) j + sf (v₁ s) j)
        (fun j => sf (z₀ s) j + sf (v₁ s) j) k) τ n := by
    intro τ hτ n
    have h1 := (ode_duh hβ0 ⟨lt_of_lt_of_le ha''_lt (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hb''_gt⟩ n
      (hv1_hc a'' b'' ha'' hb'' n) rfl rfl
      (fun s hs => (hv1_ode n).1 s (hsub_oo hs)) (fun s hs => (hv1_ode n).2 s (hsub_oo hs)) τ (hsub_cc hτ)).1
    rw [h1]
    have hlin_eq : lHat β t₀ (fun _ => a₀ n) (fun _ => b₀ n) τ n = lHat β t₀ a₀ b₀ τ n := rfl
    rw [hlin_eq]
    congr 1; unfold dHat; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsm : s ∈ Ioo p q := by
      rcases le_total t₀ τ with hle | hge
      · rw [uIcc_of_le hle] at hs; exact hsub_pq ⟨(min_le_left _ _).trans hs.1, hs.2.trans hτ.2⟩
      · rw [uIcc_of_ge hge] at hs; exact hsub_pq ⟨hτ.1.trans hs.1, hs.2.trans (le_max_left _ _)⟩
    dsimp only; rw [hconv_eq v₁ hv1_cp hv1_sum s hsm n]
  have hduh2 : ∀ τ ∈ Icc a' b', ∀ n, sf (v₂ τ) n = lHat β t₀ a₀ b₀ τ n +
      dHat β t₀ (fun s k => conv3 (fun j => sf (z₀ s) j + sf (v₂ s) j)
        (fun j => sf (z₀ s) j + sf (v₂ s) j)
        (fun j => sf (z₀ s) j + sf (v₂ s) j) k) τ n := by
    intro τ hτ n
    have h2 := (ode_duh hβ0 ⟨lt_of_lt_of_le ha''_lt (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hb''_gt⟩ n
      (hv2_hc a'' b'' ha'' hb'' n) (hinit n).1.symm (hinit n).2.symm
      (fun s hs => (hv2_ode n).1 s (hsub_oo hs)) (fun s hs => (hv2_ode n).2 s (hsub_oo hs)) τ (hsub_cc hτ)).1
    rw [h2]
    have hlin_eq : lHat β t₀ (fun _ => a₀ n) (fun _ => b₀ n) τ n = lHat β t₀ a₀ b₀ τ n := rfl
    rw [hlin_eq]
    congr 1; unfold dHat; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsm : s ∈ Ioo p q := by
      rcases le_total t₀ τ with hle | hge
      · rw [uIcc_of_le hle] at hs; exact hsub_pq ⟨(min_le_left _ _).trans hs.1, hs.2.trans hτ.2⟩
      · rw [uIcc_of_ge hge] at hs; exact hsub_pq ⟨hτ.1.trans hs.1, hs.2.trans (le_max_left _ _)⟩
    dsimp only; rw [hconv_eq v₂ hv2_cp hv2_sum s hsm n]
  have huniq := sH_uniq hβ (by linarith) ⟨min_le_left t₀ t, le_max_left t₀ t⟩
    (hz_cont a' b' (ha''.trans ha''_lt) (hb''_gt.trans hb'')) hAz
    (hv1_cont a' b' (ha''.trans ha''_lt) (hb''_gt.trans hb''))
    (hv2_cont a' b' (ha''.trans ha''_lt) (hb''_gt.trans hb''))
    (fun s hs => (hM1 s hs).mono_M (le_max_left M1 M2))
    (fun s hs => (hM2 s hs).mono_M (le_max_right M1 M2))
    hduh1 hduh2 t ⟨min_le_right t₀ t, le_max_right t₀ t⟩
  intro x
  apply Complex.ofReal_injective
  rw [(hs_sf (hv1_cp t ht).1 (hv1_cp t ht).2 (hv1_sum t ht).of_norm x).tsum_eq.symm,
    (hs_sf (hv2_cp t ht).1 (hv2_cp t ht).2 (hv2_sum t ht).of_norm x).tsum_eq.symm]
  exact tsum_congr fun n => by rw [huniq n]
set_option maxHeartbeats 800000 in
private lemma sol_base {β R Mz Az Ma_cap Mb_cap δ : ℝ}
    (hβ : 1 / 3 ≤ β) (hβ1 : β < 1 / 2) (hR : 1 ≤ R) (hMz1 : 1 ≤ Mz)
    (hMa0 : 0 ≤ Ma_cap) (hMb0 : 0 ≤ Mb_cap) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_small : 12 * δ * C_tri * (Az + (2 * (Ma_cap + 2 * Mb_cap) + 1)) ^ 3 ≤ 1)
    {z₀ : ℝ → ℝ → ℝ}
    (hz_sup : ∀ t ∈ Icc (-(R + 2)) (R + 2), ∀ x, |z₀ t x| ≤ Mz)
    (hz_c0 : ∀ t, Continuous (z₀ t) ∧ Function.Periodic (z₀ t) 1)
    (hz_cont : SC β (-(R + 2)) (R + 2) (fun τ n => sf (z₀ τ) n))
    (hz_bd : ∀ t ∈ Icc (-(R + 2)) (R + 2), SB β Az (sf (z₀ t)))
    (hz_k_all : ∀ k : ℕ, ∃ Mzk : ℝ, 0 ≤ Mzk ∧ ∀ t ∈ Icc (-(R + 2)) (R + 2),
      SB ((k : ℝ) + β) Mzk (sf (z₀ t)))
    (hz_ts : ∀ j m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x) (Ioo (-(R + 2)) (R + 2))) ∧
      (∀ t ∈ Ioo (-(R + 2)) (R + 2), ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t)) ∧
      (∀ t ∈ Ioo (-(R + 2)) (R + 2), Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) p.1) p.2)
        (Ioo (-(R + 2)) (R + 2) ×ˢ univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo (-(R + 2)) (R + 2), ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) x| ≤ B) :
    ∃ v : ℝ → ℝ → ℝ, SolIoo β Mz z₀ (-δ) δ v := by
  have hβ0 : 0 < β := by linarith
  let zHat : ℝ → ℤ → ℂ := fun τ n => sf (z₀ τ) n
  have hsub_cc : Icc (0 - δ) (0 + δ) ⊆ Icc (-(R + 2)) (R + 2) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_oo : Ioo (0 - δ) (0 + δ) ⊆ Ioo (-(R + 2)) (R + 2) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hloc := sP_pde (t₀ := 0) (δ := δ) (Ma := Ma_cap) (Mb := Mb_cap) (Mz := Az)
    hβ hβ1 hδ0 hδ1 hδ_small (SB.zero hMa0) (SB.zero hMb0)
    (fun _ => by simp) (fun _ => by simp)
    (fun k => ⟨0, 0, SB.zero le_rfl, SB.zero le_rfl⟩)
    (fun t _ => hz_c0 t) (hz_cont.mono (by linarith) (by linarith))
    (fun t ht => hz_bd t (hsub_cc ht))
    (fun k => by obtain ⟨Mzk, _, h⟩ := hz_k_all k; exact ⟨Mzk, fun t ht => h t (hsub_cc ht)⟩)
    (fun j m => by
      obtain ⟨h1, h2, h3, h4, ⟨B, hB0, hB⟩⟩ := hz_ts j m
      exact ⟨fun x => (h1 x).mono hsub_oo, fun t ht => h2 t (hsub_oo ht), fun t ht => h3 t (hsub_oo ht),
        h4.mono (prod_mono hsub_oo Subset.rfl), ⟨B, hB0, fun t ht x => hB t (hsub_oo ht) x⟩⟩)
  dsimp only at hloc
  let v := sPhys β 0 (fun _ => 0) (fun _ => 0) zHat
  have hprops := sH_prop (t₀ := 0) (δ := δ) (Ma := Ma_cap) (Mb := Mb_cap) (Mz := Az)
    hβ (by linarith) hδ0 hδ1 hδ_small (SB.zero hMa0) (SB.zero hMb0)
    (fun _ => by simp) (fun _ => by simp)
    (hz_cont.mono (by linarith) (by linarith)) (fun t ht => hz_bd t (hsub_cc ht))
    (fun t _ n => sf_conj (hz_c0 t).1 n)
  have hinit0 : ∀ n : ℤ, sf (v 0) n = 0 ∧ sf (wv v 0) n = 0 := by
    intro n
    have h0m : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
    constructor
    · rw [hloc.2.2.1 0 (Ioo_subset_Icc_self h0m) n, hprops.2.2.2.2 0 (Ioo_subset_Icc_self h0m) n]
      simp [lHat, dHat]
    · rw [hloc.2.2.2.1 0 h0m n]
      simp [lHat', dHat']
  have hv0_eq0 : ∀ x, v 0 x = 0 := fun x => by
    apply Complex.ofReal_injective
    have h0m : (0 : ℝ) ∈ Icc (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
    have hsum0 : Summable (fun n : ℤ => sf (v 0) n) := by
      simp_rw [(hinit0 _).1]; exact summable_zero
    rw [(hs_sf (hloc.2.1 0 h0m).1 (hloc.2.1 0 h0m).2 hsum0 x).tsum_eq.symm]
    have h0' : ∀ b : ℤ, sf (v 0) b = 0 := fun b => (hinit0 b).1
    dsimp only [v, zHat] at h0'
    simp [h0']
  have hE0 : wEn β v 0 = 0 := by
    unfold wEn
    simp_rw [(hinit0 _).1, (hinit0 _).2, hv0_eq0]
    simp
  have hEn := wEn_bd (a := 0 - δ) (b := 0 + δ) (t₀ := 0) (Mz := Mz) hβ0 hβ1 ⟨by linarith, by linarith⟩ hMz1
    (fun t ht x => hz_sup t (hsub_cc (Ioo_subset_Icc_self ht)) x) (fun t _ => hz_c0 t)
    hloc.2.2.2.2.2.1 hloc.2.2.2.2.2.2.1
    ⟨fun t ht => ⟨(hloc.2.1 t (Ioo_subset_Icc_self ht)).1, (hloc.2.1 t (Ioo_subset_Icc_self ht)).2,
      (hloc.2.2.2.2.2.2.2.1 t ht).1, (hloc.2.2.2.2.2.2.2.1 t ht).2.1⟩,
      hloc.2.2.2.2.2.2.2.2.1, hloc.2.2.2.2.2.2.2.2.2.1⟩
  have hhatH_c : ∀ n : ℤ, ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v τ x) ^ 3) n) (Icc (0 - δ) (0 + δ)) := by
    have hv_c : SC β (0 - δ) (0 + δ) (fun τ n => sf (v τ) n) :=
      hprops.2.1.congr fun τ hτ n => (hloc.2.2.1 τ hτ n).symm
    have htot_b : ∀ τ ∈ Icc (0 - δ) (0 + δ), SB β (Az + (2 * (Ma_cap + 2 * Mb_cap) + 1))
        (fun j => zHat τ j + sf (v τ) j) := fun τ hτ =>
      (hz_bd τ (hsub_cc hτ)).add (by
        have heq : sf (v τ) = sHat β 0 (fun _ => 0) (fun _ => 0) zHat τ := funext (hloc.2.2.1 τ hτ)
        rw [heq]; exact hprops.2.2.1 τ hτ)
    intro n
    have hconv_c := ((hz_cont.mono (by linarith) (by linarith)).add hv_c).c3_cont hβ htot_b n
    refine hconv_c.congr fun τ hτ => ?_
    obtain ⟨B2, _, hB2⟩ := hz_k_all 2
    have hzs : Summable (fun j : ℤ => ‖sf (z₀ τ) j‖) := (hB2 τ (hsub_cc hτ)).sn_ge2 (by push_cast; linarith)
    have hvs : Summable (fun j : ℤ => ‖sf (v τ) j‖) := by
      have hsub_oo_τ : τ ∈ Icc (0 - δ) (0 + δ) := hτ
      have := sH_hi 2 (t₀ := 0) (δ := δ) (Ma := Ma_cap) (Mb := Mb_cap) (Mz := Az)
        hβ (by linarith) hδ0 hδ1 hδ_small (SB.zero hMa0) (SB.zero hMb0)
        (fun _ => by simp) (fun _ => by simp)
        (hz_cont.mono (by linarith) (by linarith)) (fun s hs => hz_bd s (hsub_cc hs))
        (fun s _ j => sf_conj (hz_c0 s).1 j)
        (SB.zero le_rfl) (SB.zero le_rfl) (fun s hs => hB2 s (hsub_cc hs))
      obtain ⟨Bv2, _, hBv2⟩ := this
      have heq : sf (v τ) = sHat β 0 (fun _ => 0) (fun _ => 0) zHat τ := funext (hloc.2.2.1 τ hτ)
      rw [heq]; exact (hBv2 τ hsub_oo_τ).sn_ge2 (by push_cast; linarith)
    have hsc : Continuous (fun x => z₀ τ x + v τ x) := (hz_c0 τ).1.add (hloc.2.1 τ hτ).1
    have hsp : Function.Periodic (fun x => z₀ τ x + v τ x) 1 := fun x => by dsimp only [v]; rw [(hz_c0 τ).2 x, (hloc.2.1 τ hτ).2 x]
    have hsf := fun j => sf_add (hz_c0 τ).1 (hloc.2.1 τ hτ).1 j
    have hss : Summable (fun j : ℤ => ‖sf (fun x => z₀ τ x + v τ x) j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by rw [hsf j]; exact norm_add_le _ _) (hzs.add hvs)
    have hpow : (fun x => (z₀ τ x + v τ x) ^ 3) = fun x => (z₀ τ x + v τ x) * (z₀ τ x + v τ x) * (z₀ τ x + v τ x) := by ext x; ring
    rw [hpow, sf_mul3 hsc hsc hsc hsp hsp hsp hss hss hss n]
    have hsf_eq : sf (fun x => z₀ τ x + v τ x) = fun j => zHat τ j + sf (v τ) j := funext hsf
    rw [hsf_eq]
  refine ⟨v, ?_⟩
  have h0sub : (0 : ℝ) - δ = -δ := zero_sub δ
  have h0add : (0 : ℝ) + δ = δ := zero_add δ
  rw [h0sub, h0add] at hloc hEn hprops hhatH_c
  refine ⟨hloc.1,
    fun t ht => ⟨(hloc.2.1 t (Ioo_subset_Icc_self ht)).1, (hloc.2.1 t (Ioo_subset_Icc_self ht)).2,
      (hloc.2.2.2.2.2.2.2.1 t ht).1, (hloc.2.2.2.2.2.2.2.1 t ht).2.1, (hloc.2.2.2.2.2.2.2.1 t ht).2.2⟩,
    hinit0, hloc.2.2.2.2.1,
    fun t ht => by dsimp only [v, zHat] at hE0; simpa [hE0] using hEn t ht,
    fun t ht k => by obtain ⟨Bv, Bv', h⟩ := hloc.2.2.2.2.2.2.2.2.2.2 k; exact ⟨Bv, Bv', h t ht⟩,
    fun a' b' ha' hb' => (hprops.2.1.congr fun τ hτ n => (hloc.2.2.1 τ hτ n).symm).mono ha'.le hb'.le,
    hloc.2.2.2.2.2.1,
    fun a' b' ha' hb' n => (hhatH_c n).mono fun τ hτ => ⟨ha'.le.trans hτ.1, hτ.2.trans hb'.le⟩⟩
set_option maxHeartbeats 1200000 in
private lemma sol_ext {β R Mz Az δ A B : ℝ}
    (hβ : 1 / 3 ≤ β) (hβ1 : β < 1 / 2) (hR : 1 ≤ R) (hMz1 : 1 ≤ Mz)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_small : 12 * δ * C_tri *
      (Az + (2 * (Real.sqrt (1 + 12 * Real.exp (22 * Mz ^ 3 * (R + 1))) +
        2 * Real.sqrt (2 * Real.exp (22 * Mz ^ 3 * (R + 1)))) + 1)) ^ 3 ≤ 1)
    {z₀ v : ℝ → ℝ → ℝ}
    (hz_sup : ∀ t ∈ Icc (-(R + 2)) (R + 2), ∀ x, |z₀ t x| ≤ Mz)
    (hz_c0 : ∀ t, Continuous (z₀ t) ∧ Function.Periodic (z₀ t) 1)
    (hz_cont : SC β (-(R + 2)) (R + 2) (fun τ n => sf (z₀ τ) n))
    (hz_bd : ∀ t ∈ Icc (-(R + 2)) (R + 2), SB β Az (sf (z₀ t)))
    (hz_k_all : ∀ k : ℕ, ∃ Mzk : ℝ, 0 ≤ Mzk ∧ ∀ t ∈ Icc (-(R + 2)) (R + 2),
      SB ((k : ℝ) + β) Mzk (sf (z₀ t)))
    (hz_ts : ∀ j m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x) (Ioo (-(R + 2)) (R + 2))) ∧
      (∀ t ∈ Ioo (-(R + 2)) (R + 2), ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t)) ∧
      (∀ t ∈ Ioo (-(R + 2)) (R + 2), Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) p.1) p.2)
        (Ioo (-(R + 2)) (R + 2) ×ˢ univ) ∧
      ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ t ∈ Ioo (-(R + 2)) (R + 2), ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) x| ≤ B0)
    (hA_le : A ≤ -δ) (hB_ge : δ ≤ B) (hv : SolIoo β Mz z₀ A B v) :
    (B ≤ R + 1 → ∃ v', SolIoo β Mz z₀ A (B + δ / 2) v') ∧
    (-(R + 1) ≤ A → ∃ v', SolIoo β Mz z₀ (A - δ / 2) B v') := by
  have hβ0 : 0 < β := by linarith
  set Emax : ℝ := Real.exp (22 * Mz ^ 3 * (R + 1))
  set Ma_cap : ℝ := Real.sqrt (1 + 12 * Emax)
  set Mb_cap : ℝ := Real.sqrt (2 * Emax)
  have hmk_loc : ∀ t₀ : ℝ, t₀ ∈ Ioo A B → |t₀| ≤ R + 1 → -(R + 2) < t₀ - δ → t₀ + δ < R + 2 →
      let zHat : ℝ → ℤ → ℂ := fun τ n => sf (z₀ τ) n
      let v_loc := sPhys β t₀ (sf (v t₀)) (sf (wv v t₀)) zHat
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x, ContDiffAt ℝ ∞ (Function.uncurry v_loc) (t, x)) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Continuous (v_loc t) ∧ Function.Periodic (v_loc t) 1 ∧
        Continuous (wv v_loc t) ∧ Function.Periodic (wv v_loc t) 1 ∧
        Continuous (fun x => iteratedDeriv 2 (fun τ => v_loc τ x) t)) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ n,
        sf (fun x => iteratedDeriv 2 (fun τ => v_loc τ x) t) n +
          ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * sf (v_loc t) n +
          sf (fun x => (z₀ t x + v_loc t x) ^ 3) n = 0) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        1 + wEn β v_loc t ≤ (1 + wEn β v t₀) * Real.exp (22 * Mz ^ 3 * |t - t₀|)) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ k : ℕ, ∃ Bv Bv' : ℝ,
        SB ((k : ℝ) + β) Bv (sf (v_loc t)) ∧
        SB (k : ℝ) Bv' (sf (wv v_loc t))) ∧
      SC β (t₀ - δ) (t₀ + δ) (fun τ n => sf (v_loc τ) n) ∧
      (∀ n : ℤ,
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
          HasDerivAt (fun τ => sf (v_loc τ) n) (sf (wv v_loc t) n) t) ∧
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
          HasDerivAt (fun τ => sf (wv v_loc τ) n)
            (-((freq β n ^ 2 : ℝ) : ℂ) * sf (v_loc t) n -
              sf (fun x => (z₀ t x + v_loc t x) ^ 3) n) t)) ∧
      (∀ n : ℤ, ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v_loc τ x) ^ 3) n)
        (Icc (t₀ - δ) (t₀ + δ))) ∧
      (∀ t ∈ Ioo (max A (t₀ - δ)) (min B (t₀ + δ)), ∀ x, v t x = v_loc t x) := by
    intro t₀ ht0 ht0_abs hlo hhi
    dsimp only
    let zHat : ℝ → ℤ → ℂ := fun τ n => sf (z₀ τ) n
    let a₀ : ℤ → ℂ := sf (v t₀)
    let b₀ : ℤ → ℂ := sf (wv v t₀)
    have hE_le : wEn β v t₀ ≤ Emax := by
      have h1 := hv.energy t₀ ht0
      have h2 : Real.exp (22 * Mz ^ 3 * |t₀|) ≤ Emax :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht0_abs (by positivity))
      linarith
    obtain ⟨Bv0, _, hBv0, _⟩ := hv.higher t₀ ht0 0
    have hsob0 := en_sb hβ0 (by linarith) (hv.cp t₀ ht0).1 (hv.cp t₀ ht0).2.2.1
      (hBv0.mono_σ (by linarith : β ≤ (0 : ℕ) + β) |>.sf_sq hβ0)
    have ha_cap : SB β Ma_cap a₀ :=
      hsob0.1.mono_M (Real.sqrt_le_sqrt (by linarith))
    have hb_cap : SB 0 Mb_cap b₀ :=
      hsob0.2.mono_M (Real.sqrt_le_sqrt (by linarith))
    have hsub_cc : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc (-(R + 2)) (R + 2) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub_oo : Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo (-(R + 2)) (R + 2) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hloc := sP_pde (t₀ := t₀) (δ := δ) (Ma := Ma_cap) (Mb := Mb_cap) (Mz := Az)
      hβ hβ1 hδ0 hδ1 hδ_small ha_cap hb_cap
      (sf_conj (hv.cp t₀ ht0).1) (sf_conj (hv.cp t₀ ht0).2.2.1)
      (hv.higher t₀ ht0)
      (fun t _ => hz_c0 t) (hz_cont.mono hlo.le hhi.le) (fun t ht => hz_bd t (hsub_cc ht))
      (fun k => by obtain ⟨Mzk, _, h⟩ := hz_k_all k; exact ⟨Mzk, fun t ht => h t (hsub_cc ht)⟩)
      (fun j m => by
        obtain ⟨h1, h2, h3, h4, ⟨B0, hB0, hB⟩⟩ := hz_ts j m
        exact ⟨fun x => (h1 x).mono hsub_oo, fun t ht => h2 t (hsub_oo ht), fun t ht => h3 t (hsub_oo ht),
          h4.mono (prod_mono hsub_oo Subset.rfl), ⟨B0, hB0, fun t ht x => hB t (hsub_oo ht) x⟩⟩)
    dsimp only at hloc
    let v_loc := sPhys β t₀ a₀ b₀ zHat
    have hprops := sH_prop (t₀ := t₀) (δ := δ) (Ma := Ma_cap) (Mb := Mb_cap) (Mz := Az)
      hβ (by linarith) hδ0 hδ1 hδ_small ha_cap hb_cap
      (sf_conj (hv.cp t₀ ht0).1) (sf_conj (hv.cp t₀ ht0).2.2.1)
      (hz_cont.mono hlo.le hhi.le) (fun t ht => hz_bd t (hsub_cc ht))
      (fun t _ n => sf_conj (hz_c0 t).1 n)
    have ht0_oo : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
    have hinit_eq : ∀ n : ℤ, sf (v_loc t₀) n = a₀ n ∧ sf (wv v_loc t₀) n = b₀ n := by
      intro n
      constructor
      · rw [hloc.2.2.1 t₀ (Ioo_subset_Icc_self ht0_oo) n, hprops.2.2.2.2 t₀ (Ioo_subset_Icc_self ht0_oo) n]
        simp [lHat, dHat, sM]
      · rw [hloc.2.2.2.1 t₀ ht0_oo n]; simp [lHat', dHat']
    have hvloc_t0_eq : ∀ x, v_loc t₀ x = v t₀ x := by
      intro x
      obtain ⟨B2, _, hB2, _⟩ := hv.higher t₀ ht0 2
      have hsum_v : Summable (fun n : ℤ => ‖a₀ n‖) := hB2.sn_ge2 (by push_cast; linarith)
      have hsum_loc : Summable (fun n : ℤ => ‖sf (v_loc t₀) n‖) :=
        hsum_v.congr fun n => by rw [(hinit_eq n).1]
      apply Complex.ofReal_injective
      rw [(hs_sf (hloc.2.1 t₀ (Ioo_subset_Icc_self ht0_oo)).1
          (hloc.2.1 t₀ (Ioo_subset_Icc_self ht0_oo)).2 hsum_loc.of_norm x).tsum_eq.symm,
        (hs_sf (hv.cp t₀ ht0).1 (hv.cp t₀ ht0).2.1 hsum_v.of_norm x).tsum_eq.symm]
      exact tsum_congr fun n => by rw [(hinit_eq n).1]
    have hE_eq : wEn β v_loc t₀ = wEn β v t₀ := by
      unfold wEn
      dsimp only [a₀, b₀] at hinit_eq
      simp_rw [(hinit_eq _).1, (hinit_eq _).2, hvloc_t0_eq]
    have hEn_loc := wEn_bd (a := t₀ - δ) (b := t₀ + δ) (t₀ := t₀) (Mz := Mz) hβ0 hβ1 ht0_oo hMz1
      (fun t ht x => hz_sup t (hsub_cc (Ioo_subset_Icc_self ht)) x) (fun t _ => hz_c0 t)
      hloc.2.2.2.2.2.1 hloc.2.2.2.2.2.2.1
      ⟨fun t ht => ⟨(hloc.2.1 t (Ioo_subset_Icc_self ht)).1, (hloc.2.1 t (Ioo_subset_Icc_self ht)).2,
        (hloc.2.2.2.2.2.2.2.1 t ht).1, (hloc.2.2.2.2.2.2.2.1 t ht).2.1⟩,
        hloc.2.2.2.2.2.2.2.2.1, hloc.2.2.2.2.2.2.2.2.2.1⟩
    rw [hE_eq] at hEn_loc
    have hvloc_cont : SC β (t₀ - δ) (t₀ + δ) (fun τ n => sf (v_loc τ) n) :=
      hprops.2.1.congr fun τ hτ n => (hloc.2.2.1 τ hτ n).symm
    have hhatH_loc : ∀ n : ℤ, ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v_loc τ x) ^ 3) n)
        (Icc (t₀ - δ) (t₀ + δ)) := by
      have htot_b : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), SB β (Az + (2 * (Ma_cap + 2 * Mb_cap) + 1))
          (fun j => zHat τ j + sf (v_loc τ) j) := fun τ hτ =>
        (hz_bd τ (hsub_cc hτ)).add (by
          have heq : sf (v_loc τ) = sHat β t₀ a₀ b₀ zHat τ := funext (hloc.2.2.1 τ hτ)
          rw [heq]; exact hprops.2.2.1 τ hτ)
      obtain ⟨Bz2, _, hBz2⟩ := hz_k_all 2
      obtain ⟨Ma2, Mb2, ha2, hb2⟩ := hv.higher t₀ ht0 2
      obtain ⟨Bv2, _, hBv2⟩ := sH_hi 2 (t₀ := t₀) (δ := δ) (Ma := Ma_cap) (Mb := Mb_cap) (Mz := Az)
        hβ (by linarith) hδ0 hδ1 hδ_small ha_cap hb_cap
        (sf_conj (hv.cp t₀ ht0).1) (sf_conj (hv.cp t₀ ht0).2.2.1)
        (hz_cont.mono hlo.le hhi.le) (fun s hs => hz_bd s (hsub_cc hs))
        (fun s _ j => sf_conj (hz_c0 s).1 j)
        ha2 hb2 (fun s hs => hBz2 s (hsub_cc hs))
      intro n
      have hconv_c := ((hz_cont.mono hlo.le hhi.le).add hvloc_cont).c3_cont hβ htot_b n
      refine hconv_c.congr fun τ hτ => ?_
      have hzs : Summable (fun j : ℤ => ‖sf (z₀ τ) j‖) := (hBz2 τ (hsub_cc hτ)).sn_ge2 (by push_cast; linarith)
      have hvs : Summable (fun j : ℤ => ‖sf (v_loc τ) j‖) := by
        have heq : sf (v_loc τ) = sHat β t₀ a₀ b₀ zHat τ := funext (hloc.2.2.1 τ hτ)
        rw [heq]; exact (hBv2 τ hτ).sn_ge2 (by push_cast; linarith)
      have hsc : Continuous (fun x => z₀ τ x + v_loc τ x) := (hz_c0 τ).1.add (hloc.2.1 τ hτ).1
      have hsp : Function.Periodic (fun x => z₀ τ x + v_loc τ x) 1 := fun x => by
        dsimp only [v_loc]; rw [(hz_c0 τ).2 x, (hloc.2.1 τ hτ).2 x]
      have hsf := fun j => sf_add (hz_c0 τ).1 (hloc.2.1 τ hτ).1 j
      have hss : Summable (fun j : ℤ => ‖sf (fun x => z₀ τ x + v_loc τ x) j‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by rw [hsf j]; exact norm_add_le _ _) (hzs.add hvs)
      have hpow : (fun x => (z₀ τ x + v_loc τ x) ^ 3) = fun x => (z₀ τ x + v_loc τ x) * (z₀ τ x + v_loc τ x) * (z₀ τ x + v_loc τ x) := by ext x; ring
      rw [hpow, sf_mul3 hsc hsc hsc hsp hsp hsp hss hss hss n]
      have hsf_eq : sf (fun x => z₀ τ x + v_loc τ x) = fun j => zHat τ j + sf (v_loc τ) j := funext hsf
      rw [hsf_eq]
    have hoverlap : ∀ t ∈ Ioo (max A (t₀ - δ)) (min B (t₀ + δ)), ∀ x, v t x = v_loc t x := by
      have hsub1 : Ioo (max A (t₀ - δ)) (min B (t₀ + δ)) ⊆ Ioo A B :=
        fun τ hτ => ⟨lt_of_le_of_lt (le_max_left _ _) hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
      have hsub2 : Ioo (max A (t₀ - δ)) (min B (t₀ + δ)) ⊆ Ioo (t₀ - δ) (t₀ + δ) :=
        fun τ hτ => ⟨lt_of_le_of_lt (le_max_right _ _) hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
      obtain ⟨Bz2, _, hBz2⟩ := hz_k_all 2
      refine sol_ov hβ hβ1 ⟨max_lt ht0.1 ht0_oo.1, lt_min ht0.2 ht0_oo.2⟩
        (fun τ _ => hz_c0 τ)
        (fun a' b' ha' hb' => (hz_cont.mono hlo.le hhi.le).mono ((le_max_right _ _).trans ha'.le) (hb'.le.trans (min_le_right _ _)))
        (fun a' b' ha' hb' => ⟨Az, fun τ hτ => hz_bd τ (hsub_cc ⟨((le_max_right _ _).trans ha'.le).trans hτ.1, hτ.2.trans (hb'.le.trans (min_le_right _ _))⟩)⟩)
        (fun τ hτ => (hBz2 τ (hsub_cc (Ioo_subset_Icc_self (hsub2 hτ)))).sn_ge2 (by push_cast; linarith))
        (fun τ hτ => ⟨(hv.cp τ (hsub1 hτ)).1, (hv.cp τ (hsub1 hτ)).2.1⟩)
        (fun τ hτ => hloc.2.1 τ (Ioo_subset_Icc_self (hsub2 hτ)))
        (fun τ hτ => by obtain ⟨B2, _, hB2, _⟩ := hv.higher τ (hsub1 hτ) 2; exact hB2.sn_ge2 (by push_cast; linarith))
        (fun τ hτ => by obtain ⟨B2, _, hB2⟩ := hloc.2.2.2.2.2.2.2.2.2.2 2; exact (hB2 τ (hsub2 hτ)).1.sn_ge2 (by push_cast; linarith))
        (fun a' b' ha' hb' => hv.cont a' b' (lt_of_le_of_lt (le_max_left _ _) ha') (lt_of_lt_of_le hb' (min_le_left _ _)))
        (fun a' b' ha' hb' => hvloc_cont.mono ((le_max_right _ _).trans ha'.le) (hb'.le.trans (min_le_right _ _)))
        (fun a' b' ha' hb' => by
          refine ⟨Real.sqrt (1 + 12 * Real.exp (22 * Mz ^ 3 * max |a'| |b'|)), fun τ hτ => ?_⟩
          have hτ1 : τ ∈ Ioo A B := ⟨lt_of_le_of_lt (le_max_left _ _) (ha'.trans_le hτ.1), lt_of_lt_of_le (hτ.2.trans_lt hb') (min_le_left _ _)⟩
          obtain ⟨Bv0', _, hBv0', _⟩ := hv.higher τ hτ1 0
          have hs := (en_sb hβ0 (by linarith) (hv.cp τ hτ1).1 (hv.cp τ hτ1).2.2.1
            ((hBv0'.mono_σ (by linarith : β ≤ (0 : ℕ) + β)).sf_sq hβ0)).1
          have hτabs : |τ| ≤ max |a'| |b'| := abs_le.mpr
            ⟨by linarith [(neg_abs_le a'), le_max_left |a'| |b'|, hτ.1], by linarith [(le_abs_self b'), le_max_right |a'| |b'|, hτ.2]⟩
          have hE := hv.energy τ hτ1
          have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτabs (by positivity : 0 ≤ 22 * Mz ^ 3))
          exact hs.mono_M (Real.sqrt_le_sqrt (by linarith)))
        (fun a' b' ha' hb' => ⟨2 * (Ma_cap + 2 * Mb_cap) + 1, fun τ hτ => by
          have hτ2 : τ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨((le_max_right _ _).trans ha'.le).trans hτ.1, hτ.2.trans (hb'.le.trans (min_le_right _ _))⟩
          have heq : sf (v_loc τ) = sHat β t₀ a₀ b₀ zHat τ := funext (hloc.2.2.1 τ hτ2)
          rw [heq]; exact hprops.2.2.1 τ hτ2⟩)
        (fun a' b' ha' hb' => hv.hatH_cont a' b' (lt_of_le_of_lt (le_max_left _ _) ha') (lt_of_lt_of_le hb' (min_le_left _ _)))
        (fun a' b' ha' hb' n => (hhatH_loc n).mono fun τ hτ =>
          ⟨((le_max_right _ _).trans ha'.le).trans hτ.1, hτ.2.trans (hb'.le.trans (min_le_right _ _))⟩)
        (fun n => ⟨fun τ hτ => (hv.ode n).1 τ (hsub1 hτ), fun τ hτ => (hv.ode n).2 τ (hsub1 hτ)⟩)
        (fun n => ⟨fun τ hτ => (hloc.2.2.2.2.2.1 n).1 τ (hsub2 hτ), fun τ hτ => (hloc.2.2.2.2.2.1 n).2 τ (hsub2 hτ)⟩)
        (fun n => ⟨(hinit_eq n).1.symm, (hinit_eq n).2.symm⟩)
    exact ⟨hloc.1,
      fun t ht => ⟨(hloc.2.1 t (Ioo_subset_Icc_self ht)).1, (hloc.2.1 t (Ioo_subset_Icc_self ht)).2,
        (hloc.2.2.2.2.2.2.2.1 t ht).1, (hloc.2.2.2.2.2.2.2.1 t ht).2.1, (hloc.2.2.2.2.2.2.2.1 t ht).2.2⟩,
      hloc.2.2.2.2.1, hEn_loc,
      fun t ht k => by obtain ⟨Bv, Bv', h⟩ := hloc.2.2.2.2.2.2.2.2.2.2 k; exact ⟨Bv, Bv', h t ht⟩,
      hvloc_cont, hloc.2.2.2.2.2.1, hhatH_loc, hoverlap⟩
  constructor
  · -- Forward step: `B ≤ R + 1` → `Ioo A (B + δ / 2)`
    intro hB_le
    set t₀ : ℝ := B - δ / 4
    have ht0 : t₀ ∈ Ioo A B := by dsimp [t₀]; exact ⟨by linarith, by linarith⟩
    have ht0_pos : 0 < t₀ := by dsimp [t₀]; linarith
    have ht0_abs : |t₀| ≤ R + 1 := by rw [abs_of_pos ht0_pos]; dsimp [t₀]; linarith
    have hlo : -(R + 2) < t₀ - δ := by dsimp [t₀]; linarith
    have hhi : t₀ + δ < R + 2 := by dsimp [t₀]; linarith
    have hL := hmk_loc t₀ ht0 ht0_abs hlo hhi
    dsimp only at hL
    let v_loc := sPhys β t₀ (sf (v t₀)) (sf (wv v t₀)) (fun τ n => sf (z₀ τ) n)
    let v_new : ℝ → ℝ → ℝ := fun t x => if t < B then v t x else v_loc t x
    have hleft_eq : ∀ t ∈ Ioo A B, ∀ x, v_new t x = v t x := fun t ht x => if_pos ht.2
    have hright_eq : ∀ t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ), ∀ x, v_new t x = v_loc t x := by
      intro t ht x
      dsimp only [v_new]
      split_ifs with hlt
      · exact hL.2.2.2.2.2.2.2.2 t ⟨ht.1, lt_min hlt ht.2⟩ x
      · rfl
    have hev_left : ∀ t ∈ Ioo A B, ∀ x, (fun τ => v_new τ x) =ᶠ[𝓝 t] (fun τ => v τ x) := fun t ht x =>
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ => hleft_eq τ hτ x
    have hev_right : ∀ t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ), ∀ x, (fun τ => v_new τ x) =ᶠ[𝓝 t] (fun τ => v_loc τ x) :=
      fun t ht x => eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ => hright_eq τ hτ x
    have hvel_left : ∀ t ∈ Ioo A B, wv v_new t = wv v t := fun t ht =>
      funext fun x => (hev_left t ht x).deriv_eq
    have hvel_right : ∀ t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ), wv v_new t = wv v_loc t := fun t ht =>
      funext fun x => (hev_right t ht x).deriv_eq
    have hmax_lt_B : max A (t₀ - δ) < B := max_lt (by linarith) (by dsimp [t₀]; linarith)
    have hB_half_lt : B + δ / 2 < t₀ + δ := by dsimp [t₀]; linarith
    refine ⟨v_new, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht x
      by_cases hlt : t < B
      · refine (hv.smooth t ⟨ht.1, hlt⟩ x).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t, x) ∈ Ioo A B ×ˢ univ from ⟨⟨ht.1, hlt⟩, trivial⟩)] with q hq
        exact hleft_eq q.1 hq.1 q.2
      · have htr : t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ) := ⟨lt_of_lt_of_le hmax_lt_B (not_lt.mp hlt), ht.2.trans hB_half_lt⟩
        refine (hL.1 t ⟨lt_of_le_of_lt (le_max_right _ _) htr.1, htr.2⟩ x).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t, x) ∈ Ioo (max A (t₀ - δ)) (t₀ + δ) ×ˢ univ from ⟨htr, trivial⟩)] with q hq
        exact hright_eq q.1 hq.1 q.2
    · intro t ht
      by_cases hlt : t < B
      · have ht1 : t ∈ Ioo A B := ⟨ht.1, hlt⟩
        have h1 : v_new t = v t := funext (hleft_eq t ht1)
        have h2 : wv v_new t = wv v t := hvel_left t ht1
        have h3 : (fun x => iteratedDeriv 2 (fun τ => v_new τ x) t) = fun x => iteratedDeriv 2 (fun τ => v τ x) t :=
          funext fun x => (hev_left t ht1 x).iteratedDeriv_eq 2
        rw [h1, h2, h3]; exact hv.cp t ht1
      · have htr : t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ) := ⟨lt_of_lt_of_le hmax_lt_B (not_lt.mp hlt), ht.2.trans hB_half_lt⟩
        have h1 : v_new t = v_loc t := funext (hright_eq t htr)
        have h2 : wv v_new t = wv v_loc t := hvel_right t htr
        have h3 : (fun x => iteratedDeriv 2 (fun τ => v_new τ x) t) = fun x => iteratedDeriv 2 (fun τ => v_loc τ x) t :=
          funext fun x => (hev_right t htr x).iteratedDeriv_eq 2
        rw [h1, h2, h3]; exact hL.2.1 t ⟨lt_of_le_of_lt (le_max_right _ _) htr.1, htr.2⟩
    · intro n
      have h0m : (0 : ℝ) ∈ Ioo A B := ⟨by linarith, by linarith⟩
      rw [show v_new 0 = v 0 from funext (hleft_eq 0 h0m), hvel_left 0 h0m]
      exact hv.init0 n
    · intro t ht n
      by_cases hlt : t < B
      · have ht1 : t ∈ Ioo A B := ⟨ht.1, hlt⟩
        have h1 : v_new t = v t := funext (hleft_eq t ht1)
        have h3 : (fun x => iteratedDeriv 2 (fun τ => v_new τ x) t) = fun x => iteratedDeriv 2 (fun τ => v τ x) t :=
          funext fun x => (hev_left t ht1 x).iteratedDeriv_eq 2
        rw [h1, h3]; exact hv.pde t ht1 n
      · have htr : t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ) := ⟨lt_of_lt_of_le hmax_lt_B (not_lt.mp hlt), ht.2.trans hB_half_lt⟩
        have h1 : v_new t = v_loc t := funext (hright_eq t htr)
        have h3 : (fun x => iteratedDeriv 2 (fun τ => v_new τ x) t) = fun x => iteratedDeriv 2 (fun τ => v_loc τ x) t :=
          funext fun x => (hev_right t htr x).iteratedDeriv_eq 2
        rw [h1, h3]; exact hL.2.2.1 t ⟨lt_of_le_of_lt (le_max_right _ _) htr.1, htr.2⟩ n
    · intro t ht
      by_cases hlt : t < B
      · have ht1 : t ∈ Ioo A B := ⟨ht.1, hlt⟩
        have hEeq : wEn β v_new t = wEn β v t := by
          unfold wEn; rw [show v_new t = v t from funext (hleft_eq t ht1), hvel_left t ht1]
        rw [hEeq]; exact hv.energy t ht1
      · have htr : t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ) := ⟨lt_of_lt_of_le hmax_lt_B (not_lt.mp hlt), ht.2.trans hB_half_lt⟩
        have hEeq : wEn β v_new t = wEn β v_loc t := by
          unfold wEn; rw [show v_new t = v_loc t from funext (hright_eq t htr), hvel_right t htr]
        rw [hEeq]
        have h1 := hL.2.2.2.1 t ⟨lt_of_le_of_lt (le_max_right _ _) htr.1, htr.2⟩
        have h2 := hv.energy t₀ ht0
        have habs_add : |t₀| + |t - t₀| = |t| := by
          have hge : B ≤ t := not_lt.mp hlt
          rw [abs_of_pos ht0_pos, abs_of_nonneg (by dsimp [t₀]; linarith), abs_of_pos (by linarith)]
          ring
        calc 1 + wEn β v_loc t
            ≤ (1 + wEn β v t₀) * Real.exp (22 * Mz ^ 3 * |t - t₀|) := h1
          _ ≤ Real.exp (22 * Mz ^ 3 * |t₀|) * Real.exp (22 * Mz ^ 3 * |t - t₀|) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.exp (22 * Mz ^ 3 * |t|) := by rw [← Real.exp_add, ← mul_add, habs_add]
    · intro t ht k
      by_cases hlt : t < B
      · have ht1 : t ∈ Ioo A B := ⟨ht.1, hlt⟩
        rw [show v_new t = v t from funext (hleft_eq t ht1), hvel_left t ht1]; exact hv.higher t ht1 k
      · have htr : t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ) := ⟨lt_of_lt_of_le hmax_lt_B (not_lt.mp hlt), ht.2.trans hB_half_lt⟩
        rw [show v_new t = v_loc t from funext (hright_eq t htr), hvel_right t htr]
        exact hL.2.2.2.2.1 t ⟨lt_of_le_of_lt (le_max_right _ _) htr.1, htr.2⟩ k
    · intro a' b' ha' hb'
      by_cases hbB : b' < B
      · exact (hv.cont a' b' ha' hbB).congr fun τ hτ n => by
          rw [show v_new τ = v τ from funext (hleft_eq τ ⟨lt_of_lt_of_le ha' hτ.1, lt_of_le_of_lt hτ.2 hbB⟩)]
      · by_cases haM : max A (t₀ - δ) < a'
        · exact (hL.2.2.2.2.2.1.mono ((le_max_right _ _).trans haM.le) (hb'.le.trans hB_half_lt.le)).congr fun τ hτ n => by
            rw [show v_new τ = v_loc τ from funext (hright_eq τ ⟨lt_of_lt_of_le haM hτ.1, lt_of_le_of_lt hτ.2 (hb'.trans hB_half_lt)⟩)]
        · set m : ℝ := (max A (t₀ - δ) + B) / 2
          have hm1 : a' ≤ m := by dsimp [m]; linarith [not_lt.mp haM]
          have hm2 : m ≤ b' := by dsimp [m]; linarith [not_lt.mp hbB]
          have hmB : m < B := by dsimp [m]; linarith
          have hMm : max A (t₀ - δ) < m := by dsimp [m]; linarith
          have hc1 : SC β a' m (fun τ n => sf (v_new τ) n) :=
            (hv.cont a' m ha' hmB).congr fun τ hτ n => by
              rw [show v_new τ = v τ from funext (hleft_eq τ ⟨lt_of_lt_of_le ha' hτ.1, lt_of_le_of_lt hτ.2 hmB⟩)]
          have hc2 : SC β m b' (fun τ n => sf (v_new τ) n) :=
            (hL.2.2.2.2.2.1.mono ((le_max_right _ _).trans hMm.le) (hb'.le.trans hB_half_lt.le)).congr fun τ hτ n => by
              rw [show v_new τ = v_loc τ from funext (hright_eq τ ⟨lt_of_lt_of_le hMm hτ.1, lt_of_le_of_lt hτ.2 (hb'.trans hB_half_lt)⟩)]
          exact hc1.glue hm1 hm2 hc2
    · intro n
      constructor
      · intro t ht
        by_cases hlt : t < B
        · have ht1 : t ∈ Ioo A B := ⟨ht.1, hlt⟩
          rw [hvel_left t ht1]
          exact ((hv.ode n).1 t ht1).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_Ioo.mem_nhds ht1) fun τ hτ => by dsimp only; rw [show v_new τ = v τ from funext (hleft_eq τ hτ)])
        · have htr : t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ) := ⟨lt_of_lt_of_le hmax_lt_B (not_lt.mp hlt), ht.2.trans hB_half_lt⟩
          rw [hvel_right t htr]
          exact ((hL.2.2.2.2.2.2.1 n).1 t ⟨lt_of_le_of_lt (le_max_right _ _) htr.1, htr.2⟩).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_Ioo.mem_nhds htr) fun τ hτ => by dsimp only; rw [show v_new τ = v_loc τ from funext (hright_eq τ hτ)])
      · intro t ht
        by_cases hlt : t < B
        · have ht1 : t ∈ Ioo A B := ⟨ht.1, hlt⟩
          rw [show v_new t = v t from funext (hleft_eq t ht1)]
          exact ((hv.ode n).2 t ht1).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_Ioo.mem_nhds ht1) fun τ hτ => by dsimp only; rw [hvel_left τ hτ])
        · have htr : t ∈ Ioo (max A (t₀ - δ)) (t₀ + δ) := ⟨lt_of_lt_of_le hmax_lt_B (not_lt.mp hlt), ht.2.trans hB_half_lt⟩
          rw [show v_new t = v_loc t from funext (hright_eq t htr)]
          exact ((hL.2.2.2.2.2.2.1 n).2 t ⟨lt_of_le_of_lt (le_max_right _ _) htr.1, htr.2⟩).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_Ioo.mem_nhds htr) fun τ hτ => by dsimp only; rw [hvel_right τ hτ])
    · intro a' b' ha' hb' n
      by_cases hbB : b' < B
      · exact (hv.hatH_cont a' b' ha' hbB n).congr fun τ hτ => by
          rw [show v_new τ = v τ from funext (hleft_eq τ ⟨lt_of_lt_of_le ha' hτ.1, lt_of_le_of_lt hτ.2 hbB⟩)]
      · by_cases haM : max A (t₀ - δ) < a'
        · exact ((hL.2.2.2.2.2.2.2.1 n).mono fun τ hτ =>
            ⟨((le_max_right _ _).trans haM.le).trans hτ.1, hτ.2.trans (hb'.le.trans hB_half_lt.le)⟩).congr fun τ hτ => by
            rw [show v_new τ = v_loc τ from funext (hright_eq τ ⟨lt_of_lt_of_le haM hτ.1, lt_of_le_of_lt hτ.2 (hb'.trans hB_half_lt)⟩)]
        · set m : ℝ := (max A (t₀ - δ) + B) / 2
          have hm1 : a' ≤ m := by dsimp [m]; linarith [not_lt.mp haM]
          have hm2 : m ≤ b' := by dsimp [m]; linarith [not_lt.mp hbB]
          have hmB : m < B := by dsimp [m]; linarith
          have hMm : max A (t₀ - δ) < m := by dsimp [m]; linarith
          have hc1 : ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v_new τ x) ^ 3) n) (Icc a' m) :=
            (hv.hatH_cont a' m ha' hmB n).congr fun τ hτ => by
              rw [show v_new τ = v τ from funext (hleft_eq τ ⟨lt_of_lt_of_le ha' hτ.1, lt_of_le_of_lt hτ.2 hmB⟩)]
          have hc2 : ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v_new τ x) ^ 3) n) (Icc m b') :=
            ((hL.2.2.2.2.2.2.2.1 n).mono fun τ hτ =>
              ⟨((le_max_right _ _).trans hMm.le).trans hτ.1, hτ.2.trans (hb'.le.trans hB_half_lt.le)⟩).congr fun τ hτ => by
              rw [show v_new τ = v_loc τ from funext (hright_eq τ ⟨lt_of_lt_of_le hMm hτ.1, lt_of_le_of_lt hτ.2 (hb'.trans hB_half_lt)⟩)]
          exact co_glue hm1 hm2 hc1 hc2
  · -- Backward step: `-(R + 1) ≤ A` → `Ioo (A - δ / 2) B`
    intro hA_ge
    set t₀ : ℝ := A + δ / 4
    have ht0 : t₀ ∈ Ioo A B := by dsimp [t₀]; exact ⟨by linarith, by linarith⟩
    have ht0_neg : t₀ < 0 := by dsimp [t₀]; linarith
    have ht0_abs : |t₀| ≤ R + 1 := by rw [abs_of_neg ht0_neg]; dsimp [t₀]; linarith
    have hlo : -(R + 2) < t₀ - δ := by dsimp [t₀]; linarith
    have hhi : t₀ + δ < R + 2 := by dsimp [t₀]; linarith
    have hL := hmk_loc t₀ ht0 ht0_abs hlo hhi
    dsimp only at hL
    let v_loc := sPhys β t₀ (sf (v t₀)) (sf (wv v t₀)) (fun τ n => sf (z₀ τ) n)
    let v_new : ℝ → ℝ → ℝ := fun t x => if A < t then v t x else v_loc t x
    have hright_eq : ∀ t ∈ Ioo A B, ∀ x, v_new t x = v t x := fun t ht x => if_pos ht.1
    have hleft_eq : ∀ t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)), ∀ x, v_new t x = v_loc t x := by
      intro t ht x
      dsimp only [v_new]
      split_ifs with hgt
      · exact hL.2.2.2.2.2.2.2.2 t ⟨max_lt hgt ht.1, ht.2⟩ x
      · rfl
    have hev_right : ∀ t ∈ Ioo A B, ∀ x, (fun τ => v_new τ x) =ᶠ[𝓝 t] (fun τ => v τ x) := fun t ht x =>
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ => hright_eq τ hτ x
    have hev_left : ∀ t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)), ∀ x, (fun τ => v_new τ x) =ᶠ[𝓝 t] (fun τ => v_loc τ x) :=
      fun t ht x => eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ => hleft_eq τ hτ x
    have hvel_right : ∀ t ∈ Ioo A B, wv v_new t = wv v t := fun t ht =>
      funext fun x => (hev_right t ht x).deriv_eq
    have hvel_left : ∀ t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)), wv v_new t = wv v_loc t := fun t ht =>
      funext fun x => (hev_left t ht x).deriv_eq
    have hA_lt_min : A < min B (t₀ + δ) := lt_min (by linarith) (by dsimp [t₀]; linarith)
    have hlo_lt_Ahalf : t₀ - δ < A - δ / 2 := by dsimp [t₀]; linarith
    refine ⟨v_new, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht x
      by_cases hgt : A < t
      · refine (hv.smooth t ⟨hgt, ht.2⟩ x).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t, x) ∈ Ioo A B ×ˢ univ from ⟨⟨hgt, ht.2⟩, trivial⟩)] with q hq
        exact hright_eq q.1 hq.1 q.2
      · have htl : t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)) := ⟨hlo_lt_Ahalf.trans ht.1, lt_of_le_of_lt (not_lt.mp hgt) hA_lt_min⟩
        refine (hL.1 t ⟨htl.1, lt_of_lt_of_le htl.2 (min_le_right _ _)⟩ x).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t, x) ∈ Ioo (t₀ - δ) (min B (t₀ + δ)) ×ˢ univ from ⟨htl, trivial⟩)] with q hq
        exact hleft_eq q.1 hq.1 q.2
    · intro t ht
      by_cases hgt : A < t
      · have ht1 : t ∈ Ioo A B := ⟨hgt, ht.2⟩
        have h1 : v_new t = v t := funext (hright_eq t ht1)
        have h2 : wv v_new t = wv v t := hvel_right t ht1
        have h3 : (fun x => iteratedDeriv 2 (fun τ => v_new τ x) t) = fun x => iteratedDeriv 2 (fun τ => v τ x) t :=
          funext fun x => (hev_right t ht1 x).iteratedDeriv_eq 2
        rw [h1, h2, h3]; exact hv.cp t ht1
      · have htl : t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)) := ⟨hlo_lt_Ahalf.trans ht.1, lt_of_le_of_lt (not_lt.mp hgt) hA_lt_min⟩
        have h1 : v_new t = v_loc t := funext (hleft_eq t htl)
        have h2 : wv v_new t = wv v_loc t := hvel_left t htl
        have h3 : (fun x => iteratedDeriv 2 (fun τ => v_new τ x) t) = fun x => iteratedDeriv 2 (fun τ => v_loc τ x) t :=
          funext fun x => (hev_left t htl x).iteratedDeriv_eq 2
        rw [h1, h2, h3]; exact hL.2.1 t ⟨htl.1, lt_of_lt_of_le htl.2 (min_le_right _ _)⟩
    · intro n
      have h0m : (0 : ℝ) ∈ Ioo A B := ⟨by linarith, by linarith⟩
      rw [show v_new 0 = v 0 from funext (hright_eq 0 h0m), hvel_right 0 h0m]
      exact hv.init0 n
    · intro t ht n
      by_cases hgt : A < t
      · have ht1 : t ∈ Ioo A B := ⟨hgt, ht.2⟩
        have h1 : v_new t = v t := funext (hright_eq t ht1)
        have h3 : (fun x => iteratedDeriv 2 (fun τ => v_new τ x) t) = fun x => iteratedDeriv 2 (fun τ => v τ x) t :=
          funext fun x => (hev_right t ht1 x).iteratedDeriv_eq 2
        rw [h1, h3]; exact hv.pde t ht1 n
      · have htl : t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)) := ⟨hlo_lt_Ahalf.trans ht.1, lt_of_le_of_lt (not_lt.mp hgt) hA_lt_min⟩
        have h1 : v_new t = v_loc t := funext (hleft_eq t htl)
        have h3 : (fun x => iteratedDeriv 2 (fun τ => v_new τ x) t) = fun x => iteratedDeriv 2 (fun τ => v_loc τ x) t :=
          funext fun x => (hev_left t htl x).iteratedDeriv_eq 2
        rw [h1, h3]; exact hL.2.2.1 t ⟨htl.1, lt_of_lt_of_le htl.2 (min_le_right _ _)⟩ n
    · intro t ht
      by_cases hgt : A < t
      · have ht1 : t ∈ Ioo A B := ⟨hgt, ht.2⟩
        have hEeq : wEn β v_new t = wEn β v t := by
          unfold wEn; rw [show v_new t = v t from funext (hright_eq t ht1), hvel_right t ht1]
        rw [hEeq]; exact hv.energy t ht1
      · have htl : t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)) := ⟨hlo_lt_Ahalf.trans ht.1, lt_of_le_of_lt (not_lt.mp hgt) hA_lt_min⟩
        have hEeq : wEn β v_new t = wEn β v_loc t := by
          unfold wEn; rw [show v_new t = v_loc t from funext (hleft_eq t htl), hvel_left t htl]
        rw [hEeq]
        have h1 := hL.2.2.2.1 t ⟨htl.1, lt_of_lt_of_le htl.2 (min_le_right _ _)⟩
        have h2 := hv.energy t₀ ht0
        have habs_add : |t₀| + |t - t₀| = |t| := by
          have hle : t ≤ A := not_lt.mp hgt
          rw [abs_of_neg ht0_neg, abs_of_nonpos (by dsimp [t₀]; linarith), abs_of_neg (by linarith)]
          ring
        calc 1 + wEn β v_loc t
            ≤ (1 + wEn β v t₀) * Real.exp (22 * Mz ^ 3 * |t - t₀|) := h1
          _ ≤ Real.exp (22 * Mz ^ 3 * |t₀|) * Real.exp (22 * Mz ^ 3 * |t - t₀|) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.exp (22 * Mz ^ 3 * |t|) := by rw [← Real.exp_add, ← mul_add, habs_add]
    · intro t ht k
      by_cases hgt : A < t
      · have ht1 : t ∈ Ioo A B := ⟨hgt, ht.2⟩
        rw [show v_new t = v t from funext (hright_eq t ht1), hvel_right t ht1]; exact hv.higher t ht1 k
      · have htl : t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)) := ⟨hlo_lt_Ahalf.trans ht.1, lt_of_le_of_lt (not_lt.mp hgt) hA_lt_min⟩
        rw [show v_new t = v_loc t from funext (hleft_eq t htl), hvel_left t htl]
        exact hL.2.2.2.2.1 t ⟨htl.1, lt_of_lt_of_le htl.2 (min_le_right _ _)⟩ k
    · intro a' b' ha' hb'
      by_cases haA : A < a'
      · exact (hv.cont a' b' haA hb').congr fun τ hτ n => by
          rw [show v_new τ = v τ from funext (hright_eq τ ⟨lt_of_lt_of_le haA hτ.1, lt_of_le_of_lt hτ.2 hb'⟩)]
      · by_cases hbM : b' < min B (t₀ + δ)
        · exact (hL.2.2.2.2.2.1.mono (hlo_lt_Ahalf.le.trans ha'.le) (hbM.le.trans (min_le_right _ _))).congr fun τ hτ n => by
            rw [show v_new τ = v_loc τ from funext (hleft_eq τ ⟨(hlo_lt_Ahalf.trans ha').trans_le hτ.1, hτ.2.trans_lt hbM⟩)]
        · set m : ℝ := (A + min B (t₀ + δ)) / 2
          have hm1 : a' ≤ m := by dsimp [m]; linarith [not_lt.mp haA]
          have hm2 : m ≤ b' := by dsimp [m]; linarith [not_lt.mp hbM]
          have hAm : A < m := by dsimp [m]; linarith
          have hmM : m < min B (t₀ + δ) := by dsimp [m]; linarith
          have hc1 : SC β a' m (fun τ n => sf (v_new τ) n) :=
            (hL.2.2.2.2.2.1.mono (hlo_lt_Ahalf.le.trans ha'.le) (hmM.le.trans (min_le_right _ _))).congr fun τ hτ n => by
              rw [show v_new τ = v_loc τ from funext (hleft_eq τ ⟨(hlo_lt_Ahalf.trans ha').trans_le hτ.1, hτ.2.trans_lt hmM⟩)]
          have hc2 : SC β m b' (fun τ n => sf (v_new τ) n) :=
            (hv.cont m b' hAm hb').congr fun τ hτ n => by
              rw [show v_new τ = v τ from funext (hright_eq τ ⟨lt_of_lt_of_le hAm hτ.1, lt_of_le_of_lt hτ.2 hb'⟩)]
          exact hc1.glue hm1 hm2 hc2
    · intro n
      constructor
      · intro t ht
        by_cases hgt : A < t
        · have ht1 : t ∈ Ioo A B := ⟨hgt, ht.2⟩
          rw [hvel_right t ht1]
          exact ((hv.ode n).1 t ht1).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_Ioo.mem_nhds ht1) fun τ hτ => by dsimp only; rw [show v_new τ = v τ from funext (hright_eq τ hτ)])
        · have htl : t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)) := ⟨hlo_lt_Ahalf.trans ht.1, lt_of_le_of_lt (not_lt.mp hgt) hA_lt_min⟩
          rw [hvel_left t htl]
          exact ((hL.2.2.2.2.2.2.1 n).1 t ⟨htl.1, lt_of_lt_of_le htl.2 (min_le_right _ _)⟩).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_Ioo.mem_nhds htl) fun τ hτ => by dsimp only; rw [show v_new τ = v_loc τ from funext (hleft_eq τ hτ)])
      · intro t ht
        by_cases hgt : A < t
        · have ht1 : t ∈ Ioo A B := ⟨hgt, ht.2⟩
          rw [show v_new t = v t from funext (hright_eq t ht1)]
          exact ((hv.ode n).2 t ht1).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_Ioo.mem_nhds ht1) fun τ hτ => by dsimp only; rw [hvel_right τ hτ])
        · have htl : t ∈ Ioo (t₀ - δ) (min B (t₀ + δ)) := ⟨hlo_lt_Ahalf.trans ht.1, lt_of_le_of_lt (not_lt.mp hgt) hA_lt_min⟩
          rw [show v_new t = v_loc t from funext (hleft_eq t htl)]
          exact ((hL.2.2.2.2.2.2.1 n).2 t ⟨htl.1, lt_of_lt_of_le htl.2 (min_le_right _ _)⟩).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_Ioo.mem_nhds htl) fun τ hτ => by dsimp only; rw [hvel_left τ hτ])
    · intro a' b' ha' hb' n
      by_cases haA : A < a'
      · exact (hv.hatH_cont a' b' haA hb' n).congr fun τ hτ => by
          rw [show v_new τ = v τ from funext (hright_eq τ ⟨lt_of_lt_of_le haA hτ.1, lt_of_le_of_lt hτ.2 hb'⟩)]
      · by_cases hbM : b' < min B (t₀ + δ)
        · exact ((hL.2.2.2.2.2.2.2.1 n).mono fun τ hτ =>
            ⟨(hlo_lt_Ahalf.le.trans ha'.le).trans hτ.1, hτ.2.trans (hbM.le.trans (min_le_right _ _))⟩).congr fun τ hτ => by
            rw [show v_new τ = v_loc τ from funext (hleft_eq τ ⟨(hlo_lt_Ahalf.trans ha').trans_le hτ.1, hτ.2.trans_lt hbM⟩)]
        · set m : ℝ := (A + min B (t₀ + δ)) / 2
          have hm1 : a' ≤ m := by dsimp [m]; linarith [not_lt.mp haA]
          have hm2 : m ≤ b' := by dsimp [m]; linarith [not_lt.mp hbM]
          have hAm : A < m := by dsimp [m]; linarith
          have hmM : m < min B (t₀ + δ) := by dsimp [m]; linarith
          have hc1 : ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v_new τ x) ^ 3) n) (Icc a' m) :=
            ((hL.2.2.2.2.2.2.2.1 n).mono fun τ hτ =>
              ⟨(hlo_lt_Ahalf.le.trans ha'.le).trans hτ.1, hτ.2.trans (hmM.le.trans (min_le_right _ _))⟩).congr fun τ hτ => by
              rw [show v_new τ = v_loc τ from funext (hleft_eq τ ⟨(hlo_lt_Ahalf.trans ha').trans_le hτ.1, hτ.2.trans_lt hmM⟩)]
          have hc2 : ContinuousOn (fun τ => sf (fun x => (z₀ τ x + v_new τ x) ^ 3) n) (Icc m b') :=
            (hv.hatH_cont m b' hAm hb' n).congr fun τ hτ => by
              rw [show v_new τ = v τ from funext (hright_eq τ ⟨lt_of_lt_of_le hAm hτ.1, lt_of_le_of_lt hτ.2 hb'⟩)]
          exact co_glue hm1 hm2 hc1 hc2
private lemma g_sol {β R Mz : ℝ} (hβ : 1 / 3 ≤ β) (hβ1 : β < 1 / 2)
    (hR : 1 ≤ R) (hMz1 : 1 ≤ Mz) {z₀ : ℝ → ℝ → ℝ}
    (hz_sup : ∀ t ∈ Icc (-(R + 2)) (R + 2), ∀ x, |z₀ t x| ≤ Mz)
    (hz_c0 : ∀ t, Continuous (z₀ t) ∧ Function.Periodic (z₀ t) 1)
    (hz_cont : SC β (-(R + 2)) (R + 2) (fun τ n => sf (z₀ τ) n))
    (hz_k_all : ∀ k : ℕ, ∃ Mzk : ℝ, 0 ≤ Mzk ∧ ∀ t ∈ Icc (-(R + 2)) (R + 2),
      SB ((k : ℝ) + β) Mzk (sf (z₀ t)))
    (hz_ts : ∀ j m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x) (Ioo (-(R + 2)) (R + 2))) ∧
      (∀ t ∈ Ioo (-(R + 2)) (R + 2), ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t)) ∧
      (∀ t ∈ Ioo (-(R + 2)) (R + 2), Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) p.1) p.2)
        (Ioo (-(R + 2)) (R + 2) ×ˢ univ) ∧
      ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ t ∈ Ioo (-(R + 2)) (R + 2), ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) x| ≤ B0) :
    ∃ v : ℝ → ℝ → ℝ, SolIoo β Mz z₀ (-R) R v := by
  obtain ⟨Az, hAz0, hAz⟩ := hz_k_all 0
  have hz_bd : ∀ t ∈ Icc (-(R + 2)) (R + 2), SB β Az (sf (z₀ t)) := fun t ht => by
    simpa using hAz t ht
  set Emax : ℝ := Real.exp (22 * Mz ^ 3 * (R + 1))
  set Ma_cap : ℝ := Real.sqrt (1 + 12 * Emax)
  set Mb_cap : ℝ := Real.sqrt (2 * Emax)
  set Rtot : ℝ := Az + (2 * (Ma_cap + 2 * Mb_cap) + 1)
  have hRtot0 : 0 ≤ Rtot := by dsimp [Rtot, Ma_cap, Mb_cap]; positivity
  set δ : ℝ := min (1 / 2) (1 / (12 * C_tri * Rtot ^ 3 + 1))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by have := C_tri_pos; positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_small : 12 * δ * C_tri * Rtot ^ 3 ≤ 1 := by
    have h1 : δ ≤ 1 / (12 * C_tri * Rtot ^ 3 + 1) := min_le_right _ _
    have hden : 0 < 12 * C_tri * Rtot ^ 3 + 1 := by have := C_tri_pos; positivity
    have h2 : δ * (12 * C_tri * Rtot ^ 3 + 1) ≤ 1 := (le_div_iff₀ hden).mp h1
    nlinarith [hδ0]
  obtain ⟨v₀, hv₀⟩ := sol_base hβ hβ1 hR hMz1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hδ0 hδ1 hδ_small
    hz_sup hz_c0 hz_cont hz_bd hz_k_all hz_ts
  have hfwd : ∀ m : ℕ, ∃ B v, δ ≤ B ∧ min (R + 1) (δ + (m : ℝ) * (δ / 2)) ≤ B ∧ SolIoo β Mz z₀ (-δ) B v := by
    intro m
    induction m with
    | zero => exact ⟨δ, v₀, le_rfl, by simp, hv₀⟩
    | succ m ih =>
      obtain ⟨B, v, hBge, hBmin, hv⟩ := ih
      by_cases hdone : R + 1 ≤ B
      · exact ⟨B, v, hBge, (min_le_left _ _).trans hdone, hv⟩
      · obtain ⟨v', hv'⟩ := (sol_ext hβ hβ1 hR hMz1 hδ0 hδ1 hδ_small hz_sup hz_c0 hz_cont hz_bd hz_k_all hz_ts
          le_rfl hBge hv).1 (le_of_not_ge hdone)
        refine ⟨B + δ / 2, v', by linarith, ?_, hv'⟩
        by_cases h1 : R + 1 ≤ δ + (m : ℝ) * (δ / 2)
        · have : R + 1 ≤ B := by rwa [min_eq_left h1] at hBmin
          exact absurd this hdone
        · have hB_ge_m : δ + (m : ℝ) * (δ / 2) ≤ B := by rwa [min_eq_right (le_of_not_ge h1)] at hBmin
          refine (min_le_right _ _).trans ?_
          push_cast; linarith
  set mf : ℕ := Nat.ceil ((R + 1) / (δ / 2))
  obtain ⟨B_fin, v_pos, hBge, hBmin, hv_pos⟩ := hfwd mf
  have hR1_le_B : R + 1 ≤ B_fin := by
    have h1 : R + 1 ≤ (mf : ℝ) * (δ / 2) := (div_le_iff₀ (by positivity : 0 < δ / 2)).mp (Nat.le_ceil _)
    have h2 : R + 1 ≤ δ + (mf : ℝ) * (δ / 2) := by linarith
    rwa [min_eq_left h2] at hBmin
  have hbwd : ∀ m : ℕ, ∃ A v, A ≤ -δ ∧ A ≤ max (-(R + 1)) (-δ - (m : ℝ) * (δ / 2)) ∧ SolIoo β Mz z₀ A B_fin v := by
    intro m
    induction m with
    | zero => exact ⟨-δ, v_pos, le_rfl, by simp, hv_pos⟩
    | succ m ih =>
      obtain ⟨A, v, hAle, hAmax, hv⟩ := ih
      by_cases hdone : A ≤ -(R + 1)
      · exact ⟨A, v, hAle, hdone.trans (le_max_left _ _), hv⟩
      · obtain ⟨v', hv'⟩ := (sol_ext hβ hβ1 hR hMz1 hδ0 hδ1 hδ_small hz_sup hz_c0 hz_cont hz_bd hz_k_all hz_ts
          hAle hBge hv).2 (le_of_not_ge hdone)
        refine ⟨A - δ / 2, v', by linarith, ?_, hv'⟩
        by_cases h1 : -δ - (m : ℝ) * (δ / 2) ≤ -(R + 1)
        · have : A ≤ -(R + 1) := by rwa [max_eq_left h1] at hAmax
          exact absurd this hdone
        · have hA_le_m : A ≤ -δ - (m : ℝ) * (δ / 2) := by rwa [max_eq_right (le_of_not_ge h1)] at hAmax
          refine le_trans ?_ (le_max_right _ _)
          push_cast; linarith
  obtain ⟨A_fin, v_fin, _, hAmax, hv_fin⟩ := hbwd mf
  have hA_le_R1 : A_fin ≤ -(R + 1) := by
    have h1 : R + 1 ≤ (mf : ℝ) * (δ / 2) := (div_le_iff₀ (by positivity : 0 < δ / 2)).mp (Nat.le_ceil _)
    have h2 : -δ - (mf : ℝ) * (δ / 2) ≤ -(R + 1) := by linarith
    rwa [max_eq_left h2] at hAmax
  exact ⟨v_fin, sol_mono (by linarith) (by linarith) hv_fin⟩
private lemma id2_add {f g : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hf1 : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ f τ) (hg1 : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ g τ)
    (hf2 : DifferentiableAt ℝ (deriv f) t) (hg2 : DifferentiableAt ℝ (deriv g) t) :
    iteratedDeriv 2 (fun τ => f τ + g τ) t = iteratedDeriv 2 f t + iteratedDeriv 2 g t := by
  have hev : deriv (fun τ => f τ + g τ) =ᶠ[𝓝 t] fun τ => deriv f τ + deriv g τ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ => deriv_fun_add (hf1 τ hτ) (hg1 τ hτ)
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    hev.deriv_eq, deriv_fun_add hf2 hg2]
set_option maxHeartbeats 1200000 in
private theorem H3_proof : OMA.R_arxiv_2604_05938_R1.H3 := by
  intro β α s hβ hβ1 hα0 hα1 hs0 hs1 sample z hz hfree hdata
  have hβ0 : 0 < β := by linarith
  have hs_lt_β : s < β := by linarith
  have hMz_all : ∀ k : ℕ, ∃ Mz : ℝ, 1 ≤ Mz ∧ ∀ N : ℕ, ∀ t ∈ Icc (-((k : ℝ) + 4)) ((k : ℝ) + 4), ∀ x, |z N t x| ≤ Mz :=
    fun k => fw_sup hβ0 sample z hz hfree (R := (k : ℝ) + 4) (by positivity)
  choose Mz_seq hMz_ge1 hMz_sup using hMz_all
  have hvR_ex : ∀ (N k : ℕ), ∃ v : ℝ → ℝ → ℝ, SolIoo β (Mz_seq k) (z N) (-((k : ℝ) + 2)) ((k : ℝ) + 2) v := by
    intro N k
    obtain ⟨_, hcd, hper, _, _, _, _, _⟩ := fw_prop hβ0 sample z hz N
    obtain ⟨hsc, hsob, hts⟩ := fw_bds hβ0 sample z hz N (R := (k : ℝ) + 4) (by positivity)
    exact g_sol (R := (k : ℝ) + 2) hβ hβ1 (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hMz_ge1 k)
      (fun t ht x => hMz_sup k N t (by simpa [show ((k : ℝ) + 2) + 2 = (k : ℝ) + 4 by ring] using ht) x)
      (fun t => ⟨hcd.continuous.comp (continuous_const.prodMk continuous_id), hper t⟩)
      (by simpa [show ((k : ℝ) + 2) + 2 = (k : ℝ) + 4 by ring] using hsc)
      (by simpa [show ((k : ℝ) + 2) + 2 = (k : ℝ) + 4 by ring] using hsob)
      (by simpa [show ((k : ℝ) + 2) + 2 = (k : ℝ) + 4 by ring] using hts)
  choose vR hvR using hvR_ex
  have hvR_agree : ∀ (N k₁ k₂ : ℕ), k₁ ≤ k₂ →
      ∀ t ∈ Ioo (-((k₁ : ℝ) + 2)) ((k₁ : ℝ) + 2), ∀ x, vR N k₁ t x = vR N k₂ t x := by
    intro N k₁ k₂ hle
    have hleR : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hle
    have hv2_sub : SolIoo β (Mz_seq k₂) (z N) (-((k₁ : ℝ) + 2)) ((k₁ : ℝ) + 2) (vR N k₂) :=
      sol_mono (by linarith) (by linarith) (hvR N k₂)
    obtain ⟨_, hcd, hper, _, _, _, _, _⟩ := fw_prop hβ0 sample z hz N
    obtain ⟨hsc, hsob, _⟩ := fw_bds hβ0 sample z hz N (R := (k₁ : ℝ) + 2) (by positivity)
    obtain ⟨Az0, _, hAz0⟩ := hsob 0
    obtain ⟨Az2, _, hAz2⟩ := hsob 2
    refine sol_ov (z₀ := z N) (t₀ := 0) hβ hβ1 ⟨by linarith [Nat.cast_nonneg (α := ℝ) k₁], by positivity⟩
      (fun t _ => ⟨show Continuous (z N t) from hcd.continuous.comp (continuous_const.prodMk continuous_id), hper t⟩)
      (fun a' b' ha' hb' => hsc.mono ha'.le hb'.le)
      (fun a' b' ha' hb' => ⟨Az0, fun t ht => by simpa using hAz0 t ⟨ha'.le.trans ht.1, ht.2.trans hb'.le⟩⟩)
      (fun t ht => (hAz2 t (Ioo_subset_Icc_self ht)).sn_ge2 (by push_cast; linarith))
      (fun t ht => ⟨((hvR N k₁).cp t ht).1, ((hvR N k₁).cp t ht).2.1⟩)
      (fun t ht => ⟨(hv2_sub.cp t ht).1, (hv2_sub.cp t ht).2.1⟩)
      (fun t ht => by obtain ⟨B2, _, hB2, _⟩ := (hvR N k₁).higher t ht 2; exact hB2.sn_ge2 (by push_cast; linarith))
      (fun t ht => by obtain ⟨B2, _, hB2, _⟩ := hv2_sub.higher t ht 2; exact hB2.sn_ge2 (by push_cast; linarith))
      (hvR N k₁).cont hv2_sub.cont
      (fun a' b' ha' hb' => by
        refine ⟨Real.sqrt (1 + 12 * Real.exp (22 * Mz_seq k₁ ^ 3 * ((k₁ : ℝ) + 2))), fun t ht => ?_⟩
        have ht_oo : t ∈ Ioo (-((k₁ : ℝ) + 2)) ((k₁ : ℝ) + 2) := ⟨ha'.trans_le ht.1, ht.2.trans_lt hb'⟩
        obtain ⟨Bv0, _, hBv0, _⟩ := (hvR N k₁).higher t ht_oo 0
        have hs := (en_sb hβ0 (by linarith) ((hvR N k₁).cp t ht_oo).1 ((hvR N k₁).cp t ht_oo).2.2.1
          ((hBv0.mono_σ (by linarith : β ≤ (0 : ℕ) + β)).sf_sq hβ0)).1
        have hE := (hvR N k₁).energy t ht_oo
        have habs : |t| ≤ (k₁ : ℝ) + 2 := abs_le.mpr ⟨ht_oo.1.le, ht_oo.2.le⟩
        have hM := hMz_ge1 k₁
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 22 * Mz_seq k₁ ^ 3))
        exact hs.mono_M (Real.sqrt_le_sqrt (by linarith)))
      (fun a' b' ha' hb' => by
        refine ⟨Real.sqrt (1 + 12 * Real.exp (22 * Mz_seq k₂ ^ 3 * ((k₁ : ℝ) + 2))), fun t ht => ?_⟩
        have ht_oo : t ∈ Ioo (-((k₁ : ℝ) + 2)) ((k₁ : ℝ) + 2) := ⟨ha'.trans_le ht.1, ht.2.trans_lt hb'⟩
        obtain ⟨Bv0, _, hBv0, _⟩ := hv2_sub.higher t ht_oo 0
        have hs := (en_sb hβ0 (by linarith) (hv2_sub.cp t ht_oo).1 (hv2_sub.cp t ht_oo).2.2.1
          ((hBv0.mono_σ (by linarith : β ≤ (0 : ℕ) + β)).sf_sq hβ0)).1
        have hE := hv2_sub.energy t ht_oo
        have habs : |t| ≤ (k₁ : ℝ) + 2 := abs_le.mpr ⟨ht_oo.1.le, ht_oo.2.le⟩
        have hM := hMz_ge1 k₂
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 22 * Mz_seq k₂ ^ 3))
        exact hs.mono_M (Real.sqrt_le_sqrt (by linarith)))
      (hvR N k₁).hatH_cont hv2_sub.hatH_cont (hvR N k₁).ode hv2_sub.ode
      (fun n => ⟨by rw [((hvR N k₁).init0 n).1, (hv2_sub.init0 n).1], by rw [((hvR N k₁).init0 n).2, (hv2_sub.init0 n).2]⟩)
  let vGlob : ℕ → ℝ → ℝ → ℝ := fun N t x => vR N (Nat.floor |t|) t x
  let u : ℕ → ℝ → ℝ → ℝ := fun N t x => z N t x + vGlob N t x
  have hvGlob_eq : ∀ (N k : ℕ), ∀ t ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1), ∀ x, vGlob N t x = vR N k t x := by
    intro N k t ht x
    set m : ℕ := Nat.floor |t|
    have hm_le : m ≤ k := by
      have h1 : (m : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg t)
      have h2 : |t| < (k : ℝ) + 1 := abs_lt.mpr ht
      have h3 : (m : ℝ) < (k : ℝ) + 1 := lt_of_le_of_lt h1 h2
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3)
    have ht_m : t ∈ Ioo (-((m : ℝ) + 2)) ((m : ℝ) + 2) := by
      have hlt : |t| < (m : ℝ) + 1 := Nat.lt_floor_add_one |t|
      exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    exact hvR_agree N m k hm_le t ht_m x
  have hvGlob_vel : ∀ (N k : ℕ), ∀ t ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1),
      wv (vGlob N) t = wv (vR N k) t := fun N k t ht =>
    funext fun x =>
      have hev : (fun τ => vGlob N τ x) =ᶠ[𝓝 t] fun τ => vR N k τ x :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ => hvGlob_eq N k τ hτ x
      hev.deriv_eq
  have hsolves : SolvesTruncations sample α β univ u := by
    intro N _
    obtain ⟨_, hz_cd, hz_per, _, _, hz_pde, hz_init0, hz_init1⟩ := fw_prop hβ0 sample z hz N
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t _ x
      set k : ℕ := Nat.floor |t|
      have ht_k : t ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
        have hlt := Nat.lt_floor_add_one |t|; exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hv_cd : ContDiffAt ℝ ∞ (Function.uncurry (vGlob N)) (t, x) := by
        refine ((hvR N k).smooth t ⟨by linarith [ht_k.1], by linarith [ht_k.2]⟩ x).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t, x) ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) ×ˢ univ from ⟨ht_k, trivial⟩)] with q hq
        exact hvGlob_eq N k q.1 hq.1 q.2
      exact hz_cd.contDiffAt.add hv_cd
    · intro t _ x
      set k : ℕ := Nat.floor |t|
      have ht_k : t ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
        have hlt := Nat.lt_floor_add_one |t|; exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      dsimp only [u]
      rw [hz_per t x, hvGlob_eq N k t ht_k (x + 1), hvGlob_eq N k t ht_k x,
        ((hvR N k).cp t ⟨by linarith [ht_k.1], by linarith [ht_k.2]⟩).2.1 x]
    · intro t _ n
      set k : ℕ := Nat.floor |t|
      have ht_k : t ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
        have hlt := Nat.lt_floor_add_one |t|; exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have ht_k2 : t ∈ Ioo (-((k : ℝ) + 2)) ((k : ℝ) + 2) := ⟨by linarith [ht_k.1], by linarith [ht_k.2]⟩
      have hv_eq_t : vGlob N t = vR N k t := funext (hvGlob_eq N k t ht_k)
      have hz_c : Continuous (z N t) := hz_cd.continuous.comp (continuous_const.prodMk continuous_id)
      have hv_c : Continuous (vR N k t) := ((hvR N k).cp t ht_k2).1
      have hsf_u : sf (u N t) n = sf (z N t) n + sf (vR N k t) n := by
        have hu_eq : u N t = fun x => z N t x + vR N k t x := funext fun x => congrArg (z N t x + ·) (hvGlob_eq N k t ht_k x)
        rw [hu_eq, sf_add hz_c hv_c n]
      have hacc_u : (fun x => iteratedDeriv 2 (fun τ => u N τ x) t) =
          fun x => iteratedDeriv 2 (fun τ => z N τ x) t + iteratedDeriv 2 (fun τ => vR N k τ x) t := by
        ext x
        have hev : (fun τ => u N τ x) =ᶠ[𝓝 t] fun τ => z N τ x + vR N k τ x :=
          eventually_of_mem (isOpen_Ioo.mem_nhds ht_k) fun τ hτ => congrArg (z N τ x + ·) (hvGlob_eq N k τ hτ x)
        rw [hev.iteratedDeriv_eq 2]
        have hz_t : ContDiff ℝ ∞ (fun τ => z N τ x) := hz_cd.comp (contDiff_id.prodMk contDiff_const)
        have hv_t : ∀ τ ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1), ContDiffAt ℝ ∞ (fun s => vR N k s x) τ := fun τ hτ =>
          ((hvR N k).smooth τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x).comp τ (contDiffAt_id.prodMk contDiffAt_const)
        refine id2_add ht_k
          (fun τ _ => (hz_t.of_le (nc_inf 1)).differentiable (by simp) τ)
          (fun τ hτ => ((hv_t τ hτ).of_le (nc_inf 1)).differentiableAt (by simp))
          ((((hz_t.contDiffOn.deriv_of_isOpen isOpen_univ (by simp)).contDiffAt (isOpen_univ.mem_nhds trivial)).of_le (nc_inf 1)).differentiableAt (by simp))
          ?_
        have hv_d1 : ContDiffOn ℝ ∞ (fun s => vR N k s x) (Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
          fun τ hτ => (hv_t τ hτ).contDiffWithinAt
        exact (((hv_d1.deriv_of_isOpen isOpen_Ioo (by simp)).contDiffAt (isOpen_Ioo.mem_nhds ht_k)).of_le (nc_inf 1)).differentiableAt (by simp)
      have hz_acc_c : Continuous (fun x => iteratedDeriv 2 (fun τ => z N τ x) t) :=
        (((fw_bds hβ0 sample z hz N (R := (k : ℝ) + 1) (by positivity)).2.2 2 0).2.1 t ht_k).continuous
      have hsf_acc : sf (fun x => iteratedDeriv 2 (fun τ => u N τ x) t) n =
          sf (fun x => iteratedDeriv 2 (fun τ => z N τ x) t) n +
          sf (fun x => iteratedDeriv 2 (fun τ => vR N k τ x) t) n := by
        rw [hacc_u, sf_add hz_acc_c ((hvR N k).cp t ht_k2).2.2.2.2 n]
      have hcu : (fun x => u N t x ^ 3) = fun x => (z N t x + vR N k t x) ^ 3 :=
        funext fun x => congrArg (fun y => (z N t x + y) ^ 3) (hvGlob_eq N k t ht_k x)
      change sf _ n + _ * sf _ n + sf _ n = 0
      rw [hsf_acc, hsf_u, hcu]
      have h1 := hz_pde t n
      have h2 := (hvR N k).pde t ht_k2 n
      linear_combination h1 + h2
    · intro n
      have h0m : (0 : ℝ) ∈ Ioo (-((0 : ℕ) + 1 : ℝ)) ((0 : ℕ) + 1) := by norm_num
      have hz_c : Continuous (z N 0) := hz_cd.continuous.comp (continuous_const.prodMk continuous_id)
      have hv_c : Continuous (vR N 0 0) := ((hvR N 0).cp 0 (by norm_num)).1
      have hu0 : u N 0 = fun x => z N 0 x + vR N 0 0 x := by ext x; dsimp only [u]; rw [hvGlob_eq N 0 0 h0m x]
      change sf (u N 0) n = tD sample 0 α N n
      rw [hu0, sf_add hz_c hv_c n, hz_init0 n, ((hvR N 0).init0 n).1, add_zero]
    · intro n
      have h0m : (0 : ℝ) ∈ Ioo (-((0 : ℕ) + 1 : ℝ)) ((0 : ℕ) + 1) := by norm_num
      have hvel0 : wv (u N) 0 = fun x => wv (z N) 0 x + wv (vR N 0) 0 x := by
        ext x
        have hev : (fun τ => u N τ x) =ᶠ[𝓝 (0 : ℝ)] fun τ => z N τ x + vR N 0 τ x :=
          eventually_of_mem (isOpen_Ioo.mem_nhds h0m) fun τ hτ => by dsimp only [u]; rw [hvGlob_eq N 0 τ hτ x]
        rw [show wv (u N) 0 x = deriv (fun τ => u N τ x) 0 from rfl, hev.deriv_eq]
        have hd1 : DifferentiableAt ℝ (fun τ => z N τ x) 0 :=
          (((hz_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (nc_inf 1)).differentiable (by simp)) 0
        have hd2 : DifferentiableAt ℝ (fun τ => vR N 0 τ x) 0 :=
          ((((hvR N 0).smooth 0 (by norm_num) x).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le (nc_inf 1)).differentiableAt (by simp)
        exact deriv_fun_add hd1 hd2
      have hzv_c : Continuous (wv (z N) 0) :=
        (((fw_bds hβ0 sample z hz N (R := 1) zero_lt_one).2.2 1 0).2.1 0 (by norm_num)).continuous.congr
          fun x => by simp [wv, waveVelocity, iteratedDeriv_one]
      have hvv_c : Continuous (wv (vR N 0) 0) := ((hvR N 0).cp 0 (by norm_num)).2.2.1
      change sf (wv (u N) 0) n = tD sample 1 (α - β) N n
      rw [hvel0, sf_add hzv_c hvv_c n, hz_init1 n, ((hvR N 0).init0 n).2, add_zero]
  refine ⟨u, hsolves, ?_⟩
  intro R hR ε hε
  set k : ℕ := Nat.ceil R
  have hRk : R ≤ (k : ℝ) := Nat.le_ceil R
  have hsub_k1 : Icc (-R) R ⊆ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_k2 : Icc (-R) R ⊆ Ioo (-((k : ℝ) + 2)) ((k : ℝ) + 2) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set Mz : ℝ := Mz_seq k
  have hMz1 : 1 ≤ Mz := hMz_ge1 k
  set Mv : ℝ := Real.sqrt (1 + 12 * Real.exp (22 * Mz ^ 3 * R))
  have hMv0 : 0 ≤ Mv := Real.sqrt_nonneg _
  set R₁ : ℝ := max 1 (2 * R)
  have hR1 : 1 ≤ R₁ := le_max_left _ _
  have h2R_le : R - (-R) ≤ R₁ := by linarith [le_max_right 1 (2 * R)]
  set C_nl2 : ℝ := 384 * Mz ^ 4 + 192 * C_tri ^ 2 * Mv ^ 4
  have hCnl2 : 0 ≤ C_nl2 := by have := C_tri_pos; positivity
  set A_gron : ℝ := 4 * R₁ ^ 3 * R * C_nl2
  set K_gron : ℝ := 4 * R₁ ^ 3 * C_nl2
  set Φ_fac : ℝ := A_gron * Real.exp (K_gron * R)
  have hΦ_nn : 0 ≤ Φ_fac := by positivity
  set C_tot : ℝ := Φ_fac + R ^ 2 * C_nl2 * (1 + Φ_fac) + 1
  have hCtot_pos : 0 < C_tot := by positivity
  set δ_f : ℝ := Real.sqrt (ε / (8 * C_tot))
  have hδf_pos : 0 < δ_f := Real.sqrt_pos.mpr (by positivity)
  let aData : ℤ → ℝ := fun n => wb n ^ (2 * (s - α)) * (‖fN sample 0 n‖ ^ 2 + ‖fN sample 1 n‖ ^ 2)
  have haData_nn : ∀ n, 0 ≤ aData n := fun n => mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (by positivity)
  have htail_ex : ∃ S : Finset ℤ, ∀ G : Finset ℤ, Disjoint G S → G.sum aData ≤ ε / 40 := by
    have hsum : Tendsto (fun S : Finset ℤ => S.sum aData) atTop (𝓝 (∑' n, aData n)) := hdata.hasSum
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hsum.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < ε / 40 by positivity)))
    refine ⟨S, fun G hG => ?_⟩
    have h2 := hS S Subset.rfl
    rw [Real.dist_eq] at h2
    have hsum_u : (S ∪ G).sum aData = S.sum aData + G.sum aData := Finset.sum_union hG.symm
    have hle1 : (S ∪ G).sum aData ≤ ∑' n, aData n := hdata.sum_le_tsum (S ∪ G) fun n _ => haData_nn n
    have hge2 : ∑' n, aData n - ε / 40 < S.sum aData := by linarith [(abs_lt.mp h2).1]
    linarith
  obtain ⟨S_tail, hS_tail⟩ := htail_ex
  set N₁ : ℕ := S_tail.sup (fun n => n.natAbs) + 1
  obtain ⟨N₂, hN₂⟩ := hfree R δ_f hR hδf_pos
  refine ⟨max N₁ N₂, fun M hM K hK t ht F => ?_⟩
  have hM1 : N₁ ≤ M := (le_max_left _ _).trans hM
  have hK1 : N₁ ≤ K := (le_max_left _ _).trans hK
  have hM2 : N₂ ≤ M := (le_max_right _ _).trans hM
  have hK2 : N₂ ≤ K := (le_max_right _ _).trans hK
  have hsplit_norm : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hZ_sum : F.sum (fun n =>
      wb n ^ (2 * s) * ‖sf (z M t) n - sf (z K t) n‖ ^ 2 +
      wb n ^ (2 * (s - β)) *
        ‖sf (wv (z M) t) n - sf (wv (z K) t) n‖ ^ 2) ≤ ε / 4 := by
    have hzpM := fw_prop hβ0 sample z hz M
    have hzpK := fw_prop hβ0 sample z hz K
    have hterm : ∀ n : ℤ,
        wb n ^ (2 * s) * ‖sf (z M t) n - sf (z K t) n‖ ^ 2 +
        wb n ^ (2 * (s - β)) *
          ‖sf (wv (z M) t) n - sf (wv (z K) t) n‖ ^ 2 ≤
        if n ∈ S_tail then 0 else 10 * aData n := by
      intro n
      rw [hzpM.2.2.2.1 t n, hzpK.2.2.2.1 t n, hzpM.2.2.2.2.1 t n, hzpK.2.2.2.2.1 t n]
      by_cases hmem : n ∈ S_tail
      · have hle_n : n.natAbs ≤ S_tail.sup (fun j => j.natAbs) := Finset.le_sup (f := fun j => j.natAbs) hmem
        have htd0 : tD sample 0 α M n = tD sample 0 α K n := by
          simp [tD, truncatedData, show n.natAbs ≤ M by omega, show n.natAbs ≤ K by omega]
        have htd1 : tD sample 1 (α - β) M n = tD sample 1 (α - β) K n := by
          simp [tD, truncatedData, show n.natAbs ≤ M by omega, show n.natAbs ≤ K by omega]
        simp [fMd, fMd', htd0, htd1, hmem]
      · rw [if_neg hmem]
        by_cases hn0 : n = 0
        · subst hn0
          simp only [fMd, fMd', tD, truncatedData, truncatedData, Int.natAbs_zero, Nat.zero_le, ↓reduceIte,
            sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
          exact mul_nonneg (by norm_num) (haData_nn 0)
        · have hwb_pos : 0 < wb n := wb_pos n
          have hfreq_pos : 0 < freq β n := f_pos hn0
          have htd_diff : ∀ (i : Fin 2) (e : ℝ),
              ‖tD sample i e M n - tD sample i e K n‖ ≤
                ‖fN sample i n‖ / wb n ^ e := by
            intro i e; unfold tD truncatedData; split_ifs
            · simp [div_nonneg (norm_nonneg _) (Real.rpow_nonneg hwb_pos.le _)]
            · simp only [sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.rpow_pos_of_pos hwb_pos _)]; exact le_rfl
            · simp only [zero_sub, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.rpow_pos_of_pos hwb_pos _)]; exact le_rfl
            · simp [div_nonneg (norm_nonneg _) (Real.rpow_nonneg hwb_pos.le _)]
          have hfreq_le_wb : freq β n ≤ wb n ^ β := by
            unfold freq wb waveBracket
            refine Real.rpow_le_rpow (abs_nonneg _) ?_ hβ0.le
            rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]; linarith
          have hwb_le_2freq : wb n ^ β ≤ 2 * freq β n := wb_le_2f hβ0 (by linarith) hn0
          have hdiv_α : wb n ^ α = wb n ^ (α - β) * wb n ^ β := by
            rw [← Real.rpow_add hwb_pos]; congr 1; ring
          have hdisp : wb n ^ (2 * s) * ‖fMd sample α β M n t - fMd sample α β K n t‖ ^ 2 ≤ 8 * aData n := by
            have hdiff : fMd sample α β M n t - fMd sample α β K n t =
                (tD sample 0 α M n - tD sample 0 α K n) * (Real.cos (t * freq β n) : ℂ) +
                (tD sample 1 (α - β) M n - tD sample 1 (α - β) K n) * ((sM β t n : ℝ) : ℂ) := by
              simp [fMd]; ring
            rw [hdiff]
            have h1 := hsplit_norm
              ((tD sample 0 α M n - tD sample 0 α K n) * (Real.cos (t * freq β n) : ℂ))
              ((tD sample 1 (α - β) M n - tD sample 1 (α - β) K n) * ((sM β t n : ℝ) : ℂ))
            have ht1 : ‖(tD sample 0 α M n - tD sample 0 α K n) * (Real.cos (t * freq β n) : ℂ)‖ ≤
                ‖fN sample 0 n‖ / wb n ^ α := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact (mul_le_mul (htd_diff 0 α) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
            have hsm : |sM β t n| ≤ 2 / wb n ^ β := by
              simp only [sM, if_neg hn0, abs_div, abs_of_pos hfreq_pos]
              exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hfreq_pos.le).trans
                ((div_le_div_iff₀ hfreq_pos (Real.rpow_pos_of_pos hwb_pos _)).mpr (by linarith))
            have ht2 : ‖(tD sample 1 (α - β) M n - tD sample 1 (α - β) K n) * ((sM β t n : ℝ) : ℂ)‖ ≤
                2 * (‖fN sample 1 n‖ / wb n ^ α) := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              calc _ ≤ (‖fN sample 1 n‖ / wb n ^ (α - β)) * (2 / wb n ^ β) :=
                    mul_le_mul (htd_diff 1 (α - β)) hsm (abs_nonneg _) (by positivity)
                _ = 2 * (‖fN sample 1 n‖ / wb n ^ α) := by rw [hdiv_α]; ring
            have hrpow : wb n ^ (2 * s) / (wb n ^ α) ^ 2 = wb n ^ (2 * (s - α)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hwb_pos.le, ← Real.rpow_sub hwb_pos]; congr 1; push_cast; ring
            have hsq1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
            have hsq2 := pow_le_pow_left₀ (norm_nonneg _) ht2 2
            have hwb_nn : 0 ≤ wb n ^ (2 * s) := Real.rpow_nonneg hwb_pos.le _
            calc wb n ^ (2 * s) * _
                ≤ wb n ^ (2 * s) * (2 * (‖fN sample 0 n‖ / wb n ^ α) ^ 2 +
                    2 * (2 * (‖fN sample 1 n‖ / wb n ^ α)) ^ 2) :=
                  mul_le_mul_of_nonneg_left (h1.trans (add_le_add (mul_le_mul_of_nonneg_left hsq1 (by norm_num))
                    (mul_le_mul_of_nonneg_left hsq2 (by norm_num)))) hwb_nn
              _ = (wb n ^ (2 * s) / (wb n ^ α) ^ 2) *
                    (2 * ‖fN sample 0 n‖ ^ 2 + 8 * ‖fN sample 1 n‖ ^ 2) := by ring
              _ = wb n ^ (2 * (s - α)) * (2 * ‖fN sample 0 n‖ ^ 2 + 8 * ‖fN sample 1 n‖ ^ 2) := by rw [hrpow]
              _ ≤ 8 * aData n := by
                  simp only [aData]; have := Real.rpow_nonneg hwb_pos.le (2 * (s - α))
                  nlinarith [sq_nonneg ‖fN sample 0 n‖, sq_nonneg ‖fN sample 1 n‖]
          have hvel : wb n ^ (2 * (s - β)) * ‖fMd' sample α β M n t - fMd' sample α β K n t‖ ^ 2 ≤ 2 * aData n := by
            have hdiff : fMd' sample α β M n t - fMd' sample α β K n t =
                -((freq β n : ℝ) : ℂ) * (tD sample 0 α M n - tD sample 0 α K n) * (Real.sin (t * freq β n) : ℂ) +
                (tD sample 1 (α - β) M n - tD sample 1 (α - β) K n) * (Real.cos (t * freq β n) : ℂ) := by
              simp [fMd']; ring
            rw [hdiff]
            have h1 := hsplit_norm
              (-((freq β n : ℝ) : ℂ) * (tD sample 0 α M n - tD sample 0 α K n) * (Real.sin (t * freq β n) : ℂ))
              ((tD sample 1 (α - β) M n - tD sample 1 (α - β) K n) * (Real.cos (t * freq β n) : ℂ))
            have ht1 : ‖-((freq β n : ℝ) : ℂ) * (tD sample 0 α M n - tD sample 0 α K n) *
                  (Real.sin (t * freq β n) : ℂ)‖ ≤ ‖fN sample 0 n‖ / wb n ^ (α - β) := by
              rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hfreq_pos]
              calc freq β n * ‖tD sample 0 α M n - tD sample 0 α K n‖ * |Real.sin (t * freq β n)|
                  ≤ wb n ^ β * (‖fN sample 0 n‖ / wb n ^ α) * 1 :=
                    mul_le_mul (mul_le_mul hfreq_le_wb (htd_diff 0 α) (norm_nonneg _) (by positivity))
                      (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
                _ = ‖fN sample 0 n‖ / wb n ^ (α - β) := by
                    have hne : wb n ^ β ≠ 0 := (Real.rpow_pos_of_pos hwb_pos _).ne'
                    rw [hdiv_α, mul_one]; field_simp [hne]
            have ht2 : ‖(tD sample 1 (α - β) M n - tD sample 1 (α - β) K n) *
                  (Real.cos (t * freq β n) : ℂ)‖ ≤ ‖fN sample 1 n‖ / wb n ^ (α - β) := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact (mul_le_mul (htd_diff 1 (α - β)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
            have hrpow : wb n ^ (2 * (s - β)) / (wb n ^ (α - β)) ^ 2 = wb n ^ (2 * (s - α)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hwb_pos.le, ← Real.rpow_sub hwb_pos]; congr 1; push_cast; ring
            have hsq1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
            have hsq2 := pow_le_pow_left₀ (norm_nonneg _) ht2 2
            have hwb_nn : 0 ≤ wb n ^ (2 * (s - β)) := Real.rpow_nonneg hwb_pos.le _
            calc wb n ^ (2 * (s - β)) * _
                ≤ wb n ^ (2 * (s - β)) * (2 * (‖fN sample 0 n‖ / wb n ^ (α - β)) ^ 2 +
                    2 * (‖fN sample 1 n‖ / wb n ^ (α - β)) ^ 2) :=
                  mul_le_mul_of_nonneg_left (h1.trans (add_le_add (mul_le_mul_of_nonneg_left hsq1 (by norm_num))
                    (mul_le_mul_of_nonneg_left hsq2 (by norm_num)))) hwb_nn
              _ = (wb n ^ (2 * (s - β)) / (wb n ^ (α - β)) ^ 2) *
                    (2 * (‖fN sample 0 n‖ ^ 2 + ‖fN sample 1 n‖ ^ 2)) := by ring
              _ = 2 * aData n := by rw [hrpow]; simp only [aData]; ring
          linarith
    calc F.sum _ ≤ F.sum (fun n => if n ∈ S_tail then 0 else 10 * aData n) := Finset.sum_le_sum fun n _ => hterm n
      _ = (F \ S_tail).sum (fun n => 10 * aData n) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
          exact Finset.sum_congr (by ext n; simp [Finset.mem_filter, Finset.mem_sdiff]) fun _ _ => rfl
      _ = 10 * (F \ S_tail).sum aData := by rw [← Finset.mul_sum]
      _ ≤ 10 * (ε / 40) := mul_le_mul_of_nonneg_left (hS_tail (F \ S_tail) Finset.sdiff_disjoint) (by norm_num)
      _ = ε / 4 := by ring
  have hv_bd_Mv : ∀ (L : ℕ), ∀ τ ∈ Icc (-R) R, SB β Mv (sf (vR L k τ)) := by
    intro L τ hτ
    have hτ2 := hsub_k2 hτ
    obtain ⟨Bv0, _, hBv0, _⟩ := (hvR L k).higher τ hτ2 0
    have hs := (en_sb hβ0 (by linarith) ((hvR L k).cp τ hτ2).1 ((hvR L k).cp τ hτ2).2.2.1
      ((hBv0.mono_σ (by linarith : β ≤ (0 : ℕ) + β)).sf_sq hβ0)).1
    have hE := (hvR L k).energy τ hτ2
    have habs : |τ| ≤ R := abs_le.mpr hτ
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 22 * Mz ^ 3))
    exact hs.mono_M (Real.sqrt_le_sqrt (by linarith))
  have hv_duh : ∀ (L : ℕ), ∀ τ ∈ Icc (-R) R, ∀ n : ℤ,
      sf (vR L k τ) n = dHat β 0 (fun s j => sf (fun x => (z L s x + vR L k s x) ^ 3) j) τ n ∧
      sf (wv (vR L k) τ) n =
        dHat' β 0 (fun s j => sf (fun x => (z L s x + vR L k s x) ^ 3) j) τ n := by
    intro L τ hτ n
    have hode := ode_duh (a := -((k : ℝ) + 1)) (b := (k : ℝ) + 1) (t₀ := 0) hβ0
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by positivity⟩ n
      ((hvR L k).hatH_cont (-((k : ℝ) + 1)) ((k : ℝ) + 1) (by linarith) (by linarith) n)
      ((hvR L k).init0 n).1 ((hvR L k).init0 n).2
      (fun s hs => ((hvR L k).ode n).1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun s hs => ((hvR L k).ode n).2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      τ (hsub_k1 hτ)
    simpa [lHat, lHat', dHat, dHat'] using hode
  let ΔH : ℝ → ℝ → ℝ := fun τ x => (z M τ x + vR M k τ x) ^ 3 - (z K τ x + vR K k τ x) ^ 3
  let φ : ℝ → ℝ := fun τ => ∑' n : ℤ, wb n ^ (2 * β) * ‖sf (vR M k τ) n - sf (vR K k τ) n‖ ^ 2
  have hφ_cont : ContinuousOn φ (Icc (-R) R) :=
    (((hvR M k).cont (-R) R (by linarith) (by linarith)).sub
      ((hvR K k).cont (-R) R (by linarith) (by linarith))).co_sqn
      (fun τ hτ => (hv_bd_Mv M τ hτ).sub (hv_bd_Mv K τ hτ))
  have hφ_nn : ∀ τ ∈ Icc (-R) R, 0 ≤ φ τ := fun τ _ =>
    tsum_nonneg fun n => mul_nonneg (Real.rpow_nonneg (wb_pos n).le _) (sq_nonneg _)
  have hΔH_c : ∀ n : ℤ, ContinuousOn (fun τ => sf (ΔH τ) n) (Icc (-R) R) := by
    intro n
    have h1 := ((hvR M k).hatH_cont (-R) R (by linarith) (by linarith) n).sub
      ((hvR K k).hatH_cont (-R) R (by linarith) (by linarith) n)
    refine h1.congr fun τ hτ => ?_
    have hzMc : Continuous (z M τ) := (fw_prop hβ0 sample z hz M).2.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hzKc : Continuous (z K τ) := (fw_prop hβ0 sample z hz K).2.1.continuous.comp (continuous_const.prodMk continuous_id)
    exact sf_sub ((hzMc.add ((hvR M k).cp τ (hsub_k2 hτ)).1).pow 3)
      ((hzKc.add ((hvR K k).cp τ (hsub_k2 hτ)).1).pow 3) n
  let g_nl : ℝ → ℝ := fun τ => Real.sqrt (C_nl2 * (δ_f ^ 2 + φ τ))
  have hg_cont : ContinuousOn g_nl (Icc (-R) R) :=
    (continuousOn_const.mul (continuousOn_const.add hφ_cont)).sqrt
  have hΔH_bd : ∀ τ ∈ Icc (-R) R, SB 0 (g_nl τ) (sf (ΔH τ)) := by
    intro τ hτ
    have hτ2 := hsub_k2 hτ
    have hMz_M : ∀ x, |z M τ x| ≤ Mz := fun x => hMz_sup k M τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x
    have hMz_K : ∀ x, |z K τ x| ≤ Mz := fun x => hMz_sup k K τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x
    have hdz : ∀ x, |z M τ x - z K τ x| ≤ δ_f := fun x => (hN₂ M hM2 K hK2 τ hτ x 0).1
    have hvMc : Continuous (vR M k τ) := ((hvR M k).cp τ hτ2).1
    have hvKc : Continuous (vR K k τ) := ((hvR K k).cp τ hτ2).1
    have hvMp : Function.Periodic (vR M k τ) 1 := ((hvR M k).cp τ hτ2).2.1
    have hvKp : Function.Periodic (vR K k τ) 1 := ((hvR K k).cp τ hτ2).2.1
    have hzMc : Continuous (z M τ) := (fw_prop hβ0 sample z hz M).2.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hzKc : Continuous (z K τ) := (fw_prop hβ0 sample z hz K).2.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hΔvc : Continuous (fun x => vR M k τ x - vR K k τ x) := hvMc.sub hvKc
    have hΔvp : Function.Periodic (fun x => vR M k τ x - vR K k τ x) 1 := fun x => by dsimp only; rw [hvMp x, hvKp x]
    have hvMs : Summable (fun n : ℤ => ‖sf (vR M k τ) n‖) := by
      obtain ⟨B2, _, hB2, _⟩ := (hvR M k).higher τ hτ2 2; exact hB2.sn_ge2 (by push_cast; linarith)
    have hvKs : Summable (fun n : ℤ => ‖sf (vR K k τ) n‖) := by
      obtain ⟨B2, _, hB2, _⟩ := (hvR K k).higher τ hτ2 2; exact hB2.sn_ge2 (by push_cast; linarith)
    have hΔvs : Summable (fun n : ℤ => ‖sf (fun x => vR M k τ x - vR K k τ x) n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by rw [sf_sub hvMc hvKc n]; exact norm_sub_le _ _) (hvMs.add hvKs)
    have hΔvb : SB (1 / 3) (Real.sqrt (φ τ)) (sf (fun x => vR M k τ x - vR K k τ x)) := by
      have hβb : SB β (Real.sqrt (φ τ)) (sf (fun x => vR M k τ x - vR K k τ x)) := by
        refine ⟨Real.sqrt_nonneg _, fun G => ?_⟩
        rw [Real.sq_sqrt (hφ_nn τ hτ)]
        simp_rw [sf_sub hvMc hvKc]
        exact ((hv_bd_Mv M τ hτ).sub (hv_bd_Mv K τ hτ)).sum_sq.sum_le_tsum G fun _ _ =>
          mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _)
      exact hβb.mono_σ hβ
    have hvMb : SB (1 / 3) Mv (sf (vR M k τ)) := (hv_bd_Mv M τ hτ).mono_σ hβ
    have hvKb : SB (1 / 3) Mv (sf (vR K k τ)) := (hv_bd_Mv K τ hτ).mono_σ hβ
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        |ΔH τ x| ^ 2 ≤
          (384 * Mz ^ 4 * δ_f ^ 2) +
          (96 * δ_f ^ 2 * |vR M k τ x * vR M k τ x| ^ 2) +
          (96 * δ_f ^ 2 * |vR K k τ x * vR K k τ x| ^ 2) +
          (384 * Mz ^ 4 * |vR M k τ x - vR K k τ x| ^ 2) +
          (96 * |(vR M k τ x - vR K k τ x) * vR M k τ x * vR M k τ x| ^ 2) +
          (96 * |(vR M k τ x - vR K k τ x) * vR K k τ x * vR K k τ x| ^ 2) := by
      intro x _
      set zm := z M τ x; set zk := z K τ x; set vm := vR M k τ x; set vk := vR K k τ x
      set a := zm + vm; set b := zk + vk; set dv := vm - vk
      have hfac : ΔH τ x = (a - b) * (a ^ 2 + a * b + b ^ 2) := by dsimp [ΔH, a, b]; ring
      have hquad : |a ^ 2 + a * b + b ^ 2| ≤ 8 * Mz ^ 2 + 4 * vm ^ 2 + 4 * vk ^ 2 := by
        have h1 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b / 2)]
        have h2 : a ^ 2 + a * b + b ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
        have hzm2 : zm ^ 2 ≤ Mz ^ 2 := by rw [← sq_abs zm]; exact pow_le_pow_left₀ (abs_nonneg _) (hMz_M x) 2
        have hzk2 : zk ^ 2 ≤ Mz ^ 2 := by rw [← sq_abs zk]; exact pow_le_pow_left₀ (abs_nonneg _) (hMz_K x) 2
        have ha2 : a ^ 2 ≤ 2 * (Mz ^ 2 + vm ^ 2) := by dsimp [a]; nlinarith [sq_nonneg (zm - vm)]
        have hb2 : b ^ 2 ≤ 2 * (Mz ^ 2 + vk ^ 2) := by dsimp [b]; nlinarith [sq_nonneg (zk - vk)]
        rw [abs_of_nonneg h1]; linarith
      have hab : |a - b| ≤ δ_f + |dv| := by
        have h1 : a - b = (zm - zk) + dv := by dsimp [a, b, dv]; ring
        rw [h1]; exact (abs_add_le _ _).trans (add_le_add (hdz x) le_rfl)
      have hprod : |ΔH τ x| ≤ (δ_f + |dv|) * (8 * Mz ^ 2 + 4 * vm ^ 2 + 4 * vk ^ 2) := by
        rw [hfac, abs_mul]
        exact mul_le_mul hab hquad (abs_nonneg _) (by positivity)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hprod 2
      have h2sum : (δ_f + |dv|) ^ 2 ≤ 2 * (δ_f ^ 2 + dv ^ 2) := by
        rw [← sq_abs dv]; nlinarith [sq_nonneg (δ_f - |dv|)]
      have h3sum : (8 * Mz ^ 2 + 4 * vm ^ 2 + 4 * vk ^ 2) ^ 2 ≤ 3 * (64 * Mz ^ 4 + 16 * vm ^ 4 + 16 * vk ^ 4) := by
        nlinarith [sq_nonneg (8 * Mz ^ 2 - 4 * vm ^ 2), sq_nonneg (4 * vm ^ 2 - 4 * vk ^ 2), sq_nonneg (8 * Mz ^ 2 - 4 * vk ^ 2)]
      have hcomb : |ΔH τ x| ^ 2 ≤ 6 * (δ_f ^ 2 + dv ^ 2) * (64 * Mz ^ 4 + 16 * vm ^ 4 + 16 * vk ^ 4) := by
        rw [mul_pow] at hsq
        exact hsq.trans (by
          have := mul_le_mul h2sum h3sum (sq_nonneg _) (by positivity)
          linarith)
      have hrew : 6 * (δ_f ^ 2 + dv ^ 2) * (64 * Mz ^ 4 + 16 * vm ^ 4 + 16 * vk ^ 4) =
          384 * Mz ^ 4 * δ_f ^ 2 + 96 * δ_f ^ 2 * |vm * vm| ^ 2 + 96 * δ_f ^ 2 * |vk * vk| ^ 2 +
          384 * Mz ^ 4 * |dv| ^ 2 + 96 * |dv * vm * vm| ^ 2 + 96 * |dv * vk * vk| ^ 2 := by
        simp only [sq_abs]; ring
      linarith
    have hΔHc : Continuous (ΔH τ) := ((hzMc.add hvMc).pow 3).sub ((hzKc.add hvKc).pow 3)
    have hI1 : ∫ x in (0 : ℝ)..1, |vR M k τ x * vR M k τ x| ^ 2 ≤ (C_tri * Mv * Mv) ^ 2 :=
      bi_L2 hvMc hvMc hvMp hvMp hvMs hvMs hvMb hvMb
    have hI2 : ∫ x in (0 : ℝ)..1, |vR K k τ x * vR K k τ x| ^ 2 ≤ (C_tri * Mv * Mv) ^ 2 :=
      bi_L2 hvKc hvKc hvKp hvKp hvKs hvKs hvKb hvKb
    have hI3 : ∫ x in (0 : ℝ)..1, |vR M k τ x - vR K k τ x| ^ 2 ≤ φ τ := by
      rw [← (pars_tsum hΔvc).tsum_eq]
      simp_rw [sf_sub hvMc hvKc]
      refine Summable.tsum_le_tsum (fun n => ?_) ((pars_tsum hΔvc).summable.congr fun n => by rw [sf_sub hvMc hvKc n])
        ((hv_bd_Mv M τ hτ).sub (hv_bd_Mv K τ hτ)).sum_sq
      have hwb1 : (1 : ℝ) ≤ wb n ^ (2 * β) := Real.one_le_rpow (wb_ge1 n) (by linarith)
      nlinarith [sq_nonneg ‖sf (vR M k τ) n - sf (vR K k τ) n‖]
    have hI4 : ∫ x in (0 : ℝ)..1, |(vR M k τ x - vR K k τ x) * vR M k τ x * vR M k τ x| ^ 2 ≤
        (C_tri * Real.sqrt (φ τ) * Mv * Mv) ^ 2 :=
      tri_L2 hΔvc hvMc hvMc hΔvp hvMp hvMp hΔvs hvMs hvMs hΔvb hvMb hvMb
    have hI5 : ∫ x in (0 : ℝ)..1, |(vR M k τ x - vR K k τ x) * vR K k τ x * vR K k τ x| ^ 2 ≤
        (C_tri * Real.sqrt (φ τ) * Mv * Mv) ^ 2 :=
      tri_L2 hΔvc hvKc hvKc hΔvp hvKp hvKp hΔvs hvKs hvKs hΔvb hvKb hvKb
    have hInt : ∫ x in (0 : ℝ)..1, |ΔH τ x| ^ 2 ≤ C_nl2 * (δ_f ^ 2 + φ τ) := by
      have hc0 : IntervalIntegrable (fun _ : ℝ => 384 * Mz ^ 4 * δ_f ^ 2) volume 0 1 := intervalIntegrable_const
      have hc1 : IntervalIntegrable (fun x => 96 * δ_f ^ 2 * |vR M k τ x * vR M k τ x| ^ 2) volume 0 1 :=
        (continuous_const.mul ((hvMc.mul hvMc).abs.pow 2)).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun x => 96 * δ_f ^ 2 * |vR K k τ x * vR K k τ x| ^ 2) volume 0 1 :=
        (continuous_const.mul ((hvKc.mul hvKc).abs.pow 2)).intervalIntegrable _ _
      have hc3 : IntervalIntegrable (fun x => 384 * Mz ^ 4 * |vR M k τ x - vR K k τ x| ^ 2) volume 0 1 :=
        (continuous_const.mul (hΔvc.abs.pow 2)).intervalIntegrable _ _
      have hc4 : IntervalIntegrable (fun x => 96 * |(vR M k τ x - vR K k τ x) * vR M k τ x * vR M k τ x| ^ 2) volume 0 1 :=
        (continuous_const.mul (((hΔvc.mul hvMc).mul hvMc).abs.pow 2)).intervalIntegrable _ _
      have hc5 : IntervalIntegrable (fun x => 96 * |(vR M k τ x - vR K k τ x) * vR K k τ x * vR K k τ x| ^ 2) volume 0 1 :=
        (continuous_const.mul (((hΔvc.mul hvKc).mul hvKc).abs.pow 2)).intervalIntegrable _ _
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
        ((show Continuous (fun x => |ΔH τ x| ^ 2) from hΔHc.abs.pow 2).intervalIntegrable _ _) (((((hc0.add hc1).add hc2).add hc3).add hc4).add hc5) hpt
      rw [intervalIntegral.integral_add ((((hc0.add hc1).add hc2).add hc3).add hc4) hc5,
        intervalIntegral.integral_add (((hc0.add hc1).add hc2).add hc3) hc4,
        intervalIntegral.integral_add ((hc0.add hc1).add hc2) hc3,
        intervalIntegral.integral_add (hc0.add hc1) hc2,
        intervalIntegral.integral_add hc0 hc1,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
      simp only [sub_zero, one_smul] at hm
      have hsq_phi : (C_tri * Real.sqrt (φ τ) * Mv * Mv) ^ 2 = C_tri ^ 2 * Mv ^ 4 * φ τ := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hφ_nn τ hτ)]; ring
      rw [hsq_phi] at hI4 hI5
      have hsq_Mv : (C_tri * Mv * Mv) ^ 2 = C_tri ^ 2 * Mv ^ 4 := by ring
      rw [hsq_Mv] at hI1 hI2
      have hm1 := mul_le_mul_of_nonneg_left hI1 (show 0 ≤ 96 * δ_f ^ 2 by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hI2 (show 0 ≤ 96 * δ_f ^ 2 by positivity)
      have hm3 := mul_le_mul_of_nonneg_left hI3 (show 0 ≤ 384 * Mz ^ 4 by positivity)
      have hm4 := mul_le_mul_of_nonneg_left hI4 (by norm_num : (0 : ℝ) ≤ 96)
      have hm5 := mul_le_mul_of_nonneg_left hI5 (by norm_num : (0 : ℝ) ≤ 96)
      dsimp only [C_nl2]
      linarith
    refine ⟨Real.sqrt_nonneg _, fun G => ?_⟩
    simp only [mul_zero, Real.rpow_zero, one_mul]
    have hφnn := hφ_nn τ hτ
    rw [Real.sq_sqrt (by positivity)]
    exact (((pars_tsum hΔHc).summable.sum_le_tsum G fun _ _ => sq_nonneg _).trans_eq
      (pars_tsum hΔHc).tsum_eq).trans hInt
  have hφ_ineq : ∀ s' ∈ Icc (-R) R, φ s' ≤ A_gron * δ_f ^ 2 + K_gron * |∫ τ in (0 : ℝ)..s', φ τ| := by
    intro s' hs'
    have hsb : SB β (Real.sqrt (A_gron * δ_f ^ 2 + K_gron * |∫ τ in (0 : ℝ)..s', φ τ|))
        (fun n => sf (vR M k s') n - sf (vR K k s') n) := by
      refine ⟨Real.sqrt_nonneg _, fun G => ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      have heq : (fun n => sf (vR M k s') n - sf (vR K k s') n) =
          dHat β 0 (fun τ j => sf (ΔH τ) j) s' := by
        ext n
        rw [(hv_duh M s' hs' n).1, (hv_duh K s' hs' n).1,
          dH_sub ⟨by linarith, by linarith⟩
            ((hvR M k).hatH_cont (-R) R (by linarith) (by linarith))
            ((hvR K k).hatH_cont (-R) R (by linarith) (by linarith)) hs' n]
        unfold dHat; congr 1
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        have hτm : τ ∈ Icc (-R) R := by
          rcases le_total (0 : ℝ) s' with hle | hge
          · rw [uIcc_of_le hle] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans hs'.2⟩
          · rw [uIcc_of_ge hge] at hτ; exact ⟨hs'.1.trans hτ.1, by linarith [hτ.2]⟩
        have hzMc : Continuous (z M τ) := (fw_prop hβ0 sample z hz M).2.1.continuous.comp (continuous_const.prodMk continuous_id)
        have hzKc : Continuous (z K τ) := (fw_prop hβ0 sample z hz K).2.1.continuous.comp (continuous_const.prodMk continuous_id)
        dsimp only
        rw [← sf_sub (f := fun x => (z M τ x + vR M k τ x) ^ 3)
          (g := fun x => (z K τ x + vR K k τ x) ^ 3)
          ((hzMc.add ((hvR M k).cp τ (hsub_k2 hτm)).1).pow 3)
          ((hzKc.add ((hvR K k).cp τ (hsub_k2 hτm)).1).pow 3) n]
      rw [heq]
      have h1 := dH_sq (σ := β) hβ0 (by linarith) (a := -R) (b := R) (t₀ := 0)
        ⟨by linarith, by linarith⟩ hR1 h2R_le hΔH_c hg_cont (fun τ hτ => by simpa [sub_self] using hΔH_bd τ hτ) hs' G
      have hgeq : ∫ τ in (0 : ℝ)..s', g_nl τ ^ 2 = C_nl2 * (s' * δ_f ^ 2 + ∫ τ in (0 : ℝ)..s', φ τ) := by
        have hpt_g : ∀ τ ∈ uIcc (0 : ℝ) s', g_nl τ ^ 2 = C_nl2 * (δ_f ^ 2 + φ τ) := fun τ hτ => by
          have hτm : τ ∈ Icc (-R) R := by
            rcases le_total (0 : ℝ) s' with hle | hge
            · rw [uIcc_of_le hle] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans hs'.2⟩
            · rw [uIcc_of_ge hge] at hτ; exact ⟨hs'.1.trans hτ.1, by linarith [hτ.2]⟩
          exact Real.sq_sqrt (by have := hφ_nn τ hτm; positivity)
        have hsub_u : uIcc (0 : ℝ) s' ⊆ Icc (-R) R := fun τ hτ => by
          rcases le_total (0 : ℝ) s' with hle | hge
          · rw [uIcc_of_le hle] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans hs'.2⟩
          · rw [uIcc_of_ge hge] at hτ; exact ⟨hs'.1.trans hτ.1, by linarith [hτ.2]⟩
        rw [intervalIntegral.integral_congr hpt_g, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add intervalIntegrable_const ((hφ_cont.mono hsub_u).intervalIntegrable),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hgeq, abs_mul, abs_of_nonneg hCnl2] at h1
      have hs'_abs : |s' - 0| ≤ R₁ := by
        rw [sub_zero]; exact (abs_le.mpr hs').trans (by linarith [le_max_right (1 : ℝ) (2 * R)])
      have habs_int : |s' * δ_f ^ 2 + ∫ τ in (0 : ℝ)..s', φ τ| ≤ R * δ_f ^ 2 + |∫ τ in (0 : ℝ)..s', φ τ| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_of_nonneg (sq_nonneg δ_f)]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr hs') (sq_nonneg _)
      calc G.sum _ ≤ 4 * R₁ ^ 2 * |s' - 0| * (C_nl2 * |s' * δ_f ^ 2 + ∫ τ in (0 : ℝ)..s', φ τ|) := h1
        _ ≤ 4 * R₁ ^ 2 * R₁ * (C_nl2 * (R * δ_f ^ 2 + |∫ τ in (0 : ℝ)..s', φ τ|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs'_abs (by positivity))
              (mul_le_mul_of_nonneg_left habs_int hCnl2) (by positivity) (by positivity)
        _ = A_gron * δ_f ^ 2 + K_gron * |∫ τ in (0 : ℝ)..s', φ τ| := by dsimp [A_gron, K_gron]; ring
    have hts := hsb.ts_sq
    rwa [Real.sq_sqrt (by positivity)] at hts
  have hφ_bd : ∀ s' ∈ Icc (-R) R, φ s' ≤ Φ_fac * δ_f ^ 2 := by
    intro s' hs'
    have hgr := gr_i (a := -R) (b := R) (t₀ := 0) ⟨by linarith, by linarith⟩ (by positivity)
      (by positivity) hφ_cont hφ_nn hφ_ineq s' hs'
    have hexp : Real.exp (K_gron * |s' - 0|) ≤ Real.exp (K_gron * R) := by
      rw [sub_zero]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs') (by positivity))
    calc φ s' ≤ A_gron * δ_f ^ 2 * Real.exp (K_gron * |s' - 0|) := hgr
      _ ≤ A_gron * δ_f ^ 2 * Real.exp (K_gron * R) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = Φ_fac * δ_f ^ 2 := by dsimp [Φ_fac]; ring
  have hV_disp : F.sum (fun n => wb n ^ (2 * s) *
      ‖sf (vR M k t) n - sf (vR K k t) n‖ ^ 2) ≤ Φ_fac * δ_f ^ 2 := by
    have h1 : F.sum (fun n => wb n ^ (2 * s) *
          ‖sf (vR M k t) n - sf (vR K k t) n‖ ^ 2) ≤
        F.sum (fun n => wb n ^ (2 * β) *
          ‖sf (vR M k t) n - sf (vR K k t) n‖ ^ 2) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (wb_ge1 n) (by linarith)) (sq_nonneg _)
    exact h1.trans ((((hv_bd_Mv M t ht).sub (hv_bd_Mv K t ht)).sum_sq.sum_le_tsum F
      fun _ _ => mul_nonneg (Real.rpow_nonneg (wb_pos _).le _) (sq_nonneg _)).trans (hφ_bd t ht))
  have hV_vel : F.sum (fun n => wb n ^ (2 * (s - β)) *
      ‖sf (wv (vR M k) t) n - sf (wv (vR K k) t) n‖ ^ 2) ≤
      R ^ 2 * C_nl2 * (1 + Φ_fac) * δ_f ^ 2 := by
    have hΔH_unif : ∀ τ ∈ Icc (0 - R) (0 + R),
        SB 0 (Real.sqrt (C_nl2 * (1 + Φ_fac)) * δ_f) (sf (ΔH τ)) := by
      intro τ hτ
      have hτ' : τ ∈ Icc (-R) R := by simpa using hτ
      refine (hΔH_bd τ hτ').mono_M ?_
      dsimp only [g_nl]
      have hle : C_nl2 * (δ_f ^ 2 + φ τ) ≤ (Real.sqrt (C_nl2 * (1 + Φ_fac)) * δ_f) ^ 2 := by
        have h1 : δ_f ^ 2 + φ τ ≤ (1 + Φ_fac) * δ_f ^ 2 := by linarith [hφ_bd τ hτ']
        have h2 := mul_le_mul_of_nonneg_left h1 hCnl2
        rw [mul_pow, Real.sq_sqrt (show 0 ≤ C_nl2 * (1 + Φ_fac) by positivity)]
        linarith
      calc Real.sqrt (C_nl2 * (δ_f ^ 2 + φ τ))
          ≤ Real.sqrt ((Real.sqrt (C_nl2 * (1 + Φ_fac)) * δ_f) ^ 2) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (C_nl2 * (1 + Φ_fac)) * δ_f := Real.sqrt_sq (by positivity)
    have hduh'_bd := dHat'_sobolev_const (β := β) (t₀ := 0) (δ := R) (σ := 0) hR (by positivity)
      (fun n => by simpa using hΔH_c n) hΔH_unif (by simpa using ht)
    have hvel_eq : ∀ n : ℤ, sf (wv (vR M k) t) n - sf (wv (vR K k) t) n =
        dHat' β 0 (fun τ j => sf (ΔH τ) j) t n := by
      intro n
      rw [(hv_duh M t ht n).2, (hv_duh K t ht n).2]
      unfold dHat'
      have hsub_u : uIcc (0 : ℝ) t ⊆ Icc (-R) R := fun τ hτ => by
        rcases le_total (0 : ℝ) t with hle | hge
        · rw [uIcc_of_le hle] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
        · rw [uIcc_of_ge hge] at hτ; exact ⟨ht.1.trans hτ.1, by linarith [hτ.2]⟩
      have hcos_c : ContinuousOn (fun τ => ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ)) (Icc (-R) R) :=
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
          ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn
      have hi1 : IntervalIntegrable (fun τ => ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * sf (fun x => (z M τ x + vR M k τ x) ^ 3) n) volume 0 t :=
        ((hcos_c.mul ((hvR M k).hatH_cont (-R) R (by linarith) (by linarith) n)).mono hsub_u).intervalIntegrable
      have hi2 : IntervalIntegrable (fun τ => ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * sf (fun x => (z K τ x + vR K k τ x) ^ 3) n) volume 0 t :=
        ((hcos_c.mul ((hvR K k).hatH_cont (-R) R (by linarith) (by linarith) n)).mono hsub_u).intervalIntegrable
      dsimp only
      rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτm := hsub_u hτ
      have hzMc : Continuous (z M τ) := (fw_prop hβ0 sample z hz M).2.1.continuous.comp (continuous_const.prodMk continuous_id)
      have hzKc : Continuous (z K τ) := (fw_prop hβ0 sample z hz K).2.1.continuous.comp (continuous_const.prodMk continuous_id)
      rw [← mul_sub, ← sf_sub (f := fun x => (z M τ x + vR M k τ x) ^ 3) (g := fun x => (z K τ x + vR K k τ x) ^ 3)
        ((hzMc.add ((hvR M k).cp τ (hsub_k2 hτm)).1).pow 3)
        ((hzKc.add ((hvR K k).cp τ (hsub_k2 hτm)).1).pow 3) n]
    have h1 : F.sum (fun n => wb n ^ (2 * (s - β)) *
          ‖sf (wv (vR M k) t) n - sf (wv (vR K k) t) n‖ ^ 2) ≤
        F.sum (fun n => wb n ^ (2 * (0 : ℝ)) * ‖dHat' β 0 (fun τ j => sf (ΔH τ) j) t n‖ ^ 2) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [hvel_eq n]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (wb_ge1 n) (by linarith)) (sq_nonneg _)
    refine h1.trans ((hduh'_bd.2 F).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hu_sf : ∀ (L : ℕ) (n : ℤ),
      sf (u L t) n = sf (z L t) n + sf (vR L k t) n ∧
      sf (wv (u L) t) n =
        sf (wv (z L) t) n + sf (wv (vR L k) t) n := by
    intro L n
    obtain ⟨_, hz_cd, _, _, _, _, _, _⟩ := fw_prop hβ0 sample z hz L
    have hz_c : Continuous (z L t) := hz_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hv_c : Continuous (vR L k t) := ((hvR L k).cp t (hsub_k2 ht)).1
    have hu_eq : u L t = fun x => z L t x + vR L k t x := by ext x; dsimp only [u]; rw [hvGlob_eq L k t (hsub_k1 ht) x]
    have hvel_eq : wv (u L) t = fun x => wv (z L) t x + wv (vR L k) t x := by
      ext x
      have hev : (fun τ => u L τ x) =ᶠ[𝓝 t] fun τ => z L τ x + vR L k τ x :=
        eventually_of_mem (isOpen_Ioo.mem_nhds (hsub_k1 ht)) fun τ hτ => by dsimp only [u]; rw [hvGlob_eq L k τ hτ x]
      rw [show wv (u L) t x = deriv (fun τ => u L τ x) t from rfl, hev.deriv_eq]
      have hd1 : DifferentiableAt ℝ (fun τ => z L τ x) t :=
        (((hz_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (nc_inf 1)).differentiable (by simp)) t
      have hd2 : DifferentiableAt ℝ (fun τ => vR L k τ x) t :=
        ((((hvR L k).smooth t (hsub_k2 ht) x).comp t (contDiffAt_id.prodMk contDiffAt_const)).of_le (nc_inf 1)).differentiableAt (by simp)
      exact deriv_fun_add hd1 hd2
    have hzv_c : Continuous (wv (z L) t) :=
      (((fw_bds hβ0 sample z hz L (R := (k : ℝ) + 1) (by positivity)).2.2 1 0).2.1 t (hsub_k1 ht)).continuous.congr
        fun x => by simp [wv, waveVelocity, iteratedDeriv_one]
    have hvv_c : Continuous (wv (vR L k) t) := ((hvR L k).cp t (hsub_k2 ht)).2.2.1
    exact ⟨by rw [hu_eq, sf_add hz_c hv_c n], by rw [hvel_eq, sf_add hzv_c hvv_c n]⟩
  have hcomb_pt : ∀ n : ℤ,
      wb n ^ (2 * s) * ‖sf (u M t) n - sf (u K t) n‖ ^ 2 +
      wb n ^ (2 * (s - β)) *
        ‖sf (wv (u M) t) n - sf (wv (u K) t) n‖ ^ 2 ≤
      2 * (wb n ^ (2 * s) * ‖sf (z M t) n - sf (z K t) n‖ ^ 2 +
           wb n ^ (2 * (s - β)) *
             ‖sf (wv (z M) t) n - sf (wv (z K) t) n‖ ^ 2) +
      2 * (wb n ^ (2 * s) * ‖sf (vR M k t) n - sf (vR K k t) n‖ ^ 2) +
      2 * (wb n ^ (2 * (s - β)) *
             ‖sf (wv (vR M k) t) n - sf (wv (vR K k) t) n‖ ^ 2) := by
    intro n
    rw [(hu_sf M n).1, (hu_sf K n).1, (hu_sf M n).2, (hu_sf K n).2]
    have h1 : (sf (z M t) n + sf (vR M k t) n) -
        (sf (z K t) n + sf (vR K k t) n) =
        (sf (z M t) n - sf (z K t) n) +
        (sf (vR M k t) n - sf (vR K k t) n) := by ring
    have h2 : (sf (wv (z M) t) n + sf (wv (vR M k) t) n) -
        (sf (wv (z K) t) n + sf (wv (vR K k) t) n) =
        (sf (wv (z M) t) n - sf (wv (z K) t) n) +
        (sf (wv (vR M k) t) n - sf (wv (vR K k) t) n) := by ring
    rw [h1, h2]
    have hs1 := hsplit_norm (sf (z M t) n - sf (z K t) n)
      (sf (vR M k t) n - sf (vR K k t) n)
    have hs2 := hsplit_norm (sf (wv (z M) t) n - sf (wv (z K) t) n)
      (sf (wv (vR M k) t) n - sf (wv (vR K k) t) n)
    have hw1 : 0 ≤ wb n ^ (2 * s) := Real.rpow_nonneg (wb_pos n).le _
    have hw2 : 0 ≤ wb n ^ (2 * (s - β)) := Real.rpow_nonneg (wb_pos n).le _
    nlinarith [mul_le_mul_of_nonneg_left hs1 hw1, mul_le_mul_of_nonneg_left hs2 hw2]
  have hδf_sq : C_tot * δ_f ^ 2 = ε / 8 := by
    dsimp only [δ_f]; rw [Real.sq_sqrt (by positivity)]; field_simp [hCtot_pos.ne']
  have hV_tot : Φ_fac * δ_f ^ 2 + R ^ 2 * C_nl2 * (1 + Φ_fac) * δ_f ^ 2 ≤ ε / 8 := by
    have h1 : Φ_fac * δ_f ^ 2 + R ^ 2 * C_nl2 * (1 + Φ_fac) * δ_f ^ 2 ≤ C_tot * δ_f ^ 2 := by
      dsimp only [C_tot]; nlinarith [sq_nonneg δ_f]
    linarith
  calc F.sum _ ≤ F.sum (fun n =>
          2 * (wb n ^ (2 * s) * ‖sf (z M t) n - sf (z K t) n‖ ^ 2 +
               wb n ^ (2 * (s - β)) *
                 ‖sf (wv (z M) t) n - sf (wv (z K) t) n‖ ^ 2) +
          2 * (wb n ^ (2 * s) * ‖sf (vR M k t) n - sf (vR K k t) n‖ ^ 2) +
          2 * (wb n ^ (2 * (s - β)) *
                 ‖sf (wv (vR M k) t) n - sf (wv (vR K k) t) n‖ ^ 2)) :=
        Finset.sum_le_sum fun n _ => hcomb_pt n
    _ = 2 * F.sum (fun n => wb n ^ (2 * s) * ‖sf (z M t) n - sf (z K t) n‖ ^ 2 +
            wb n ^ (2 * (s - β)) *
              ‖sf (wv (z M) t) n - sf (wv (z K) t) n‖ ^ 2) +
        2 * F.sum (fun n => wb n ^ (2 * s) * ‖sf (vR M k t) n - sf (vR K k t) n‖ ^ 2) +
        2 * F.sum (fun n => wb n ^ (2 * (s - β)) *
              ‖sf (wv (vR M k) t) n - sf (wv (vR K k) t) n‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (ε / 4) + 2 * (Φ_fac * δ_f ^ 2) + 2 * (R ^ 2 * C_nl2 * (1 + Φ_fac) * δ_f ^ 2) := by linarith
    _ ≤ ε := by linarith
end GlobalSol
end
end OMA.P_arxiv_2604_05938_R1_H3
theorem OMA.solution : OMA.R_arxiv_2604_05938_R1.H3 := OMA.P_arxiv_2604_05938_R1_H3.H3_proof
