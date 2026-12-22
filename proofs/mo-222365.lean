import OMAStatements.S_mo_222365
import Mathlib

namespace OMA.H222365
open OMA.S_mo_222365

section
variable {K : Type*} [Field K]

lemma bqq (q : K) : b q q = 0 := by simp [b, R2]

lemma aqq (q : K) (hq : Regular q) : a q q = q / (1 - 2 * q) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hq
  unfold a R1
  field_simp

lemma one_sub_aqq (q : K) (hq : Regular q) : 1 - a q q = (1 - 3 * q) / (1 - 2 * q) := by
  have h2 := hq.2.2.1
  rw [aqq q hq, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
  ring

lemma cqq (q : K) (hq : Regular q) :
    c q q = -q ^ 2 * ((1 - 2 * q ^ 2) / ((1 - 2 * q) * (1 - 3 * q ^ 2))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hq
  unfold c R3
  rw [show q - 2 * q = -q by ring]
  field_simp

lemma cqq_ne (q : K) (hq : Regular q) : c q q ≠ 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hq
  rw [cqq q ⟨h0, h1, h2, h3, h4, h5⟩]
  exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ h0)) (div_ne_zero h4 (mul_ne_zero h2 h3))

lemma aqq_ne (q : K) (hq : Regular q) : 1 - a q q ≠ 0 := by
  rw [one_sub_aqq q hq]
  exact div_ne_zero hq.2.2.2.2.2 hq.2.2.1

lemma orig_q (q : K) (f : K → K) :
    original q f q = R0 q q + a q q * f q + c q q * f (2 * q ^ 2) := by
  unfold original; rw [bqq]; ring

lemma bad_sub (q : K) (hq : Regular q) (f : K → K) (z : K) :
    bad q f z - original q f z = (c z q / c q q) * (f q - original q f q) := by
  have hc := cqq_ne q hq
  rw [orig_q]
  unfold bad original
  field_simp
  ring

lemma good_sub (q : K) (hq : Regular q) (f : K → K) (z : K) :
    good q f z - original q f z = (a z q / (1 - a q q)) * (original q f q - f q) := by
  have hc := aqq_ne q hq
  rw [orig_q]
  unfold good original
  field_simp
  ring

lemma rep_eq (q : K) (hq : Regular q) (f : K → K) (z : K) :
    repaired q f z = original q f z := by
  have hc := cqq_ne q hq
  unfold repaired
  rw [orig_q]
  unfold original
  field_simp
  ring

lemma bad_at_q (q : K) (hq : Regular q) (f : K → K) : bad q f q = f q := by
  have hc := cqq_ne q hq
  unfold bad
  rw [bqq]
  field_simp
  ring

lemma bad_iter (q : K) (hq : Regular q) (f : K → K) (n : ℕ) : ((bad q)^[n] f) q = f q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', bad_at_q q hq, ih]

lemma regq (q : K) (hq : Regular q) : RegularAt q q := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hq
  refine ⟨h1, ?_, ?_⟩
  · rw [show q - 2 * q = -q by ring]; exact neg_ne_zero.2 h0
  · rw [show 1 - 2 * q * q = 1 - 2 * q ^ 2 by ring]; exact h4

lemma fixed_bad (q : K) (hq : Regular q) (f : K → K) (h : FixedOnRegular original q f) :
    FixedOnRegular bad q f := by
  intro z hz
  have e := bad_sub q hq f z
  rw [h z hz, h q (regq q hq), sub_self, mul_zero, sub_eq_zero] at e
  exact e

lemma fixed_good (q : K) (hq : Regular q) (f : K → K) :
    FixedOnRegular good q f ↔ FixedOnRegular original q f := by
  constructor
  · intro h
    have hq' : original q f q = f q := by
      have e := good_sub q hq f q
      rw [h q (regq q hq)] at e
      have hne := aqq_ne q hq
      have e2 : (f q - original q f q) * (1 - a q q) = a q q * (original q f q - f q) := by
        rw [e]; field_simp
      linear_combination -e2
    intro z hz
    have e := good_sub q hq f z
    rw [h z hz, hq', sub_self, mul_zero, sub_eq_zero] at e
    exact e.symm
  · intro h z hz
    have e := good_sub q hq f z
    rw [h z hz, h q (regq q hq), sub_self, mul_zero, sub_eq_zero] at e
    exact e

lemma bad0 (q : K) (hq : Regular q) (z : K) (hz : RegularAt q z) :
    (z - 2 * q) * r0Denominator z q * r0Denominator q q * bad q (fun _ => 0) z =
      (z - 2 * q) * r0Denominator q q * r0Numerator z q + q * r0Denominator z q * r0Numerator q q := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hq
  obtain ⟨g1, g2, g3⟩ := hz
  have hc := cqq_ne q ⟨h0, h1, h2, h3, h4, h5⟩
  have hcz : c z q / c q q = -q / (z - 2 * q) := by
    rw [div_eq_div_iff hc g2]
    unfold c R3
    rw [show q - 2 * q = -q by ring]
    generalize 1 - 2 * q ^ 2 = A
    generalize 1 - 2 * q = B at h2 ⊢
    generalize 1 - 3 * q ^ 2 = C at h3 ⊢
    generalize z - 2 * q = Y at g2 ⊢
    field_simp
  have h6 : 1 - 2 * q * q ≠ 0 := by rw [show 1 - 2 * q * q = 1 - 2 * q ^ 2 by ring]; exact h4
  have hDz : r0Denominator z q ≠ 0 := by
    unfold r0Denominator; exact mul_ne_zero (mul_ne_zero h3 g1) g3
  have hDq : r0Denominator q q ≠ 0 := by
    unfold r0Denominator; exact mul_ne_zero (mul_ne_zero h3 h1) h6
  have e : bad q (fun _ => 0) z = R0 z q - (c z q / c q q) * R0 q q := by
    unfold bad; field_simp; ring
  rw [e, hcz]
  unfold R0
  field_simp
  ring

end

lemma real_reg (q : ℝ) (h0 : 0 < q) (h1 : q < 1 / 4) : Regular q := by
  refine ⟨h0.ne', ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> nlinarith

open MvPowerSeries in
lemma no_series : ¬ ∃ f : Series, BadFirstSeries f := by
  rintro ⟨f, hf⟩
  unfold BadFirstSeries numerator0 denominator0 r0Numerator r0Denominator Q Z at hf
  have e1 := congrArg (fun g => constantCoeff (pderiv ℚ (0 : Fin 2) g)) hf
  have e2 := congrArg (fun g => constantCoeff (pderiv ℚ (1 : Fin 2) g)) hf
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, pderiv_X_of_ne, map_ofNat] at e1 e2
  linarith

lemma orders : badDenominatorSeries.order = 2 ∧ goodDenominatorSeries.order = 0 := by
  constructor
  · unfold badDenominatorSeries
    rw [neg_mul, PowerSeries.order_neg, PowerSeries.order_mul, PowerSeries.order_X_pow,
      PowerSeries.order_zero_of_unit]
    · simp
    · rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
  · unfold goodDenominatorSeries
    apply PowerSeries.order_zero_of_unit
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp

end OMA.H222365

open OMA.H222365 in
theorem OMA.solution : type_of% @OMA.S_mo_222365.main := by
  refine ⟨fun K _ q hq => ⟨⟨aqq q hq, one_sub_aqq q hq, cqq q hq⟩,
    fun f z _ => ⟨bad_sub q hq f z, good_sub q hq f z, rep_eq q hq f z⟩,
    fun f n => bad_iter q hq f n, fun f h => fixed_bad q hq f h, fun f => fixed_good q hq f,
    fun z hz => bad0 q hq z hz⟩, fun q h0 h1 => real_reg q h0 h1, no_series, orders⟩
