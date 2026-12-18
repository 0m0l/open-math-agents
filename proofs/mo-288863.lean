import OMAStatements.S_mo_288863
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ZeroDelayErasure

open OMA.S_mo_288863

private lemma source_law : IsLaw source := by
  constructor
  · intro x
    fin_cases x <;> norm_num [source]
  · norm_num [source, Fin.sum_univ_two]

private lemma fair_law : IsLaw uniform := by
  constructor
  · intro x
    norm_num [uniform]
  · norm_num [uniform, Fin.sum_univ_two]

private lemma channel_laws (x : Bit) : IsLaw (noiseless x) ∧ IsLaw (halfErasure x) := by
  constructor
  · constructor
    · intro y
      by_cases h : x = y <;> norm_num [noiseless, h]
    · fin_cases x <;> norm_num [noiseless, Fin.sum_univ_two]
  · constructor
    · intro y
      by_cases h : y = none ∨ y = some x <;> norm_num [halfErasure, h]
    · fin_cases x <;>
        norm_num [halfErasure, Fintype.sum_option, Fin.sum_univ_two, Option.some_ne_none]

private lemma log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]

private lemma log_one_sixteenth : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, one_div, Real.log_inv, Real.log_pow]
  norm_num

private lemma entropy_half_value : Real.negMulLog (1 / 2 : ℝ) = Real.log 2 / 2 := by
  rw [Real.negMulLog, log_half]
  ring

private lemma source_entropy_small : entropy source < Real.log 2 / 2 := by
  have hlog₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1 : ℝ) / 2)
    rw [log_half] at h
    linarith only [h]
  have hlog₁₅ : -Real.log (15 / 16 : ℝ) ≤ 1 / 15 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (16 : ℝ) / 15)
    rw [show (16 / 15 : ℝ) = (15 / 16 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    linarith only [h]
  unfold entropy
  norm_num [Fin.sum_univ_two, source, Real.negMulLog, log_one_sixteenth]
  linarith only [hlog₂, hlog₁₅]

private lemma noiseless_information (p : Bit → ℝ) : information noiseless p = entropy p := by
  have houtput : output noiseless p = p := by
    funext y
    fin_cases y <;> norm_num [output, noiseless, Fin.sum_univ_two]
  have hrows (x : Bit) : entropy (noiseless x) = 0 := by
    fin_cases x <;> norm_num [entropy, noiseless, Fin.sum_univ_two, Real.negMulLog]
  simp [information, houtput, hrows]

private lemma eta_half (x : ℝ) :
    Real.negMulLog (x / 2) = Real.negMulLog x / 2 + x * Real.log 2 / 2 := by
  by_cases hz : x = 0
  · simp [hz]
  · simp only [Real.negMulLog, Real.log_div hz (by norm_num : (2 : ℝ) ≠ 0)]
    ring

private lemma output_erased (p : Bit → ℝ) (hp : IsLaw p) :
    output halfErasure p none = 1 / 2 := by
  simp only [output, halfErasure, true_or, if_true, ← Finset.sum_mul, hp.2, one_mul]

private lemma output_observed (p : Bit → ℝ) (y : Bit) :
    output halfErasure p (some y) = p y / 2 := by
  fin_cases y <;> norm_num [output, halfErasure, Fin.sum_univ_two, Option.some_ne_none] <;> ring

private lemma erasure_row_entropy (x : Bit) : entropy (halfErasure x) = Real.log 2 := by
  fin_cases x <;>
    norm_num [entropy, halfErasure, Fintype.sum_option, Fin.sum_univ_two, Option.some_ne_none,
      entropy_half_value]

private lemma erasure_information (p : Bit → ℝ) (hp : IsLaw p) :
    information halfErasure p = entropy p / 2 := by
  have hsum := hp.2
  rw [Fin.sum_univ_two] at hsum
  have hconditional : (∑ x, p x * entropy (halfErasure x)) = Real.log 2 := by
    simp only [erasure_row_entropy, ← Finset.sum_mul, hp.2, one_mul]
  unfold information
  rw [hconditional]
  simp only [entropy,
    Fintype.sum_option, output_erased p hp, output_observed, entropy_half_value, Fin.sum_univ_two]
  rw [eta_half (p 0), eta_half (p 1)]
  linear_combination (Real.log 2 / 2) * hsum

private lemma uniform_entropy : entropy uniform = Real.log 2 := by
  simp only [entropy, Fin.sum_univ_two, uniform, entropy_half_value]
  ring

private lemma entropy_upper (p : Bit → ℝ) (hp : IsLaw p) : entropy p ≤ Real.log 2 := by
  have hsum := hp.2
  rw [Fin.sum_univ_two] at hsum
  have hm : (1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * p 1 = 1 / 2 := by linarith only [hsum]
  have h := Real.concaveOn_negMulLog.2
    (show p 0 ∈ Set.Ici (0 : ℝ) from hp.1 0) (show p 1 ∈ Set.Ici (0 : ℝ) from hp.1 1)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, hm, entropy_half_value] at h
  simp only [entropy, Fin.sum_univ_two]
  linarith only [h]

private lemma erasure_expectation (x : Bit) (f : Option Bit → ℝ) :
    (∑ y, halfErasure x y * f y) = (f none + f (some x)) / 2 := by
  fin_cases x <;>
    norm_num [halfErasure, Fintype.sum_option, Fin.sum_univ_two, Option.some_ne_none] <;> ring

private lemma local_risk_lower (e : Bit → Bit) (d : Option Bit → ℝ) :
    15 / 512 ≤ ∑ x, source x * ∑ y, halfErasure (e x) y * squaredError x (d y) := by
  simp only [erasure_expectation, Fin.sum_univ_two]
  norm_num [source, squaredError]
  nlinarith only [sq_nonneg (d none - 1 / 16), sq_nonneg (d (some (e 0))),
    sq_nonneg (1 - d (some (e 1)))]

private noncomputable def directDecode (y : Option Bit) : ℝ :=
  match y with
  | none => 1 / 16
  | some x => x.val

private lemma direct_risk :
    (∑ x, source x * ∑ y, halfErasure x y * squaredError x (directDecode y)) = 15 / 512 := by
  simp only [erasure_expectation, Fin.sum_univ_two]
  norm_num [source, squaredError, directDecode]

private lemma history_risk {H : Type} [Fintype H] (history : H → ℝ) (hh : IsLaw history) :
    (∀ encoder decoder, 15 / 512 ≤ risk history encoder decoder) ∧
      ∃ encoder decoder, risk history encoder decoder = 15 / 512 := by
  have hconstant : (∑ h, history h * (15 / 512 : ℝ)) = 15 / 512 := by
    rw [← Finset.sum_mul, hh.2, one_mul]
  constructor
  · intro e d
    rw [← hconstant]
    exact Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
      (local_risk_lower (e h) (d h)) (hh.1 h)
  · refine ⟨fun _ x ↦ x, fun _ ↦ directDecode, ?_⟩
    simpa only [risk, direct_risk] using hconstant

end ZeroDelayErasure

open OMA.S_mo_288863 ZeroDelayErasure in
theorem OMA.solution : type_of% @OMA.S_mo_288863.main := by
  refine ⟨source_law, fair_law, channel_laws, noiseless_information source,
    fun x ↦ by simp [squaredError], source_entropy_small, ?_, ?_, ?_⟩
  · rw [erasure_information uniform fair_law, uniform_entropy]
  · intro p hp
    rw [erasure_information p hp]
    linarith only [entropy_upper p hp]
  · intro H _ history hh
    exact ⟨(history_risk history hh).1, (history_risk history hh).2, by norm_num⟩
