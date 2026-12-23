import OMAStatements.S_arxiv_2609_36334

open OMA.S_arxiv_2609_36334

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_36334.main := by
  intro Z τ lam q r hτ hcont hpos q'
  let lo := Real.exp (-2 * |lam| * τ)
  let hi := Real.exp (2 * |lam| * τ)
  have hlo : 0 < lo := Real.exp_pos _
  have hhi : 0 < hi := Real.exp_pos _
  have hb (t : ℝ) (ht : t ∈ Set.Icc 0 τ) :
      lo ≤ Real.exp (-2 * lam * t) ∧ Real.exp (-2 * lam * t) ≤ hi := by
    have hv : |lam| * t ≤ |lam| * τ :=
      mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    have ha : -|lam| * t ≤ lam * t := mul_le_mul_of_nonneg_right (neg_abs_le _) ht.1
    have ha' : lam * t ≤ |lam| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
    constructor <;> apply Real.exp_le_exp.mpr <;> linarith only [hv, ha, ha']
  have hc (z : Z) : Continuous (q' z) :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-2 * lam * t))).mul (hcont z)
  have lower (z : Z) : lo * energy τ (q z) ≤ energy τ (q' z) := by
    unfold energy
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hτ
      ((continuous_const.mul (hcont z)).intervalIntegrable _ _)
      ((hc z).intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_right (hb t ht).1 (hpos z t))
  have upper (z : Z) : energy τ (q' z) ≤ hi * energy τ (q z) := by
    unfold energy
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hτ
      ((hc z).intervalIntegrable _ _)
      ((continuous_const.mul (hcont z)).intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_right (hb t ht).2 (hpos z t))
  constructor
  · constructor
    · rintro ⟨c, hc', h⟩
      refine ⟨lo * c, mul_pos hlo hc', fun z => ?_⟩
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h z) hlo.le).trans (lower z)
    · rintro ⟨c, hc', h⟩
      refine ⟨c / hi, div_pos hc' hhi, fun z => ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hhi, mul_comm (energy _ _)]
      exact (h z).trans (upper z)
  · have hn (z : Z) : 0 ≤ energy τ (q z) := intervalIntegral.integral_nonneg_of_forall hτ (hpos z)
    constructor <;> intro h z hz <;> apply h
    · exact le_antisymm (nonpos_of_mul_nonpos_right ((lower z).trans_eq hz) hlo) (hn z)
    · exact le_antisymm ((upper z).trans_eq (by rw [hz, mul_zero]))
        ((mul_nonneg hlo.le (hn z)).trans (lower z))
