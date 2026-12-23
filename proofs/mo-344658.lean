import OMAStatements.S_mo_344658
import Mathlib

theorem OMA.m344658_term (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp only [zero_mul, sub_zero]; exact hq.le
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hp')
    rw [Real.log_div hq.ne' hp'.ne'] at h
    have h2 : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h hp
    have h3 : p * (q / p - 1) = q - p := by field_simp
    linarith

theorem OMA.m344658_formula (ι : Type) [Fintype ι] [Nonempty ι] (ε : ℝ) (hε : 0 < ε)
    (y : ι → ℝ) :
    OMA.S_mo_344658.entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  set Z := ∑ i, Real.exp (y i / ε) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  set q : ι → ℝ := fun i => Real.exp (y i / ε) / Z with hq
  have hqpos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZpos
  have hqsum : ∑ i, q i = 1 := by
    simp only [hq]; rw [← Finset.sum_div, div_self hZpos.ne']
  have hlogq : ∀ i, Real.log (q i) = y i / ε - Real.log Z := by
    intro i; simp only [hq]; rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hyε : ∀ i, ε * (y i / ε) = y i := by
    intro i; field_simp
  have hy : ∀ i, y i = ε * (Real.log (q i) + Real.log Z) := by
    intro i; rw [hlogq]; linear_combination -(hyε i)
  unfold OMA.S_mo_344658.entropyConjugate
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨q, ⟨fun i => (hqpos i).le, hqsum⟩, ?_⟩
    unfold OMA.S_mo_344658.entropyValue
    have h1 : ∀ i, q i * y i - ε * (q i * Real.log (q i)) = ε * Real.log Z * q i := by
      intro i; rw [hlogq]; linear_combination (-(q i)) * hyε i
    simp_rw [h1]; rw [← Finset.mul_sum, hqsum, mul_one]
  · rintro v ⟨p, ⟨hp0, hp1⟩, rfl⟩
    unfold OMA.S_mo_344658.entropyValue
    have key : ∀ i, p i * y i - ε * (p i * Real.log (p i)) ≤
        ε * Real.log Z * p i + ε * (q i - p i) := by
      intro i
      have t := OMA.m344658_term (p i) (q i) (hp0 i) (hqpos i)
      have t2 := mul_le_mul_of_nonneg_left t hε.le
      rw [hy i]
      nlinarith [t2]
    calc ∑ i, (p i * y i - ε * (p i * Real.log (p i)))
        ≤ ∑ i, (ε * Real.log Z * p i + ε * (q i - p i)) := Finset.sum_le_sum (fun i _ => key i)
      _ = ε * Real.log Z := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
          hp1, hqsum]; ring

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  have hf : OMA.S_mo_344658.entropyConjugate (ι := ι) ε =
      fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) := funext (OMA.m344658_formula ι ε hε)
  refine ⟨OMA.m344658_formula ι ε hε, ?_⟩
  rw [hf]
  apply contDiff_const.mul
  apply ContDiff.log
  · exact ContDiff.sum (fun i _ => Real.contDiff_exp.comp ((contDiff_apply ℝ ℝ i).div_const ε))
  · intro y; exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'
