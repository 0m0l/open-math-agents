import OMAStatements.S_mo_370790
import Mathlib
open MeasureTheory Set OMA.S_mo_370790
open scoped NNReal ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_370790.main := by
  intro C hC
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 2)
  have h : (2:ℝ) < n := by linarith
  let a : ℝ≥0 := ⟨((n:ℝ)^2)⁻¹, by positivity⟩
  have e : (a:ℝ) * n ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have p : 0 < (a:ℝ) := by change 0 < ((n:ℝ)^2)⁻¹; positivity
  have hm (k q : ℕ) : moment (a • .dirac k) q = a * (k:ℝ)^q := by simp [moment, integral_smul_nnreal_measure]; rfl
  have hI (k : ℕ) : Integrable (fun k : ℕ => (k:ℝ)^2) (a • .dirac k) := (integrable_dirac (by finiteness)).smul_measure_nnreal
  have hr (k : ℕ) (s : Set ℕ) : 0 ≤ (a • Measure.dirac k).real s ∧ (a • Measure.dirac k).real s ≤ a := by
    simp [Measure.real, indicator]; split_ifs <;> simp
  have a1 : (a:ℝ) ≤ 1 := by nlinarith
  refine ⟨a • .dirac n, a • .dirac 1, a, inferInstance, inferInstance, by simp, by simpa using a1, ?_, fun s => abs_le.2 ⟨by linarith [hr n s, hr 1 s], by linarith [hr n s, hr 1 s]⟩, ?_, ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, hm]
    exact ⟨⟨by positivity, by nlinarith, by nlinarith, hI n⟩, by simpa using ⟨p, a1, hI 1⟩⟩
  all_goals rw [hm, hm]; refine lt_of_lt_of_le ?_ (le_abs_self _); simp; nlinarith
