import OMAStatements.S_mo_278057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278057.main := by
  intro q hq
  set r : ℝ := Real.sqrt (q : ℝ)
  let a : ℕ → ℝ := fun n => (OMA.S_mo_278057.heronSeq q n : ℝ)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr_sq : r ^ 2 = (q : ℝ) := Real.sq_sqrt hqR.le
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have ha_pos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => simp [a, OMA.S_mo_278057.heronSeq]
    | succ n ih =>
      have h_rec : a (n + 1) = (a n + (q : ℝ) / a n) / 2 := by
        simp [a, OMA.S_mo_278057.heronSeq]
      rw [h_rec]
      positivity
  have h_err : ∀ n, a (n + 1) - r = (a n - r) ^ 2 / (2 * a n) := by
    intro n
    have h_rec : a (n + 1) = (a n + (q : ℝ) / a n) / 2 := by
      simp [a, OMA.S_mo_278057.heronSeq]
    rw [h_rec, ← hr_sq]
    have hne : a n ≠ 0 := (ha_pos n).ne'
    field_simp
    ring
  have h_nonneg : ∀ n, 0 ≤ a (n + 1) - r := by
    intro n
    rw [h_err n]
    exact div_nonneg (sq_nonneg _) (by linarith [ha_pos n])
  have h_step : ∀ n, a (n + 2) - r ≤ (1 / 2 : ℝ) * (a (n + 1) - r) := by
    intro n
    rw [h_err (n + 1), div_le_iff₀ (by linarith [ha_pos (n + 1)])]
    have h1 := h_nonneg n
    nlinarith
  have h_bound : ∀ k, r ≤ a (k + 1) ∧ a (k + 1) ≤ r + (1 / 2 : ℝ) ^ k * (a 1 - r) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by linarith [h_nonneg 0], by simp⟩
    | succ k ih =>
      refine ⟨by linarith [h_nonneg (k + 1)], ?_⟩
      have hs := h_step k
      have hk : (1 / 2 : ℝ) ^ (k + 1) * (a 1 - r) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (a 1 - r)) := by
        ring
      linarith
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k => (h_bound k).1) (fun k => (h_bound k).2)
  have h_pow : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.add (h_pow.mul_const (a 1 - r))
