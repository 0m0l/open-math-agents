import OMAStatements.S_oeis_a201227

/-! Closed formula from Colin Barker, OEIS A201227 (2016), shifted to start at index 1. -/

open OMA.S_oeis_a201227 Filter

private noncomputable def q : ℝ := 9 - 4 * Real.sqrt 5
private noncomputable def r : ℝ := 9 + 4 * Real.sqrt 5

private lemma roots : r*q = 1 ∧ 0 < q ∧ q < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg (5 : ℝ)
  dsimp [q, r]
  constructor
  · nlinarith
  constructor <;> nlinarith

private noncomputable def F (n : ℕ) : ℝ :=
  3375 * (-11 + (38-17*Real.sqrt 5) * q^n + (38+17*Real.sqrt 5) * r^n)

private lemma recurrence (n : ℕ) : F (n+3) = 19*F (n+2) - 19*F (n+1) + F n := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hq : q^2 - 18*q + 1 = 0 := by dsimp [q]; nlinarith
  have hr : r^2 - 18*r + 1 = 0 := by dsimp [r]; nlinarith
  unfold F
  simp only [pow_add, pow_one]
  linear_combination 3375*(38-17*Real.sqrt 5)*q^n*(q-1)*hq +
    3375*(38+17*Real.sqrt 5)*r^n*(r-1)*hr

private lemma closed_form (n : ℕ) : (a (n+1) : ℝ) = F n := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs]
  suffices h : ∀ k : ℕ, (a (k+1) : ℝ) = F k ∧ (a (k+2) : ℝ) = F (k+1) ∧
      (a (k+3) : ℝ) = F (k+2) from (h n).1
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [a, F, q, r] <;> ring_nf <;> (try rw [hs, hs3]) <;> (try rw [hs]) <;> (try rw [hs3]) <;> ring
  | succ k ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change (a (k+4) : ℝ) = F (k+3)
    rw [a, recurrence]
    push_cast
    rw [ih.1, ih.2.1, ih.2.2]

private noncomputable def normalized (n : ℕ) : ℝ := (a (n+1) : ℝ) * q^n

private lemma normalized_limit : Tendsto normalized atTop (nhds (3375*(38+17*Real.sqrt 5))) := by
  have hg : Tendsto (fun n : ℕ => q^n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one roots.2.1.le roots.2.2
  have hn (n : ℕ) : normalized n =
      3375 * (-11*q^n + (38-17*Real.sqrt 5)*(q^n*q^n) + (38+17*Real.sqrt 5)) := by
    rw [normalized, closed_form, F]
    have hp : r^n * q^n = 1 := by rw [← mul_pow, roots.1, one_pow]
    linear_combination 3375*(38+17*Real.sqrt 5)*hp
  simp_rw [show normalized = _ from funext hn]
  simpa using (tendsto_const_nhds (x := (3375:ℝ))).mul
    (((hg.const_mul (-11)).add ((hg.mul hg).const_mul (38-17*Real.sqrt 5))).add_const (38+17*Real.sqrt 5))

theorem OMA.solution : type_of% @OMA.S_oeis_a201227.main := by
  have hc : 3375*(38+17*Real.sqrt 5) ≠ 0 := by positivity
  have hs := (normalized_limit.comp (tendsto_add_atTop_nat 1)).div normalized_limit hc
  have hq := roots.2.1.ne'
  have hrq := roots.1
  apply (tendsto_add_atTop_iff_nat 1).mp
  have he (n : ℕ) : (a (n+1+1) : ℝ) / (a (n+1) : ℝ) =
      r * (normalized (n+1) / normalized n) := by
    rw [normalized, normalized, pow_succ]
    by_cases h : (a (n+1) : ℝ) = 0
    · simp [h]
    · field_simp [h, hq]
      linear_combination -(a (n+1+1) : ℝ) * hrq
  change Tendsto (fun n : ℕ => (a (n+1+1) : ℝ) / (a (n+1) : ℝ)) atTop (nhds r)
  simp_rw [he]
  simpa [hc, Function.comp_def] using hs.const_mul r
