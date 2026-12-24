import OMAStatements.S_arxiv_2408_10447

open scoped BigOperators

namespace OMA.R_arxiv_2408_10447_R1

def H1 : Prop :=
  ∀ lower : ℝ, 0 < lower → lower < 1 → lower * (1 - Real.log lower) = 1 / 2 →
    ∀ x : ℝ, Real.exp 1 ≤ x →
      x / Real.log x *
        (∑ j ∈ Finset.range ⌊lower * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
      (lower * Real.log x - (⌊lower * Real.log x⌋₊ : ℝ)) * x / Real.log x *
        (((⌊lower * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊lower * Real.log x⌋₊) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ)

def H2 : Prop :=
  ∀ upper : ℝ, 1 < upper → upper < Real.exp 1 → upper * (1 - Real.log upper) = 1 / 2 →
    ∀ x : ℝ, Real.exp 1 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / Real.log x *
        (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
      (upper * Real.log x - (⌊upper * Real.log x⌋₊ : ℝ)) * x / Real.log x *
        (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊)

section Helpers

private lemma exists_lower_root :
    ∃ lower : ℝ, 0 < lower ∧ lower < 1 ∧ lower * (1 - Real.log lower) = 1 / 2 := by
  let φ : ℝ → ℝ := fun κ => κ * (1 - Real.log κ)
  have hcont : ContinuousOn φ (Set.Icc (1 / 10 : ℝ) 1) :=
    continuousOn_id.mul
      (continuousOn_const.sub (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1])))
  have he3 : (10 : ℝ) < Real.exp 3 := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hmul : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [hmul]; nlinarith
  have hlog10 : Real.log 10 < 3 := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (by norm_num) he3
  have hleft : φ (1 / 10) < 1 / 2 := by
    simp only [φ, one_div, Real.log_inv]
    linarith
  have hright : φ 1 = 1 := by simp [φ]
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (φ (1 / 10)) (φ 1) := ⟨hleft.le, by linarith⟩
  obtain ⟨lower, hl_mem, hl_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 1) hcont hmem
  have hne1 : lower ≠ 1 := by
    intro h1; rw [h1, hright] at hl_eq; norm_num at hl_eq
  exact ⟨lower, by linarith [hl_mem.1], lt_of_le_of_ne hl_mem.2 hne1, hl_eq⟩

private lemma exists_upper_root :
    ∃ upper : ℝ, 1 < upper ∧ upper < Real.exp 1 ∧ upper * (1 - Real.log upper) = 1 / 2 := by
  let φ : ℝ → ℝ := fun κ => κ * (1 - Real.log κ)
  have h1e : (1 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hcont : ContinuousOn φ (Set.Icc (1 : ℝ) (Real.exp 1)) :=
    continuousOn_id.mul
      (continuousOn_const.sub (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1])))
  have hleft : φ 1 = 1 := by simp [φ]
  have hright : φ (Real.exp 1) = 0 := by simp [φ]
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (φ (Real.exp 1)) (φ 1) := by
    rw [hleft, hright]; norm_num
  obtain ⟨upper, hu_mem, hu_eq⟩ := intermediate_value_Icc' h1e hcont hmem
  have hne1 : upper ≠ 1 := by
    intro h1; rw [h1, hleft] at hu_eq; norm_num at hu_eq
  have hnee : upper ≠ Real.exp 1 := by
    intro he; rw [he, hright] at hu_eq; norm_num at hu_eq
  exact ⟨upper, lt_of_le_of_ne hu_mem.1 hne1.symm, lt_of_le_of_ne hu_mem.2 hnee, hu_eq⟩

private lemma trunc_mono_weight {x κ w1 w2 : ℝ} (hx : Real.exp 1 ≤ x) (hw : w1 ≤ w2) :
    x / Real.log x *
      (∑ j ∈ Finset.range ⌊κ * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
    w1 * x / Real.log x *
      (((⌊κ * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊κ * Real.log x⌋₊) ≤
    x / Real.log x *
      (∑ j ∈ Finset.range ⌊κ * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
    w2 * x / Real.log x *
      (((⌊κ * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊κ * Real.log x⌋₊) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog_ge1 : 1 ≤ Real.log x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hterm_nn : 0 ≤ x / Real.log x *
      (((⌊κ * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊κ * Real.log x⌋₊) := by
    positivity
  have hmul : w1 * (x / Real.log x *
      (((⌊κ * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊κ * Real.log x⌋₊)) ≤
    w2 * (x / Real.log x *
      (((⌊κ * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊κ * Real.log x⌋₊)) :=
    mul_le_mul_of_nonneg_right hw hterm_nn
  have h1 : w1 * x / Real.log x *
      (((⌊κ * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊κ * Real.log x⌋₊) =
    w1 * (x / Real.log x *
      (((⌊κ * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊κ * Real.log x⌋₊)) := by ring
  have h2 : w2 * x / Real.log x *
      (((⌊κ * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊κ * Real.log x⌋₊) =
    w2 * (x / Real.log x *
      (((⌊κ * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊κ * Real.log x⌋₊)) := by ring
  linarith

private lemma frac_bounds {x κ : ℝ} (hx : Real.exp 1 ≤ x) (hκ : 0 < κ) :
    0 ≤ κ * Real.log x - (⌊κ * Real.log x⌋₊ : ℝ) ∧
      κ * Real.log x - (⌊κ * Real.log x⌋₊ : ℝ) ≤ 1 := by
  have hlog_ge1 : 1 ≤ Real.log x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hnn : 0 ≤ κ * Real.log x := by positivity
  constructor
  · linarith [Nat.floor_le hnn]
  · linarith [Nat.lt_floor_add_one (κ * Real.log x)]

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2408_10447.main := by
  intro h1 h2
  change ∃ lower upper : ℝ,
    0 < lower ∧ lower < 1 ∧ 1 < upper ∧ upper < Real.exp 1 ∧
    lower * (1 - Real.log lower) = 1 / 2 ∧
    upper * (1 - Real.log upper) = 1 / 2 ∧
    ∀ x : ℝ, Real.exp 1 ≤ x →
      let primeCount := (Nat.primeCounting ⌊x⌋₊ : ℝ)
      (x / Real.log x *
          (∑ j ∈ Finset.range ⌊lower * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
        0 * x / Real.log x *
          (((⌊lower * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊lower * Real.log x⌋₊)) ≤ primeCount ∧
      primeCount ≤ (x / Real.log x *
          (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
        1 * x / Real.log x *
          (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊)) ∧
      (x / Real.log x *
          (∑ j ∈ Finset.range ⌊lower * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
        (lower * Real.log x - (⌊lower * Real.log x⌋₊ : ℝ)) * x / Real.log x *
          (((⌊lower * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊lower * Real.log x⌋₊)) ≤ primeCount ∧
      primeCount ≤ (x / Real.log x *
          (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
        (upper * Real.log x - (⌊upper * Real.log x⌋₊ : ℝ)) * x / Real.log x *
          (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊))
  obtain ⟨lower, hl0, hl1, hl_eq⟩ := exists_lower_root
  obtain ⟨upper, hu1, hue, hu_eq⟩ := exists_upper_root
  refine ⟨lower, upper, hl0, hl1, hu1, hue, hl_eq, hu_eq, fun x hx => ?_⟩
  have hlow := h1 lower hl0 hl1 hl_eq x hx
  have hhigh := h2 upper hu1 hue hu_eq x hx
  have ⟨hfl0, _⟩ := frac_bounds hx hl0
  have ⟨_, hfu1⟩ := frac_bounds hx (by linarith : 0 < upper)
  refine ⟨le_trans (trunc_mono_weight (κ := lower) hx hfl0) hlow,
    le_trans hhigh (trunc_mono_weight (κ := upper) hx hfu1),
    hlow, hhigh⟩

end OMA.R_arxiv_2408_10447_R1
