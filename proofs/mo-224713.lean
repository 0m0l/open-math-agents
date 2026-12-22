import OMAStatements.S_mo_224713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, f = fun n : ℕ => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s) :=
    ⟨_, rfl⟩
  rw [← hf]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-a) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by rw [hr]; exact Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hb : ∀ n : ℕ, ‖f n‖ ≤ r ^ n := by
    intro n
    rw [hf]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : ((n : ℂ) + 1) = (((n:ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have h2 : ((n:ℝ) + 1) ^ (-s).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [n.cast_nonneg (α := ℝ)])
        (by simp; linarith)
    have h3 : Real.exp (-a * n) = r ^ n := by rw [hr, ← Real.exp_nat_mul]; congr 1; ring
    rw [h3]
    have : 0 ≤ r ^ n := pow_nonneg hr0.le n
    nlinarith
  have hsum : Summable f := Summable.of_norm_bounded (summable_geometric_of_lt_one hr0.le hr1) hb
  have h0 : f 0 = 1 := by rw [hf]; simp
  have htail : (∑' n : ℕ, f n) - 1 = ∑' n : ℕ, f (n+1) := by
    rw [hsum.tsum_eq_zero_add, h0]; ring
  have hbound : ‖∑' n : ℕ, f (n+1)‖ ≤ r / (1 - r) := by
    have hg : HasSum (fun n : ℕ => r * r ^ n) (r * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r
    rw [div_eq_mul_inv]
    refine tsum_of_norm_bounded hg (fun n => ?_)
    have := hb (n+1)
    rw [pow_succ] at this
    linarith [mul_comm r (r ^ n)]
  refine ⟨hsum, by rw [htail]; exact hbound, ?_⟩
  intro hla h
  have hb2 := hbound
  rw [← htail, h] at hb2
  simp at hb2
  have hhalf : r < 1 / 2 := by
    rw [hr]
    have : Real.exp (-a) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    linarith
  rw [le_div_iff₀ (by linarith)] at hb2
  linarith
