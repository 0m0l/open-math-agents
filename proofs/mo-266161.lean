import OMAStatements.S_mo_266161

open OMA.S_mo_266161
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_266161.main := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hinv (M : ℝ) : cylMod (Real.exp (2 * Real.pi * M)) = M := by
    rw [cylMod, Real.log_exp, mul_div_cancel_left₀ M hp.ne']
  have hmono : StrictMonoOn cylMod (Ioi 1) := by
    intro a ha b hb hab
    exact div_lt_div_of_pos_right (Real.log_lt_log (lt_trans zero_lt_one ha) hab) hp
  refine ⟨⟨?_, hmono, hinv, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, hmono.injOn, ?_⟩
    · intro r hr
      exact div_pos (Real.log_pos hr) hp
    · intro M hM
      refine ⟨Real.exp (2 * Real.pi * M), ?_, hinv M⟩
      exact Real.one_lt_exp_iff.mpr (mul_pos hp hM)
  · have hc : ContinuousAt cylMod 1 :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).div_const _
    have ht : Tendsto cylMod (nhdsWithin 1 (Ioi 1)) (nhds (cylMod 1)) :=
      hc.continuousWithinAt
    simpa [cylMod] using ht
  · exact Real.tendsto_log_atTop.atTop_div_const hp
  · intro n ux uy he
    subst uy
    rcases ux with ⟨x, y⟩
    change ((∑ i, x i * x i) + (∑ i, y i * y i) +
      ((∑ i, (-y i) * (-y i)) + (∑ i, x i * x i))) / 2 =
        (∑ i, (-y i) * (-y i)) + (∑ i, x i * x i) ∧
      0 ≤ (∑ i, (-y i) * (-y i)) + (∑ i, x i * x i) ∧
      ((x, y) ≠ 0 → 0 < (∑ i, (-y i) * (-y i)) + (∑ i, x i * x i))
    simp only [neg_mul_neg]
    have hx : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hy : 0 ≤ ∑ i, y i * y i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine ⟨by ring, add_nonneg hy hx, ?_⟩
    intro hne
    by_contra! h
    apply hne
    have hzero (f : Fin n → ℝ) (hf : (∑ i, f i * f i) ≤ 0) : f = 0 := by
      funext i
      have hi : f i * f i ≤ ∑ j, f j * f j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (f j)) (Finset.mem_univ i)
      change f i = 0
      exact mul_self_eq_zero.mp (le_antisymm (hi.trans hf) (mul_self_nonneg _))
    exact Prod.ext (hzero x (by linarith)) (hzero y (by linarith))
  · intro k ε₀ E₀ hε hE
    refine ⟨Nat.le_floor ((le_div_iff₀ hε).mpr hE), ?_⟩
    intro hlt
    by_contra! hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hh := mul_le_mul_of_nonneg_right hk' hε.le
    linarith
