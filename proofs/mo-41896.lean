import OMAStatements.S_mo_41896
import Mathlib

open OMA.S_mo_41896

theorem OMA.solution : type_of% @OMA.S_mo_41896.main := by
  classical
  intro n hn F z A r C W hs hz hA hr hC hW hsmall hrem x w hinit hind hsum hcancel hnext hbound
  have step (k : ℕ) (d : ℝ) (hd : d ≤ r) (he : ∀ i : Fin (n+1), ‖x (k+i.val) - z‖ ≤ d) : ‖x (k+n+1) - z‖ ≤ W * C * d^2 := by
    have hz' : ∑ i, w k i • z = z := by rw [← Finset.sum_smul, hsum, one_smul]
    have hc : ∑ i, w k i • A.symm (F (x (k+i.val))) = 0 := by
      simpa only [map_sum, map_smul, map_zero] using congrArg A.symm (hcancel k)
    have hid : x (k+n+1) - z = ∑ i, w k i • ((x (k+i.val) - z) - A.symm (F (x (k+i.val)))) := by
      simp only [smul_sub, Finset.sum_sub_distrib, hz', hc, sub_zero, hnext k]
    rw [hid]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ i, |w k i| * (C * d^2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (hrem _ ((he i).trans hd)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he i) _) hC.le)
      _ ≤ W * C * d^2 := by
        rw [← Finset.sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbound k) (by positivity)
  have scale (t : ℝ) : W*C*(r*t)^2 ≤ r*t^2 := by
    calc
      _ = (W*C*r)*(r*t^2) := by ring
      _ ≤ 1*(r*t^2) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  have base (j : ℕ) : ‖x j-z‖ ≤ r/2 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j ≤ n
      · exact hinit _ hj
      · let k := j-(n+1)
        have hk : k+n+1=j := by dsimp [k]; omega
        have hh := step k (r*(1/2)) (by linarith) (fun i => by
          have hi := i.isLt
          have hj' : k+i.val < j := by omega
          linarith [ih _ hj'])
        rw [hk] at hh
        linarith [hh.trans (scale (1/2))]
  have rate (m : ℕ) : ∀ j : ℕ, (n+1)*m ≤ j → ‖x j-z‖ ≤ r*(1/2:ℝ)^(2^m : ℕ) := by
    induction m with
    | zero => intro j hj; simpa [div_eq_mul_inv] using base j
    | succ m ih =>
      intro j hj
      rw [Nat.mul_succ] at hj
      let k := j-(n+1)
      have hk : k+n+1=j := by dsimp [k]; omega
      let t := (1/2:ℝ)^(2^m : ℕ)
      have ht : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hh := step k (r*t) (by nlinarith) (fun i => ih _ (by dsimp [k]; omega))
      rw [hk] at hh
      simpa only [t, pow_succ (2:ℕ) m, ← pow_mul] using hh.trans (scale t)
  refine ⟨Metric.tendsto_atTop.mpr ?_,rate⟩
  intro ε hε
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).const_mul r
  rw [mul_zero] at hlim
  obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨(n+1)*m, fun j hj => ?_⟩
  rw [dist_eq_norm]
  have hh := hm (2^m) (Nat.lt_two_pow_self.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
  exact (rate m j hj).trans_lt hh
