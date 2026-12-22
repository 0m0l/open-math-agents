import OMAStatements.S_mo_230586
import Mathlib
open Filter Set
open scoped Topology BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_230586.main := by
  intro I hc hpos ⟨x, hx, he⟩
  let grid (n k : ℕ) : ℝ := (k : ℝ) / n
  let w (n : ℕ) (k : Fin (n+1)) := Real.exp (-(n : ℝ) * I (grid n k))
  let Z (n : ℕ) := ∑ k, w n k
  have hz (n : ℕ) : 0 < Z n := Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun n k => w n k / Z n, fun n k => div_pos (Real.exp_pos _) (hz n), fun n => ?_, ?_⟩
  · rw [← Finset.sum_div]; exact div_self (hz n).ne'
  let j (n : ℕ) : Fin (n+1) := ⟨⌊(n : ℝ)*x⌋₊, by
    have : (n : ℝ)*x ≤ n := by simpa using mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le this)⟩
  have hg (n : ℕ) (k : Fin (n+1)) (hn : 0 < n) : grid n k ∈ Icc 0 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · apply (div_le_one (by exact_mod_cast hn)).2
      exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hlim : Tendsto (fun n => grid n (j n)) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun n : ℕ => 1 / (n : ℝ))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h : 0 < (n : ℝ) := by exact_mod_cast hn
      rw [Real.dist_eq, abs_of_nonpos]
      · dsimp [grid,j]; apply (le_div_iff₀ h).2; field_simp; linarith [Nat.lt_floor_add_one ((n:ℝ)*x)]
      · dsimp [grid,j]; apply sub_nonpos.mpr; apply (div_le_iff₀ h).2
        simpa [mul_comm] using Nat.floor_le (mul_nonneg h.le hx.1)
    · exact tendsto_one_div_atTop_nhds_zero_nat
  have hi : Tendsto (fun n => I (grid n (j n))) atTop (𝓝 0) := by
    rw [← he]; apply (hc x hx).tendsto.comp; exact tendsto_nhdsWithin_iff.mpr ⟨hlim, by filter_upwards [eventually_gt_atTop 0] with n hn using hg n _ hn⟩
  have hu : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1) / n) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h' : Tendsto (fun n : ℕ => ((n : ℝ)+1)/n) atTop (𝓝 (1+0)) := by
      apply Tendsto.congr' _ (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)
      filter_upwards [eventually_gt_atTop 0] with n hn; field_simp
    simpa only [add_zero, zero_mul] using (h.mul h').congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn; field_simp)
  have hZ : Tendsto (fun n : ℕ => Real.log (Z n) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hi.neg) hu
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).2
      have H := Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (f := w n) (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ (j n)))
      simpa [Z,w, mul_comm] using H
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n); apply Real.log_le_log (hz n)
      calc Z n ≤ ∑ _k : Fin (n+1), (1:ℝ) := Finset.sum_le_sum fun k _ => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (hpos _ (hg n k hn)))
           _ = _ := by simp
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hZ) ε hε, eventually_gt_atTop 0] with n h hn k
  rw [Real.dist_eq, sub_zero] at h
  rw [Real.log_div (Real.exp_pos _).ne' (hz n).ne']
  rw [Real.log_exp]; change |-(-(n:ℝ)*I (grid n k) - Real.log (Z n)) / n - I (grid n k)| < ε
  convert h using 2 <;> field_simp <;> ring
