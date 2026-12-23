import OMAReductions.R_arxiv_1907_05379_R1
import Mathlib
open Filter Topology

theorem OMA.solution : OMA.R_arxiv_1907_05379_R1.H2 := by
  intro a g c inc small
  let x (n : ℕ) := (n : ℝ)^((1 : ℝ)/3)
  have xc (n : ℕ) : (x n)^3 = n := by
    simpa [x,one_div] using
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) n) (by decide : (3:ℕ) ≠ 0)
  have cx (n : ℕ) : x (n^3) = n := by
    simpa [x,one_div] using
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg (α := ℝ) n) (by decide : (3:ℕ) ≠ 0)
  constructor
  · intro l
    have cubes : Tendsto (fun n : ℕ => a (n^3) / n) atTop (𝓝 c) := by
      simpa only [sub_div,Pi.add_apply,sub_add_cancel,zero_add] using small.add l
    let m (n : ℕ) := ⌊x n⌋₊
    have top : Tendsto x atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    have tm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp top
    have ts : Tendsto (fun n => m n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ (m n)) tm
    have ratio : Tendsto (fun n => (m n : ℝ) / x n) atTop (𝓝 1) :=
      tendsto_nat_floor_div_atTop.comp top
    have next : Tendsto (fun n => ((m n + 1 : ℕ) : ℝ) / x n) atTop (𝓝 1) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using
        ratio.add (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop top)
    have aux (k : ℕ → ℕ) (tk : Tendsto k atTop atTop)
        (r : Tendsto (fun n => (k n : ℝ) / x n) atTop (𝓝 1)) :
        Tendsto (fun n => a ((k n)^3) / x n) atTop (𝓝 c) := by
      rw [← mul_one c]
      refine ((cubes.comp tk).mul r).congr' ?_
      filter_upwards [tk.eventually (eventually_gt_atTop 0)] with n hn
      dsimp only [Function.comp_apply]
      have h : (k n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← mul_div_assoc,div_mul_cancel₀ _ h]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (aux m tm ratio) (aux _ ts next)
    · intro n
      have hp : 0 ≤ x n := by unfold x; positivity
      have ht : (m n : ℝ)^3 ≤ n := (pow_le_pow_left₀
        (by positivity) (show (m n : ℝ) ≤ x n from Nat.floor_le hp) 3).trans_eq (xc n)
      exact div_le_div_of_nonneg_right (inc (by exact_mod_cast ht : (m n)^3 ≤ n)) hp
    · intro n
      have hp : 0 ≤ x n := by unfold x; positivity
      have ht : (n : ℝ) ≤ ((m n : ℝ)+1)^3 :=
        (xc n).symm.le.trans (pow_le_pow_left₀ hp (Nat.lt_floor_add_one (x n)).le 3)
      exact div_le_div_of_nonneg_right (inc (by exact_mod_cast ht : n ≤ (m n+1)^3)) hp
  · intro l
    have grow : Tendsto (fun n : ℕ => n^3) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide : 3 ≠ 0) n) tendsto_id
    have cubes : Tendsto (fun n : ℕ => a (n^3) / n) atTop (𝓝 c) := by
      change Tendsto (fun n => a n / x n) atTop (𝓝 c) at l
      simpa only [Function.comp_def,cx] using l.comp grow
    simpa only [sub_div,sub_sub_cancel,sub_zero] using cubes.sub small
