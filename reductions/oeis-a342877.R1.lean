import OMAStatements.S_oeis_a342877
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A342877. Fixed cutoffs for the gap law suffice, even if
-- the preceding mean is only controlled in natural density.
namespace OMA.R_oeis_a342877_R1
open OMA.S_oeis_a342877 Finset Filter
open scoped Topology Classical
noncomputable section

/-- Local version of the exponential gap conjecture, only near one. -/
def H1 : Prop :=
  let gap (i : ℕ) := (Nat.nth Nat.Prime (i-1) : ℝ) - Nat.nth Nat.Prime (i-2)
  ∀ c : ℝ, |c-1| < 1/2 → Tendsto (fun n : ℕ =>
    (∑ i ∈ Icc 3 n, if c * Real.log i < gap i then (1:ℝ) else 0) / n)
      atTop (𝓝 (Real.exp (-c)))

/-- A weak prime number theorem input about positions, independent of gaps. -/
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → Tendsto (fun n : ℕ =>
    (∑ i ∈ Icc 3 n, if |(avg (i-1) : ℝ) - Real.log i| ≤ d * Real.log i
      then (0:ℝ) else 1) / n) atTop (𝓝 0)

lemma rise (i : ℕ) (hi : 3 ≤ i) :
    avg (i-1) < avg i ↔ (avg (i-1) : ℝ) <
      (Nat.nth Nat.Prime (i-1) : ℝ) - Nat.nth Nat.Prime (i-2) := by
  rw [← Rat.cast_lt (K := ℝ)]
  unfold avg
  rw [Nat.sub_sub, Nat.cast_sub (show 1 ≤ i by omega)]
  push_cast
  have h : (3:ℝ) ≤ i := by exact_mod_cast hi
  rw [div_lt_div_iff₀ (by linarith) (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> intro h' <;> nlinarith

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342877.main := by
  intro hg hm
  refine ⟨Real.exp (-1), ?_, ?_⟩
  · let gap (i : ℕ) := (Nat.nth Nat.Prime (i-1) : ℝ) - Nat.nth Nat.Prime (i-2)
    let stat (c : ℝ) (i : ℕ) := if c * Real.log i < gap i then (1:ℝ) else 0
    let freq (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Icc 3 n, f i) / (n:ℝ)
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨r,hr,near⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt (fun c : ℝ => Real.exp (-c)) 1 by fun_prop) (ε/2) (half_pos he)
    let d : ℝ := min r (1/2) / 2
    have hd : 0 < d := by unfold d; positivity
    have dr : d < r := by unfold d; linarith [min_le_left r (1/2)]
    have ds : d < 1/2 := by unfold d; linarith [min_le_right r (1/2)]
    have close (c : ℝ) (hc : |c-1| = d) :
        |Real.exp (-c) - Real.exp (-1)| < ε/2 := by
      simpa only [Real.dist_eq] using near (x := c) (by rw [Real.dist_eq,hc]; exact dr)
    have hp : |1+d-1| = d := by rw [add_sub_cancel_left,abs_of_pos hd]
    have hn : |1-d-1| = d := by rw [show 1-d-1 = -d by ring,abs_neg,abs_of_pos hd]
    let bad (i : ℕ) := if |(avg (i-1) : ℝ) - Real.log i| ≤ d * Real.log i
      then (0:ℝ) else 1
    have lo : Tendsto (fun n => freq (stat (1+d)) n - freq bad n) atTop
        (𝓝 (Real.exp (-(1+d)))) := by
      simpa only [sub_zero] using (hg (1+d) (hp.trans_lt ds)).sub (hm d hd)
    have up : Tendsto (fun n => freq (stat (1-d)) n + freq bad n) atTop
        (𝓝 (Real.exp (-(1-d)))) := by
      simpa only [add_zero] using (hg (1-d) (hn.trans_lt ds)).add (hm d hd)
    filter_upwards [Metric.tendsto_nhds.mp lo (ε/2) (half_pos he),
      Metric.tendsto_nhds.mp up (ε/2) (half_pos he)] with n hl hu
    have bounds (i : ℕ) (hi : i ∈ Icc 3 n) :
        stat (1+d) i - bad i ≤ (a i:ℝ) ∧ (a i:ℝ) ≤ stat (1-d) i + bad i := by
      unfold a
      simp only [rise i (mem_Icc.mp hi).1]
      unfold stat bad gap
      split_ifs <;> norm_num <;> try constructor
      all_goals nlinarith [le_abs_self ((avg (i-1):ℝ)-Real.log i),neg_le_abs ((avg (i-1):ℝ)-Real.log i)]
    have l : freq (stat (1+d)) n - freq bad n ≤ freq (fun i => a i) n := by
      unfold freq
      rw [← sub_div, ← sum_sub_distrib]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i h => (bounds i h).1) (by positivity)
    have u : freq (fun i => a i) n ≤ freq (stat (1-d)) n + freq bad n := by
      unfold freq
      rw [← add_div, ← sum_add_distrib]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i h => (bounds i h).2) (by positivity)
    rw [Real.dist_eq] at hl hu ⊢
    change |freq (fun i => a i) n - Real.exp (-1)| < ε
    rw [abs_lt] at hl hu ⊢
    constructor <;> linarith [(abs_lt.mp (close _ hp)).1,(abs_lt.mp (close _ hn)).2]
  · rw [Real.exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two

end
end OMA.R_oeis_a342877_R1
