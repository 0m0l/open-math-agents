import OMAReductions.R_oeis_a111081_R1

/-!
# A111081: comparing growth rates of length and discrepancy

Credit: @Zihanbubu. Source: https://oeis.org/A111081.
The one-step length bound is due to @sturdy4days in #170729.
Iterating it from the actual tenth generation gives an explicit lower
envelope. It suffices for the raw signed count difference to grow at any
strictly smaller exponential rate. This would even give absolute convergence.
-/

namespace OMA.R_oeis_a111081_R1_H2_R1

open OMA.S_oeis_a111081 Filter Topology

def H1 : Prop :=
  ∀ m : ℕ, 38 * (55 / 38 : ℝ)^m ≤ ((generation (m+10)).length : ℝ)

def H2 : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 55 / 38 ∧ ∀ m : ℕ,
    |((generation (m+10)).count 2 : ℝ) - ((generation (m+10)).count 1 : ℝ)| ≤ C * r^m

theorem length_floor : H1 := by
  intro m
  induction m with
  | zero =>
    have h : (generation 10).length = 38 := by decide
    rw [Nat.zero_add, h]
    norm_num
  | succ m ih =>
    have h := (KolakoskiBounds.generation_bounds (m+10) (by omega)).2.1
    have h' : 55 * ((generation (m+10)).length : ℝ) ≤
        38 * ((generation (m+10+1)).length : ℝ) := by exact_mod_cast h
    rw [show m.succ + 10 = m + 10 + 1 by omega, pow_succ]
    linarith

theorem main : H1 → H2 → OMA.R_oeis_a111081_R1.H2 := by
  intro growth disc
  obtain ⟨C, r, hc, hr, hr', h⟩ := disc
  let b (k : ℕ) : ℝ := (((generation k).count 2 : ℝ) - ((generation k).count 1 : ℝ)) /
      (3 * ((generation k).length : ℝ))
  have geo : Summable (fun m : ℕ => C * (r / (55/38)) ^ m) :=
    (summable_geometric_of_lt_one (show 0 ≤ r / (55/38) by positivity)
      (by rw [div_lt_one (by norm_num : (0:ℝ) < 55/38)]; exact hr')).mul_left C
  have total : Summable b := by
    apply (summable_nat_add_iff 10).mp
    refine Summable.of_norm_bounded geo (fun m => ?_)
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg
        (show 0 ≤ 3 * ((generation (m+10)).length : ℝ) by positivity),
      div_pow, ← mul_div_assoc]
    exact div_le_div₀ (by positivity) (h m) (by positivity)
      (by linarith [growth m, show (0:ℝ) ≤ (55/38)^m by positivity])
  exact ⟨_, total.hasSum.tendsto_sum_nat⟩

end OMA.R_oeis_a111081_R1_H2_R1
