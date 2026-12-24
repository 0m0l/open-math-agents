import OMAStatements.S_oeis_a161847
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A161847. Use counts strictly below endpoints so ranks are exact.
namespace OMA.R_oeis_a161847_R1
open OMA.S_oeis_a161847 Filter
open scoped Topology Classical
noncomputable section

/-- Mass in a single deterministic window, normalized by n. -/
def H1 : Prop :=
  let A (n : ℕ) := prime (n^2) + 4*prime n
  let C (m : ℕ) := (Nat.count Nat.Prime m : ℝ)
  Tendsto (fun n : ℕ => (C (A n) - C (prime (n^2))) / n) atTop (𝓝 2)

/-- No macroscopic interval abutting the anchor on either side
has vanishing normalized prime mass. No asymptotic constant is required. -/
def H2 : Prop :=
  let A (n : ℕ) := prime (n^2) + 4*prime n
  let C (m : ℕ) := (Nat.count Nat.Prime m : ℝ)
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    ε * prime n ≤ |(m:ℝ) - A n| → δ * n ≤ |C m - C (A n)|

lemma rank (k : ℕ) (h : 0 < k) :
    (Nat.count Nat.Prime (prime k) : ℝ) = (k:ℝ)-1 := by
  rw [prime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
    Nat.cast_sub h,Nat.cast_one]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a161847.main := by
  intro mass thickness
  let A (n : ℕ) := prime (n^2) + 4*prime n
  let C (m : ℕ) := (Nat.count Nat.Prime m : ℝ)
  let B (n : ℕ) := prime ((n+1)^2)
  have gap : Tendsto (fun n : ℕ => (C (B n) - C (prime (n^2))) / n) atTop (𝓝 2) := by
    have inv := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
    have t := (tendsto_const_nhds (x:=(2:ℝ))).add inv
    rw [add_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.inv_apply]
    unfold C B
    rw [rank _ (by positivity),rank _ (by positivity)]
    push_cast
    field_simp
    ring
  have small : Tendsto (fun n : ℕ => (C (B n) - C (A n))/n) atTop (𝓝 0) := by
    have t := gap.sub (show Tendsto (fun n : ℕ => (C (A n) - C (prime (n^2))) / n)
      atTop (𝓝 2) from mass)
    rw [sub_self] at t
    apply t.congr'
    filter_upwards with n
    ring
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hd,h⟩ := thickness ε he
  filter_upwards [eventually_gt_atTop 0,h, Metric.tendsto_nhds.mp small δ hd] with n hn low hδ
  have np : (0:ℝ) < n := by positivity
  have pp : (0:ℝ) < prime n := by
    exact_mod_cast (show Nat.Prime (prime n) from
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos np,div_lt_iff₀ np] at hδ
  have near : |(B n:ℝ) - A n| < ε * prime n :=
    lt_of_not_ge (fun hfar => hδ.not_ge (low (B n) hfar))
  rw [Real.dist_eq,show ((B n:ℝ)-prime (n^2))/prime n-4 =
      ((B n:ℝ)-A n)/prime n by
    unfold A
    push_cast
    field_simp
    ring,abs_div,abs_of_pos pp,div_lt_iff₀ pp]
  exact near

end
end OMA.R_oeis_a161847_R1
