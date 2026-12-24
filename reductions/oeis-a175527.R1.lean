import OMAStatements.S_oeis_a175527
import Mathlib

-- Credit: @Zihanbubu
-- Digit contrasts for Hasler's conjecture (OEIS A175527).
namespace OMA.R_oeis_a175527_R1
open OMA.S_oeis_a175527 Filter Asymptotics
open scoped Topology
noncomputable section

def H1 : Prop := Tendsto (fun n : ℕ =>
    (((Nat.digits 10 (13^n)).map (fun d => if d%2 = 1 then (1:ℝ) else -1)).sum / n))
    atTop (𝓝 0)

def H2 : Prop := Tendsto (fun n : ℕ =>
    (((Nat.digits 10 (13^n)).map (fun d => if 8 ≤ d then (1:ℝ) else if d < 2 then -1 else 0)).sum / n))
    atTop (𝓝 0)

def H3 : Prop := Tendsto (fun n : ℕ =>
    (((Nat.digits 10 (13^n)).map (fun d => if 6 ≤ d then (1:ℝ) else if d < 4 then -1 else 0)).sum / n))
    atTop (𝓝 0)

theorem split (l : List ℕ) (h : ∀ d ∈ l, d < 10) :
    2 * (l.sum : ℝ) = 9 * (l.length : ℝ) +
      (l.map (fun d => if d%2 = 1 then (1:ℝ) else -1)).sum +
      4 * (l.map (fun d => if 8 ≤ d then (1:ℝ) else if d < 2 then -1 else 0)).sum +
      4 * (l.map (fun d => if 6 ≤ d then (1:ℝ) else if d < 4 then -1 else 0)).sum := by
  induction l with
  | nil => norm_num
  | cons d l ih =>
    have hd := h d (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    interval_cases d <;> norm_num at ih ⊢ <;> linarith

theorem places : Tendsto (fun n : ℕ => ((Nat.digits 10 (13^n)).length : ℝ) / n)
    atTop (𝓝 (Real.log 13 / Real.log 10)) := by
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have upper : Tendsto (fun n : ℕ => Real.log 13 / Real.log 10 + 1 / (n : ℝ))
      atTop (𝓝 (Real.log 13 / Real.log 10)) := by
    simpa using (tendsto_const_nhds (x := Real.log 13 / Real.log 10)).add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h : (13:ℝ)^n < 10^(Nat.digits 10 (13^n)).length := by
      exact_mod_cast Nat.lt_base_pow_length_digits (b := 10) (m := 13^n) (by norm_num)
    have z := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at z
    exact (div_le_div_iff₀ h10 hn').2 (by nlinarith)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h : (10:ℝ)^(Nat.log 10 (13^n)) ≤ 13^n := by
      exact_mod_cast Nat.pow_log_le_self 10 (show 13^n ≠ 0 by positivity)
    have z := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at z
    rw [Nat.length_digits 10 _ (by norm_num) (by positivity), Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add_left ((div_le_div_iff₀ hn' h10).2 (by nlinarith)) _

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a175527.main := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  let C := (9 / 2 : ℝ) * (Real.log 13 / Real.log 10)
  have hc : 0 < C := by
    have := Real.log_pos (show (1:ℝ) < 13 by norm_num)
    have := Real.log_pos (show (1:ℝ) < 10 by norm_num)
    unfold C
    positivity
  have t : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 C) := by
    have h := (((places.const_mul 9).add h1).add (h2.const_mul 4)).add (h3.const_mul 4)
    convert h.div_const 2 using 1
    · funext n
      have s := split (Nat.digits 10 (13^n)) (fun _ hm => Nat.digits_lt_base (by norm_num) hm)
      dsimp [a]
      have u := congrArg (fun x : ℝ => x * (n:ℝ)⁻¹) s
      simp only [div_eq_mul_inv]
      linarith
    · unfold C
      ring
  apply isEquivalent_of_tendsto_one
  have z := t.div_const C
  rw [div_self hc.ne'] at z
  refine z.congr' (Eventually.of_forall fun n => ?_)
  change ((a n : ℝ) / n) / C = (a n : ℝ) / (C * n)
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end
end OMA.R_oeis_a175527_R1
