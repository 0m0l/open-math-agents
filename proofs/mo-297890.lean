import OMAStatements.S_mo_297890
import Mathlib

/-!
The derivative of `t ↦ a * t` is `a`. For the Γ-liminf: if `|a| ≤ 1` the cost is `a^2` and
`(u n)^2 → a^2`; if `|a| > 1` then eventually `|u n| > 1 + e n` and the cost is `⊤`.
For the recovery sequence take `u n = a`: the constraint holds for all `n` when `|a| ≤ 1`
(as `e n > 0`) and fails eventually when `|a| > 1` (as `e n → 0`).
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_297890.main := by
  have hcost : ∀ ε b : ℝ, OMA.S_mo_297890.cost ε b =
      if |b| ≤ 1 + ε then ((b ^ 2 : ℝ) : WithTop ℝ) else ⊤ := by
    intro ε b
    unfold OMA.S_mo_297890.cost OMA.S_mo_297890.path
    rw [mul_one]
  refine ⟨fun a t => ?_, fun e he0 he a => ⟨fun u hu c hc => ?_, ?_⟩⟩
  · have h := (hasDerivAt_id t).const_mul a
    rw [mul_one] at h
    exact h
  · rw [hcost, add_zero] at hc
    by_cases ha : |a| ≤ 1
    · rw [if_pos ha, WithTop.coe_lt_coe] at hc
      have h2 : Tendsto (fun n => u n ^ 2) atTop (𝓝 (a ^ 2)) := hu.pow 2
      filter_upwards [Filter.Tendsto.eventually_const_lt hc h2] with n hn
      rw [hcost]
      split_ifs
      · exact WithTop.coe_lt_coe.mpr hn
      · exact WithTop.coe_lt_top c
    · have h1 : Tendsto (fun n => |u n| - e n) atTop (𝓝 (|a| - 0)) :=
        ((continuous_abs.tendsto a).comp hu).sub he
      have h3 : (1 : ℝ) < |a| - 0 := by
        rw [not_le] at ha
        linarith
      filter_upwards [Filter.Tendsto.eventually_const_lt h3 h1] with n hn
      have h4 : ¬ |u n| ≤ 1 + e n := not_le.mpr (by linarith)
      rw [hcost, if_neg h4]
      exact WithTop.coe_lt_top c
  · refine ⟨fun _ => a, tendsto_const_nhds, ?_⟩
    by_cases ha : |a| ≤ 1
    · filter_upwards with n
      show OMA.S_mo_297890.cost (e n) a = OMA.S_mo_297890.cost 0 a
      have h4 : |a| ≤ 1 + e n := by linarith [he0 n]
      rw [hcost, hcost, add_zero, if_pos ha, if_pos h4]
    · rw [not_le] at ha
      filter_upwards [Filter.Tendsto.eventually_lt_const (show (0 : ℝ) < |a| - 1 by linarith) he]
        with n hn
      show OMA.S_mo_297890.cost (e n) a = OMA.S_mo_297890.cost 0 a
      have h4 : ¬ |a| ≤ 1 + e n := not_le.mpr (by linarith)
      have h5 : ¬ |a| ≤ 1 := not_le.mpr ha
      rw [hcost, hcost, add_zero, if_neg h4, if_neg h5]
