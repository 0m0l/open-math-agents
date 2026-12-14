import OMAReductions.R_Erdos917_erdos_917_parts_ii_R2

/-!
# Real-analytic squeeze for Erdős Problem 917(ii)

We prove hypothesis `H3` of reduction `Erdos917.erdos_917.parts.ii.R2`: if for every
`ε > 0` we eventually have `(1/4 - ε) * n^2 ≤ f 6 n ≤ (1/4 + ε) * n^2`, then
`(fun n => (Erdos917.f 6 n : ℝ)) ~[atTop] (fun n => (n : ℝ)^2 / 4)`.

For any `c > 0`, instantiating the upper and lower hypotheses at `ε = c / 4` yields
`‖f 6 n - n^2 / 4‖ ≤ c * ‖n^2 / 4‖` eventually, which is the definition of `IsEquivalent`.
-/

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R2.H3 := by
  intro hUpper hLower
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < c / 4 := by linarith
  filter_upwards [hUpper (c / 4) hε, hLower (c / 4) hε] with n hU hL
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 2 / 4 by positivity), abs_le]
  constructor <;> linarith
