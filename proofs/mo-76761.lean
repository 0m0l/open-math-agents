import OMAStatements.S_mo_76761
import Mathlib

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_76761.main := by
  rintro ⟨steps, trace, h0, hstep, hfin, C, hC, hev⟩
  have hlen : ∀ n t, (trace n t).length ≤ t := by
    intro n t
    induction t with
    | zero => simp [h0]
    | succ t ih => have := hstep n t; omega
  have hsteps : ∀ n, n ≤ steps n := fun n => by have := hlen n (steps n); rw [(hfin n).1] at this; exact this
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 := hll.eventually_gt_atTop C
  have h2 := eventually_gt_atTop (0 : ℕ)
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev.and (h1.and h2)).exists
  have hLpos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans hC hn2
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn3
  have hs : (n : ℝ) ≤ steps n := by exact_mod_cast hsteps n
  have : C * ((n : ℝ) / Real.log (Real.log (n : ℝ))) < n := by
    rw [mul_div_assoc', div_lt_iff₀ hLpos]
    nlinarith
  linarith
