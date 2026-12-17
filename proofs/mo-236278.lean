import OMAStatements.S_mo_236278
import Mathlib

/-!
Choose n with C / t < n. Then C < n * t < (n + 1) * t < (n + 1) * t + 1 ≤ exp ((n + 1) * t).
-/

theorem OMA.solution : type_of% @OMA.S_mo_236278.main := by
  intro t ht C
  obtain ⟨n, hn⟩ := exists_nat_gt (C / t)
  refine ⟨n, ?_⟩
  have h1 : C < (n : ℝ) * t := (div_lt_iff₀ ht).1 hn
  have h2 := Real.add_one_le_exp (((n : ℝ) + 1) * t)
  nlinarith
