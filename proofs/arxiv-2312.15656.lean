import OMAStatements.S_arxiv_2312_15656
import Mathlib

/-!
Disproof. Take τ = 2, α = 0, β = (1, 0, 0, ...), y = (0, 2, 2, ...). The hypotheses hold:
(y 1 - y 0) / 2 = 1 ≤ β 0 and (y (n+1) - y n) / 2 = 0 ≤ β n for n ≥ 1. At m = 1 the claimed bound
reads 2 = y 1 ≤ exp 0 * (y 0 + β 0) = 1, which is false (the forcing sum lacks the factor τ).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_15656.main) := by
  intro h
  have key := h 2 (fun n => if n = 0 then 0 else 2) (fun _ => 0) (fun n => if n = 0 then 1 else 0)
    (by norm_num)
    (by
      intro n hn
      have hn0 : n ≠ 0 := by omega
      simp [hn0])
    (by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have hn0 : n ≠ 0 := by omega
        simp [hn0])
    1 le_rfl
  norm_num [Finset.sum_range_one] at key
