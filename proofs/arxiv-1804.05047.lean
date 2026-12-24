import OMAStatements.S_arxiv_1804_05047
import Mathlib


theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05047.main := by
  intro q a hq
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  constructor
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (q : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (q : ℚ) ^ i ≠ 0 := by positivity
    rw [div_eq_iff (mul_ne_zero h1 h2)]
    ring
  · induction a with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      ring
