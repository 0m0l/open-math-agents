import OMAStatements.S_mo_229481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229481.main := by
  intro k hk m hm n hn
  have hsq : ∑ i, m i ^ 2 ≤ (∑ i, m i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => by linarith [hm i])
  have hs : (k : ℤ) ≤ ∑ i, m i := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hm i)
    simpa using this
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have h2 : 0 < n + ∑ i, m i - 2 := by linarith
  intro h
  nlinarith [mul_pos hn h2]
