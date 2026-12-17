import OMAReductions.R_oeis_a000961_R2_H2_R4
import Mathlib

open Finset in
theorem OMA.a000961_prod_le (T : Finset ℕ) (hT : ∀ r ∈ T, 1 ≤ r) :
    (∏ r ∈ T, (r : ℤ)) ≤ (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ r ∈ s, 1 ≤ r := fun r hr => hT r (mem_insert_of_mem hr)
    have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast hT a (mem_insert_self a s)
    have ih := ih hs
    have hsum : ∑ r ∈ insert a s, ∏ q ∈ (insert a s).erase r, (q : ℤ)
        = (∏ q ∈ s, (q : ℤ)) + a * ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ) := by
      rw [sum_insert ha, erase_insert ha, mul_sum]
      congr 1
      refine sum_congr rfl fun r hr => ?_
      have hne : a ≠ r := fun h => ha (h ▸ hr)
      rw [erase_insert_of_ne hne, prod_insert (fun h => ha (mem_of_mem_erase h))]
    have hS : 0 ≤ ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ) :=
      sum_nonneg fun r _ => prod_nonneg fun q _ => by positivity
    rw [hsum, prod_insert ha, prod_insert ha]
    nlinarith

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R4.H2 := by
  intro T _ hT
  exact OMA.a000961_prod_le T fun r hr => (hT r hr).1.one_lt.le
