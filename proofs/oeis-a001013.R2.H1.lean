import OMAReductions.R_oeis_a001013_R2
import Mathlib

/-! If `k - 1 ∈ s` then `s = (k - 1) ::ₘ t`, and cancelling `(k - 1)!` from `k! = (k-1)! * ∏ t!`
gives `k = ∏ t!`, so `k` is Jordan-Polya with witness `t`. -/

open scoped Nat

theorem OMA.solution : OMA.R_oeis_a001013_R2.H1 := by
  intro k s hk hs hprod hmem
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
  refine ⟨t, fun j hj => (hs j (Multiset.mem_cons_of_mem hj)).1, ?_⟩
  rw [Multiset.map_cons, Multiset.prod_cons] at hprod
  have hk' : k ! = (k - 1) ! * k := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Nat.factorial_succ, show k - 1 + 1 = k by omega, mul_comm]
  rw [hk'] at hprod
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hprod
