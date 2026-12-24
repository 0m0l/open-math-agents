import OMAReductions.R_mo_435208_R1_H1_R1_H1_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, by induction on m. Write L m for the left side and
-- B m for the product of the odd numbers below 2m. Splitting off the first and the last
-- factor of L m shows that L (m + 1) * (2m + 2) = L m * (4m + 2) * (4m + 4), and B satisfies
-- the matching recurrence, so cancelling 2m + 2 gives the claim.

theorem OMA.solution : OMA.R_mo_435208_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_mo_435208_R1_H1_R1_H1_R1.H1
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : ∏ i ∈ Finset.range (m + 1), (2 * m + 1 + (2 * i + 1)) =
        (∏ i ∈ Finset.range m, (2 * m + 1 + (2 * (i + 1) + 1))) * (2 * m + 1 + (2 * 0 + 1)) :=
      Finset.prod_range_succ' (fun i => 2 * m + 1 + (2 * i + 1)) m
    have e2 : ∏ i ∈ Finset.range (m + 1), (2 * m + 1 + (2 * i + 1)) =
        (∏ i ∈ Finset.range m, (2 * m + 1 + (2 * i + 1))) * (2 * m + 1 + (2 * m + 1)) :=
      Finset.prod_range_succ (fun i => 2 * m + 1 + (2 * i + 1)) m
    have e3 : ∏ i ∈ Finset.range (m + 1), (2 * (m + 1) + 1 + (2 * i + 1)) =
        (∏ i ∈ Finset.range m, (2 * (m + 1) + 1 + (2 * i + 1))) * (2 * (m + 1) + 1 + (2 * m + 1)) :=
      Finset.prod_range_succ (fun i => 2 * (m + 1) + 1 + (2 * i + 1)) m
    have e4 : ∏ i ∈ Finset.range m, (2 * (m + 1) + 1 + (2 * i + 1)) =
        ∏ i ∈ Finset.range m, (2 * m + 1 + (2 * (i + 1) + 1)) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    have r1 : ∏ i ∈ Finset.range (m + 1), (2 * i + 1) =
        (∏ i ∈ Finset.range m, (2 * i + 1)) * (2 * m + 1) :=
      Finset.prod_range_succ (fun i => 2 * i + 1) m
    have key := e1.symm.trans e2
    rw [e3, e4, r1]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * m + 2 by omega)
    calc (∏ i ∈ Finset.range m, (2 * m + 1 + (2 * (i + 1) + 1))) * (2 * (m + 1) + 1 + (2 * m + 1)) *
          (2 * m + 2)
        = (∏ i ∈ Finset.range m, (2 * m + 1 + (2 * (i + 1) + 1))) * (2 * m + 1 + (2 * 0 + 1)) *
          (4 * m + 4) := by ring
      _ = (∏ i ∈ Finset.range m, (2 * m + 1 + (2 * i + 1))) * (2 * m + 1 + (2 * m + 1)) *
          (4 * m + 4) := by rw [key]
      _ = 2 ^ (2 * m) * (∏ i ∈ Finset.range m, (2 * i + 1)) * (2 * m + 1 + (2 * m + 1)) *
          (4 * m + 4) := by rw [ih]
      _ = 2 ^ (2 * (m + 1)) * ((∏ i ∈ Finset.range m, (2 * i + 1)) * (2 * m + 1)) * (2 * m + 2) := by
          ring
