import OMAReductions.R_Erdos396_erdos_396_R50
import Mathlib

-- Step Erdos396.erdos_396.R50.H1: hypothesis H1 of reduction Erdos396.erdos_396.R50

/-!
# Erdos396.erdos_396.R50.H1

The hockey-stick identity for falling factorials by induction on `N`
(`(N + 2)^{(k+2)} = (N + 1)^{(k+2)} + (k + 2) (N + 1)^{(k+1)}`), the mirror
`n^{(k+1)} = (n - k)^{\overline{k+1}}` (`Nat.add_descFactorial_eq_ascFactorial'`), the product identity
`(n - k) (n + 1)^{(k+1)} = (n + 1) n^{(k+1)}`, its factorization, and the rewrite of divisibility.
-/

namespace E396R50

open Finset in
theorem hockey (k : ℕ) : ∀ N : ℕ,
    (k + 2) * ∑ m ∈ Finset.Ico k (N + 1), m.descFactorial (k + 1) =
      (N + 1).descFactorial (k + 2) := by
  intro N
  induction N with
  | zero =>
    have hr : (0 + 1).descFactorial (k + 2) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hr, Finset.sum_eq_zero, mul_zero]
    intro m hm
    rw [Finset.mem_Ico] at hm
    exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  | succ N ih =>
    by_cases hk : k ≤ N + 1
    · rw [Finset.sum_Ico_succ_top hk, mul_add, ih]
      rw [Nat.descFactorial_succ (N + 1) (k + 1), Nat.succ_descFactorial_succ (N + 1) (k + 1)]
      rcases Nat.lt_or_ge N k with h | h
      · have h0 : (N + 1).descFactorial (k + 1) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [h0]
        ring
      · have e : N + 1 - (k + 1) + (k + 2) = N + 1 + 1 := by omega
        rw [← add_mul, e]
    · have h1 : Finset.Ico k (N + 1 + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      have h2 : (N + 1 + 1).descFactorial (k + 2) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h1, h2, Finset.sum_empty, mul_zero]

theorem mirror (k n : ℕ) (hkn : k < n) :
    n.descFactorial (k + 1) = (n - k).ascFactorial (k + 1) := by
  have h := Nat.add_descFactorial_eq_ascFactorial' (n - k) (k + 1)
  rw [show n - k + (k + 1) - 1 = n by omega] at h
  exact h

theorem prod_id (k n : ℕ) :
    (n - k) * (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial (k + 1) := by
  rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  ring

end E396R50

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R50.H1 := by
  refine ⟨fun k N => E396R50.hockey k N, fun k n hkn => ?_⟩
  refine ⟨E396R50.mirror k n hkn, E396R50.prod_id k n, fun p => ?_, ?_⟩
  · have hd0 : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have hd1 : (n + 1).descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have h := congrArg (fun x => x.factorization p) (E396R50.prod_id k n)
    rw [Nat.factorization_mul (by omega) hd1, Nat.factorization_mul (by omega) hd0,
      Finsupp.add_apply, Finsupp.add_apply] at h
    omega
  · rw [E396R50.mirror k n hkn]
