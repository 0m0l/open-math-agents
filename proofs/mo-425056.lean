import OMAStatements.S_mo_425056
import Mathlib

namespace OMA.MO425056

def U (K n : ℕ) : ℕ := ∑ k ∈ Finset.range (K - n + 1), (K + 1).choose (K - n - k)

theorem U_eq (N m : ℕ) : ∑ k ∈ Finset.range (m + 1), N.choose (m - k) =
    ∑ i ∈ Finset.range (m + 1), N.choose i := by
  have h := Finset.sum_range_reflect (fun i => N.choose i) (m + 1)
  simpa using h

theorem V_succ (N m : ℕ) : ∑ i ∈ Finset.range (m + 2), (N + 1).choose i =
    ∑ i ∈ Finset.range (m + 2), N.choose i + ∑ i ∈ Finset.range (m + 1), N.choose i := by
  rw [Finset.sum_range_succ' (fun i => (N + 1).choose i) (m + 1),
    Finset.sum_range_succ' (fun i => N.choose i) (m + 1)]
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right, Finset.sum_add_distrib]
  ring

theorem U_succ (K n : ℕ) (hn : n ≤ K) : U (K + 1) n = 2 * U K n + (K + 1).choose n := by
  unfold U
  rw [U_eq (K + 1 + 1) (K + 1 - n), U_eq (K + 1) (K - n)]
  obtain ⟨m, rfl⟩ : ∃ m, K = n + m := ⟨K - n, by omega⟩
  have e1 : n + m + 1 - n = m + 1 := by omega
  have e2 : n + m - n = m := by omega
  rw [e1, e2]
  show ∑ i ∈ Finset.range (m + 2), (n + m + 1 + 1).choose i =
    2 * ∑ i ∈ Finset.range (m + 1), (n + m + 1).choose i + (n + m + 1).choose n
  rw [V_succ (n + m + 1) m, Finset.sum_range_succ (fun i => (n + m + 1).choose i) (m + 1)]
  have e3 : (n + m + 1).choose (m + 1) = (n + m + 1).choose n := by
    have h := Nat.choose_symm (by omega : n ≤ n + m + 1)
    rw [show n + m + 1 - n = m + 1 by omega] at h
    exact h
  rw [e3]
  ring

theorem U_self (K : ℕ) : U (K + 1) (K + 1) = 1 := by
  simp [U]

theorem key (c : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ Finset.range (K + 1), (1 / (2:ℂ) ^ (n + 1)) *
        ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℂ) * c k) =
      (1 / (2:ℂ) ^ (K + 1)) * ∑ n ∈ Finset.range (K + 1), c n * (U K n : ℂ) := by
  induction K with
  | zero => simp [U]
  | succ K ih =>
    have hA := Finset.sum_range_succ (fun n => (1 / (2:ℂ) ^ (n + 1)) *
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℂ) * c k)) (K + 1)
    have hD := Finset.sum_range_succ (fun n => c n * (U (K + 1) n : ℂ)) (K + 1)
    have hB := Finset.sum_range_succ (fun k => ((K + 1).choose k : ℂ) * c k) (K + 1)
    have h1 : ∑ n ∈ Finset.range (K + 1), c n * (U (K + 1) n : ℂ) =
        2 * ∑ n ∈ Finset.range (K + 1), c n * (U K n : ℂ) +
          ∑ n ∈ Finset.range (K + 1), ((K + 1).choose n : ℂ) * c n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ K := by
        have := Finset.mem_range.mp hn
        omega
      rw [U_succ K n hn']
      push_cast
      ring
    have h3 : (2:ℂ) ^ (K + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [hA, ih, hD, h1, hB, U_self, Nat.choose_self, pow_succ (2:ℂ) (K + 1)]
    simp only [Nat.cast_one]
    field_simp
    ring

end OMA.MO425056

open OMA.S_mo_425056 OMA.MO425056 in
theorem OMA.solution : type_of% @OMA.S_mo_425056.main := by
  intro K s
  unfold formula1 formula3
  rw [mul_assoc]
  congr 1
  have h := key (fun n : ℕ => (-1 : ℂ) ^ n / ((n:ℂ) + 1) ^ s) K
  simp only [U, Nat.cast_sum] at h
  simp only [mul_div_assoc]
  exact h
