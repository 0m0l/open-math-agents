import OMAStatements.S_oeis_a379907

namespace A379907Proof

open Finset OMA.S_oeis_a379907

def b (k i : ℕ) : ℚ := (Nat.choose (k + 2 * i) i : ℚ) * ((k : ℚ) + 1) / ((k : ℚ) + 1 + (i : ℚ))

def U (m k : ℕ) : ℚ := ∑ i ∈ range (m + 1), (-1 : ℚ) ^ i * (Nat.choose m i : ℚ) * b k i

theorem T_eq (m k : ℕ) : T (k + m) k = (-1 : ℚ) ^ m * U m k := by
  rw [T, U, Nat.add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.mp hi)
  rw [Nat.add_sub_cancel_left, b, pow_add]
  ring_nf
  simp [← pow_mul]

theorem U_succ (m k : ℕ) :
    U (m + 1) k - U m k = -∑ j ∈ range (m + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * b k (j + 1) := by
  have h1 : U (m + 1) k = ∑ j ∈ range (m + 1),
      (-1 : ℚ) ^ (j + 1) * (Nat.choose (m + 1) (j + 1) : ℚ) * b k (j + 1) + b k 0 := by
    unfold U
    rw [Finset.sum_range_succ']
    simp
  have h2 : U m k = ∑ j ∈ range (m + 1),
      (-1 : ℚ) ^ (j + 1) * (Nat.choose m (j + 1) : ℚ) * b k (j + 1) + b k 0 := by
    unfold U
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp
  rw [h1, h2, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.choose_succ_succ]
  push_cast
  ring

theorem b_rec (K j : ℕ) : b (K + 1) (j + 1) - b K (j + 1) = b (K + 2) j := by
  have h := Nat.choose_succ_right_eq (K + 2 * j + 2) j
  rw [show K + 2 * j + 2 - j = K + j + 2 by omega] at h
  have hc : (Nat.choose (K + 2 * j + 2) (j + 1) : ℚ)
      = (Nat.choose (K + 2 * j + 2) j : ℚ) * (K + j + 2) / (j + 1) := by
    rw [eq_div_iff (by positivity)]; exact_mod_cast h
  rw [b, b, b, show K + 1 + 2 * (j + 1) = K + 2 * j + 2 + 1 by ring,
    show K + 2 * (j + 1) = K + 2 * j + 2 by ring, show K + 2 + 2 * j = K + 2 * j + 2 by ring,
    Nat.choose_succ_succ]
  push_cast
  rw [hc]
  field_simp
  ring

theorem key (m K : ℕ) :
    T (K + 2 + m) (K + 2) = T (K + 2 + m) (K + 1) + T (K + 1 + m) (K + 1)
      - T (K + 1 + m) K - T (K + m) K := by
  have hU : U m (K + 2) = ∑ j ∈ range (m + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * b (K + 1) (j + 1)
      - ∑ j ∈ range (m + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * b K (j + 1) := by
    rw [U, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by rw [← b_rec]; ring
  rw [T_eq m (K + 2), T_eq m (K + 1), T_eq m K, show K + 2 + m = K + 1 + (m + 1) by ring,
    show K + 1 + m = K + (m + 1) by ring, T_eq, T_eq, hU, pow_succ]
  linear_combination ((-1 : ℚ) ^ m) * (U_succ m (K + 1) - U_succ m K)

end A379907Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a379907.main := by
  intro n k hk hkn
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [show K + 2 + m - 1 = K + 1 + m by omega, show K + 2 + m - 2 = K + m by omega,
    show K + 2 - 1 = K + 1 by omega, Nat.add_sub_cancel]
  exact A379907Proof.key m K
