import OMAReductions.R_oeis_a254617_R1
import Mathlib

namespace A254617Small

open Finset OMA.S_oeis_a254617

def T (x : ℕ) : ℕ := x * (x + 1) / 2
def Pp (y : ℕ) : ℕ := y * (3 * y + 1) / 2
def Q (z : ℕ) : ℕ := z * (3 * z - 1) / 2

def B : ℕ := ((List.range 62).map (fun z => 2 ^ Q z)).sum

def qc (r : ℕ) : ℕ := ∑ z ∈ range 62, if Q z = r then 1 else 0

def qb (r : ℕ) : ℕ := if B.testBit r then 1 else 0

theorem qcA : ∀ r < 1000, qc r = qb r := by decide +kernel
theorem qcB : ∀ r < 1000, qc (r + 1000) = qb (r + 1000) := by decide +kernel
theorem qcC : ∀ r < 1000, qc (r + 2000) = qb (r + 2000) := by decide +kernel
theorem qcD : ∀ r < 1000, qc (r + 3000) = qb (r + 3000) := by decide +kernel
theorem qcE : ∀ r < 1000, qc (r + 4000) = qb (r + 4000) := by decide +kernel
theorem qcF : ∀ r < 663, qc (r + 5000) = qb (r + 5000) := by decide +kernel

theorem qc_eq (r : ℕ) (hr : r < 5663) : qc r = qb r := by
  rcases (by omega : r < 1000 ∨ (1000 ≤ r ∧ r < 2000) ∨ (2000 ≤ r ∧ r < 3000) ∨
      (3000 ≤ r ∧ r < 4000) ∨ (4000 ≤ r ∧ r < 5000) ∨ (5000 ≤ r ∧ r < 5663)) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact qcA r h
  · obtain ⟨w, rfl⟩ : ∃ w, r = w + 1000 := ⟨r - 1000, by omega⟩
    exact qcB w (by omega)
  · obtain ⟨w, rfl⟩ : ∃ w, r = w + 2000 := ⟨r - 2000, by omega⟩
    exact qcC w (by omega)
  · obtain ⟨w, rfl⟩ : ∃ w, r = w + 3000 := ⟨r - 3000, by omega⟩
    exact qcD w (by omega)
  · obtain ⟨w, rfl⟩ : ∃ w, r = w + 4000 := ⟨r - 4000, by omega⟩
    exact qcE w (by omega)
  · obtain ⟨w, rfl⟩ : ∃ w, r = w + 5000 := ⟨r - 5000, by omega⟩
    exact qcF w (by omega)

def fast (m : ℕ) : ℕ :=
  ∑ x ∈ range 107, ∑ y ∈ range 62, if T x + Pp y ≤ m then qb (m - (T x + Pp y)) else 0

theorem bT (x m : ℕ) (h : x * (x + 1) / 2 ≤ m) (hm : m < 5663) : x < 107 ∧ x < m + 1 := by
  have key : x * (x + 1) < 2 * (m + 1) := by omega
  constructor
  · by_contra hx
    push_neg at hx
    nlinarith
  · by_contra hx
    push_neg at hx
    nlinarith

theorem bP (y m : ℕ) (h : y * (3 * y + 1) / 2 ≤ m) (hm : m < 5663) : y < 62 ∧ y < m + 1 := by
  have key : y * (3 * y + 1) < 2 * (m + 1) := by omega
  constructor
  · by_contra hy
    push_neg at hy
    nlinarith
  · by_contra hy
    push_neg at hy
    nlinarith

theorem bQ (z m : ℕ) (h : z * (3 * z - 1) / 2 ≤ m) (hm : m < 5663) : z < 62 ∧ z < m + 1 := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · omega
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  rw [show 3 * (w + 1) - 1 = 3 * w + 2 by omega] at h
  have key : (w + 1) * (3 * w + 2) < 2 * (m + 1) := by omega
  constructor
  · by_contra hw
    push_neg at hw
    nlinarith
  · by_contra hw
    push_neg at hw
    nlinarith

theorem inner (m x y : ℕ) (hm : m < 5663) :
    (∑ z ∈ range 62, if T x + Pp y + Q z = m then 1 else 0) =
      if T x + Pp y ≤ m then qb (m - (T x + Pp y)) else 0 := by
  split_ifs with h
  · rw [← qc_eq _ (by omega)]
    unfold qc
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : Q z = m - (T x + Pp y)
    · rw [if_pos (by omega), if_pos hz]
    · rw [if_neg (by omega), if_neg hz]
  · apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (by omega)]

theorem r_eq (m : ℕ) (hm : m < 5663) : r m = fast m := by
  unfold r
  have h1 : ((range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).filter
      (fun p : ℕ × ℕ × ℕ => p.1 * (p.1 + 1) / 2 + p.2.1 * (3 * p.2.1 + 1) / 2 +
        p.2.2 * (3 * p.2.2 - 1) / 2 = m)) =
      ((range 107 ×ˢ range 62 ×ˢ range 62).filter
      (fun p : ℕ × ℕ × ℕ => p.1 * (p.1 + 1) / 2 + p.2.1 * (3 * p.2.1 + 1) / 2 +
        p.2.2 * (3 * p.2.2 - 1) / 2 = m)) := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨⟨(bT x m (by omega) hm).1, (bP y m (by omega) hm).1, (bQ z m (by omega) hm).1⟩, h⟩
    · rintro ⟨-, h⟩
      exact ⟨⟨(bT x m (by omega) hm).2, (bP y m (by omega) hm).2, (bQ z m (by omega) hm).2⟩, h⟩
  rw [h1, Finset.card_filter, Finset.sum_product]
  unfold fast
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro y _
  exact inner m x y hm

def wit : List ℕ := [49, 1, 3, 20, 8, 15, 30, 22, 58, 48, 93, 78, 92, 148, 113, 127, 155, 198, 197, 323, 268, 272, 288, 345, 358, 338, 555, 568, 443, 498, 612, 547, 653, 730, 708, 687, 722, 778, 1002, 897, 1107, 1030, 1112, 1205, 1535, 1343, 1458, 1093, 1203, 1588, 1548, 1822, 1623, 2162, 2208, 1577, 1497, 1948, 2228, 2473, 2207, 2193, 2302, 2017, 2283, 2087, 2542, 2708, 2438, 2512, 3282, 3733, 3348, 2967, 3417, 2988, 3018, 3257, 4005, 3513, 3732, 3373, 3473, 4357, 3667, 4223, 4192, 5228, 4122, 4397, 4318, 4682, 4747, 5438, 5088, 5097, 4943, 5662, 5237, 5077]

theorem witA : ∀ n < 25, fast (wit.getD n 0) = n + 1 := by decide +kernel
theorem witB : ∀ n < 25, fast (wit.getD (n + 25) 0) = n + 26 := by decide +kernel
theorem witC : ∀ n < 25, fast (wit.getD (n + 50) 0) = n + 51 := by decide +kernel
theorem witD : ∀ n < 25, fast (wit.getD (n + 75) 0) = n + 76 := by decide +kernel
theorem witR : ∀ n < 100, 0 < wit.getD n 0 ∧ wit.getD n 0 < 5663 := by decide +kernel

theorem fast_wit (n : ℕ) (hn : n < 100) : fast (wit.getD n 0) = n + 1 := by
  rcases (by omega : n < 25 ∨ (25 ≤ n ∧ n < 50) ∨ (50 ≤ n ∧ n < 75) ∨ (75 ≤ n ∧ n < 100)) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact witA n h
  · obtain ⟨w, rfl⟩ : ∃ w, n = w + 25 := ⟨n - 25, by omega⟩
    exact witB w (by omega)
  · obtain ⟨w, rfl⟩ : ∃ w, n = w + 50 := ⟨n - 50, by omega⟩
    exact witC w (by omega)
  · obtain ⟨w, rfl⟩ : ∃ w, n = w + 75 := ⟨n - 75, by omega⟩
    exact witD w (by omega)

end A254617Small

theorem OMA.solution : OMA.R_oeis_a254617_R1.H1 := by
  intro n hle hpos
  obtain ⟨h0, h1⟩ := A254617Small.witR (n - 1) (by omega)
  refine ⟨A254617Small.wit.getD (n - 1) 0, h0, ?_⟩
  rw [A254617Small.r_eq _ h1, A254617Small.fast_wit (n - 1) (by omega)]
  omega
