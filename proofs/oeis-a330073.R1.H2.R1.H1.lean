import OMAReductions.R_oeis_a330073_R1_H2_R1
import Mathlib

namespace R5A330073b

def symA (a b : ℕ) : ℕ := if b % 5 = 0 then a / 5 else 6 * a

def symB (a b : ℕ) : ℕ := if b % 5 = 0 then b / 5 else 6 * b - b % 5 + 5

theorem f_aff (c q b : ℕ) :
    OMA.S_oeis_a330073.f (5 * c * q + b) = symA (5 * c) b * q + symB (5 * c) b := by
  have e1 : 5 * c * q = 5 * (c * q) := Nat.mul_assoc 5 c q
  have e3 : 5 * c / 5 = c := Nat.mul_div_cancel_left c (by decide)
  unfold OMA.S_oeis_a330073.f symA symB
  by_cases h : b % 5 = 0
  · simp only [if_pos h, if_pos (show (5 * c * q + b) % 5 = 0 by omega)]
    rw [e3, e1]
    generalize c * q = m
    omega
  · simp only [if_neg h, if_neg (show ¬ (5 * c * q + b) % 5 = 0 by omega)]
    have e2 : 6 * (5 * c) * q = 30 * (c * q) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc 6 5]
    rw [e2, e1]
    generalize c * q = m
    omega

def desc (a0 b0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ a0) && decide (b < b0)
  | k + 1, a, b => (decide (a ≤ a0) && decide (b < b0)) ||
      (Nat.beq (a % 5) 0 && desc a0 b0 k (symA a b) (symB a b))

theorem base (a0 b0 a b q : ℕ) (h1 : a ≤ a0) (h2 : b < b0) :
    ∃ j, OMA.S_oeis_a330073.f^[j] (a * q + b) < a0 * q + b0 :=
  ⟨0, by
    show a * q + b < a0 * q + b0
    have := Nat.mul_le_mul_right q h1
    omega⟩

theorem desc_spec (a0 b0 : ℕ) : ∀ k a b, desc a0 b0 k a b = true →
    ∀ q, ∃ j, OMA.S_oeis_a330073.f^[j] (a * q + b) < a0 * q + b0 := by
  intro k
  induction k with
  | zero =>
    intro a b h q
    simp only [desc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact base a0 b0 a b q h.1 h.2
  | succ k ih =>
    intro a b h q
    simp only [desc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h5, h⟩
    · exact base a0 b0 a b q h.1 h.2
    · have h5' : a % 5 = 0 := Nat.eq_of_beq_eq_true h5
      have ha : 5 * (a / 5) = a := by omega
      have hf : OMA.S_oeis_a330073.f (a * q + b) = symA a b * q + symB a b := by
        have := f_aff (a / 5) q b
        rw [ha] at this
        exact this
      obtain ⟨j, hj⟩ := ih (symA a b) (symB a b) h q
      refine ⟨j + 1, ?_⟩
      show OMA.S_oeis_a330073.f^[j] (OMA.S_oeis_a330073.f (a * q + b)) < a0 * q + b0
      rw [hf]
      exact hj

def L : List ℕ := [2, 22, 42, 47, 57, 77, 97, 132, 167, 177, 182, 247, 252, 297, 317, 332, 352, 372, 382, 392, 407, 427, 442, 452, 457, 522, 592, 627, 642, 647, 657, 667, 682, 702, 717, 722, 727, 757, 797, 847, 917, 922, 927, 932, 942, 957, 977, 997, 1002, 1017, 1032, 1052, 1122, 1132, 1192, 1202, 1207, 1217, 1252, 1272, 1292, 1307, 1327, 1347, 1382, 1392, 1397, 1407, 1467, 1477, 1547, 1567, 1582, 1597, 1602, 1622, 1642, 1657, 1667, 1672, 1677, 1682, 1752, 1802, 1842, 1872, 1877, 1882, 1897, 1917, 1932, 1942, 1952, 1957, 1972, 2007, 2077, 2142, 2147, 2157, 2172, 2192, 2207, 2217, 2227, 2247, 2267, 2282, 2302, 2347, 2352, 2417, 2422, 2432, 2467, 2502, 2522, 2542, 2552, 2557, 2577, 2597, 2622, 2627, 2632, 2692, 2707, 2757, 2797, 2817, 2827, 2832, 2852, 2872, 2892, 2897, 2907, 2927, 2967, 3017, 3032, 3092, 3097, 3102]

theorem all_desc : L.all (fun r => desc 3125 r 9 3125 r) = true := by decide +kernel

end R5A330073b

theorem OMA.solution : OMA.R_oeis_a330073_R1_H2_R1.H1 := by
  intro y _ _ hmem
  have hr := List.all_eq_true.mp R5A330073b.all_desc (y % 3125) hmem
  obtain ⟨j, hj⟩ := R5A330073b.desc_spec 3125 (y % 3125) 9 3125 (y % 3125) hr (y / 3125)
  have hy : 3125 * (y / 3125) + y % 3125 = y := Nat.div_add_mod y 3125
  rw [hy] at hj
  exact ⟨j, hj⟩
