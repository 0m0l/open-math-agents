import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R2
import Mathlib

-- Finite check: Bool-valued Collatz step, residues mod 1024 enumerated per block of 1024, bounded descent search
-- (fuel 300) decided by the kernel in five chunks; soundness lemmas transfer back to collatzStep.

namespace OMA.P_CollatzR2H1

open CollatzConjecture

def L1 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239,
      251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543,
      559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839,
      859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

def L2 : List ℕ := [191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935,
      1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727,
      1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431,
      2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551,
      3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327,
      4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191,
      5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951,
      5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747,
      6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655,
      7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159]

def cs (x : ℕ) : ℕ := bif x % 2 == 0 then x / 2 else 3 * x + 1

theorem cs_eq (x : ℕ) : cs x = collatzStep x := by
  unfold cs collatzStep
  by_cases h : x % 2 = 0
  · have he : Even x := Nat.even_iff.mpr h
    simp [h, he]
  · have he : ¬ Even x := fun e => h (Nat.even_iff.mp e)
    have hb : (x % 2 == 0) = false := beq_false_of_ne h
    simp [hb, he]

def desc (n0 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x => Nat.blt x n0 || desc n0 fuel (cs x)

theorem desc_sound (n0 : ℕ) : ∀ fuel x, desc n0 fuel x = true → ∃ i, collatzStep^[i] x < n0 := by
  intro fuel
  induction fuel with
  | zero => intro x h; simp [desc] at h
  | succ fuel ih =>
    intro x h
    simp only [desc, Bool.or_eq_true, Nat.blt_eq] at h
    rcases h with hx | h
    · exact ⟨0, hx⟩
    · obtain ⟨i, hi⟩ := ih _ h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← cs_eq]
      exact hi

def chk (m : ℕ) : Bool :=
  !(Nat.ble 600000 m && Nat.blt m 645423) || L2.elem (m % 8192) || desc m 300 m

def allQ (q : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => L1.all (fun r => chk (1024 * q + r)) && allQ (q + 1) k

theorem allQ_sound : ∀ k q, allQ q k = true → ∀ q', q ≤ q' → q' < q + k →
    ∀ r ∈ L1, chk (1024 * q' + r) = true := by
  intro k
  induction k with
  | zero => intro q _ q' h1 h2; omega
  | succ k ih =>
    intro q h q' h1 h2
    simp only [allQ, Bool.and_eq_true, List.all_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (q + 1) h.2 q' (by omega) (by omega)

theorem chk_sound (m : ℕ) (h : chk m = true) (h1 : 600000 ≤ m) (h2 : m < 645423)
    (h3 : m % 8192 ∉ L2) : ∃ i, collatzStep^[i] m < m := by
  unfold chk at h
  have e1 : (Nat.ble 600000 m && Nat.blt m 645423) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  have e2 : L2.elem (m % 8192) = false := by
    cases hh : L2.elem (m % 8192)
    · rfl
    · exact absurd (List.elem_iff.mp hh) h3
  rw [e1, e2] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact desc_sound m 300 m h

theorem c0 : allQ 585 10 = true := by decide +kernel
theorem c1 : allQ 595 10 = true := by decide +kernel
theorem c2 : allQ 605 10 = true := by decide +kernel
theorem c3 : allQ 615 10 = true := by decide +kernel
theorem c4 : allQ 625 6 = true := by decide +kernel

theorem h1 : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R2.H1 := by
  intro n hlo hhi hL1 hL2
  have hr : n % 1024 ∈ L1 := hL1
  have hn : 1024 * (n / 1024) + n % 1024 = n := Nat.div_add_mod n 1024
  have hc : chk (1024 * (n / 1024) + n % 1024) = true := by
    have hq1 : 585 ≤ n / 1024 := by omega
    have hq2 : n / 1024 < 631 := by omega
    rcases (show n / 1024 < 595 ∨ (595 ≤ n / 1024 ∧ n / 1024 < 605) ∨
        (605 ≤ n / 1024 ∧ n / 1024 < 615) ∨ (615 ≤ n / 1024 ∧ n / 1024 < 625) ∨
        625 ≤ n / 1024 by omega) with h | h | h | h | h
    · exact allQ_sound 10 585 c0 _ hq1 (by omega) _ hr
    · exact allQ_sound 10 595 c1 _ h.1 (by omega) _ hr
    · exact allQ_sound 10 605 c2 _ h.1 (by omega) _ hr
    · exact allQ_sound 10 615 c3 _ h.1 (by omega) _ hr
    · exact allQ_sound 6 625 c4 _ h (by omega) _ hr
  rw [hn] at hc
  exact chk_sound n hc hlo hhi hL2

end OMA.P_CollatzR2H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R2.H1 := OMA.P_CollatzR2H1.h1
