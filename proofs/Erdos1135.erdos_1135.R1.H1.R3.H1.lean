import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R3
import Mathlib

-- Step Erdos1135.erdos_1135.R1.H1.R3.H1: descent for the twelve classes mod 1024 with stopping time 10, and for the listed n below 1000 (n mod 27 version).

/-!
First part: on a class B * q + c with B even a Collatz step depends only on the pair (B, c); iterating on pairs from (1024, r) reaches a smaller affine form within 25 steps for each of the twelve residues (the method of the merged proof of Erdos1135.erdos_1135.R1.H2.R2.H1). Second part: for the listed n below 1000 the trajectory drops below n within 140 steps; both parts are kernel decisions.
-/

namespace OMA.P_Erdos1135_erdos_1135_R1_H1_R3_H1

open CollatzConjecture

/-- One Collatz step on the pair `(B, c)` standing for the class `B * q + c`. -/
def g (p : ℕ × ℕ) : ℕ × ℕ := if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1, 3 * p.2 + 1)

theorem t (q : ℕ) : ∀ i (p : ℕ × ℕ), (∀ j < i, 2 ∣ (g^[j] p).1) →
    collatzStep^[i] (p.1 * q + p.2) = (g^[i] p).1 * q + (g^[i] p).2
  | 0, _, _ => rfl
  | i + 1, (_, c), h => by
    obtain ⟨b, rfl⟩ := h 0 i.succ_pos
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← t q i _ fun j _ => h (j + 1) (by omega)]
    congr 1
    have e : 2 * b * q = 2 * (b * q) := by ring
    simp only [collatzStep, g, e]
    split_ifs <;> simp only [Nat.mul_div_cancel_left _ two_pos, Nat.even_iff] at * <;> first | omega | ring

/-- The Collatz step written with a remainder test, for kernel evaluation. -/
def c2 (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem c2_eq : collatzStep = c2 := by
  funext n
  simp [collatzStep, c2, Nat.even_iff]

/-- The twelve classes modulo `1024`: the pair iteration reaches a smaller affine form within 25 steps. -/
def cls : PLift (∀ r ∈ ([287, 347, 367, 423, 507, 575, 583, 735, 815, 923, 975, 999] : List ℕ),
    ∃ i < 25, (∀ j < i, 2 ∣ (g^[j] (1024, r)).1) ∧ (g^[i] (1024, r)).1 ≤ 1024 ∧ (g^[i] (1024, r)).2 < r) :=
  ⟨by decide +kernel⟩

/-- The finite range below `1000`. -/
def low : PLift (∀ n < 1000, n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    ∃ k < 140, c2^[k] n < n) :=
  ⟨by decide +kernel⟩

theorem part1 (n : ℕ) (h : n % 1024 ∈ ([287, 347, 367, 423, 507, 575, 583, 735, 815, 923, 975, 999] : List ℕ)) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨i, -, a, b, c⟩ := cls.down (n % 1024) h
  have h1 := t (n / 1024) i (1024, n % 1024) a
  have h2 := Nat.mul_le_mul_right (n / 1024) b
  have h3 := Nat.div_add_mod n 1024
  refine ⟨i, ?_⟩
  have h4 : (1024, n % 1024).1 * (n / 1024) + (1024, n % 1024).2 = n := by
    show 1024 * (n / 1024) + n % 1024 = n
    exact h3
  rw [h4] at h1
  rw [h1]
  omega

end OMA.P_Erdos1135_erdos_1135_R1_H1_R3_H1

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R3.H1 := by
  refine ⟨OMA.P_Erdos1135_erdos_1135_R1_H1_R3_H1.part1, ?_⟩
  intro n _ hn h27 h1024
  obtain ⟨k, -, hk⟩ := OMA.P_Erdos1135_erdos_1135_R1_H1_R3_H1.low.down n hn h27 h1024
  exact ⟨k, by rw [OMA.P_Erdos1135_erdos_1135_R1_H1_R3_H1.c2_eq]; exact hk⟩
