-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2

/-! Reduction of the R2 ratio hypothesis to finite parity frequency bounds. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2

lemma even_add_odd_eq (n m : ℕ) :
    ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card +
      ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      by_cases h : collatzStep^[m] n % 2 = 0
      · simp [h]
        omega
      · have h1 : collatzStep^[m] n % 2 = 1 := by omega
        simp [h1]
        omega

lemma pow17_base : 3001 ^ 17 < 2 ^ 27 * 1000 ^ 17 := by decide

lemma ratio_of_linear_even_freq {n m : ℕ} (hm : 1 ≤ m)
    (hlin : 27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card) :
    3001 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
      2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
        1000 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card := by
  let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  change 3001 ^ o < 2 ^ e * 1000 ^ o
  have heo : e + o = m := by
    dsimp [e, o]
    exact even_add_odd_eq n m
  by_cases ho : o = 0
  · rw [ho]
    simp only [pow_zero, mul_one]
    exact Nat.one_lt_pow (by omega : e ≠ 0) (by omega : 1 < 2)
  · have ho_pos : o ≠ 0 := by omega
    have hlin' : 27 * o ≤ 17 * e := by
      change 27 * m ≤ 44 * e at hlin
      omega
    have hp := Nat.pow_lt_pow_left pow17_base ho_pos
    have hpow2 : 2 ^ (27 * o) ≤ 2 ^ (17 * e) := Nat.pow_le_pow_right (by omega) hlin'
    have hpow : (3001 ^ o) ^ 17 < (2 ^ e * 1000 ^ o) ^ 17 := by
      calc
        (3001 ^ o) ^ 17 = (3001 ^ 17) ^ o := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          omega
        _ < (2 ^ 27 * 1000 ^ 17) ^ o := hp
        _ = 2 ^ (27 * o) * 1000 ^ (17 * o) := by rw [mul_pow, pow_mul, pow_mul]
        _ ≤ 2 ^ (17 * e) * 1000 ^ (17 * o) := Nat.mul_le_mul_right _ hpow2
        _ = (2 ^ e * 1000 ^ o) ^ 17 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          congr 1
          · exact congrArg (fun z : ℕ => 2 ^ z) (Nat.mul_comm _ _)
          · exact congrArg (fun z : ℕ => 1000 ^ z) (Nat.mul_comm _ _)
    by_contra! hle
    exact (not_lt_of_ge (Nat.pow_le_pow_left hle 17)) hpow

lemma mod256_partition {n : ℕ}
    (h32 : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) :
    n % 256 ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ) ∨
      n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) := by
  have hlt : n % 256 < 256 := Nat.mod_lt n (by omega)
  have hmod : n % 32 = (n % 256) % 32 := by omega
  interval_cases r : n % 256 <;> simp_all

def H1 : Prop :=
  ∀ n : ℕ,
    n % 256 ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ) →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 13 ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    n % 3 ≠ 2 →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2.H2 := by
  intro h1 h2 n hn h32 hmod3
  rcases mod256_partition h32 with hsmall | hlarge
  · obtain ⟨m, hm1, _, hlin⟩ := h1 n hsmall
    refine ⟨m, ?_⟩
    dsimp only
    exact ratio_of_linear_even_freq hm1 hlin
  · obtain ⟨m, hm1, hlin⟩ := h2 n hn hlarge hmod3
    refine ⟨m, ?_⟩
    dsimp only
    exact ratio_of_linear_even_freq hm1 hlin

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2
