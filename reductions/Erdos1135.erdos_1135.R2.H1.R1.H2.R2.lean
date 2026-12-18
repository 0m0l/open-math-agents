-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1

/-! Split R2.H1.R1.H2 by starting residue modulo 256 into 45 eliminated classes and surv19. -/

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R2

open Finset

private lemma linear_bound (a k : ℕ) (ha : 2047 ≤ a) :
    (a + 2 * k) * 2047 ^ k ≤ a * 2049 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = ((a + 2 * (k + 1)) * 2047) * 2047 ^ k := by rw [pow_succ]; ring
      _ ≤ ((a + 2 * k) * 2049) * 2047 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = ((a + 2 * k) * 2047 ^ k) * 2049 := by ac_rfl
      _ ≤ (a * 2049 ^ k) * 2049 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]

private lemma rate_bound (k s : ℕ) (hk : 1 ≤ k) (hs : 27 * s ≤ 17 * k) :
    2049 ^ k * (3 ^ s) ^ 6 < 2047 ^ k * (2 ^ k) ^ 6 := by
  have hb : (2049 : ℕ) ^ 27 * (3 ^ 6) ^ 17 < 2047 ^ 27 * (2 ^ 6) ^ 27 := by decide
  have hp : (2049 ^ k * (3 ^ s) ^ 6) ^ 27 < (2047 ^ k * (2 ^ k) ^ 6) ^ 27 := calc
    _ = (2049 ^ 27) ^ k * (3 ^ 6) ^ (27 * s) := by
      rw [mul_pow]; simp only [← pow_mul]; congr 1 <;> congr 1 <;> ac_rfl
    _ ≤ (2049 ^ 27) ^ k * (3 ^ 6) ^ (17 * k) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
    _ = (2049 ^ 27 * (3 ^ 6) ^ 17) ^ k := by rw [mul_pow, pow_mul]
    _ < (2047 ^ 27 * (2 ^ 6) ^ 27) ^ k := Nat.pow_lt_pow_left hb (by omega)
    _ = _ := by
      simp only [mul_pow, ← pow_mul]; congr 1 <;> congr 1 <;> ac_rfl
  exact lt_of_not_ge fun h => hp.not_ge (Nat.pow_le_pow_left h _)

private lemma descent (n k s : ℕ) (hn : 2048 < n) (hk : 1 ≤ k) (hs : 27 * s ≤ 17 * k) :
    (n - 2 + 2 * s) * (3 ^ s) ^ 6 < (n - 2) * (2 ^ k) ^ 6 := by
  let a := n - 2
  have ha : 2047 ≤ a := by dsimp [a]; omega
  have hl : (a + 2 * s) * 2047 ^ k ≤ a * 2049 ^ k :=
    (Nat.mul_le_mul_right _ (show a + 2 * s ≤ a + 2 * k by omega)).trans (linear_bound a k ha)
  apply Nat.lt_of_mul_lt_mul_right (a := 2047 ^ k)
  calc
    _ = ((a + 2 * s) * 2047 ^ k) * (3 ^ s) ^ 6 := by dsimp [a]; ac_rfl
    _ ≤ (a * 2049 ^ k) * (3 ^ s) ^ 6 := Nat.mul_le_mul_right _ hl
    _ = a * (2049 ^ k * (3 ^ s) ^ 6) := mul_assoc ..
    _ < a * (2047 ^ k * (2 ^ k) ^ 6) := Nat.mul_lt_mul_of_pos_left (rate_bound k s hk hs) (by omega)
    _ = _ := by dsimp [a]; ac_rfl

def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, n % 4 = 3 →
    n % 256 ∉ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ 27 * ((Finset.range k).filter fun i => T^[i] n % 2 = 1).card ≤ 17 * k

def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∃ k : ℕ, T^[k] n < n) →
    ∃ k : ℕ, 1 ≤ k ∧ 27 * ((Finset.range k).filter fun i => T^[i] n % 2 = 1).card ≤ 17 * k

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1.H2 := by
  intro h1 h2 n hn hr hdrop
  by_cases hm : n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ)
  · obtain ⟨k, hk, hs⟩ := h2 n hn hm hdrop
    exact ⟨k, descent n k _ hn hk hs⟩
  · obtain ⟨k, hk, _, hs⟩ := h1 n hr hm
    exact ⟨k, descent n k _ hn hk hs⟩

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R2
