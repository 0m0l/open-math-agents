import OMAReductions.R_Erdos773_erdos_773_R1
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
An explicit square-root-size boundary for dyadic Sidon subsets of squares.
The indices are the final 2^ceil(k/2) integers below 2^k, for k>=4.
The elementary interval condition L^2<4M gives unique unordered square sums.
This proves the assigned estimate for epsilon>=1/2; smaller epsilon is OPEN.
Alon and Erdos already proved a stronger 2/3-o(1) lower bound in 1985.
This construction is formal boundary progress, not an improved lower bound.
Credit: @jjbaloo2023
-/

namespace OMA.R_Erdos773_erdos_773_R1_H2_R2
open Filter

lemma interval_square_sum (M L a b c d : ℤ) (_hL : 0 ≤ L)
    (hML : L ^ 2 < 4 * M)
    (ha : M ≤ a ∧ a ≤ M + L) (hb : M ≤ b ∧ b ≤ M + L)
    (hc : M ≤ c ∧ c ≤ M + L) (hd : M ≤ d ∧ d ≤ M + L)
    (heq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hM : 0 < M := by nlinarith [sq_nonneg L]
  have hab : (a - b) ^ 2 ≤ L ^ 2 := by
    have h1 : 0 ≤ L - (a - b) := by omega
    have h2 : 0 ≤ L + (a - b) := by omega
    nlinarith [mul_nonneg h1 h2]
  have hcd : (c - d) ^ 2 ≤ L ^ 2 := by
    have h1 : 0 ≤ L - (c - d) := by omega
    have h2 : 0 ≤ L + (c - d) := by omega
    nlinarith [mul_nonneg h1 h2]
  have hsum : a + b = c + d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hdiff : 1 ≤ (c + d) - (a + b) := by omega
      have hpos : 0 ≤ a + b + (c + d) := by omega
      have hmul := mul_le_mul_of_nonneg_right hdiff hpos
      nlinarith [sq_nonneg (c - d)]
    · have hdiff : 1 ≤ (a + b) - (c + d) := by omega
      have hpos : 0 ≤ a + b + (c + d) := by omega
      have hmul := mul_le_mul_of_nonneg_right hdiff hpos
      nlinarith [sq_nonneg (a - b)]
  have hprod : (a - c) * (a - d) = 0 := by nlinarith [heq]
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

lemma nat_interval_square_sum (M L a b c d : ℕ) (hML : L ^ 2 < 4 * M)
    (ha : M ≤ a ∧ a ≤ M + L) (hb : M ≤ b ∧ b ≤ M + L)
    (hc : M ≤ c ∧ c ≤ M + L) (hd : M ≤ d ∧ d ≤ M + L)
    (heq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h := interval_square_sum (M : ℤ) L a b c d (by omega)
    (by exact_mod_cast hML)
    (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) (by exact_mod_cast heq)
  exact_mod_cast h

lemma dyadic_sqrt_construction (k : ℕ) (hk : 4 ≤ k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let N := 2 ^ k
  let L := 2 ^ ((k + 1) / 2)
  have hLpos : 0 < L := Nat.two_pow_pos _
  have hL2 : L * 2 ≤ N := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show (k + 1) / 2 + 1 ≤ k by omega)
    simpa [pow_succ, N, L] using h
  have hsq_lo : N ≤ L ^ 2 := by
    dsimp [N, L]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hsq_hi : L ^ 2 ≤ 2 * N := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show ((k + 1) / 2) * 2 ≤ k + 1 by omega)
    dsimp [N, L]
    rw [← pow_mul]
    calc 2 ^ (((k + 1) / 2) * 2) ≤ 2 ^ (k + 1) := h
      _ = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hM : 1 ≤ N - L := by omega
  have hML : (L - 1) ^ 2 < 4 * (N - L) := by
    have hsub : N - L + L = N := by omega
    have hsub1 : L - 1 + 1 = L := by omega
    nlinarith
  let A := Finset.Icc (N - L) (N - 1)
  have hcard : A.card = L := by
    dsimp [A]
    rw [Nat.card_Icc]
    omega
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    have h := Finset.mem_Icc.mp ha
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [hcard, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, by exact_mod_cast hsq_lo⟩
  · intro a ha b hb c hc d hd heq
    apply nat_interval_square_sum (N - L) (L - 1) a b c d hML
    · have := Finset.mem_Icc.mp ha; omega
    · have := Finset.mem_Icc.mp hb; omega
    · have := Finset.mem_Icc.mp hc; omega
    · have := Finset.mem_Icc.mp hd; omega
    · exact heq

theorem epsilon_half_boundary (ε : ℝ) (hε : (1 / 2 : ℝ) ≤ ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
        ((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ (A.card : ℝ) ∧
        ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
          a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  filter_upwards [Filter.eventually_ge_atTop 4] with k hk
  obtain ⟨A, hsub, hcard, hs⟩ := dyadic_sqrt_construction k hk
  refine ⟨A, hsub, le_trans ?_ hcard, hs⟩
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (show 1 ≤ 2 ^ k from Nat.one_le_two_pow)
  · linarith


def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (1 / 2 : ℝ) → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      ((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def H2 : Prop :=
  ∀ ε : ℝ, (1 / 2 : ℝ) ≤ ε → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      ((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem main : H1 → H2 → OMA.R_Erdos773_erdos_773_R1.H2 := by
  intro h1 h2 ε hε
  by_cases h : (1 / 2 : ℝ) ≤ ε
  · exact h2 ε h
  · exact h1 ε hε (lt_of_not_ge h)

theorem proved_H2 : H2 := by
  intro ε hε
  exact epsilon_half_boundary ε hε

end OMA.R_Erdos773_erdos_773_R1_H2_R2
