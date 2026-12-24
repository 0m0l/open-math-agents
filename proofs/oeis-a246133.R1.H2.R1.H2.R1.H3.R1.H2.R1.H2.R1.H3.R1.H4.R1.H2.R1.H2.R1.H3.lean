import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1

open Nat

def a246P (a q c : ℕ) : Bool :=
  q ∣ a || ((5 ≤ q → c % q ^ 3 ≠ 2 % q ^ 3) && (q = 3 → (c * (1 + 9 * a ^ 3)) % 243 ≠ 2))

lemma a246_all : ∀ a < 134, ∀ q < a, a246P a q ((2*a)! / (a ! * a !)) = true := by decide +kernel

theorem a246_H3 : ∀ a q : ℕ, a ≤ 133 → q < a → ¬ q ∣ a →
    (5 ≤ q → ¬ centralBinom a ≡ 2 [MOD q ^ 3]) ∧
    (q = 3 → ¬ centralBinom a * (1 + 9 * a ^ 3) ≡ 2 [MOD 243]) := by
  intro a q ha hq hd
  have e : centralBinom a = (2*a)! / (a ! * a !) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by omega)]
    congr 3; omega
  have h := a246_all a (by omega) q hq
  simp only [a246P, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rw [e]
  rcases h with h | ⟨h1, h2⟩
  · exact absurd h hd
  · refine ⟨fun h5 hm => ?_, fun h3 hm => ?_⟩
    · exact h1 h5 hm
    · exact h2 h3 hm

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := a246_H3
