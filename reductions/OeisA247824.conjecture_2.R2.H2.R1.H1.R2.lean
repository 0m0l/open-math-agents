import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1

/-!
Split @Wrosoly's four-slope forward rank traps into two pairs for the
counterexample of Khai-Hoan Nguyen-Dang to Zhi-Wei Sun's conjecture.
The bounds, iteration counts and starting points are the registered ones.
-/

namespace OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2

/-- The forward rank trap is reached for slopes 16 and 17. -/
def H1 : Prop :=
  (1868322 ≤ ((fun a : ℕ => max a (min 1748116320732
      (Nat.primeCounting' (16 * (a + 1322164) - 20868473) + 1)))^[850]) 1) ∧
    (5439831 ≤ ((fun a : ℕ => max a (min 1748116320732
      (Nat.primeCounting' (17 * (a + 1322164) - 20868473) + 1)))^[850]) 1)

/-- The forward rank trap is reached for slopes 18 and 19. -/
def H2 : Prop :=
  (13035617 ≤ ((fun a : ℕ => max a (min 1748116320732
      (Nat.primeCounting' (18 * (a + 1322164) - 20868473) + 1)))^[850]) 1) ∧
    (30841311 ≤ ((fun a : ℕ => max a (min 1748116320732
      (Nat.primeCounting' (19 * (a + 1322164) - 20868473) + 1)))^[850]) 1)

theorem main : H1 → H2 → OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by
  intro small large k low high
  have cases_k : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl
  · exact small.1
  · exact small.2
  · exact large.1
  · exact large.2

end OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2
