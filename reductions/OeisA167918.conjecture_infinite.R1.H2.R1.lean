import OMAReductions.R_OeisA167918_conjecture_infinite_R1

/-!
Split tail 2000 < n at n = 2300.
-/

namespace OMA.R_OeisA167918_conjecture_infinite_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2300 → ∃ k : ℕ, n < k ∧ OeisA167918.S n ∣ OeisA167918.S k

def H2 : Prop :=
  ∀ n : ℕ, 2300 < n → ∃ k : ℕ, n < k ∧ OeisA167918.S n ∣ OeisA167918.S k

theorem main : H1 → H2 → OMA.R_OeisA167918_conjecture_infinite_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_OeisA167918_conjecture_infinite_R1_H2_R1
