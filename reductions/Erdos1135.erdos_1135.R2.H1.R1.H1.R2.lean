-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1

/-! Reduce R2.H1.R1.H1 by eliminating the 45 mod-256 classes outside surv19. -/

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2

def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, n % 4 = 3 →
    n % 256 ∉ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    ∃ k : ℕ, T^[k] n < n

def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    ∃ k : ℕ, T^[k] n < n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1.H1 := by
  intro h1 h2 n hn hr
  by_cases hm : n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ)
  · exact h2 n hn hm
  · exact h1 n hr hm

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2
