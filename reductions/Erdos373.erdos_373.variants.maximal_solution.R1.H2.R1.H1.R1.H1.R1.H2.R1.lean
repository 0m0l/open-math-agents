import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1

/-!
Split tail 442 < n at n = 742.
-/

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 442 < n → n ≤ 742 → (∀ p : ℕ, p.Prime → p ≤ n → p ≤ n - 3) →
    (∀ p : ℕ, p.Prime → p ∣ n.descFactorial 3 → p.factorial ∣ n.descFactorial 3) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 742 < n → (∀ p : ℕ, p.Prime → p ≤ n → p ≤ n - 3) →
    (∀ p : ℕ, p.Prime → p ∣ n.descFactorial 3 → p.factorial ∣ n.descFactorial 3) →
    False

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 742
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1
