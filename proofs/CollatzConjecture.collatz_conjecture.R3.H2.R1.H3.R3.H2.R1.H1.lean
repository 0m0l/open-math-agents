import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R3.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R3.H2.R1
-- Credit: @Bytes007
-- H1 := ∀ S : Finset ℕ, (∀ m ∈ S, m % 2 = 1 ∧ ¬ 3 ∣ m) →     S.card ^ 5 ≤       16 * ((S.filter (fun m => m % 6 = 1)).card ^ 5 +         (S.filter (fun m => m % 6 = 5)).card ^ 5)

namespace OMA.CollatzMod6FifthPowerAux

lemma fifth_power_convex (a b : ℕ) : (a + b) ^ 5 ≤ 16 * (a ^ 5 + b ^ 5) := by
  have key : ((a : ℤ) + b) ^ 5 ≤ 16 * ((a : ℤ) ^ 5 + (b : ℤ) ^ 5) := by
    have h0 : (0 : ℤ) ≤ 5 * ((a : ℤ) - b) ^ 2 * (3 * a ^ 3 + 5 * a ^ 2 * b + 5 * a * b ^ 2 + 3 * b ^ 3) := by
      positivity
    nlinarith [h0]
  exact_mod_cast key

end OMA.CollatzMod6FifthPowerAux

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1.H1 := by
  intro S hS
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun m => m % 6 = 1)
  have hneg : S.filter (fun m => ¬ m % 6 = 1) = S.filter (fun m => m % 6 = 5) := by
    apply Finset.filter_congr
    intro m hm
    obtain ⟨h2, h3⟩ := hS m hm
    constructor
    · intro h
      omega
    · intro h
      omega
  rw [hneg] at hsplit
  rw [← hsplit]
  exact OMA.CollatzMod6FifthPowerAux.fifth_power_convex _ _
