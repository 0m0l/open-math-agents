import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H1.R1.H1.R1 of step Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H1.R1.H1
-- Credit: @bigfish170

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1

/-- Mid range: the sieve is impossible for `64 < n ≤ 442`. -/
def H1 : Prop :=
  ∀ n : ℕ, 64 < n → n ≤ 442 →
    (∀ p : ℕ, p.Prime → p ≤ n → p ≤ n - 3) →
    (∀ p : ℕ, p.Prime → p ∣ n.descFactorial 3 → p.factorial ∣ n.descFactorial 3) →
    False

/-- Large range: the sieve is impossible for `n > 442`. -/
def H2 : Prop :=
  ∀ n : ℕ, 442 < n →
    (∀ p : ℕ, p.Prime → p ≤ n → p ≤ n - 3) →
    (∀ p : ℕ, p.Prime → p ∣ n.descFactorial 3 → p.factorial ∣ n.descFactorial 3) →
    False

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1.H1 := by
  intro hMid hLarge n hn hprimefree D hsieve _l _hl
  -- Parent packs `let D := n.descFactorial 3`, so `D` is an explicit binder here.
  have hD : D = n.descFactorial 3 := rfl
  by_cases h442 : n ≤ 442
  · exact (hMid n hn h442 hprimefree (by simpa [hD] using hsieve)).elim
  · exact (hLarge n (Nat.lt_of_not_ge h442) hprimefree (by simpa [hD] using hsieve)).elim

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1
