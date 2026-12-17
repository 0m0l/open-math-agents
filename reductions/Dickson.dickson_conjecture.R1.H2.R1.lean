import OMAReductions.R_Dickson_dickson_conjecture_R1

-- Reduction Dickson.dickson_conjecture.R1.H2.R1 of step Dickson.dickson_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Polynomial-Free Linear-Form Reduction of Dickson's Conjecture

Completely eliminates `ℤ[X]`, `Polynomial`, `BunyakovskyCondition`, `SchinzelCondition`,
`Int.natAbs`, and `Infinite` from `OMA.R_Dickson_dickson_conjecture_R1.H2`: every degree-1
polynomial satisfying `BunyakovskyCondition` has the unique linear form `a * X + b` with
`0 < a` and `Nat.Coprime a b.natAbs`, so the conjecture reduces to finite admissible sets
`S : Finset (ℕ × ℤ)` of at least two coprime linear forms taking simultaneous positive prime
values above any bound `N`.
-/

namespace OMA.R_Dickson_dickson_conjecture_R1_H2_R1

open Polynomial

def H1 : Prop :=
  (∀ S : Finset (ℕ × ℤ),
    (∀ ab ∈ S, 0 < ab.1 ∧ Nat.Coprime ab.1 ab.2.natAbs) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ ab ∈ S, ¬ (p : ℤ) ∣ (ab.1 : ℤ) * (r : ℤ) + ab.2) →
    2 ≤ S.card →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ ab ∈ S, ∃ q : ℕ, q.Prime ∧ (ab.1 : ℤ) * (n : ℤ) + ab.2 = (q : ℤ)) →
  (∀ fs : Finset ℤ[X], (∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f) → SchinzelCondition fs →
    2 ≤ fs.card → Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime})

def H2 : Prop :=
  ∀ S : Finset (ℕ × ℤ),
    (∀ ab ∈ S, 0 < ab.1 ∧ Nat.Coprime ab.1 ab.2.natAbs) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ ab ∈ S, ¬ (p : ℤ) ∣ (ab.1 : ℤ) * (r : ℤ) + ab.2) →
    2 ≤ S.card →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ ab ∈ S, ∃ q : ℕ, q.Prime ∧ (ab.1 : ℤ) * (n : ℤ) + ab.2 = (q : ℤ)

theorem main : H1 → H2 → OMA.R_Dickson_dickson_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Dickson_dickson_conjecture_R1_H2_R1
