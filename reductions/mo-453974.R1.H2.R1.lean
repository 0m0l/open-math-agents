import OMAReductions.R_mo_453974_R1

namespace OMA.R_mo_453974_R1_H2_R1

open OMA.S_mo_453974
open scoped BigOperators

/-- Reversal permutation with a shape different from the single full column. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (m : Fin n) (lam : Fin k → ℕ),
    0 < k → IsLastDescent (revPerm n) m → Antitone lam →
    (∀ i : Fin k, m.val + 1 - k ≤ lam i) →
    (k ≠ n - 1 ∨ lam ≠ (fun _ => 1)) →
    ∃ (M : ℕ) (hn : n ≤ M) (hk : k ≤ M) (hlam : ∀ i : Fin k, k + lam i ≤ M),
      ∀ (lw : Equiv.Perm (Fin M) → List (Fin (M - 1))),
        (∀ w, IsReducedWord M (lw w) (w⁻¹ * revPerm M)) →
        ∃ p : Equiv.Perm (Fin M) → MvPolynomial (Var M) ℤ,
          doubleSchur M k lam hk hlam * doubleSchubertZ M (lw (embedPerm hn (revPerm n))) =
            ∑ w, p w * doubleSchubertZ M (lw w) ∧
          ∀ w, IsPosInDiffs M (p w)

/-- Non-reversal permutations. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (u : Equiv.Perm (Fin n)) (m : Fin n) (lam : Fin k → ℕ),
    0 < k → IsLastDescent u m → Antitone lam →
    (∀ i : Fin k, m.val + 1 - k ≤ lam i) →
    u ≠ revPerm n →
    ∃ (M : ℕ) (hn : n ≤ M) (hk : k ≤ M) (hlam : ∀ i : Fin k, k + lam i ≤ M),
      ∀ (lw : Equiv.Perm (Fin M) → List (Fin (M - 1))),
        (∀ w, IsReducedWord M (lw w) (w⁻¹ * revPerm M)) →
        ∃ p : Equiv.Perm (Fin M) → MvPolynomial (Var M) ℤ,
          doubleSchur M k lam hk hlam * doubleSchubertZ M (lw (embedPerm hn u)) =
            ∑ w, p w * doubleSchubertZ M (lw w) ∧
          ∀ w, IsPosInDiffs M (p w)

theorem main : H1 → H2 → OMA.R_mo_453974_R1.H2 := by
  intro h1 h2 n k u m lam hk hm hanti hfat hcond
  by_cases hu : u = revPerm n
  · subst hu
    exact h1 n k m lam hk hm hanti hfat (hcond.resolve_left (not_not.mpr rfl))
  · exact h2 n k u m lam hk hm hanti hfat hu

end OMA.R_mo_453974_R1_H2_R1
