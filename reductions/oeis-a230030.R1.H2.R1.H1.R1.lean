import OMAReductions.R_oeis_a230030_R1_H2_R1

/-!
For (k<5^{12}), the zero-or-one digit constraint already rules out
(25k^2+18k+3). The unbounded classification is left above that threshold.
-/

namespace OMA.R_oeis_a230030_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k < 5 ^ 12 → ¬ (∀ d ∈ Nat.digits 5 (25*k^2 + 18*k + 3), d ≤ 1)

def H2 : Prop :=
  ∀ k : ℕ, 5 ^ 12 ≤ k →
    (∀ d ∈ Nat.digits 5 (25*k^2 + 18*k + 3), d ≤ 1) → k = 33569121436

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1_H2_R1.H1 := by
  intro hlow hhigh k hg
  by_cases hb : k < 5 ^ 12
  · exact (hlow k hb hg).elim
  · exact hhigh k (le_of_not_gt hb) hg

end OMA.R_oeis_a230030_R1_H2_R1_H1_R1
