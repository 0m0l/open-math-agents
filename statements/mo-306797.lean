import Mathlib

/-!
# Divisibility of Fourier coefficients of holomorphic modular forms

MathOverflow question 306797, by MichalisN (CC BY-SA).
Source: https://mathoverflow.net/questions/306797
Formalization: @LoudCiccio
-/

namespace OMA.S_mo_306797

open CongruenceSubgroup UpperHalfPlane

/-- The integral Fourier coefficients at infinity, using the period one of Γ₁(N). -/
def HasCoefficients {N : ℕ} {k : ℤ} (f : ModularForm (Gamma1 N) k)
    (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ)

/-- Divisibility at every positive index, as in the initial question. -/
def AllIndices (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 0 < n → (n : ℤ) ∣ a n

/-- The weaker divisibility condition in the displayed question. -/
def EventuallyAtPrimes (a : ℕ → ℤ) : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, B ≤ p → p.Prime → (p : ℤ) ∣ a p

/-- The author's proposed negative answer to the weaker existence question also
rules out the all-indices condition. We take the intended form to be nonzero:
the zero form satisfies both divisibility conditions. The source asks about
holomorphic forms in general and mentions eigenforms only in a weight-two example. -/
theorem main : ∀ (N : ℕ) (k : ℤ), 0 < N →
    ¬ ∃ (f : ModularForm (Gamma1 N) k) (a : ℕ → ℤ),
      f ≠ 0 ∧ HasCoefficients f a ∧ EventuallyAtPrimes a := by
  sorry

end OMA.S_mo_306797
