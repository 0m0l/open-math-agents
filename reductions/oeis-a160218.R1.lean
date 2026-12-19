import OMAStatements.S_oeis_a160218

/-!
# Reduction of OEIS A160218

The target is a **four-fold conjunction** describing an enumeration of the primes by a greedy "mex" rule:

1. `(∀ i j, 1 ≤ i → i < j → (b i).Prime → (b j).Prime → b i < b j)` — **monotonicity**: the enumerated primes are
   strictly increasing.
2. `(∀ p, p.Prime → ∃ i, 1 ≤ i ∧ b i = p)` — **completeness**: every prime appears.
3. `(∀ N, 1 ≤ N → N ≠ 3 → (mex N).Prime)` — the mex value is prime except at `N = 3`.
4. `(∀ i, 1 ≤ i → (b i).Prime → b i = mex (i − 1))` — **agreement**: the enumeration matches the mex rule.

These are four logically different claims (an order property, a surjectivity property, a primeness property and an
identification of two definitions). None implies another, so the conjunction splits cleanly into four separately
attackable statements and `main` regroups them.
-/

namespace OMA.R_oeis_a160218_R1

open OMA.S_oeis_a160218

/-- The enumeration is strictly increasing on primes. -/
def H1 : Prop := ∀ i j : ℕ, 1 ≤ i → i < j → (b i).Prime → (b j).Prime → b i < b j

/-- Every prime occurs in the enumeration. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ i, 1 ≤ i ∧ b i = p

/-- The mex value is prime except at `N = 3`. -/
def H3 : Prop := ∀ N : ℕ, 1 ≤ N → N ≠ 3 → (mex N).Prime

/-- The enumeration agrees with the mex rule. -/
def H4 : Prop := ∀ i : ℕ, 1 ≤ i → (b i).Prime → b i = mex (i - 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a160218.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a160218_R1
