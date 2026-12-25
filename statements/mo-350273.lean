import Mathlib

/-!
# Fargues–Fontaine Graded Ring, Degree Formula, and Finite-Type Obstruction

Source: https://mathoverflow.net/questions/350273 (question body on Fontaine's
curve `X = Proj ⨁_{k ≥ 0} B_cris^{+, φ=p^k}`, the degree formula
`∑ ord_x(f) = 0`, and comments noting `B_cris^{+, φ=1} = ℚ_p` and that proper
requires finite type).

This statement formalizes three exact algebraic pillars:
1. **Graded ring structure on `φ = p^k` eigenspaces:** for any commutative ring
   `B`, ring endomorphism `φ : B →+* B`, and element `p : B`, the `φ = 1`
   invariants contain `1` and are closed under addition, negation, and
   multiplication, and the `φ = p^k` eigenspaces are graded-multiplicative:
   `φ b = p^j * b` and `φ c = p^k * c` imply `φ (b * c) = p^(j + k) * (b * c)`.
2. **Consequence of the degree formula:** on any finite type `ι`, if
   `d : ι → ℤ` satisfies `∑ x, d x = 0` and `∀ x, 0 ≤ d x`, then `∀ x, d x = 0`.
3. **Finite-dimensionality obstruction:** no finite-dimensional vector space
   `A` over a field `K` admits an `ℕ`-indexed `K`-linearly independent family.

What is not formalized: period rings `B_cris^+`, the scheme-theoretic
construction of the Fargues–Fontaine curve, or its non-Noetherian/non-finite-type
structure over `ℚ_p`.

Credit: @yhay81
-/

namespace OMA.S_mo_350273

theorem main : (∀ (B : Type) [CommRing B] (φ : B →+* B) (p : B), φ 1 = 1 ∧ (∀ a b : B, φ a = a → φ b = b → φ (a + b) = a + b ∧ φ (-a) = -a ∧ φ (a * b) = a * b) ∧ (∀ (j k : ℕ) (b c : B), φ b = p ^ j * b → φ c = p ^ k * c → φ (b * c) = p ^ (j + k) * (b * c))) ∧ (∀ (ι : Type) [Fintype ι] (d : ι → ℤ), (∑ x : ι, d x) = 0 → (∀ x : ι, 0 ≤ d x) → ∀ x : ι, d x = 0) ∧ (∀ (K A : Type) [Field K] [AddCommGroup A] [Module K A] [Module.Finite K A] (f : ℕ → A), ¬ LinearIndependent K f) := by sorry

end OMA.S_mo_350273
