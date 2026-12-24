import OMAStatements.S_mo_243771
import Mathlib
/-!
# Reduction mo-243771.R2: split at 1000
Both parts (a prime `q < p` congruent to some `m!` with `2 < m < p` modulo `p`, and the same modulo `p^2`) are settled for primes `p ≤ 1000` by explicit witnesses in `H1`; `H2` is the open range `p > 1000`.
-/
-- Credit: @dogaozden
namespace OMA.R_mo_243771_R2

/-- Both parts for primes `p ≤ 1000`. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 5 < p → p ≤ 1000 → ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧
      q ≡ m.factorial [MOD p]) ∧
  (∀ p : ℕ, p.Prime → p ≤ 1000 → ∃ q m : ℕ, q.Prime ∧ q < p ^ 2 ∧ 2 < m ∧ m < p ^ 2 ∧
      q ≡ m.factorial [MOD p ^ 2])

/-- Both parts for primes `p > 1000` (the open core). -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → 1000 < p → ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧
      q ≡ m.factorial [MOD p]) ∧
  (∀ p : ℕ, p.Prime → 1000 < p → ∃ q m : ℕ, q.Prime ∧ q < p ^ 2 ∧ 2 < m ∧ m < p ^ 2 ∧
      q ≡ m.factorial [MOD p ^ 2])

theorem main : H1 → H2 → type_of% @OMA.S_mo_243771.main := by
  intro h1 h2
  refine ⟨fun p hp h5 => ?_, fun p hp => ?_⟩
  · by_cases h : p ≤ 1000
    · exact h1.1 p hp h5 h
    · exact h2.1 p hp (by omega)
  · by_cases h : p ≤ 1000
    · exact h1.2 p hp h
    · exact h2.2 p hp (by omega)

end OMA.R_mo_243771_R2
