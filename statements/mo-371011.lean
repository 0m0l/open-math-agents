import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic

/-!
# Kubilius model in higher sieve dimension

Source: https://mathoverflow.net/questions/371011 (H. A. Helfgott)

For real parameters `2 ≤ y ≤ x`, a sieve dimension `κ ≥ 1`, and fixed integers
`a₁, ..., a_κ`, let `X'_{p, i}(n) ∈ {false, true}` record whether `n ≡ a_i (mod p)`
across primes `p ≤ y` and `1 ≤ i ≤ κ`, where `n` is drawn uniformly from
`{1, ..., ⌊x⌋₊}`. In the corresponding higher-dimensional Kubilius product model, the
vectors `(Y'_{p, i})_{1 ≤ i ≤ κ}` are mutually independent across primes `p ≤ y`, with
the marginal at `p` induced by a uniformly random residue `m ∈ {0, ..., p - 1}` modulo
`p`. Writing `u = log x / log y` and `u_κ = log x / (κ log y)`, the question asks
whether the total variation distance between the empirical distribution and the
Kubilius product model is bounded by `O(exp (-c u_κ))`, by `O(u_κ^(-c u_κ) + x^(-c))`,
and (for fixed `κ`, eliminating the `(log y)^κ` factor from a naive Brun fundamental
lemma bound) by `O_κ(exp (-c u) + x^(-c))`.
-/

namespace OMA.S_mo_371011

/-- The finite set of prime numbers `p` with `p ≤ y`. -/
noncomputable def primesUpTo (y : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime

/-- Outcome space `{0, 1}^{P(y) × {1, ..., κ}}` of prime congruence indicators. -/
abbrev SieveOutcome (y : ℝ) (κ : ℕ) : Type :=
  primesUpTo y → Fin κ → Bool

/-- Empirical congruence-indicator profile `(1_{n ≡ a i (mod p)})_{p ≤ y, i < κ}`. -/
noncomputable def empiricalProfile (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) (n : ℕ) :
    SieveOutcome y κ :=
  fun p i => if (p.1 : ℤ) ∣ (n : ℤ) - a i then true else false

/-- Empirical distribution of `empiricalProfile y a n` for `n` uniform on `{1, ..., ⌊x⌋₊}`. -/
noncomputable def empiricalLaw (x y : ℝ) {κ : ℕ} (a : Fin κ → ℤ)
    (σ : SieveOutcome y κ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => empiricalProfile y a n = σ)).card : ℝ) /
    (⌊x⌋₊ : ℝ)

/-- Local congruence-indicator profile modulo `p`. -/
def localProfile (p : ℕ) {κ : ℕ} (a : Fin κ → ℤ) (m : ℕ) : Fin κ → Bool :=
  fun i => if (p : ℤ) ∣ (m : ℤ) - a i then true else false

/-- Higher-dimensional Kubilius product distribution across primes `p ≤ y`. -/
noncomputable def kubiliusLaw (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ)
    (σ : SieveOutcome y κ) : ℝ :=
  ∏ p : primesUpTo y,
    (((Finset.range p.1).filter (fun m => localProfile p.1 a m = σ p)).card : ℝ) /
      (p.1 : ℝ)

/-- Total variation distance between `empiricalLaw x y a` and `kubiliusLaw y a`. -/
noncomputable def kubiliusTV (x y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : SieveOutcome y κ, |empiricalLaw x y a σ - kubiliusLaw y a σ|

/-- Total variation bounds for the Kubilius model in higher sieve dimension `κ ≥ 1`:
`κ`-uniform `O(exp (-c u_κ))` and `O(u_κ^(-c u_κ) + x^(-c))` bounds together with the
fixed-`κ` `(log y)^κ`-free `O_κ(exp (-c u) + x^(-c))` bound across all integer shifts
`a : Fin κ → ℤ` and all `2 ≤ y ≤ x`. -/
theorem main :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * Real.exp (-c * (Real.log x / ((κ : ℝ) * Real.log y)))) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * ((Real.log x / ((κ : ℝ) * Real.log y)) ^
              (-c * (Real.log x / ((κ : ℝ) * Real.log y))) +
            x ^ (-c))) ∧
    (∀ κ : ℕ, 1 ≤ κ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * (Real.exp (-c * (Real.log x / Real.log y)) + x ^ (-c))) := by
  sorry

end OMA.S_mo_371011
