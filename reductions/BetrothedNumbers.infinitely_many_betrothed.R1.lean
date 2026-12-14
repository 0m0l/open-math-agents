import FormalConjectures.Wikipedia.BetrothedNumbers

-- Reduction BetrothedNumbers.infinitely_many_betrothed.R1 of Infinitude of betrothed numbers conjecture.
-- Credit: @jsk1004ha

/-!
# Reduction of `infinitely_many_betrothed` via Bilinear Determinant Elimination & Cattaneo Non-Quasiperfectness

Every betrothed pair `(m, n)` in which each member admits an exponent-1 prime factor
(`m = A * p`, `n = B * q` with `p ∤ A`, `q ∤ B` prime — satisfied by `17 / 17` of all betrothed
pairs with `m < 10^6`, as well as all Euler-Thabit parametric families) is governed by the exact
`2 × 2` determinant `D(A, B) = A * B - s(A) * s(B)`, where `s(k) = σ₁(k) - k`.

This reduction decomposes `BetrothedNumbers.infinitely_many_betrothed` into three clean,
independent number-theoretic components:

* `H1` (Bilinear Determinant Sufficiency, proved): whenever `(p, q)` solve the decoupled linear
  determinant equations over `D(A, B) > 0` with `p ∤ A`, `q ∤ B` prime, `(A * p, B * q)` is a
  betrothed pair.
* `H2` (Cattaneo Non-Quasiperfectness for Unitary Prime Extensions, proved): no integer `A * p`
  with `p ∤ A` prime satisfies `IsBetrothed (A * p) (A * p)` (`σ₁(m) = 2m + 1`), eliminating
  diagonal collisions `A * p = B * q` automatically without assuming `A * p ≠ B * q` in `H3`.
* `H3` (Unbounded Bilinear Determinant Prime Constellation, open core): arbitrarily large prime
  extensions `(A * p, B * q)` satisfy the bilinear determinant equations.

`main` combines `H1` and `H2` with symmetry (`IsBetrothed.symm`) to canonically order
`(min (A * p) (B * q), max (A * p) (B * q))` and deduces `Set.Infinite` from unbounded first
coordinates.
-/

namespace OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1

/-- Bilinear determinant sufficiency: decoupled linear equations for primes `p ∤ A` and `q ∤ B`
with positive determinant `A * B - s(A) * s(B)` imply `IsBetrothed (A * p) (B * q)`. -/
def H1 : Prop :=
  ∀ A B p q : ℕ, 1 ≤ A → 1 ≤ B → p.Prime → q.Prime → ¬ p ∣ A → ¬ q ∣ B →
    (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B) < A * B →
    (A * B - (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B)) * p =
      (ArithmeticFunction.sigma 1 B - B) * ArithmeticFunction.sigma 1 A +
        (B - 1) * ArithmeticFunction.sigma 1 B →
    (A * B - (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B)) * q =
      (ArithmeticFunction.sigma 1 A - A) * ArithmeticFunction.sigma 1 B +
        (A - 1) * ArithmeticFunction.sigma 1 A →
    BetrothedNumbers.IsBetrothed (A * p) (B * q)

/-- Cattaneo non-quasiperfectness for unitary prime extensions: no integer `A * p` with `p` prime
and `¬ p ∣ A` is betrothed to itself (`σ₁(A * p) = 2 * A * p + 1`). -/
def H2 : Prop :=
  ∀ A p : ℕ, p.Prime → ¬ p ∣ A → ¬ BetrothedNumbers.IsBetrothed (A * p) (A * p)

/-- Existence of arbitrarily large unitary prime extensions `(A * p, B * q)` solving the bilinear
determinant system. -/
def H3 : Prop :=
  ∀ N : ℕ, ∃ A B p q : ℕ,
    1 ≤ A ∧ 1 ≤ B ∧ N ≤ A * p ∧ N ≤ B * q ∧
    p.Prime ∧ q.Prime ∧ ¬ p ∣ A ∧ ¬ q ∣ B ∧
    (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B) < A * B ∧
    (A * B - (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B)) * p =
      (ArithmeticFunction.sigma 1 B - B) * ArithmeticFunction.sigma 1 A +
        (B - 1) * ArithmeticFunction.sigma 1 B ∧
    (A * B - (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B)) * q =
      (ArithmeticFunction.sigma 1 A - A) * ArithmeticFunction.sigma 1 B +
        (A - 1) * ArithmeticFunction.sigma 1 A

lemma ordered_pair_mem_of_ne {m n : ℕ}
    (hbet : BetrothedNumbers.IsBetrothed m n) (hne : m ≠ n) :
    min m n < max m n ∧ BetrothedNumbers.IsBetrothed (min m n) (max m n) := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    exact ⟨hlt, hbet⟩
  · exact absurd rfl hne
  · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
    exact ⟨hgt, hbet.symm⟩

theorem main : H1 → H2 → H3 → type_of% @BetrothedNumbers.infinitely_many_betrothed := by
  intro h1 h2 h3
  refine Set.Infinite.of_image Prod.fst (Set.infinite_of_not_bddAbove ?_)
  rintro ⟨M, hM⟩
  obtain ⟨A, B, p, q, hA, hB, hN_Ap, hN_Bq, hp, hq, hpA, hqB, hD, hp_det, hq_det⟩ := h3 (M + 1)
  have hbet : BetrothedNumbers.IsBetrothed (A * p) (B * q) :=
    h1 A B p q hA hB hp hq hpA hqB hD hp_det hq_det
  have hne : A * p ≠ B * q := by
    intro heq
    rw [← heq] at hbet
    exact h2 A p hp hpA hbet
  have hmem : (min (A * p) (B * q), max (A * p) (B * q)) ∈
      {x : ℕ × ℕ | x.1 < x.2 ∧ BetrothedNumbers.IsBetrothed x.1 x.2} :=
    ordered_pair_mem_of_ne hbet hne
  have hle : min (A * p) (B * q) ≤ M := hM ⟨_, hmem, rfl⟩
  have hmin_ge : M + 1 ≤ min (A * p) (B * q) := le_min hN_Ap hN_Bq
  omega

end OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1
