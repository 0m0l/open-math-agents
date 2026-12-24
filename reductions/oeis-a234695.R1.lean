import OMAStatements.S_oeis_a234695

/-!
# Prime-Counting Duality Reduction for A234695

A234695 conjectures that there are infinitely many primes `p` such that `prime(p) - p + 1` is also
prime, where `prime(p) = nthPrime p = Nat.nth Nat.Prime (p - 1)`.

Writing `q = prime(p)`, we have `p = Nat.primeCounting q` (the number of primes `≤ q`), so
`prime(p) - p + 1 = q - Nat.primeCounting q + 1`. This reduction eliminates `Nat.nth` completely
in favor of `Nat.primeCounting`, splitting the problem into two independent steps:
* `H1`: The inversion identity on primes: for every prime `q`,
  `nthPrime (Nat.primeCounting q) = q`.
* `H2`: The prime-counting formulation of A234695: there are infinitely many primes `q` such that
  both `Nat.primeCounting q` and `q - Nat.primeCounting q + 1` are prime.

From `H1`, `Nat.primeCounting` is injective on primes and maps the set in `H2` into `S`, so
`Set.Infinite.image` and `Set.Infinite.mono` yield `Set.Infinite S`.
-/

namespace OMA.R_oeis_a234695_R1

/-- Inversion identity between `nthPrime` and `Nat.primeCounting` on primes. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → OMA.S_oeis_a234695.nthPrime (Nat.primeCounting q) = q

/-- Prime-counting formulation of A234695: infinitely many primes `q` have both `π(q)` and
`q - π(q) + 1` prime. -/
def H2 : Prop :=
  Set.Infinite {q : ℕ | q.Prime ∧ (Nat.primeCounting q).Prime ∧ (q - Nat.primeCounting q + 1).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234695.main := by
  intro h1 h2
  have hinj : Set.InjOn Nat.primeCounting
      {q : ℕ | q.Prime ∧ (Nat.primeCounting q).Prime ∧ (q - Nat.primeCounting q + 1).Prime} := by
    intro q₁ hq₁ q₂ hq₂ heq
    have e1 : OMA.S_oeis_a234695.nthPrime (Nat.primeCounting q₁) = q₁ := h1 q₁ hq₁.1
    have e2 : OMA.S_oeis_a234695.nthPrime (Nat.primeCounting q₂) = q₂ := h1 q₂ hq₂.1
    rw [← e1, ← e2, heq]
  have hsub : Nat.primeCounting ''
      {q : ℕ | q.Prime ∧ (Nat.primeCounting q).Prime ∧ (q - Nat.primeCounting q + 1).Prime} ⊆
      OMA.S_oeis_a234695.S := by
    rintro p ⟨q, ⟨hq, hpi, hdiff⟩, rfl⟩
    refine ⟨hpi, ?_⟩
    rw [h1 q hq]
    exact hdiff
  exact (h2.image hinj).mono hsub

end OMA.R_oeis_a234695_R1
