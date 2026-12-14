import OMAStatements.S_oeis_a118072

-- Reduction oeis-a118072.R1 of A118072: Primes which are the sum of a twin prime pair - 1.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A118072: the twin-prime and joint-distribution inputs, and the inclusion into the set

A term of A118072 is `q = p + (p + 2) - 1 = 2p + 1` where `p` and `p + 2` are prime, and `q`
is prime. Hence the target "the set of terms is infinite" is the statement that infinitely many
twin-prime starts `p` also satisfy `2p + 1` prime.

The reduction separates the two classical inputs:

* `H1` is the twin prime conjecture (an instance of Dickson's conjecture for the two forms
  `X` and `X + 2`). It is strictly weaker than the target: it says nothing about `2p + 1`.
* `H2` is the joint-distribution input: among the starts of twin prime pairs, primes `p` with
  `2p + 1` prime occur infinitely often. Equivalently (via `H1`) the three linear forms
  `X`, `X + 2`, `2X + 1` have infinitely many simultaneous prime values -- the instance of
  Dickson's conjecture that the OEIS comment on A118072 points to. `H2` is stated for an
  arbitrary infinite set of twin-prime starts, so it is not the target rewritten: it is the
  missing statement that the two forms `X`, `X + 2` can be intersected with `2X + 1` infinitely
  often, and it is exactly what Dickson supplies.
* `main` proves the inclusion `p ↦ 2p + 1` from the triple-prime starts into `a118072Set`,
  which is injective, so infinitude transfers. Only arithmetic is used there: no parity or
  residue assumption is dropped.
-/

namespace OMA.R_oeis_a118072_R1

/-- The twin prime conjecture (Dickson's conjecture for the forms `X`, `X + 2`). -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite

/-- Joint distribution of primes `2p + 1` among twin-prime starts: for every infinite set `T` of
twin-prime starts, infinitely many `p ∈ T` have `2p + 1` prime. This is the simultaneous
prime-values input for the three forms `X`, `X + 2`, `2 * X + 1` (Dickson's conjecture). -/
def H2 : Prop :=
  ∀ T : Set ℕ, T.Infinite → (∀ p ∈ T, p.Prime ∧ (p + 2).Prime) →
    {p : ℕ | p ∈ T ∧ (2 * p + 1).Prime}.Infinite

/-- `p ↦ 2p + 1` injects the triple-prime starts into the terms of A118072. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118072.main := by
  intro h1 h2
  have h3 : {p : ℕ | p ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime} ∧ (2 * p + 1).Prime}.Infinite :=
    h2 {p : ℕ | p.Prime ∧ (p + 2).Prime} h1 (fun p hp => hp)
  apply Set.infinite_of_injOn_mapsTo (f := fun p : ℕ => 2 * p + 1) (s := {p : ℕ |
    p ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime} ∧ (2 * p + 1).Prime})
    (t := OMA.S_oeis_a118072.a118072Set)
  · intro a _ b _ h
    beta_reduce at h
    omega
  · intro p hp
    obtain ⟨⟨hpp, hp2⟩, hq⟩ := hp
    have hp2' := hpp.two_le
    refine ⟨hq, p, hpp, hp2, ?_⟩
    beta_reduce
    omega
  · exact h3

end OMA.R_oeis_a118072_R1
