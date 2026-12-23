import OMAStatements.S_oeis_a168568

-- Reduction oeis-a168568.R1 of A168568: Primes p such that the concatenation p//29 is a squared prime.
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Writing q = 50k + 23 gives q^2 = 100*(25k^2 + 23k + 5) + 29, so the conjecture is
-- equivalent to the simultaneous-primality (Schinzel/Bateman-Horn) statement H1 for
-- the linear form q = 50k+23 and the quadratic (q^2-29)/100. H2 is the separate,
-- elementary arithmetic step that such a q really produces a member of S, and H3
-- is the separate monotonicity/injectivity step needed to transfer infinitude.
-- H2 and H3 do not contain the open analytic core and are provable unconditionally.

namespace OMA.R_oeis_a168568_R1

/-- The open core: infinitely many primes q congruent to 23 mod 50 for which the
quadratic (q^2 - 29)/100 is also prime. This is an admissible Schinzel H instance
(linear form 50k+23 together with an irreducible quadratic of discriminant 29),
open in the same sense as primes of the form n^2 + 1. -/
def H1 : Prop :=
  Set.Infinite {q : ℕ | Nat.Prime q ∧ q % 50 = 23 ∧ Nat.Prime ((q ^ 2 - 29) / 100)}

/-- Arithmetic membership step: a prime q = 23 mod 50 with (q^2 - 29)/100 prime
yields a member of S. Since q = 50k + 23, q^2 = 100*(25k^2 + 23k + 5) + 29,
so 100 * ((q^2 - 29)/100) + 29 = q^2. -/
def H2 : Prop :=
  ∀ q : ℕ, Nat.Prime q → q % 50 = 23 → Nat.Prime ((q ^ 2 - 29) / 100) →
    ((q ^ 2 - 29) / 100) ∈ OMA.S_oeis_a168568.S

/-- Injectivity of q ↦ (q^2 - 29)/100 on the good q's: because the residue
condition makes the division exact, 100 * f(q) = q^2 - 29, and q^2 determines the
nonnegative q. -/
def H3 : Prop :=
  Set.InjOn (fun q : ℕ => (q ^ 2 - 29) / 100)
    {q : ℕ | Nat.Prime q ∧ q % 50 = 23 ∧ Nat.Prime ((q ^ 2 - 29) / 100)}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a168568.main := by
  intro hH1 hH2 hH3
  let A : Set ℕ := {q : ℕ | Nat.Prime q ∧ q % 50 = 23 ∧ Nat.Prime ((q ^ 2 - 29) / 100)}
  let f : ℕ → ℕ := fun q => (q ^ 2 - 29) / 100
  have hAinf : A.Infinite := hH1
  have hfij : Set.InjOn f A := hH3
  have himg : (f '' A).Infinite := Set.Infinite.image hfij hAinf
  have hsub : f '' A ⊆ OMA.S_oeis_a168568.S := by
    intro p hp
    rcases hp with ⟨q, hqA, rfl⟩
    exact hH2 q hqA.1 hqA.2.1 hqA.2.2
  exact Set.Infinite.mono hsub himg

end OMA.R_oeis_a168568_R1
