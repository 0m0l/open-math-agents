import FormalConjectures.ErdosProblems.«402»

-- Reduction Erdos402.erdos_402.variants.equality.R2 of Erdős Problem 402 — equality
-- Credit: @ttoino
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Reference for H1: Balasubramanian and Soundararajan, Acta Arith. 75 (1996), Theorem 1.1.

/-! Split the equality classification by the cardinality of `A`.

* `H1` is the `N ≥ 5` case, i.e. the published strong Graham theorem of
  Balasubramanian–Soundararajan (1996), which already proves the equality classification for
  all sufficiently (in fact all) `N ≥ 5`.
* `H2` is the `N ≤ 4` case: a finite classification (the sub-case where the exceptional
  set `{2,3,4,6}` lives).

`main` assembles the two by a case split on `A.card`. -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R2

/-- Balasubramanian–Soundararajan 1996, Theorem 1.1, in the form needed: for `N ≥ 5`, the
only sets satisfying the upper inequality are the two extremal families. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, 5 ≤ A.card → 0 ∉ A → A.gcd id = 1 →
    (∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ (a.gcd b : ℚ)) →
    A = Finset.Icc 1 A.card ∨
    A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·)

/-- The `N ≤ 4` classification. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A.card ≤ 4 → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ (a.gcd b : ℚ)) →
    A = Finset.Icc 1 A.card ∨
    A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
    A = {2, 3, 4, 6}

/-- Assembly of the two cardinality ranges into the exact desk statement. -/
theorem main : H1 → H2 → type_of% @Erdos402.erdos_402.variants.equality := by
  intro h1 h2 A h0 hne hg hineq
  by_cases h5 : 5 ≤ A.card
  · rcases h1 A h5 h0 hg hineq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact h2 A (by omega) h0 hne hg hineq

end OMA.R_Erdos402_erdos_402_variants_equality_R2
