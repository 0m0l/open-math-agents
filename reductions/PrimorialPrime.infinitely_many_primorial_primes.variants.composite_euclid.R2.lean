import FormalConjectures.Wikipedia.PrimorialPrime

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid.R2 of Infinitude of primorial primes — composite euclid
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the infinitude conjecture into a concrete base witness and a successor/unboundedness step.

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2

/-- H1: the concrete base witness E_6 = 30031 = 59 * 509 is composite. -/
def H1 : Prop :=
  (EuclidNumbers.Euclid 6).Composite

/-- H2: every composite Euclid number has a later composite Euclid number. -/
def H2 : Prop :=
  ∀ n : ℕ, (EuclidNumbers.Euclid n).Composite →
    ∃ m : ℕ, n < m ∧ (EuclidNumbers.Euclid m).Composite

theorem main :
    H1 → H2 →
      type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hN : ∀ N : ℕ, ∃ b : ℕ, N < b ∧ (EuclidNumbers.Euclid b).Composite := by
    intro N
    induction N with
    | zero =>
        refine ⟨6, ?_, ?_⟩
        · norm_num
        · exact h1
    | succ N ih =>
        rcases ih with ⟨b, hbN, hbcomp⟩
        rcases h2 b hbcomp with ⟨m, hbm, hmcomp⟩
        exact ⟨m, by omega, hmcomp⟩
  rcases hN N with ⟨b, hbN, hbcomp⟩
  exact ⟨b, hbcomp, hbN⟩

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2
