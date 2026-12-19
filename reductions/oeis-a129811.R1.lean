import OMAStatements.S_oeis_a129811

-- Reduction oeis-a129811.R1 of A129811: Lesser of consecutive prime pairs whose last digits differ by 4.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a129811_R1

open Filter

/-- Counts adjacent primes whose last digits both lie in the two non-square classes modulo five. -/
def H1 : Prop :=
  ∃ᶠ N : ℕ in atTop, N ≤ 5 * ((Finset.range N).filter (fun i =>
    Nat.nth Nat.Prime i % 10 ∈ ({3, 7} : Finset ℕ) ∧
    Nat.nth Nat.Prime (i + 1) % 10 ∈ ({3, 7} : Finset ℕ))).card

/-- Upper bound for the two diagonal patterns within those classes. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, 6 * ((Finset.range N).filter (fun i =>
    Nat.nth Nat.Prime i % 10 ∈ ({3, 7} : Finset ℕ) ∧
    Nat.nth Nat.Prime i % 10 = Nat.nth Nat.Prime (i + 1) % 10)).card ≤ N

lemma infinite_of_prefix_counts (B D : ℕ → Prop) [DecidablePred B] [DecidablePred D]
    (hB : ∃ᶠ N : ℕ in atTop, N ≤ 5 * ((Finset.range N).filter B).card)
    (hD : ∀ᶠ N : ℕ in atTop, 6 * ((Finset.range N).filter D).card ≤ N) :
    {i : ℕ | B i ∧ ¬ D i}.Infinite := by
  classical
  intro hfin
  obtain ⟨N, hB', hD', hN⟩ :=
    (hB.and_eventually (hD.and (eventually_ge_atTop (30 * hfin.toFinset.card + 1)))).exists
  have hsub : (Finset.range N).filter B ⊆ (Finset.range N).filter D ∪ hfin.toFinset := by
    intro i hi
    obtain ⟨hiN, hiB⟩ := Finset.mem_filter.mp hi
    by_cases hiD : D i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiN, hiD⟩)
    · exact Finset.mem_union_right _ (hfin.mem_toFinset.mpr ⟨hiB, hiD⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129811.main := by
  let digit (i : ℕ) := Nat.nth Nat.Prime i % 10
  let B (i : ℕ) : Prop :=
    digit i ∈ ({3, 7} : Finset ℕ) ∧ digit (i + 1) ∈ ({3, 7} : Finset ℕ)
  let D (i : ℕ) : Prop := digit i ∈ ({3, 7} : Finset ℕ) ∧ digit i = digit (i + 1)
  intro hB hD
  have h := infinite_of_prefix_counts B D hB hD
  have inj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  apply (h.image inj.injOn).mono
  rintro _ ⟨i, hi, rfl⟩
  change B i ∧ ¬ D i at hi
  rcases hi with ⟨⟨hi, hj⟩, hd⟩
  have hne : digit i ≠ digit (i + 1) := fun heq => hd ⟨hi, heq⟩
  refine ⟨Nat.prime_nth_prime _, Nat.nth Nat.Prime (i + 1), Nat.prime_nth_prime _,
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i),
    fun _ hl hu hr => hl.not_ge (Nat.le_nth_of_lt_nth_succ hu hr), ?_⟩
  change ((digit i : ℤ) - (digit (i + 1) : ℤ)).natAbs = 4
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with h | h <;> rcases hj with h' | h' <;> simp_all

end OMA.R_oeis_a129811_R1
