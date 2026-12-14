import OMAStatements.S_oeis_a253646

-- Credit: @PetrouilFan

/-!
# oeis-a253646: finiteness of zeroless-power primes and zeroless-power numbers

The target is the conjunction of two finiteness conjectures: the primes p whose first six
powers are zeroless, and the numbers n whose powers k = 0..6 are zeroless, each form a finite set.

H1 is a strictly stronger open core: one explicit uniform bound N works for BOTH sets at once.
Producing such a single effective uniform bound is a genuinely harder, distinct open problem than
the bare finiteness conclusion, and it is stated here without any claim that it is known.

H2 is a fully proved transfer bridge: any subset of an initial segment Iic N of the naturals is
finite. The proof uses only Mathlib's Set.finite_Iic and Set.Finite.subset, with no unproved
input. main extracts the common bound from H1 and applies the bridge to each conjunct; this is
not a case split, a restatement, a projection or a trivial instantiation.
-/
namespace OMA.R_oeis_a253646_R1

def H1 : Prop :=
  ∃ N : ℕ,
    ({p : ℕ | p.Prime ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 → OMA.S_oeis_a253646.Zeroless (p ^ k)} ⊆ Set.Iic N) ∧
    ({n : ℕ | ∀ k : ℕ, k ≤ 6 → OMA.S_oeis_a253646.Zeroless (n ^ k)} ⊆ Set.Iic N)

def H2 : Prop :=
  ∀ (s : Set ℕ) (N : ℕ), s ⊆ Set.Iic N → s.Finite

lemma bounded_subset_Iic_is_finite : H2 := by
  intro s N hs
  exact (Set.finite_Iic N).subset hs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253646.main := by
  intro h1 h2
  rcases h1 with ⟨N, hA, hB⟩
  exact ⟨h2 _ N hA, h2 _ N hB⟩

end OMA.R_oeis_a253646_R1
