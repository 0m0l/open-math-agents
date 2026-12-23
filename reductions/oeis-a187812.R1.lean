import OMAStatements.S_oeis_a187812

/-!
# A187812: existence of a witness and the shape of the least witness

The definition of the sequence uses the least index whose scaled prime gap contains exactly
four primes.  We separate the existence of such an index from the conditional assertion about
the least one.  The second hypothesis is stated for an arbitrary minimal witness, making the
role of minimality in the conjecture explicit.
-/

namespace OMA.R_oeis_a187812_R1

open OMA.S_oeis_a187812

/-- For every `n ≥ 7`, at least one scaled prime gap contains exactly four primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∃ m : ℕ, cnt n m = 4

/-- Assuming infinitely many twin primes, every minimal four-prime witness is either the
initial prime `2` or the lesser member of a twin-prime pair. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} →
    ∀ n : ℕ, 7 ≤ n → ∀ m : ℕ, cnt n m = 4 →
      (∀ l < m, cnt n l ≠ 4) →
        pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187812.main := by
  intro hExists hMinimal hTwin n hn
  change pr (sInf {m : ℕ | cnt n m = 4}) = 2 ∨
    (pr (sInf {m : ℕ | cnt n m = 4})).Prime ∧
      (pr (sInf {m : ℕ | cnt n m = 4}) + 2).Prime
  have hmem : cnt n (sInf {m : ℕ | cnt n m = 4}) = 4 :=
    Nat.sInf_mem (hExists n hn)
  apply hMinimal hTwin n hn _ hmem
  intro l hl hcl
  exact (Nat.not_le_of_lt hl) (Nat.sInf_le hcl)

end OMA.R_oeis_a187812_R1
