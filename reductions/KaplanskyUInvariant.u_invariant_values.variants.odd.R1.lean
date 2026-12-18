import FormalConjectures.Paper.KaplanskyUInvariant

-- Reduction KaplanskyUInvariant.u_invariant_values.variants.odd.R1 of the expectation that
-- every odd integer n >= 9 is the u-invariant of a field.
-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-reduction)

/-!
# The u-invariant problem for odd values: Karpenko's theorem plus the two open families

`u_invariant_values.variants.odd` asks whether every odd integer `n >= 9` is the `u`-invariant of
some field of characteristic not `2`. The expected answer is yes; the formal-conjectures source
records that, granting Karpenko's theorem (`u_invariant_values.variants.karpenko`), the problem is
open exactly for `n = 2^r - 1` and `n = 2^r - 3` with `r >= 4`, the smallest cases being `15` and
`13`.

This reduction makes that decomposition precise. Every odd `n >= 9` is either of the form
`2^r - 1`, of the form `2^r - 3`, or neither; in the last case Karpenko's theorem applies.

* `H1` (known, Karpenko 2026, Theorem 1.1): if neither `n + 1` nor `n + 3` is a power of two,
  then `n` is a `u`-invariant. This is the already-solved part, and for odd `n >= 9` it is the
  complement of the two families below.
* `H2` (open): the Mersenne family `2^r - 1`, `r >= 4` (15, 31, 63, ...); the first open family.
* `H3` (open): the family `2^r - 3`, `r >= 4` (13, 29, 61, ...); the second open family.

The smallest members of the two open families, `13` and `15`, are themselves catalogue problems
(`u_invariant_values.variants.thirteen`, `u_invariant_values.variants.fifteen`); `H2` and `H3`
isolate the whole families they start.

`main` is a case split on whether `n + 1` or `n + 3` is a power of two. `n >= 9` forces `r >= 4` in
both cases, so the three hypotheses cover every odd `n >= 9`. No hypothesis is stronger than the
target: `H2` and `H3` are the two special cases in which the answer is still unknown, and `H1` is a
theorem of Karpenko.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_odd_R1

open KaplanskyUInvariant

/-- Karpenko's theorem [Karpenko2026, Theorem 1.1]: if neither `n + 1` nor `n + 3` is a power of
two, then some field of characteristic not `2` has `u`-invariant `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ r : ℕ, 2 ^ r ≠ n + 1) → (∀ r : ℕ, 2 ^ r ≠ n + 3) → IsUInvariant n

/-- The Mersenne values `2^r - 1` with `r >= 4` (15, 31, 63, ...) are `u`-invariants. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → IsUInvariant (2 ^ r - 1)

/-- The values `2^r - 3` with `r >= 4` (13, 29, 61, ...) are `u`-invariants. -/
def H3 : Prop :=
  ∀ r : ℕ, 4 ≤ r → IsUInvariant (2 ^ r - 3)

theorem main : H1 → H2 → H3 → type_of% @KaplanskyUInvariant.u_invariant_values.variants.odd := by
  intro h1 h2 h3 n hn hn9
  by_cases hA : ∃ r : ℕ, n + 1 = 2 ^ r
  · obtain ⟨r, hr⟩ := hA
    have hr4 : 4 ≤ r := by
      by_contra hlt
      push Not at hlt
      interval_cases r <;> omega
    have hn' : n = 2 ^ r - 1 := by omega
    rw [hn']
    exact h2 r hr4
  · by_cases hB : ∃ r : ℕ, n + 3 = 2 ^ r
    · obtain ⟨r, hr⟩ := hB
      have hr4 : 4 ≤ r := by
        by_contra hlt
        push Not at hlt
        interval_cases r <;> omega
      have hn' : n = 2 ^ r - 3 := by omega
      rw [hn']
      exact h3 r hr4
    · push Not at hA hB
      exact h1 n (fun r => (hA r).symm) (fun r => (hB r).symm)

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_odd_R1
