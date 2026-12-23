import OMAStatements.S_oeis_a371511
import Mathlib

/-!
# A371511 and the least arithmetically admissible digit sum

The mandatory digits contribute B = (n-2)(n-1)/2. Any prime containing
all of them exceeds n-1, so its digit sum must be coprime to n-1.
H1 computes the exact minimum allowed by those two constraints and
certifies them for every such prime. H2 is the open ordering question:
can a prime with minimum admissible sum beat every prime with larger sum?

Source: https://oeis.org/A371511 (Chai Wah Wu). The digit-sum test
was also suggested in the A371511 desk notes.
-/

namespace OMA.R_oeis_a371511_R1
open OMA.S_oeis_a371511

/-- Sharp arithmetic threshold, including primes that also use the digit n-1. -/
def H1 : Prop := ∀ n : ℕ, 3 < n →
  let B := (n-2)*(n-1)/2
  let S := {s : ℕ | B ≤ s ∧ s.Coprime (n-1)}
  IsLeast S (if n % 4 = 3 then 2+B else 1+B) ∧
  ∀ p : ℕ, p.Prime → (∀ d < n-1, d ∈ Nat.digits n p) → (Nat.digits n p).sum ∈ S

/-- There is a qualifying prime before every candidate with excess digit sum. -/
def H2 : Prop := ∀ n : ℕ, 3 < n →
  let P := {p : ℕ | p.Prime ∧ (∀ d < n-1, d ∈ Nat.digits n p) ∧ n-1 ∉ Nat.digits n p}
  ∃ p ∈ P, ∀ q ∈ P, ∀ s : ℕ, (n-2)*(n-1)/2 ≤ s → s.Coprime (n-1) →
    s < (Nat.digits n q).sum → p < q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a371511.main := by
  intro arithmetic order n hn
  obtain ⟨p,hp,first⟩ := order n hn
  obtain ⟨⟨hs,lower⟩,valid⟩ := arithmetic n hn
  have ha := Nat.sInf_mem (Set.nonempty_of_mem hp)
  have le := lower (valid (a n) ha.1 ha.2.1)
  apply le_antisymm _ le
  exact le_of_not_gt fun h => (Nat.sInf_le hp).not_gt (first (a n) ha _ hs.1 hs.2 h)

end OMA.R_oeis_a371511_R1
