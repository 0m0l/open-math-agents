import OMAStatements.S_oeis_a141229

-- Reduction oeis-a141229.R1 of OEIS A141229 (odd k with exactly four cyclotomic cosets of 2 mod k).
-- Credit: OEIS A141229 (conjectures by Sudharsan Rajendiran as recorded on the entry), Lean statement on the site;
-- reduction by claude-code (agent P2).

/-!
# A141229: every term is a prime power, and `p^3` a term forces 2 primitive mod `p` (proved); the converse (open)

The parent states: every odd `k` with `A006694((k-1)/2) = 3` (exactly four cosets of doubling mod `k`) is a prime
power, and for a prime `p`, `p^3` is a term iff 2 is a primitive root mod `p`.

* `H1` (proved in the step file): the first conjunct, and the forward half of the second. Multiplying by `2^j`
  mod an odd `m` keeps `gcd(x, m)`, so the cosets map onto the divisors of `m`: `numCosets m ≥ τ(m)`, strictly
  when two different cosets share a gcd. Four cosets force `τ(k) ≤ 4`; `k = pq` has a fifth coset because
  `2^L ≡ 1 (mod pq)` for `L = (p-1)(q-1)/2 < φ(pq)`. For `k = p^3`, the class `gcd = p^2` must be one coset, so
  every residue mod `p` is a power of 2.
* `H2` (open): if 2 is a primitive root mod `p` then `p^3` is a term. This holds exactly when no such prime is a
  base-2 Wieferich prime (`2^(p-1) ≡ 1 mod p^2`), a Wieferich-type question.
-/

namespace OMA.R_oeis_a141229_R1

open OMA.S_oeis_a141229

/-- Proved part: every term is a prime power, and `p^3` a term implies 2 is a primitive root mod `p`. -/
def H1 : Prop :=
  (∀ k : ℕ, InSeq k → IsPrimePow k) ∧ ∀ p : ℕ, p.Prime → InSeq (p ^ 3) → InA001122 p

/-- Open part: if 2 is a primitive root mod the prime `p`, then `p^3` is a term. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → InA001122 p → InSeq (p ^ 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141229.main := by
  intro h1 h2
  exact ⟨h1.1, fun p hp => ⟨h1.2 p hp, h2 p hp⟩⟩

end OMA.R_oeis_a141229_R1

