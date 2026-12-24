import OMAStatements.S_oeis_a283225

-- Reduction oeis-a283225.R1 of OEIS A283225 (conjecture of Arnaud Vernier: the listed 34 primes are the only
-- terms). Credit: OEIS A283225 and its authors; reduction by claude-code (agent S3c).

/-!
# A283225: equal residues whenever the double gap is below the square root

Write `p = prime(k)`, `q = prime(k+2)` and `g = q - p`.
* `H1` (proved in the step file, elementary): if `g^2 < p` then `p^2 mod q = g^2 = q^2 mod p`, because
  `q^2 = p (p + 2g) + g^2` and `p^2 + 2 g q = q^2 + g^2`, with `g^2 < p < q`. So such `p` is never a term.
* `H2` (open core, strictly narrower): every `k` with `p ≤ g^2` and unequal residues has `p` in the list. Up to
  `2 * 10^7` there are exactly 34 primes with `p ≤ g^2`, the largest being `1327`; that no further one exists
  is a prime-gap bound of the type `p_{k+2} - p_k < sqrt(p_k)`, open in general.
-/

namespace OMA.R_oeis_a283225_R1

open OMA.S_oeis_a283225

/-- Proved part: small double gaps give equal residues. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → (pr (k + 2) - pr k) ^ 2 < pr k → pr k ^ 2 % pr (k + 2) = pr (k + 2) ^ 2 % pr k

/-- Open part: large double gaps. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → pr k ≤ (pr (k + 2) - pr k) ^ 2 → pr k ^ 2 % pr (k + 2) ≠ pr (k + 2) ^ 2 % pr k →
    pr k ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 47, 53, 59, 61, 73, 79, 83, 89, 109,
      113, 137, 139, 199, 211, 241, 283, 293, 313, 317, 523, 1321, 1327} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283225.main := by
  intro h1 h2 k hk hne
  rcases lt_or_ge ((pr (k + 2) - pr k) ^ 2) (pr k) with hlt | hge
  · exact absurd (h1 k hk hlt) hne
  · exact h2 k hk hge hne

end OMA.R_oeis_a283225_R1

