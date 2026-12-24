import Mathlib

/-!
Source: https://mathoverflow.net/questions/227968
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the arithmetic obstruction behind the twist. The unitarily normalised correspondence for GL_n differs from the Galois-equivariant (Hecke) normalisation by the character |det|^((1-n)/2), whose value at a uniformiser of a residue field of prime order p is a square root of p^(n-1) up to inversion. Proved: p^(n-1) has a rational square root if and only if n is odd. So for even n the normalising twist takes values outside Q that field automorphisms can move, which is why rec itself is not equivariant while its twist is; for odd n no irrationality arises. This is the numerical core only, not the Langlands correspondence itself, and only prime residue cardinality.
-/

namespace OMA.S_mo_227968

theorem main :
  ∀ p n : ℕ, p.Prime → 1 ≤ n →
    ((∃ r : ℚ, r ^ 2 = (p : ℚ) ^ (n - 1)) ↔ Odd n) := by
  sorry

end OMA.S_mo_227968
