import Mathlib

/-!
# Even vs Odd `GL_2(F)` Galois Representations and Coincidence at Characteristic `2`

Source: https://mathoverflow.net/questions/99575 (question body observing that
for `p = 2`, the theories of even and odd `2`-dimensional representations over
`𝔽̄_p` must coincide).

This statement formalizes the exact algebraic parity distinction for a
representation `ρ : G →* GL_2(K)` equipped with a complex-conjugation
involution `c : G` (`c ^ 2 = 1`):
1. **Sign dichotomy:** for every field `K`, `(ρ c).1.det = 1 ∨ (ρ c).1.det = -1`.
2. **Disjointness in characteristic `≠ 2`:** if `(2 : K) ≠ 0`, then no
   representation is both even (`det ρ(c) = 1`) and odd (`det ρ(c) = -1`), and
   every odd representation has `ρ c` diagonalizable with distinct eigenvalues
   `1` and `-1` (trace `0` and charpoly `X^2 - 1`).
3. **Coincidence at characteristic `2`:** over any field `K` of characteristic
   `2` (e.g. `ZMod 2` or `AlgebraicClosure (ZMod 2)`), `(-1 : K) = 1`, so
   `((ρ c).1.det = 1 ↔ (ρ c).1.det = -1)` — every representation is
   simultaneously even and odd!

What is not formalized: Khare-Wintenberger's theorem (Serre's conjecture) or
an analytic theory of mod-`p` Maass forms.

Credit: @yhay81
-/

namespace OMA.S_mo_99575

theorem main : (∀ (G K : Type) [Group G] [Field K] (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K) (c : G), c ^ 2 = 1 → (ρ c).1.det = 1 ∨ (ρ c).1.det = -1) ∧ (∀ (G K : Type) [Group G] [Field K] (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K) (c : G), c ^ 2 = 1 → (2 : K) ≠ 0 → ¬ ((ρ c).1.det = 1 ∧ (ρ c).1.det = -1) ∧ ((ρ c).1.det = -1 → (ρ c).1.trace = 0 ∧ (ρ c).1.charpoly = Polynomial.X ^ 2 - 1)) ∧ (∀ (G K : Type) [Group G] [Field K] [CharP K 2] (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K) (c : G), (ρ c).1.det = 1 ↔ (ρ c).1.det = -1) := by sorry

end OMA.S_mo_99575
