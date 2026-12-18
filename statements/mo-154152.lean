import Mathlib

/-!
# Effective rational points on a diagonal conic (Legendre / Holzer type bound)
Source: https://mathoverflow.net/questions/154152
The asker wonders whether the proof of Hasse-Minkowski for `a X^2 + b Y^2 = c Z^2` can produce
an explicit nontrivial solution. Precise claim (a Legendre-type theorem with an effective bound,
in the spirit of Holzer's theorem): for positive pairwise coprime squarefree `a, b, c`, if the
conic has a nontrivial integer (equivalently rational) solution, then it has one of height at
most `2abc`; so a solution is found by a finite search, and the local-to-global argument can be
made effective. The proof is a pigeonhole (Minkowski type) argument on a lattice of index `abc`.
-/

namespace OMA.S_mo_154152

theorem main : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Squarefree a → Squarefree b → Squarefree c →
    Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime a c →
    (∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℤ) * x ^ 2 + b * y ^ 2 = c * z ^ 2) →
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℤ) * x ^ 2 + b * y ^ 2 = c * z ^ 2 ∧
      |x| ≤ 2 * a * b * c ∧ |y| ≤ 2 * a * b * c ∧ |z| ≤ 2 * a * b * c := by
  sorry

end OMA.S_mo_154152
