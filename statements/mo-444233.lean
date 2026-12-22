import Mathlib

/-!
# Strict symmetric bounded Bezout coefficients need not exist

Source: https://mathoverflow.net/questions/444233
Credit: @jaredwilder

READING CHOICES:
- The source proposes a concrete integer program with two unknown integers u,v, strict symmetric bounds -q/2<u<q/2 and -a/2<v<a/2, and the exact Bezout equation a*u+q*v=1.
- The inputs a,q are positive natural numbers and coprime, as explicitly assumed in the first paragraph.
- Multiplying strict inequalities by two converts the half-integer bounds exactly into linear integer inequalities, so this formalization avoids any rounded integer division.
- The universal assertion to test is that this proposed integer program is feasible for each positive coprime pair; a counterexample rules out computing a solution to this exact program in general.
- The broader algorithmic question of modular inverse in NC without a Euclidean algorithm remains distinct. Falsity of these strict bounds alone does not disprove the existence of other algorithms.
-/

namespace OMA.S_mo_444233

/-- Universal feasibility of the proposed strictly half-bounded Bezout program. -/
theorem main : ∀ (a q : ℕ), 0 < a → 0 < q → Nat.Coprime a q →
    ∃ u v : ℤ,
      (-(q : ℤ) < 2*u ∧ 2*u < (q : ℤ)) ∧
      (-(a : ℤ) < 2*v ∧ 2*v < (a : ℤ)) ∧
      (a : ℤ)*u + (q : ℤ)*v = 1 := by
  sorry

end OMA.S_mo_444233
