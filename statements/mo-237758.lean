import Mathlib

/-!
Source: https://mathoverflow.net/questions/237758
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: algebraic torsion structure only. For an Enriques surface over a finite
field of odd characteristic the standard computation gives second 2-adic etale
cohomology isomorphic to Z_2^10 + Z/2 (rank 10, torsion from the 2-torsion
canonical class). We take that group as the model and prove: every torsion
element is killed by 2, so there is no element of order 4 or more, and the
torsion subgroup has exactly one nonzero element. The identification of etale
cohomology with this model is not formalized.
-/

namespace OMA.S_mo_237758



theorem main :
  (∀ x : (Fin 10 → ℤ_[2]) × ZMod 2, (∃ n : ℕ, n ≠ 0 ∧ n • x = 0) → 2 • x = 0) ∧
  (∃ x : (Fin 10 → ℤ_[2]) × ZMod 2, x ≠ 0 ∧ 2 • x = 0) ∧
  (∀ x : (Fin 10 → ℤ_[2]) × ZMod 2, 2 • x = 0 → x = 0 ∨ x = (0, 1)) := by
  sorry

end OMA.S_mo_237758
