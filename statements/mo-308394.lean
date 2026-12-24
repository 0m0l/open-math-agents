import Mathlib

/-!
Source: https://mathoverflow.net/questions/308394
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the abelian-group step behind question 1 (Harder: finite K-groups are rationally trivial). A finite abelian group has zero rationalization, while the finitely generated group Z has nonzero rationalization; so finiteness kills the rational group but finite generation (finite rational dimension) alone does not. No K-theory of varieties is formalized and the Parshin conjecture itself is not addressed.
-/

namespace OMA.S_mo_308394

theorem main :
  (∀ (A : Type) [AddCommGroup A] [Finite A] (x : TensorProduct ℤ A ℚ), x = 0) ∧
  (∃ x : TensorProduct ℤ ℤ ℚ, x ≠ 0) := by
  sorry

end OMA.S_mo_308394
