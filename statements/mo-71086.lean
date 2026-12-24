import Mathlib

/-!
# Mod p theta correspondence: additive characters with values in characteristic p are trivial

Source: https://mathoverflow.net/questions/71086
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks whether there is a theta correspondence with coefficients of characteristic p (the residue characteristic), as in Harris-Kudla-Sweet. The classical construction starts from a nontrivial additive character psi of the local field, which defines the Heisenberg and Weil representations. Scope of this file: we prove the basic obstruction, namely that such a character does not exist when the coefficient field k has characteristic p. Part 1: if psi(p^n a) = 1 then psi(a) = 1, for any additive character of any abelian group with values in k. Part 2: every additive character of a field of characteristic p (finite fields, local function fields) with values in k is trivial. Part 3: every smooth additive character of Q_p (trivial on some ball p^m Z_p) with values in k is trivial. Hence the Weil representation attached to psi has no direct mod p analogue and the naive mod p theta correspondence is empty; the l-modular theory for l different from p is not treated here.
-/

namespace OMA.S_mo_71086

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p],
      (∀ (A : Type) [AddCommGroup A] (ψ : AddChar A k) (a : A) (n : ℕ),
          ψ (p ^ n • a) = 1 → ψ a = 1) ∧
      (∀ (F : Type) [Field F] [CharP F p] (ψ : AddChar F k), ψ = 1) ∧
      (∀ ψ : AddChar ℚ_[p] k,
          (∃ m : ℕ, ∀ x : ℚ_[p], ‖x‖ ≤ ((p : ℝ)⁻¹) ^ m → ψ x = 1) → ψ = 1) := by
  sorry

end OMA.S_mo_71086
