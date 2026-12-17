import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_365429

/-- An abelian group `A` is a Whitehead group (`Ext¹(A, ℤ) = 0`) if every short exact sequence
`0 → ℤ → E → A → 0` of abelian groups splits. -/
def IsWhitehead (A : Type) [AddCommGroup A] : Prop :=
  ∀ (E : Type) [AddCommGroup E] (i : ℤ →+ E) (p : E →+ A),
    Function.Injective i → Function.Surjective p → i.range = p.ker →
    ∃ s : A →+ E, p.comp s = AddMonoidHom.id A

/--
Fundamental properties of Whitehead groups (MathOverflow 365429, Whitehead's Problem):
1. Every free abelian group `I →₀ ℤ` is a Whitehead group.
2. Every Whitehead group `A` has the lifting property along `ℤ →+ ZMod n` for every `n > 0`.
3. Consequently, for every `n > 0`, `ZMod n` is a Whitehead group if and only if `n = 1`.
-/
theorem main :
    (∀ (I : Type), IsWhitehead (I →₀ ℤ)) ∧
    (∀ (A : Type) [AddCommGroup A], IsWhitehead A →
      ∀ (n : ℕ), 0 < n → ∀ (f : A →+ ZMod n),
        ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a) ∧
    (∀ (n : ℕ), 0 < n → (IsWhitehead (ZMod n) ↔ n = 1)) := by
  sorry

end OMA.S_mo_365429
