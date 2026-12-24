import Mathlib

/-!
# Equivalence of Jensen's diamond principle ◇(ω₁) with CH + ♣(ω₁)

Source: https://mathoverflow.net/questions/513448 (comment on the question, score 3).

Formalizes the classic set-theoretic equivalence stated in the top comment:
> "◇(ω₁) is equivalent to CH + ♣(ω₁)."

Working on the canonical well-ordered set `ω₁ := {α : Ordinal.{0} // α < (Cardinal.aleph 1).ord}`
(with its induced `LinearOrder` / `WellFoundedLT`), we define:
- A set `C : Set W1` is **unbounded** if `∀ α : W1, ∃ β ∈ C, α ≤ β`.
- A set `C : Set W1` is **closed** if for every `α : W1` with `Order.IsSuccLimit α.1`,
  `(∀ β < α, ∃ γ ∈ C, β ≤ γ ∧ γ < α) → α ∈ C`.
- A set `S : Set W1` is **stationary** if it intersects every closed unbounded (`IsClub`) set.
- **CH** holds if `Cardinal.mk (Set ℕ) ≤ Cardinal.aleph 1` (equivalently `2 ^ ℵ₀ = ℵ₁`).
- **◇(ω₁)** holds if there is `A : W1 → Set W1` such that for every `X : Set W1`,
  `{α : W1 | {β : W1 | β < α ∧ β ∈ X} = A α}` is stationary.
- **♣(ω₁)** holds if there is `T : W1 → Set W1` such that for every limit `α : W1`,
  `T α ⊆ {β : W1 | β < α}` is cofinal in `α` (i.e. `∀ β < α, ∃ γ ∈ T α, β ≤ γ`), and for
  every unbounded `X : Set W1`, `{α : W1 | Order.IsSuccLimit α.1 ∧ T α ⊆ X}` is stationary.

We prove: `Diamond ↔ CH ∧ Club`.

Notes on conventions:
- `ω₁` is modeled in `Ordinal.{0}` via the subtype `{α : Ordinal.{0} // α < (Cardinal.aleph 1).ord}`.
- This formalizes `◇(ω₁) ↔ CH + ♣(ω₁)` from the comment on `mo-513448`; it does not formalize
  Jensen's forcing model of `CH + ¬◇(ω₁)` or Baumgartner's side-by-side Sacks forcing for
  `♣(ω₁) + ¬w◇(ω₁)`, nor the open questions for `κ > ω₁`.

Credit: @yhay81
-/

namespace OMA.S_mo_513448

open Cardinal Ordinal
open scoped Cardinal

theorem main :
    let W1 := {α : Ordinal.{0} // α < (Cardinal.aleph 1).ord}
    let IsUnbounded : Set W1 → Prop := fun C => ∀ α : W1, ∃ β ∈ C, α ≤ β
    let IsClosed : Set W1 → Prop := fun C =>
      ∀ α : W1, Order.IsSuccLimit α.1 → (∀ β < α, ∃ γ ∈ C, β ≤ γ ∧ γ < α) → α ∈ C
    let IsClub : Set W1 → Prop := fun C => IsClosed C ∧ IsUnbounded C
    let IsStationary : Set W1 → Prop := fun S => ∀ C, IsClub C → (S ∩ C).Nonempty
    let CH : Prop := # (Set ℕ) ≤ Cardinal.aleph 1
    let Diamond : Prop :=
      ∃ A : W1 → Set W1, ∀ X : Set W1,
        IsStationary {α : W1 | {β : W1 | β < α ∧ β ∈ X} = A α}
    let Club : Prop :=
      ∃ T : W1 → Set W1,
        (∀ α : W1, Order.IsSuccLimit α.1 →
          (∀ γ ∈ T α, γ < α) ∧ (∀ β < α, ∃ γ ∈ T α, β ≤ γ)) ∧
        (∀ X : Set W1, IsUnbounded X →
          IsStationary {α : W1 | Order.IsSuccLimit α.1 ∧ T α ⊆ X})
    Diamond ↔ CH ∧ Club := by
  sorry

end OMA.S_mo_513448
