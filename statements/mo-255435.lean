import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_255435

open Cardinal Ordinal

/-- A node of height `α < ω₁` in a tree of height `ω₁`, represented as a pair `(α, val)`
where `val : Set.Iio ω₁ → ℚ` vanishes from `α` onward. -/
structure Node : Type 1 where
  height : Set.Iio (ω₁ : Ordinal.{0})
  val : Set.Iio (ω₁ : Ordinal.{0}) → ℚ
  zero_of_ge : ∀ β, height ≤ β → val β = 0

/-- Extension partial order on `Node`: `s ≤ t` iff `s.height ≤ t.height` and `s.val` agrees
with `t.val` on all ordinals strictly below `s.height`. -/
def nodeLE (s t : Node) : Prop :=
  s.height ≤ t.height ∧ ∀ β < s.height, s.val β = t.val β

/-- A set `T : Set Node` is an Aronszajn tree on `ω₁` if:
1. It is downward closed under `nodeLE` (every initial segment of a node in `T` is in `T`).
2. Every level `{t ∈ T | t.height = α}` for `α < ω₁` is nonempty and countable.
3. It has no cofinal (`ω₁`-)branch (no chain `b : Set.Iio ω₁ → Node` in `T` with
   `(b α).height = α` for all `α`). -/
def IsAronszajnTree (T : Set Node) : Prop :=
  (∀ s t : Node, t ∈ T → nodeLE s t → s ∈ T) ∧
  (∀ α : Set.Iio (ω₁ : Ordinal.{0}),
    ({t ∈ T | t.height = α}).Nonempty ∧ ({t ∈ T | t.height = α}).Countable) ∧
  ¬ ∃ b : Set.Iio (ω₁ : Ordinal.{0}) → Node,
      (∀ α, b α ∈ T ∧ (b α).height = α) ∧
      (∀ α β, α ≤ β → nodeLE (b α) (b β))

/--
Existence of an Aronszajn tree on `ω₁` (MathOverflow 255435):
In ZFC, there exists a tree of height `ω₁` whose every level is nonempty and countable,
yet which has no cofinal branch (equivalently, `ω₁` fails the tree property).
-/
theorem main : ∃ T : Set Node, IsAronszajnTree T := by
  sorry

end OMA.S_mo_255435
