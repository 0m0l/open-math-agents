import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Regular

namespace OMA.S_mo_418979

open ZFSet Cardinal Ordinal

/-- Formalization of Scott's ZFC reformulation (`Specification + Reflection to V_α + Choice`)
and its large-cardinal parallel:
1. **Scott Axioms ⇒ ZFC**: Any transitive class `M : Set ZFSet` satisfying unrestricted
   Specification (`X.sep P ∈ M`), finite-parameter reflection into `V_α ∈ M`, inductive
   successor reflection (`∃ α, V_α ∈ M ∧ ∅ ∈ V_α ∧ ∀ x ∈ V_α, insert x x ∈ V_α`), and
   image reflection satisfies Empty, Pairing, Union, Powerset, Infinity (`ZFSet.omega ∈ M`),
   Replacement, and internal Choice (existence of a choice-function graph in `M`).
2. **ZFC ⇒ Levy–Montague Reflection to `V_α`**: For any lower bound `β : Ordinal`, finite
   parameters `S : Finset ZFSet`, and countable families of unary/binary Skolem functions
   `f, g`, there exists `α ≥ β` such that `S ⊆ V_α` and `V_α` is closed under every `f n` and
   `g n`; in particular `Set.univ` satisfies all Scott hypotheses in Part 1.
3. **Large-Cardinal Parallel (Second-Order Reflection ⇔ Strongly Inaccessible Cardinal)**:
   For any ordinal `α > ω`, `V_α` is closed under powerset and arbitrary second-order
   replacement (`∀ a ∈ V_α, ∀ F, ...`) if and only if `α = κ.ord` for an uncountable
   strongly inaccessible cardinal `κ` (`ℵ₀ < κ ∧ κ.IsRegular ∧ κ.IsStrongLimit`). -/
theorem main :
    -- (1) Scott's reformulation (Specification + Reflection to V_α + Choice) implies ZFC axioms
    (∀ M : Set ZFSet.{0},
      (∀ x ∈ M, ∀ y, y ∈ x → y ∈ M) →
      (∀ X ∈ M, ∀ P : ZFSet.{0} → Prop, X.sep P ∈ M) →
      (∀ S : Finset ZFSet.{0}, (∀ x ∈ S, x ∈ M) →
        ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ S, x ∈ V_ α) →
      (∃ α : Ordinal.{0}, V_ α ∈ M ∧ (∅ : ZFSet.{0}) ∈ V_ α ∧
        ∀ x ∈ V_ α, insert x x ∈ V_ α) →
      (∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
        ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ A, F x ∈ V_ α) →
      (∅ : ZFSet.{0}) ∈ M ∧
      (∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet.{0}) ∈ M) ∧
      (∀ A ∈ M, ⋃₀ A ∈ M) ∧
      (∀ A ∈ M, powerset A ∈ M) ∧
      ZFSet.omega.{0} ∈ M ∧
      (∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
        ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ A, F x = y) ∧
      (∀ A ∈ M, (∀ x ∈ A, x.Nonempty) →
        ∃ G ∈ M, ∀ x ∈ A, ∃ y ∈ x, ZFSet.pair x y ∈ G ∧
          ∀ z, ZFSet.pair x z ∈ G → z = y)) ∧
    -- (2) Levy–Montague Reflection in ZFC: arbitrarily large Skolem-closed levels V_α
    (∀ (β : Ordinal.{0}) (S : Finset ZFSet.{0})
      (f : ℕ → ZFSet.{0} → ZFSet.{0}) (g : ℕ → ZFSet.{0} → ZFSet.{0} → ZFSet.{0}),
      ∃ α : Ordinal.{0}, β ≤ α ∧
        (∀ x ∈ S, x ∈ V_ α) ∧
        (∀ n, ∀ x ∈ V_ α, f n x ∈ V_ α) ∧
        (∀ n, ∀ x ∈ V_ α, ∀ y ∈ V_ α, g n x y ∈ V_ α)) ∧
    -- (3) Second-order reflection / replacement closure of V_α iff α = κ.ord for κ inaccessible
    (∀ α : Ordinal.{0}, ω < α →
      (((∀ x ∈ V_ α, powerset x ∈ V_ α) ∧
        (∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
          ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y)) ↔
       (∃ κ : Cardinal.{0}, ℵ₀ < κ ∧ κ.IsRegular ∧ κ.IsStrongLimit ∧ α = κ.ord))) := by
  sorry

end OMA.S_mo_418979
