import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# A common fixed linear order for rank-into-rank embeddings

Source: https://mathoverflow.net/questions/320417
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

For a limit ordinal λ, must finitely many elementary self-embeddings of the membership
structure on V_(λ+1) have a common fixed strict linear order of V_λ? The order is coded
as a set of Kuratowski pairs in V_(λ+1).
-/

namespace OMA.S_mo_320417

open FirstOrder
open scoped FirstOrder

universe u

/-- The sole nonlogical symbol is binary membership. -/
inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

/-- The first-order language of set theory. -/
def membershipLanguage : Language where
  Functions := fun _ => Empty
  Relations := MembershipSymbol

/-- The elements of a level of the von Neumann hierarchy. -/
abbrev RankStage (level : Ordinal.{u}) : Type (u + 1) :=
  {x : ZFSet.{u} // x ∈ ZFSet.vonNeumann level}

instance rankStageStructure (level : Ordinal.{u}) : membershipLanguage.Structure (RankStage level) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {_} r => match r with
    | MembershipSymbol.mem => fun x => (x 0).val ∈ (x 1).val

/-- The strict relation whose ordered pairs belong to A. -/
def codedOrder (level : Ordinal.{u}) (A : ZFSet.{u}) (x y : RankStage level) : Prop :=
  ZFSet.pair x.val y.val ∈ A

theorem main :
    ∀ (level : Ordinal.{u}), Order.IsSuccLimit level →
      ∀ (n : ℕ) (j : Fin n →
        RankStage (level + 1) ↪ₑ[membershipLanguage] RankStage (level + 1)),
        ∃ A : RankStage (level + 1),
          A.val ⊆ ZFSet.prod (ZFSet.vonNeumann level) (ZFSet.vonNeumann level) ∧
          (∀ x, ¬ codedOrder level A.val x x) ∧
          (∀ x y z, codedOrder level A.val x y → codedOrder level A.val y z →
            codedOrder level A.val x z) ∧
          (∀ x y, x ≠ y → codedOrder level A.val x y ∨ codedOrder level A.val y x) ∧
          ∀ i, j i A = A := by
  sorry

end OMA.S_mo_320417
