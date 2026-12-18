import Mathlib

/-!
# Can the two Dedekind cardinal bounds differ?
Source: https://mathoverflow.net/questions/72130

The question asks whether `ded* λ < ded λ` can be consistent. For each infinite λ the
strict inequality is impossible in classical set theory. Here `ded` bounds the sizes
of linear orders with an order-topologically dense subset of size λ. The definition of
`dedStar` groups the maximal branches of a λ-node tree by their ordinal order type
before taking the supremum. A tree is a partial order with well-ordered strict
predecessors. Every type in the two suprema belongs to the same arbitrary universe.

The posted answer cites Baumgartner's order-to-tree comparison and leaves the final
comparison as a question. The proof uses a comparison-record tree and counts its
branches by height.
-/

namespace OMA.S_mo_72130

universe u

open Cardinal

def IsOrderTree (T : Type u) [PartialOrder T] : Prop :=
  ∀ t : T, IsWellOrder (Set.Iio t) (· < ·)

def BranchesOfHeight (T : Type u) [PartialOrder T] (h : Ordinal.{u}) : Type u :=
  {s : Set T // IsMaxChain (· ≤ ·) s ∧
    ∃ wo : IsWellOrder s (· < ·), @Ordinal.type s (· < ·) wo = h}

noncomputable def ded (κ : Cardinal.{u}) : Cardinal.{u} :=
  sSup {μ | ∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L) (_ : OrderTopology L)
    (D : Set L), Dense D ∧ #D = κ ∧ #L = μ}

noncomputable def dedStar (κ : Cardinal.{u}) : Cardinal.{u} :=
  sSup {μ | ∃ (T : Type u) (_ : PartialOrder T), IsOrderTree T ∧ #T = κ ∧
    ∃ h : Ordinal.{u}, #(BranchesOfHeight T h) = μ}

theorem main : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → ¬ dedStar κ < ded κ := by
  sorry

end OMA.S_mo_72130
