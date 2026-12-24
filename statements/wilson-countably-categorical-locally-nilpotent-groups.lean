import Mathlib

/-!
# Wilson conjecture on countably categorical locally nilpotent groups

Source: https://arxiv.org/abs/2608.15664
Credit: @SkylerIreland

Let `G` be a countable group such that `G` is countably categorical, meaning that every countable
group satisfying the same first-order sentences in the language of groups as `G` is isomorphic to
`G`. Assume also that `G` is locally nilpotent, i.e. every finitely generated subgroup of `G` is
nilpotent. Must `G` itself be nilpotent?

The language of groups has the function symbols `1`, `⁻¹` and `*` and no relation symbols; a group
is a structure for it in the evident way, and two groups satisfy the same first-order sentences
when they are elementarily equivalent (`FirstOrder.Language.ElementarilyEquivalent`).
-/

namespace OMA.S_wilson_countably_categorical_locally_nilpotent_groups

open FirstOrder FirstOrder.Language

/-- The function symbols of the language of groups. -/
inductive GroupFunc : ℕ → Type
  | one : GroupFunc 0
  | inv : GroupFunc 1
  | mul : GroupFunc 2

/-- The first-order language of groups. -/
def groupLang : Language :=
  ⟨GroupFunc, fun _ => Empty⟩

/-- A group as a structure for the language of groups. -/
instance groupStructure (G : Type) [Group G] : groupLang.Structure G where
  funMap := fun {n} f x =>
    match n, f with
    | 0, GroupFunc.one => 1
    | 1, GroupFunc.inv => (x 0)⁻¹
    | 2, GroupFunc.mul => x 0 * x 1
  RelMap := fun r _ => Empty.elim r

/-- `G` is countably categorical: every countable group elementarily equivalent to `G` is
isomorphic to `G`. -/
def IsCountablyCategorical (G : Type) [Group G] : Prop :=
  ∀ (H : Type) [Group H] [Countable H], groupLang.ElementarilyEquivalent G H → Nonempty (G ≃* H)

theorem main : ∀ (G : Type) [Group G] [Countable G], IsCountablyCategorical G →
    (∀ K : Subgroup G, K.FG → Group.IsNilpotent K) → Group.IsNilpotent G := by
  sorry

end OMA.S_wilson_countably_categorical_locally_nilpotent_groups
