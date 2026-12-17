import Mathlib

/-!
# Monotonicity properties of `δ`-strongly compact cardinals (Bagaria–Magidor)

Source: https://mathoverflow.net/questions/194087

The question recalls the Bagaria–Magidor definition of a `δ`-strongly compact cardinal: a cardinal
`κ` such that for every index set `I`, every `κ`-complete proper filter on `I` extends to a
`δ`-complete ultrafilter on `I`. As noted in the question and Joel David Hamkins' comment, this
property is upward-monotone in `κ`, downward-monotone in `δ`, and at `δ = ℵ₀` holds for every
cardinal `κ` via the Ultrafilter Lemma.
-/

namespace OMA.S_mo_194087

/-- A filter `F` on `I` is `κ`-complete if it is closed under intersections of families
indexed by any type of cardinality strictly less than `κ`. -/
def IsKappaComplete {I : Type} (κ : Cardinal.{0}) (F : Filter I) : Prop :=
  ∀ (J : Type), Cardinal.mk J < κ →
    ∀ (S : J → Set I), (∀ j : J, S j ∈ F) → (⋂ j : J, S j) ∈ F

/-- A cardinal `κ` is `δ`-strongly compact (in the Bagaria–Magidor sense) if every `κ`-complete
proper filter on any index set `I` can be extended to a `δ`-complete ultrafilter on `I`. -/
def IsDeltaStronglyCompact (δ κ : Cardinal.{0}) : Prop :=
  ∀ (I : Type) (F : Filter I), F.NeBot → IsKappaComplete κ F →
    ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ IsKappaComplete δ (U : Filter I)

/-- `IsDeltaStronglyCompact δ κ` is upward-monotone in `κ`, downward-monotone in `δ`, and holds
for all `κ` when `δ = ℵ₀` (finite completeness). -/
theorem main :
    (∀ δ κ κ' : Cardinal.{0}, κ ≤ κ' →
      IsDeltaStronglyCompact δ κ → IsDeltaStronglyCompact δ κ') ∧
    (∀ δ' δ κ : Cardinal.{0}, δ' ≤ δ →
      IsDeltaStronglyCompact δ κ → IsDeltaStronglyCompact δ' κ) ∧
    (∀ κ : Cardinal.{0}, IsDeltaStronglyCompact Cardinal.aleph0 κ) := by
  sorry

end OMA.S_mo_194087
