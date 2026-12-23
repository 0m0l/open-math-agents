import Mathlib
/-! # Properties of βω minus ω and the P-points
https://mathoverflow.net/questions/95266 -/
namespace OMA.S_mo_95266
open Set Filter Topology
abbrev X := {u : Ultrafilter ℕ // u ∉ range (pure : ℕ → Ultrafilter ℕ)}
def P : Set X := {x | ∀ U : ℕ → Set X, (∀ n, U n ∈ 𝓝 x) → (⋂ n, U n) ∈ 𝓝 x}
abbrev Y := (Pᶜ : Set X)
theorem main : LindelofSpace Y ↔ P = ∅ := by sorry
end OMA.S_mo_95266
