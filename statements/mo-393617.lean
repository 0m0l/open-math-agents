import Mathlib

/-!
# Arrangement of points, lines, and planes

Daniel Sebald asks whether a finite arrangement with the following incidences
exists in Euclidean three-space. All counts are among members of the arrangement.

Source: https://mathoverflow.net/questions/393617
Credit: @kelanok
-/

namespace OMA.S_mo_393617

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Flat := AffineSubspace ℝ Point

theorem main :
    ∃ (points : Finset Point) (lines planes : Finset Flat),
      (∀ line ∈ lines, Module.finrank ℝ line.direction = 1) ∧
      (∀ plane ∈ planes, Module.finrank ℝ plane.direction = 2) ∧
      (∃ p ∈ points, ∃ plane ∈ planes, p ∈ plane) ∧
      (∀ line ∈ lines,
        {p | p ∈ points ∧ p ∈ line}.ncard = 4 ∧
        {plane | plane ∈ planes ∧ line ≤ plane}.ncard = 4) ∧
      (∀ p ∈ points, ∀ plane ∈ planes, p ∈ plane →
        {line | line ∈ lines ∧ p ∈ line ∧ line ≤ plane}.ncard = 4) := by
  sorry

end OMA.S_mo_393617
