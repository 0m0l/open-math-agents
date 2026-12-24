import OMAReductions.R_mo_510794_R1

/-!
Split `mo-510794.R1.H2` into:
- `H1`: horizontal planar trace curves (contained in a level plane `q 2 = z`).
- `H2`: non-horizontal trace curves.
-/

namespace OMA.R_mo_510794_R1_H2_R1

open S_mo_510794

/-- Non-circular trace curves lying in a horizontal plane `q 2 = z`. -/
def H1 : Prop :=
  ∀ (H : ℝ) (γ : ℝ → E3) (u : E2 → E3),
    0 < H → IsImmersedSphereCurve γ → IsCMCDisk H γ u →
    (∃ z : ℝ, ∀ t : ℝ, γ t 2 = z) →
    (¬ ∃ (r z : ℝ), 0 < r ∧ Set.range γ =
      {q : E3 | q 2 = z ∧ q 0 ^ 2 + q 1 ^ 2 = r ^ 2}) →
    ∃ v : E2 → E3, IsCMCDisk H γ v ∧ u '' D2 ≠ v '' D2

/-- Trace curves not contained in any horizontal plane. -/
def H2 : Prop :=
  ∀ (H : ℝ) (γ : ℝ → E3) (u : E2 → E3),
    0 < H → IsImmersedSphereCurve γ → IsCMCDisk H γ u →
    (¬ ∃ z : ℝ, ∀ t : ℝ, γ t 2 = z) →
    (¬ ∃ (r z : ℝ), 0 < r ∧ Set.range γ =
      {q : E3 | q 2 = z ∧ q 0 ^ 2 + q 1 ^ 2 = r ^ 2}) →
    ∃ v : E2 → E3, IsCMCDisk H γ v ∧ u '' D2 ≠ v '' D2

theorem main : H1 → H2 → OMA.R_mo_510794_R1.H2 := by
  classical
  intro h1 h2 H γ u hH hγ hu hnot
  by_cases hp : ∃ z : ℝ, ∀ t : ℝ, γ t 2 = z
  · exact h1 H γ u hH hγ hu hp hnot
  · exact h2 H γ u hH hγ hu hp hnot

end OMA.R_mo_510794_R1_H2_R1
