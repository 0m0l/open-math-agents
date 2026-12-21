import OMAStatements.S_wp_selberg_s_1_4_conjecture
import Mathlib.Tactic

-- Reduction wp-selberg-s-1-4-conjecture.R2 of Selberg's 1/4 eigenvalue conjecture
-- Credit: @zxcipo753

/-!
# Full modular group and eigenvalue-band split for Selberg's `1 / 4` conjecture

Separates the full modular group `SL(2, ℤ)` and partitions the exceptional spectrum `(0, 1 / 4)`
of proper congruence subgroups at the clean threshold `6 / 25`:

* `H1`: full modular group (`Γ = ⊤`).
* `H2`: proper congruence subgroups (`Γ ≠ ⊤`), lower band `0 < eigenvalue < 6 / 25`.
* `H3`: proper congruence subgroups (`Γ ≠ ⊤`), upper band `6 / 25 ≤ eigenvalue < 1 / 4`.
-/

namespace OMA.R_wp_selberg_s_1_4_conjecture_R2

open MeasureTheory
open scoped ContDiff MatrixGroups UpperHalfPlane

/-- Selberg's `1 / 4` bound for the full modular group `SL(2, ℤ)`. -/
def H1 : Prop :=
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 0 < eigenvalue →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : SL(2, ℤ)) (z : ℍ), f ((g • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    1 / 4 ≤ eigenvalue

/-- Exclusion of positive eigenvalues below `6 / 25` on proper congruence subgroups. -/
def H2 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)), CongruenceSubgroup.IsCongruenceSubgroup Γ → Γ ≠ ⊤ →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 0 < eigenvalue → eigenvalue < 6 / 25 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : Γ) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    False

/-- Exclusion of eigenvalues in `[6 / 25, 1 / 4)` on proper congruence subgroups. -/
def H3 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)), CongruenceSubgroup.IsCongruenceSubgroup Γ → Γ ≠ ⊤ →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 6 / 25 ≤ eigenvalue → eigenvalue < 1 / 4 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : Γ) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_selberg_s_1_4_conjecture.main := by
  intro h1 h2 h3 Γ hΓ f eigenvalue hpos hsm hne hinv hint hlap
  by_cases htop : Γ = ⊤
  · subst htop
    exact h1 f eigenvalue hpos hsm hne (fun g z => hinv ⟨g, trivial⟩ z) hint hlap
  · by_cases hge : (1 / 4 : ℝ) ≤ eigenvalue
    · exact hge
    · have hlt : eigenvalue < 1 / 4 := lt_of_not_ge hge
      by_cases hlow : eigenvalue < 6 / 25
      · exact False.elim (h2 Γ hΓ htop f eigenvalue hpos hlow hsm hne hinv hint hlap)
      · exact False.elim (h3 Γ hΓ htop f eigenvalue (le_of_not_gt hlow) hlt hsm hne hinv hint hlap)

end OMA.R_wp_selberg_s_1_4_conjecture_R2
