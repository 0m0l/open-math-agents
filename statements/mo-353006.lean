import Mathlib

/-!
# Failure of (1, 2) stability for a compact set in R^2 with measure-zero boundary

Source: https://mathoverflow.net/questions/353006
Credit: @agi2029

Disproves the test question in MathOverflow 353006 asking whether a set E in R^n
whose boundary has Lebesgue measure zero must be (1, 2) stable (W_0^{1,2}(E) = W_0^{1,2}(E^0)).
Exhibits a compact perforated disk E in R^2 with volume(frontier E) = 0 and an explicit
H^1(R^2)-limit (u, g) of C^1_c(R^2) functions that vanishes pointwise everywhere outside E
(hence u belongs to W_0^{1,2}(E)) while remaining uniformly bounded away in H^1(R^2)
from every C^1_c(R^2) test function supported in the interior of E (hence u does not
belong to W_0^{1,2}(E^0)).
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_353006

noncomputable abbrev R2 := EuclideanSpace ℝ (Fin 2)

noncomputable def h1SqDiff
    (u : R2 → ℝ) (g : R2 → (R2 →L[ℝ] ℝ))
    (v : R2 → ℝ) (gv : R2 → (R2 →L[ℝ] ℝ)) : ℝ :=
  ∫ z : R2, (u z - v z) ^ 2 + ‖g z - gv z‖ ^ 2

theorem main :
    ∃ (E : Set R2) (u : R2 → ℝ) (g : R2 → (R2 →L[ℝ] ℝ)) (c : ℝ),
      IsCompact E ∧
      volume (frontier E) = 0 ∧
      0 < c ∧
      Integrable (fun z : R2 => (u z) ^ 2 + ‖g z‖ ^ 2) ∧
      (∀ z : R2, z ∉ E → u z = 0) ∧
      (∃ s : ℕ → R2 → ℝ,
        (∀ n : ℕ, ContDiff ℝ 1 (s n) ∧ HasCompactSupport (s n)) ∧
        Tendsto (fun n : ℕ => h1SqDiff (s n) (fderiv ℝ (s n)) u g) atTop (nhds 0)) ∧
      (∀ φ : R2 → ℝ,
        ContDiff ℝ 1 φ →
        HasCompactSupport φ →
        tsupport φ ⊆ interior E →
        c ≤ h1SqDiff u g φ (fderiv ℝ φ)) := by
  sorry

end OMA.S_mo_353006
