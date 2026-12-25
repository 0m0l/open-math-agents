import Mathlib

/-!
Source: https://mathoverflow.net/questions/95603
Credit: @Kay0k1

Rank one minuscule weight: two distinct monic inversion-invariant Laurent families with the same Macdonald limit z+1/z for fixed real parameters. Constant perturbations show nonuniqueness under the stated conditions, not identification of the geometric family.
-/

namespace OMA.S_mo_95603

theorem main :
  ∀ q t z : ℝ, z ≠ 0 → q ≠ t →
    let P := fun (n : ℕ) (w : ℝ) => w + w⁻¹ + (q-t)/(n+1 : ℝ)
    (∀ n, P n z⁻¹ = P n z ∧ P n z ≠ z + z⁻¹) ∧
    Filter.Tendsto (fun n => P n z) Filter.atTop (nhds (z + z⁻¹)) := by
  sorry

end OMA.S_mo_95603
