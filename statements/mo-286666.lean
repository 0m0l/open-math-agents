import Mathlib

/-!
Source: https://mathoverflow.net/questions/286666
Credit: @Kay0k1

Numerical Newton slope obstruction only. For a finite slope list with duality permutation and total slope g, height is twice g and the positive-slope part has height twice g minus the multiplicity of slope one. Assumes slopes nonnegative; no realization sufficiency.
-/

namespace OMA.S_mo_286666

theorem main :
  ∀ (ι : Type) [Fintype ι] (s : ι → ℚ) (e : Equiv.Perm ι) (g : ℕ),
    (∀ i, 0 ≤ s i) → (∀ i, s (e i) = 1 - s i) → (∑ i, s i) = g →
    Fintype.card ι = 2*g ∧
    (∑ i, if 0 < s i then 1 else 0 : ℕ) + (∑ i, if s i = 1 then 1 else 0 : ℕ) = 2*g := by
  sorry

end OMA.S_mo_286666
