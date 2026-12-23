import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, eu⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [eu] at hi
  have h := hX.mul (hi.comp_hasDerivAt t hY)
  change HasDerivAt (X * (Ring.inverse ∘ Y)) _ t
  convert h using 1
  simp [Function.comp_def, ← eu, mul_assoc, sub_eq_add_neg]
