import OMAStatements.S_mo_338752
import Mathlib

/-!
Part 1: both compositions equal a*b*z plus a constant; comparing at z = 0 gives the relation,
and conversely the relation makes the constants agree. Part 2: z = t / (1 - a) is the common
fixed point. Part 3: the maps multiply differences by a unit-norm scalar.
-/

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  refine ⟨⟨fun h => ?_, fun h z => ?_⟩, fun ha1 h => ?_, fun z w => ⟨?_, ?_⟩⟩
  · have h0 := h 0
    linear_combination h0
  · linear_combination h
  · have hne : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have hinv : (1 - a) * (1 - a)⁻¹ = 1 := mul_inv_cancel₀ hne
    refine ⟨t * (1 - a)⁻¹, ?_, ?_⟩
    · linear_combination (-t) * hinv
    · linear_combination (-u) * hinv - (1 - a)⁻¹ * h
  · rw [dist_eq_norm, dist_eq_norm, show a * z + t - (a * w + t) = a * (z - w) by ring,
      norm_mul, ha, one_mul]
  · rw [dist_eq_norm, dist_eq_norm, show b * z + u - (b * w + u) = b * (z - w) by ring,
      norm_mul, hb, one_mul]
