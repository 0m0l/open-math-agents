import Mathlib

/-!
# Big APN problem: is there an APN permutation of 8-bit vectors?

Source: https://isitsolved.com/open/IIS-O-0025
Credit: @mattdax

A map `F : 𝔽₂⁸ → 𝔽₂⁸` is almost perfect nonlinear (APN) if for every nonzero `a` and every `b`
the equation `F x + F (x + a) = b` has at most 2 solutions `x`. The question asks whether some
bijective APN map `𝔽₂⁸ → 𝔽₂⁸` exists (an 8-bit S-box with differential uniformity 2).
The statement below asserts existence; its negation answers the question just as well.

Conventions: `𝔽₂⁸` is `Fin 8 → ZMod 2` with coordinatewise addition (bitwise XOR), and a
bijective map is an equivalence `V ≃ V`.
-/

namespace OMA.S_apn_permutation_dim8

/-- The vector space `𝔽₂⁸`. -/
abbrev V := Fin 8 → ZMod 2

/-- `F` is almost perfect nonlinear: for every nonzero `a` and every `b`, the equation
`F x + F (x + a) = b` has at most two solutions `x`. -/
def IsAPN (F : V → V) : Prop :=
  ∀ a b : V, a ≠ 0 → (Finset.univ.filter (fun x : V => F x + F (x + a) = b)).card ≤ 2

/-- There is an APN permutation of `𝔽₂⁸`. -/
theorem main : ∃ F : V ≃ V, IsAPN F := by
  sorry

end OMA.S_apn_permutation_dim8
