import Mathlib

/-!
# The real Weil group extension `1 → ℂ^× → W_ℝ → ℤ/2 → 1` does not split

Source: https://mathoverflow.net/questions/331084, comment on the question by LSpice: "the
extension `1 → ℂ^× → W_ℝ → ℤ/2ℤ → 1` is non-split (there's a lift of the non-trivial element of
`ℤ/2ℤ` to an element of `W_ℝ` whose square is `-1 ∈ ℂ^×`, but not one whose square is `1`)".
Credit: @yhay81

The real Weil group is modelled in the standard way inside the nonzero real quaternions
`ℍ[ℝ]`: `ℂ^×` is the set of nonzero `a + b i`, `W_ℝ = ℂ^× ∪ j ℂ^×`, and the map `W_ℝ → ℤ/2ℤ`
sends `ℂ^×` to `0` and the other coset `j ℂ^× = {c j + d k | (c, d) ≠ (0, 0)}` to `1`.
Stated here, as in the comment: the lift `j` squares to `-1`; no element `c j + d k` of the
non-trivial coset squares to `1`; hence there is no group homomorphism
`s : ℤ/2ℤ → (Quaternion ℝ)ˣ` (written `Multiplicative (ZMod 2)`) sending the generator into the
non-trivial coset, i.e. the extension has no section.

Not stated here: the question itself (a "Frobenius at the infinite prime" as a limit of the
`Fr_p`) and the other comments on the Weil group and Gamma factors.
-/

namespace OMA.S_mo_331084

/-- The non-trivial coset `j ℂ^×` of `ℂ^×` in the real Weil group, inside `ℍ[ℝ]`. -/
def jCoset : Set (Quaternion ℝ) := {x | x.re = 0 ∧ x.imI = 0 ∧ (x.imJ ≠ 0 ∨ x.imK ≠ 0)}

/-- `j` lies in the non-trivial coset and squares to `-1`, no element of that coset squares to
`1`, and no homomorphism `ℤ/2ℤ → (Quaternion ℝ)ˣ` sends the generator into it. -/
theorem main :
    (⟨0, 0, 1, 0⟩ : Quaternion ℝ) ∈ jCoset ∧ (⟨0, 0, 1, 0⟩ : Quaternion ℝ) ^ 2 = -1 ∧
      (∀ x ∈ jCoset, x ^ 2 ≠ 1) ∧
      ¬ ∃ s : Multiplicative (ZMod 2) →* (Quaternion ℝ)ˣ,
        ((s (Multiplicative.ofAdd 1) : (Quaternion ℝ)ˣ) : Quaternion ℝ) ∈ jCoset := by
  sorry

end OMA.S_mo_331084
