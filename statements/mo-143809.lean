import Mathlib

/-!
# Norming functionals from the Hahn-Banach theorem

The question asks which Banach spaces `E` over a complete normed field are proper (the projective
seminorm on every tensor power of `E` is a norm), and recalls that over `ℝ` and `ℂ` every `E` is
proper, which textbooks prove with the Hahn-Banach theorem. Formalized here: the Hahn-Banach
consequence those proofs use: over `ℝ` or `ℂ`, every nonzero vector `x` of a normed space has a
continuous linear functional of norm `1` taking the value `‖x‖` at `x`.

Source: https://mathoverflow.net/questions/143809
-/

namespace OMA.S_mo_143809

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E), x ≠ 0 →
    ∃ g : StrongDual 𝕜 E, ‖g‖ = 1 ∧ g x = ((‖x‖ : ℝ) : 𝕜) := by
  sorry

end OMA.S_mo_143809
