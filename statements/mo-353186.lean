import Mathlib
/-! # Rigidity for comodules over a Hopf algebra
Source: https://mathoverflow.net/questions/353186

The answer for the category of all comodules is negative. Over the unit Hopf
algebra ℚ, every vector space has its canonical trivial coaction. The comodule
ℕ →₀ ℚ has no dual. We state the obstruction in underlying linear maps:
`ev` is evaluation, `coev` is coevaluation, and `C` is contraction of the
coevaluation tensor against an input. The last equality is the triangle
identity. Thus even one of the two required triangle identities is impossible.
-/
namespace OMA.S_mo_353186
open scoped TensorProduct
 theorem main :
  ¬ ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
    (ev : W →ₗ[ℚ] (ℕ →₀ ℚ) →ₗ[ℚ] ℚ)
    (coev : ℚ →ₗ[ℚ] TensorProduct ℚ (ℕ →₀ ℚ) W)
    (C : TensorProduct ℚ (ℕ →₀ ℚ) W →ₗ[ℚ] ((ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ))),
    (∀ v w x, C (v ⊗ₜ[ℚ] w) x = (ev w x) • v) ∧
    C (coev 1) = LinearMap.id := by sorry
end OMA.S_mo_353186
