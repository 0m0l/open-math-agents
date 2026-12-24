import Mathlib

/-!
# Is every crooked function quadratic?

Source: https://arxiv.org/abs/2608.23888
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_crooked_nonquadratic

/-- The derivative `D_a F(x) = F(x) + F(x + a)` of an `(n, n)`-function in direction `a`. -/
def Der {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (a : Fin n → ZMod 2) :
    (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
  fun x => F x + F (x + a)

/-- `F : 𝔽₂ⁿ → 𝔽₂ⁿ` is crooked (Carlet and Thornburgh, arXiv:2608.23888): for every nonzero `a`,
the image of `D_a F` is an affine hyperplane, a coset `v + H` of a subspace `H` of dimension
`n - 1`. -/
def IsCrooked {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ a : Fin n → ZMod 2, a ≠ 0 → ∃ H : Submodule (ZMod 2) (Fin n → ZMod 2), ∃ v : Fin n → ZMod 2,
    Module.finrank (ZMod 2) H + 1 = n ∧ Set.range (Der F a) = {w | w - v ∈ H}

/-- `F` is quadratic (of algebraic degree at most 2): every derivative `D_a F` is affine, the sum
of a linear map and a constant. -/
def IsQuadratic {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ a : Fin n → ZMod 2, ∃ L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
    ∃ c : Fin n → ZMod 2, ∀ x, Der F a x = L x + c

/-- The open problem recalled by Carlet and Thornburgh (arXiv:2608.23888, Section 1): every known
crooked function is quadratic, and it is open whether non-quadratic crooked functions exist.
Stated as: every crooked `(n, n)`-function is quadratic. A refutation exhibits a non-quadratic
crooked function. -/
theorem main : ∀ n : ℕ, ∀ F : (Fin n → ZMod 2) → (Fin n → ZMod 2),
    IsCrooked F → IsQuadratic F := by
  sorry

end OMA.S_crooked_nonquadratic
