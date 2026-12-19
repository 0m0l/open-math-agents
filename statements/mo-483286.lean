import Mathlib

/-!
# GL_n, SL_n and PGL_n for n ≥ 3 admit no Shimura datum (axiom SV2 fails)
Source: https://mathoverflow.net/questions/483286

The asker has heard that some reductive groups `G` over `ℚ` admit no Shimura datum and asks
whether this is really true and which groups are known examples.

A Shimura datum `(G, X)` consists of homomorphisms `h : 𝕊 → G_ℝ` from the Deligne torus
(`𝕊(ℝ) = ℂˣ`) satisfying Deligne's axioms SV1-SV3; axiom SV2 demands that `ad h(i)` is a
Cartan involution of the adjoint group, i.e. of its Lie algebra. For `G = GL_n`, `SL_n` or
`PGL_n` the adjoint Lie algebra is `sl_n(ℝ)` (traceless real matrices) and `h(i)` acts on it by
conjugation by the invertible real matrix `h(i)`.

We prove: for every `n ≥ 3` and every group homomorphism `h : ℂˣ → GL_n(ℝ)` (algebraic or
not), conjugation by `h(i)` is not a Cartan involution of `sl_n(ℝ)`. Hence SV2 can never hold
and `GL_n`, `SL_n`, `PGL_n` (n ≥ 3) admit no Shimura datum; this confirms the claim the asker
heard, with an explicit infinite family of examples. (For `n = 2` conjugation by a rotation by
a right angle is the Cartan involution `X ↦ -Xᵀ`, matching the modular curve.)

A Cartan involution `θ` of `sl_n(ℝ)` is an involutive Lie algebra automorphism such that
`(X, Y) ↦ -B(X, θ Y)` is positive definite, where `B(X, Y) = 2n tr(XY)` is the Killing form of
`sl_n(ℝ)` (classical formula); this is the predicate `IsCartanInvolution` below.
-/

namespace OMA.S_mo_483286

/-- `θ` is a Cartan involution of `sl_n(ℝ)`: it preserves trace-zero matrices, is linear,
preserves the bracket and is an involution on them, and `-B(X, θ X) > 0` for every nonzero
trace-zero `X`, where `B(X, Y) = 2n tr(XY)` is the Killing form of `sl_n(ℝ)`. -/
def IsCartanInvolution (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  (∀ X, Matrix.trace X = 0 → Matrix.trace (θ X) = 0) ∧
  (∀ X Y, Matrix.trace X = 0 → Matrix.trace Y = 0 → θ (X + Y) = θ X + θ Y) ∧
  (∀ (c : ℝ) X, Matrix.trace X = 0 → θ (c • X) = c • θ X) ∧
  (∀ X Y, Matrix.trace X = 0 → Matrix.trace Y = 0 →
    θ (X * Y - Y * X) = θ X * θ Y - θ Y * θ X) ∧
  (∀ X, Matrix.trace X = 0 → θ (θ X) = X) ∧
  (∀ X, Matrix.trace X = 0 → X ≠ 0 → 0 < -(2 * (n : ℝ) * Matrix.trace (X * θ X)))

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ h : ℂˣ →* GL (Fin n) ℝ,
    ¬ IsCartanInvolution n (fun X => (h (Units.mk0 Complex.I Complex.I_ne_zero) : Matrix (Fin n)
      (Fin n) ℝ) * X * ((h (Units.mk0 Complex.I Complex.I_ne_zero))⁻¹ : GL (Fin n) ℝ)) := by
  sorry

end OMA.S_mo_483286
