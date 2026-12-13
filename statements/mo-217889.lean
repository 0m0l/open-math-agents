import Mathlib

/-!
# Periodic cycles of endomorphisms of `ℙⁿ` that miss the critical hypersurface

Source: https://mathoverflow.net/questions/217889
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

The question: let `φ : ℙⁿ → ℙⁿ` be an algebraic morphism of degree `d > 1` (that is,
`φ^* 𝒪(1) = 𝒪(d)`). Is there a periodic cycle of `φ` all of whose points miss the critical
hypersurface of `φ`? (For such a cycle the derivative of the iterate at each of its points is
invertible, i.e. all eigenvalues of the cycle multiplier are nonzero.)

Status: there is no posted answer, but two comments (ACL, and a second commenter confirming the
asker's follow-up) explain why the answer is yes over a field of characteristic `0`: the periodic
points produced over a finite field in Fakhruddin's proof of Zariski density (arXiv:math/0212208,
via Hrushovski's twisted Lang–Weil estimate) have orbits made of Galois conjugates, so the whole
cycle misses any hypersurface defined over the field of definition of `φ` that misses one of its
points; such a cycle is then lifted to characteristic `0`. We state the positive answer over `ℂ`.

Conventions:
* A morphism `φ : ℙⁿ → ℙⁿ` of degree `d` is given by a homogeneous lift
  `F = (F₀, …, Fₙ)`: `n + 1` homogeneous polynomials of degree `d` in `n + 1` variables over `ℂ`
  with no common zero in `ℂⁿ⁺¹ \ {0}`; then `φ [x] = [F x]`.
* `[x]` is periodic of period `k ≥ 1` when `Fᵏ(x) = c • x` for some `c ≠ 0`; its cycle is
  `[x], [F x], …, [F^(k-1) x]` (`k` need not be the exact period).
* The critical hypersurface of `φ` is the zero set of `det J_F`, where `J_F` is the
  `(n+1) × (n+1)` Jacobian matrix of `F`. By Euler's relation `J_F(x) x = d • F(x)` with
  `F(x) ≠ 0`, the differential of `φ` at `[x]` is invertible iff `det J_F(x) ≠ 0`, so a point of
  the cycle misses the critical hypersurface iff `det J_F(Fʲ x) ≠ 0`. This condition does not
  depend on the representative `x` (`det J_F` is homogeneous).
-/

namespace OMA.S_mo_217889

open MvPolynomial

variable {n : ℕ}

/-- `F` is a homogeneous lift of a morphism `ℙⁿ → ℙⁿ` of degree `d`: homogeneous of degree `d`
with no common zero other than `0`. -/
def IsMorphismLift (d : ℕ) (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  (∀ i, (F i).IsHomogeneous d) ∧ ∀ x : Fin (n + 1) → ℂ, (∀ i, eval x (F i) = 0) → x = 0

/-- The map `x ↦ F x` on `ℂⁿ⁺¹`. -/
noncomputable def evalMap (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (x : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun i => eval x (F i)

/-- The Jacobian matrix `J_F(x)`, with entries `∂F_i/∂x_j (x)`. -/
noncomputable def jacobian (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (x : Fin (n + 1) → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => eval x (pderiv j (F i))

/-- Every morphism `ℙⁿ → ℙⁿ` of degree `d ≥ 2` over `ℂ` has a periodic cycle all of whose points
miss its critical hypersurface. -/
theorem main :
    ∀ (n d : ℕ), 2 ≤ d → ∀ F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ,
      IsMorphismLift d F →
        ∃ (k : ℕ) (x : Fin (n + 1) → ℂ) (c : ℂ), 1 ≤ k ∧ x ≠ 0 ∧ c ≠ 0 ∧
          (evalMap F)^[k] x = c • x ∧
          ∀ j < k, ((jacobian F ((evalMap F)^[j] x)).det ≠ 0) := by
  sorry

end OMA.S_mo_217889
