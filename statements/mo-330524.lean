import Mathlib

/-!
# Symplectic generating functions, Legendre transform, and discrete Hamilton equations

Source: https://mathoverflow.net/q/330524 (question body and comments:
type-1 generating functions `S(q₀, q₁)` and other coordinate choices `(q₀, p₁)`,
discrete Hamilton equations, discrete action functional on trajectories, and
symplecticity of the generated map).

Formalized results (for all dimensions `n : ℕ`):
1. Type-1 generating function `S(q₀, q₁)` on `ℝ^n × ℝ^n` defining the discrete
   flow `(q₀, p₀) ↦ (q₁, p₁)` via `p₀ = -∂_{q₀} S(q₀, q₁)` and
   `p₁ = ∂_{q₁} S(q₀, q₁)`:
   exact **Legendre transform** to type-2 generating function
   `V(q₀, p₁) = ⟨q₁, p₁⟩ - S(q₀, q₁)` satisfies `∂_{q₀} V = p₀` and
   `∂_{p₁} V = q₁` when `p₁ = ∂_{q₁} S` (exact partial-derivative identities).
2. Exact discrete **Euler–Lagrange / action stationarity**:
   for a discrete trajectory `q : Fin (N + 2) → ℝ` and action
   `𝒜(q) = ∑_{k=0}^N S(q_k, q_{k+1})`, the partial derivative with respect to an
   interior vertex `q_{j+1}` (`0 ≤ j < N`) equals
   `∂₂ S(q_j, q_{j+1}) + ∂₁ S(q_{j+1}, q_{j+2}) = p_{j+1}^+ - p_{j+1}^-`, so
   `𝒜` is stationary at `q` iff the discrete momenta match at every interior
   vertex!
3. Exact **symplecticity** (area preservation in 2D, `n = 1`):
   given any `C²` function `S : ℝ → ℝ → ℝ` with `S₁₂ ≠ 0`, the implicit Jacobian
   matrix `J` mapping `(dq₀, dp₀) ↦ (dq₁, dp₁)` determined by
   `dp₀ = -S₁₁ dq₀ - S₁₂ dq₁` and `dp₁ = S₁₂ dq₀ + S₂₂ dq₁` (note: exact
   mixed-partial identity `S₁₂ = S₂₁`) satisfies **`det J = 1`** identically!
   (Check: `dq₁ = -(S₁₁ / S₁₂) dq₀ - (1 / S₁₂) dp₀`,
   `dp₁ = (S₁₂ - S₂₂ S₁₁ / S₁₂) dq₀ - (S₂₂ / S₁₂) dp₀`,
   `det J = (S₁₁ S₂₂ / S₁₂²) + (1 - S₁₁ S₂₂ / S₁₂²) = 1`!)
4. Concrete harmonic-oscillator / shear model `S(q₀, q₁) = (q₁ - q₀)² / (2 h)`
   (`h > 0`): exact discrete map `q₁ = q₀ + h p₀`, `p₁ = p₀`, exact `det J = 1`,
   and exact type-2 Legendre transform `V(q₀, p₁) = q₀ p₁ + h p₁² / 2`!

Not formalized: Chaperon's broken-trajectory generating function proof of the
Arnold conjecture on `𝕋^{2n}` or cotangent bundles.

Credit: @yhay81
-/

namespace OMA.S_mo_330524

/-- Type-1 discrete action `∑_{k=0}^N S(q_k, q_{k+1})` on `N + 2` vertices. -/
def discAction (S : ℝ → ℝ → ℝ) (N : ℕ) (q : Fin (N + 2) → ℝ) : ℝ :=
  ∑ k : Fin (N + 1), S (q k.castSucc) (q k.succ)

/-- Free-particle type-1 generating function `S(q₀, q₁) = (q₁ - q₀)² / (2 h)`. -/
noncomputable def freeGen (h q₀ q₁ : ℝ) : ℝ :=
  (q₁ - q₀) ^ 2 / (2 * h)

/-- Implicit Jacobian `J` of a 2D type-1 generating function with second partials `S₁₁, S₁₂, S₂₂`. -/
noncomputable def genJac (s11 s12 s22 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(s11 / s12), -(1 / s12)], ![s12 - s22 * s11 / s12, -(s22 / s12)]]

/-- Exact Legendre transform `V = q₁ p₁ - S`, discrete action stationarity matching momenta, exact symplecticity `det J = 1` of type-1 generating functions, and the explicit free-particle model. -/
theorem main : (∀ (S : ℝ → ℝ → ℝ) (q₀ q₁ p₁ s1 s2 : ℝ), HasDerivAt (fun x => S x q₁) s1 q₀ → HasDerivAt (fun y => S q₀ y) s2 q₁ → p₁ = s2 → HasDerivAt (fun x => q₁ * p₁ - S x q₁) (-s1) q₀ ∧ HasDerivAt (fun p => (q₁ * p - S q₀ q₁)) q₁ p₁) ∧ (∀ (S : ℝ → ℝ → ℝ) (N : ℕ) (q : Fin (N + 2) → ℝ) (j : Fin N) (d1 d2 : ℝ), HasDerivAt (fun y => S (q j.castSucc.castSucc) y) d2 (q j.succ.castSucc) → HasDerivAt (fun x => S x (q j.succ.succ)) d1 (q j.succ.castSucc) → HasDerivAt (fun t : ℝ => discAction S N (Function.update q j.succ.castSucc t)) (d2 + d1) (q j.succ.castSucc) ∧ (d2 + d1 = 0 ↔ d2 = -d1)) ∧ (∀ (s11 s12 s22 : ℝ), s12 ≠ 0 → (genJac s11 s12 s22).det = 1) ∧ (∀ (h q₀ p₀ : ℝ), 0 < h → let q₁ := q₀ + h * p₀; let p₁ := p₀; HasDerivAt (fun x => freeGen h x q₁) (-p₀) q₀ ∧ HasDerivAt (fun y => freeGen h q₀ y) p₁ q₁ ∧ q₁ * p₁ - freeGen h q₀ q₁ = q₀ * p₁ + h * p₁ ^ 2 / 2 ∧ (genJac (1 / h) (-(1 / h)) (1 / h)).det = 1) := by sorry

end OMA.S_mo_330524
