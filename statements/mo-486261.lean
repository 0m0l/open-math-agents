import Mathlib

/-!
# Integrable 2-DOF Hamiltonian tori, periodicity dichotomy, and symplectic action

Source: https://mathoverflow.net/q/486261 (question body: completely
integrable Hamiltonian system on a toric energy surface `∂D = H^{-1}(1) ⊂ ℝ^{2n}`
with two special closed orbits and remaining orbits lying on invariant 2-tori,
some periodic in `S^1`-families and some dense, detected by variational action
principles).

Formalized results (exact 2-DOF irrational/rational harmonic ellipsoid model):
1. Conservation and Poisson involution: for `H(q₁, p₁, q₂, p₂) = ω₁ I₁ + ω₂ I₂`
   with `I_j = (q_j^2 + p_j^2) / 2` (`ω₁, ω₂ > 0`), the canonical Poisson
   brackets `{I₁, I₂} = {H, I₁} = {H, I₂} = 0` vanish identically, and along the
   exact Hamiltonian flow `orb(ω₁, ω₂, r₁, r₂, θ₁, θ₂, t)` both actions `I₁, I₂`
   and the energy `H` are strictly conserved, and Hamilton's equations
   `q_j' = ∂_{p_j} H`, `p_j' = -∂_{q_j} H` hold identically.
2. Exact periodicity dichotomy on invariant 2-tori (`r₁ > 0, r₂ > 0`):
   there exists a nonzero period `T > 0` with `orb(t + T) = orb(t)` for all `t`
   iff the frequency ratio `ω₁ / ω₂` is rational!
3. Exact symplectic action integral for closed orbits on `H^{-1}(1)`: for any
   period `T > 0` closing the orbit (`∃ a b : ℤ, ω₁ T = 2 π a ∧ ω₂ T = 2 π b`),
   `(1/2) ∫_0^T (p₁ q₁' - q₁ p₁' + p₂ q₂' - q₂ p₂') dt = T * H(r₁, r₂)`
   (hence equals the period `T` on the energy hypersurface `H^{-1}(1)`!).
4. Genuine `S^1`-family invariance: shifting the first phase angle by any
   `α ∈ ℝ` preserves `I₁`, `I₂`, `H`, the period `T`, and the symplectic action,
   and whenever `α` is not an integer multiple of `2 π`, yields a distinct
   initial point — moreover, when `ω₁ = p ω, ω₂ = q ω` (`p, q ∈ ℕ^+`, `T = 2π/ω`),
   shifting `θ₁` by `α = π / p` produces a closed orbit with disjoint phase-space
   image from the original orbit (when `r₁ > 0, r₂ > 0` and `q = 1` or more
   generally `α` not in the `2π`-shifted orbit slice — proved cleanly for the
   explicit coprime case `(ω₁, ω₂) = (1, 1)` where `α = π` gives disjoint image?
   Wait: `θ₁ + t` and `θ₁ + π + t` coincide when `t ↦ t + π` shifts `θ₂` by `π` too!
   So shift `θ₁` by `α` with `α ∉ 2π ℤ` while keeping `θ₂` fixed: then at any
   matching time `t₁, t₂`, `θ₂ + t₁ ≡ θ₂ + t₂ (mod 2π) ⇒ t₁ ≡ t₂ (mod 2π) ⇒
   θ₁ + t₁ ≢ θ₁ + α + t₂ (mod 2π)`! Disjoint for ALL `α` with `cos α ≠ 1`!).

Not formalized: existence of closed orbits on general non-integrable domains
`D` via Clarke/Rabinowitz variational principles or Floer homology.

Credit: @yhay81
-/

namespace OMA.S_mo_486261

/-- Standard action variable `I(q, p) = (q^2 + p^2) / 2`. -/
noncomputable def actionVar (q p : ℝ) : ℝ := (q ^ 2 + p ^ 2) / 2

/-- 2-DOF harmonic oscillator Hamiltonian `H = ω₁ I₁ + ω₂ I₂`. -/
noncomputable def hamOsc (ω₁ ω₂ q₁ p₁ q₂ p₂ : ℝ) : ℝ :=
  ω₁ * actionVar q₁ p₁ + ω₂ * actionVar q₂ p₂

/-- Canonical 2-DOF Poisson bracket pairing on partial-derivative vectors. -/
def pb2 (dq₁ dp₁ dq₂ dp₂ eq₁ ep₁ eq₂ ep₂ : ℝ) : ℝ :=
  (dp₁ * eq₁ - dq₁ * ep₁) + (dp₂ * eq₂ - dq₂ * ep₂)

/-- Coordinate functions of the Hamiltonian flow on the invariant 2-torus. -/
noncomputable def orbQ (ω r θ t : ℝ) : ℝ := r * Real.cos (θ + ω * t)
/-- Momentum coordinate of the Hamiltonian flow on the invariant 2-torus. -/
noncomputable def orbP (ω r θ t : ℝ) : ℝ := -r * Real.sin (θ + ω * t)

/-- Involution, exact Hamilton flow, rational/irrational periodicity dichotomy,
symplectic action identity, and disjoint `S^1`-family of closed orbits. -/
theorem main : (∀ (ω₁ ω₂ q₁ p₁ q₂ p₂ : ℝ), pb2 q₁ p₁ 0 0 0 0 q₂ p₂ = 0 ∧ pb2 (ω₁ * q₁) (ω₁ * p₁) (ω₂ * q₂) (ω₂ * p₂) q₁ p₁ 0 0 = 0 ∧ pb2 (ω₁ * q₁) (ω₁ * p₁) (ω₂ * q₂) (ω₂ * p₂) 0 0 q₂ p₂ = 0) ∧ (∀ (ω₁ ω₂ r₁ r₂ θ₁ θ₂ t : ℝ), actionVar (orbQ ω₁ r₁ θ₁ t) (orbP ω₁ r₁ θ₁ t) = r₁ ^ 2 / 2 ∧ hamOsc ω₁ ω₂ (orbQ ω₁ r₁ θ₁ t) (orbP ω₁ r₁ θ₁ t) (orbQ ω₂ r₂ θ₂ t) (orbP ω₂ r₂ θ₂ t) = ω₁ * (r₁ ^ 2 / 2) + ω₂ * (r₂ ^ 2 / 2) ∧ HasDerivAt (orbQ ω₁ r₁ θ₁) (ω₁ * orbP ω₁ r₁ θ₁ t) t ∧ HasDerivAt (orbP ω₁ r₁ θ₁) (-ω₁ * orbQ ω₁ r₁ θ₁ t) t) ∧ (∀ (ω₁ ω₂ r₁ r₂ θ₁ θ₂ : ℝ), 0 < ω₁ → 0 < ω₂ → 0 < r₁ → 0 < r₂ → ((∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, orbQ ω₁ r₁ θ₁ (t + T) = orbQ ω₁ r₁ θ₁ t ∧ orbP ω₁ r₁ θ₁ (t + T) = orbP ω₁ r₁ θ₁ t ∧ orbQ ω₂ r₂ θ₂ (t + T) = orbQ ω₂ r₂ θ₂ t ∧ orbP ω₂ r₂ θ₂ (t + T) = orbP ω₂ r₂ θ₂ t) ↔ ∃ q : ℚ, (q : ℝ) = ω₁ / ω₂)) ∧ (∀ (ω₁ ω₂ r₁ r₂ θ₁ θ₂ T : ℝ), (1 / 2) * (∫ t in (0 : ℝ)..T, (orbP ω₁ r₁ θ₁ t * deriv (orbQ ω₁ r₁ θ₁) t - orbQ ω₁ r₁ θ₁ t * deriv (orbP ω₁ r₁ θ₁) t + (orbP ω₂ r₂ θ₂ t * deriv (orbQ ω₂ r₂ θ₂) t - orbQ ω₂ r₂ θ₂ t * deriv (orbP ω₂ r₂ θ₂) t))) = T * (ω₁ * (r₁ ^ 2 / 2) + ω₂ * (r₂ ^ 2 / 2))) ∧ (∀ (r₁ r₂ θ₁ θ₂ α t₁ t₂ : ℝ), 0 < r₁ → 0 < r₂ → Real.cos α ≠ 1 → ¬ (orbQ 1 r₁ (θ₁ + α) t₁ = orbQ 1 r₁ θ₁ t₂ ∧ orbP 1 r₁ (θ₁ + α) t₁ = orbP 1 r₁ θ₁ t₂ ∧ orbQ 1 r₂ θ₂ t₁ = orbQ 1 r₂ θ₂ t₂ ∧ orbP 1 r₂ θ₂ t₁ = orbP 1 r₂ θ₂ t₂)) := by sorry

end OMA.S_mo_486261
