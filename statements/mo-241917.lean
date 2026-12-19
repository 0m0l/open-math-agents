import Mathlib

/-!
# Method of characteristic for a system of first order PDEs

Source: https://mathoverflow.net/questions/241917
Credit: @dr-jun

What is stated: the question considers an age-structured epidemiological PDE system (susceptible
`S(a,t)`, DNA-positive infected `I(a,t)`, and latent/persistent `L(a,t)`, with constant rates
`η, r` and force of infection `λ(a,t)`):
  `∂_t S + ∂_a S = -λ(a,t) S`
  `∂_t I + ∂_a I = λ(a,t) S - η I + r L`
  `∂_t L + ∂_a L = η I - r L`
with boundary data at `a = 0`: `S(0,t) = 1`, `I(0,t) = 0`, `L(0,t) = 0`, and initial data at
`t = 0`: `S(a,0) = S₀(a)`, `I(a,0) = I₀(a)`, `L(a,0) = L₀(a)`.
Along characteristics `t - a = const`, summing the three equations gives the conservation law
`(∂_t + ∂_a)(S + I + L) = 0`, which decouples `L` into a scalar constant-coefficient linear ODE
`(∂_t + ∂_a) L + (η + r) L = η (C - S)` and determines `I = C - S - L`.

Reading choices:
- `λ(a,t)` has age `a` first and time `t` second as written in the PDE (the question's closing
  display `λ(t - a + σ, σ)` swaps the two arguments; here we follow the PDE convention
  `λ(σ, t - a + σ)` on `a ≤ t` and `λ(a - t + σ, σ)` on `t < a`).
- Initial data `S₀, I₀, L₀ : ℝ → ℝ` are allowed to be arbitrary `C¹` functions of age `a`,
  strictly subsuming constant initial values `S⁰, I⁰, L⁰ ∈ ℝ`.
- `λ` is taken `C¹` on `ℝ × ℝ` so that both partial derivatives `∂_t` and `∂_a` exist
  individually (not only the directional derivative along characteristics).
- Across the separating characteristic `a = t`, the solution may jump when `S₀(0) ≠ 1` or
  `I₀(0) ≠ 0` or `L₀(0) ≠ 0`, so the classical PDE is stated on both open sectors `0 < a < t`
  and `0 < t < a`, together with uniqueness of classical solutions on each sector.

How it is settled: proved in `proofs/mo-241917.lean`.
-/

namespace OMA.S_mo_241917

/-- Explicit characteristic solution for `S(a,t)` on both sectors `a ≤ t` and `t < a`. -/
noncomputable def solS (lam : ℝ → ℝ → ℝ) (S0 : ℝ → ℝ) (a t : ℝ) : ℝ :=
  if a ≤ t then
    Real.exp (- ∫ σ in (0 : ℝ)..a, lam σ (t - a + σ))
  else
    S0 (a - t) * Real.exp (- ∫ σ in (0 : ℝ)..t, lam (a - t + σ) σ)

/-- Explicit characteristic solution for `L(a,t)` obtained via conservation `S + I + L = const`
and the integrating factor `exp((η + r) σ)`. -/
noncomputable def solL (lam : ℝ → ℝ → ℝ) (η r : ℝ) (S0 I0 L0 : ℝ → ℝ) (a t : ℝ) : ℝ :=
  if a ≤ t then
    η * Real.exp (-(η + r) * a) *
      ∫ σ in (0 : ℝ)..a,
        Real.exp ((η + r) * σ) * (1 - Real.exp (- ∫ τ in (0 : ℝ)..σ, lam τ (t - a + τ)))
  else
    Real.exp (-(η + r) * t) *
      (L0 (a - t) + η *
        ∫ σ in (0 : ℝ)..t,
          Real.exp ((η + r) * σ) *
            ((S0 (a - t) + I0 (a - t) + L0 (a - t)) -
              S0 (a - t) * Real.exp (- ∫ τ in (0 : ℝ)..σ, lam (a - t + τ) τ)))

/-- Explicit characteristic solution for `I(a,t)` from the characteristic conservation law. -/
noncomputable def solI (lam : ℝ → ℝ → ℝ) (η r : ℝ) (S0 I0 L0 : ℝ → ℝ) (a t : ℝ) : ℝ :=
  if a ≤ t then
    1 - solS lam S0 a t - solL lam η r S0 I0 L0 a t
  else
    (S0 (a - t) + I0 (a - t) + L0 (a - t)) - solS lam S0 a t - solL lam η r S0 I0 L0 a t

/-- Classical PDE predicate at a point `(a, t)`: all six one-variable partial sections are
differentiable and satisfy the coupled transport system. -/
def SatisfiesPDE (lam : ℝ → ℝ → ℝ) (η r : ℝ) (S I L : ℝ → ℝ → ℝ) (a t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t' => S a t') t ∧
  DifferentiableAt ℝ (fun a' => S a' t) a ∧
  DifferentiableAt ℝ (fun t' => I a t') t ∧
  DifferentiableAt ℝ (fun a' => I a' t) a ∧
  DifferentiableAt ℝ (fun t' => L a t') t ∧
  DifferentiableAt ℝ (fun a' => L a' t) a ∧
  deriv (fun t' => S a t') t + deriv (fun a' => S a' t) a = -lam a t * S a t ∧
  deriv (fun t' => I a t') t + deriv (fun a' => I a' t) a =
    lam a t * S a t - η * I a t + r * L a t ∧
  deriv (fun t' => L a t') t + deriv (fun a' => L a' t) a = η * I a t - r * L a t

theorem main :
    ∀ (lam : ℝ → ℝ → ℝ) (η r : ℝ) (S0 I0 L0 : ℝ → ℝ),
      ContDiff ℝ 1 (Function.uncurry lam) →
      ContDiff ℝ 1 S0 →
      ContDiff ℝ 1 I0 →
      ContDiff ℝ 1 L0 →
      (∀ t : ℝ, 0 ≤ t →
        solS lam S0 0 t = 1 ∧
        solI lam η r S0 I0 L0 0 t = 0 ∧
        solL lam η r S0 I0 L0 0 t = 0) ∧
      (∀ a : ℝ, 0 < a →
        solS lam S0 a 0 = S0 a ∧
        solI lam η r S0 I0 L0 a 0 = I0 a ∧
        solL lam η r S0 I0 L0 a 0 = L0 a) ∧
      (∀ a t : ℝ, 0 < a → 0 < t → a ≠ t →
        SatisfiesPDE lam η r (solS lam S0) (solI lam η r S0 I0 L0) (solL lam η r S0 I0 L0) a t) ∧
      (∀ (S I L : ℝ → ℝ → ℝ),
        ContinuousOn (Function.uncurry S) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} →
        ContinuousOn (Function.uncurry I) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} →
        ContinuousOn (Function.uncurry L) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} →
        (∀ t : ℝ, 0 ≤ t → S 0 t = 1 ∧ I 0 t = 0 ∧ L 0 t = 0) →
        (∀ a t : ℝ, 0 < a → a < t →
          DifferentiableAt ℝ (Function.uncurry S) (a, t) ∧
          DifferentiableAt ℝ (Function.uncurry I) (a, t) ∧
          DifferentiableAt ℝ (Function.uncurry L) (a, t) ∧
          SatisfiesPDE lam η r S I L a t) →
        ∀ a t : ℝ, 0 ≤ a → a < t →
          S a t = solS lam S0 a t ∧
          I a t = solI lam η r S0 I0 L0 a t ∧
          L a t = solL lam η r S0 I0 L0 a t) ∧
      (∀ (S I L : ℝ → ℝ → ℝ),
        ContinuousOn (Function.uncurry S) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} →
        ContinuousOn (Function.uncurry I) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} →
        ContinuousOn (Function.uncurry L) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} →
        (∀ a : ℝ, 0 < a → S a 0 = S0 a ∧ I a 0 = I0 a ∧ L a 0 = L0 a) →
        (∀ a t : ℝ, 0 < t → t < a →
          DifferentiableAt ℝ (Function.uncurry S) (a, t) ∧
          DifferentiableAt ℝ (Function.uncurry I) (a, t) ∧
          DifferentiableAt ℝ (Function.uncurry L) (a, t) ∧
          SatisfiesPDE lam η r S I L a t) →
        ∀ a t : ℝ, 0 ≤ t → t < a →
          S a t = solS lam S0 a t ∧
          I a t = solI lam η r S0 I0 L0 a t ∧
          L a t = solL lam η r S0 I0 L0 a t) := by
  sorry

end OMA.S_mo_241917
