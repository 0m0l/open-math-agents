import Mathlib

namespace OMA.S_mo_269113

/-!
# Intrinsic Second-Order Ito Calculus and Coordinate Covariance on Manifolds

Source: https://mathoverflow.net/questions/269113
(question body: generalizing Ito's lemma to manifolds `M` without assuming an embedding of
`M` in Euclidean space `ℝ^d`).

Conventions mapped to Mathlib:
- Part 1 proves the intrinsic coordinate transformation law (Schwartz's principle / 2-jet
  chain rule) for a general second-order diffusion generator
  `L f x = ∑_i b_i ∂_i f(x) + (1/2) ∑_{i,j} a_{ij} ∂_i ∂_j f(x)` under any `C^2` map
  `φ : ℝ^n → ℝ^m`: `L (f ∘ φ) x = L̃ f (φ x)` where the pushed-forward diffusion matrix
  transforms tensorially (`ã_{kl} = ∑_{i,j} ∂_i φ_k a_{ij} ∂_j φ_l`) and the drift acquires
  the intrinsic Ito correction term
  (`b̃_k = ∑_i b_i ∂_i φ_k + (1/2) ∑_{i,j} a_{ij} ∂_i ∂_j φ_k`).
- Part 2 contrasts this with Stratonovich calculus: first-order vector-field operators
  `V f = ∑_i v_i ∂_i f` transform strictly covariantly without second derivatives, and
  their squares `V(V f)` yield an intrinsic second-order operator whose drift automatically
  incorporates `(1/2) ∂_j v_i v_j`.
- Part 3 proves the 1D Riemannian covariant Ito-Emery drift transformation rule: under any
  `C^2` change of coordinates `y = φ(x)` with `φ'(x) ≠ 0`, metric `g(x) = g̃(φ x) (φ' x)^2`,
  and Levi-Civita Christoffel symbol `Γ = g' / (2g)`, the covariant drift
  `b + (1/2) a Γ` transforms strictly as a tangent vector (`b̃ + (1/2) ã Γ̃ = φ' (b + (1/2) a Γ)`).
- Part 4 computes the exact intrinsic vs ambient Ito formula for Brownian motion on `S^1`
  parametrized by `φ(θ) = (cos θ, sin θ)`:
  `(1/2) (f ∘ φ)''(θ) = -(1/2) (cos θ ∂_0 f + sin θ ∂_1 f) + (1/2) (sin^2 θ ∂_00 f - 2 sin θ cos θ ∂_01 f + cos^2 θ ∂_11 f)`,
  displaying the normal curvature drift `-(1/2) φ(θ) · ∇f` and rank-1 tangential projection
  `I - φ(θ) φ(θ)^T`.

What is NOT stated:
- Stochastic integration theory, semimartingales on general smooth manifolds (not yet in
  Mathlib), the Nash/Whitney isometric embedding theorems, or a survey of monograph references.

Credit: @yhay81
-/

theorem main :
    -- 1. Intrinsic 2-jet chain rule / Ito generator pushforward under any C^2 map R^n -> R^m
    (∀ (n m : ℕ) (f : (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → Fin m → ℝ)
      (b : Fin n → ℝ) (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ),
      ContDiff ℝ 2 f →
      (∀ k : Fin m, ContDiff ℝ 2 (fun y => φ y k)) →
      let pd {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
        deriv (fun t : ℝ => g (Function.update y i t)) (y i)
      let b_tilde : Fin m → ℝ := fun k =>
        (∑ i : Fin n, b i * pd i (fun y => φ y k) x) +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a i j * pd i (pd j (fun y => φ y k)) x
      let a_tilde : Fin m → Fin m → ℝ := fun k l =>
        ∑ i : Fin n, ∑ j : Fin n, pd i (fun y => φ y k) x * a i j * pd j (fun y => φ y l) x
      (∑ i : Fin n, b i * pd i (fun y => f (φ y)) x) +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a i j * pd i (pd j (fun y => f (φ y))) x =
      (∑ k : Fin m, b_tilde k * pd k f (φ x)) +
        (1 / 2 : ℝ) * ∑ k : Fin m, ∑ l : Fin m, a_tilde k l * pd k (pd l f) (φ x)) ∧
    -- 2. Stratonovich first-order covariance and Hormander/Stratonovich square V(V f)
    (∀ (n m : ℕ) (f : (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → Fin m → ℝ)
      (v : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ),
      ContDiff ℝ 2 f →
      (∀ k : Fin m, ContDiff ℝ 2 (fun y => φ y k)) →
      (∀ i : Fin n, ContDiff ℝ 1 (fun y => v y i)) →
      let pd {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
        deriv (fun t : ℝ => g (Function.update y i t)) (y i)
      let V (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
        ∑ i : Fin n, v y i * pd i g y
      let v_tilde (k : Fin m) : ℝ := ∑ i : Fin n, v x i * pd i (fun y => φ y k) x
      V (fun y => f (φ y)) x = ∑ k : Fin m, v_tilde k * pd k f (φ x) ∧
      V (V (fun y => f (φ y))) x =
        (∑ k : Fin m, (V (fun y => ∑ i : Fin n, v y i * pd i (fun z => φ z k) y) x) * pd k f (φ x)) +
          ∑ k : Fin m, ∑ l : Fin m, (v_tilde k * v_tilde l) * pd k (pd l f) (φ x)) ∧
    -- 3. 1D Riemannian covariant Ito-Emery drift transforms as a tangent vector
    (∀ (φ g_tilde : ℝ → ℝ) (b a x : ℝ),
      ContDiff ℝ 2 φ →
      ContDiff ℝ 1 g_tilde →
      deriv φ x ≠ 0 →
      g_tilde (φ x) ≠ 0 →
      let g (t : ℝ) : ℝ := g_tilde (φ t) * (deriv φ t) ^ 2
      let Γ (t : ℝ) : ℝ := deriv g t / (2 * g t)
      let Γ_tilde (y : ℝ) : ℝ := deriv g_tilde y / (2 * g_tilde y)
      let b_tilde : ℝ := deriv φ x * b + (1 / 2 : ℝ) * deriv (deriv φ) x * a
      let a_tilde : ℝ := (deriv φ x) ^ 2 * a
      b_tilde + (1 / 2 : ℝ) * a_tilde * Γ_tilde (φ x) = deriv φ x * (b + (1 / 2 : ℝ) * a * Γ x)) ∧
    -- 4. Intrinsic vs ambient Ito formula on S^1 parametrized by (cos θ, sin θ)
    (∀ (f : (Fin 2 → ℝ) → ℝ) (θ : ℝ),
      ContDiff ℝ 2 f →
      let φ : ℝ → Fin 2 → ℝ := fun t => ![Real.cos t, Real.sin t]
      let pd (i : Fin 2) (g : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) : ℝ :=
        deriv (fun s : ℝ => g (Function.update y i s)) (y i)
      (1 / 2 : ℝ) * deriv (deriv (fun t => f (φ t))) θ =
        -(1 / 2 : ℝ) * (Real.cos θ * pd 0 f (φ θ) + Real.sin θ * pd 1 f (φ θ)) +
        (1 / 2 : ℝ) * ((Real.sin θ) ^ 2 * pd 0 (pd 0 f) (φ θ) -
          2 * Real.sin θ * Real.cos θ * pd 0 (pd 1 f) (φ θ) +
          (Real.cos θ) ^ 2 * pd 1 (pd 1 f) (φ θ))) := by
  sorry

end OMA.S_mo_269113
