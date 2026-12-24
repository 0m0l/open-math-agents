import Mathlib

/-!
# Symplectic reduction and the canonical one-form on cotangent bundles

Source: https://mathoverflow.net/q/265579 (question body: canonical one-form
`α = ∑ p_i dq_i` and symplectic form `β = dα` on `T*X`, Hamiltonian group
action, quotient Poisson manifold `Y = (T*X)/G`, and symplectic forms on
symplectic leaves).

Formalized results (exact flat/local cotangent-bundle model `T*ℝ^n`):
1. Cartan exterior derivative identity `dα = ω` on constant vector fields,
   together with skew-symmetry and nondegeneracy of `ω = ∑ dp_i ∧ dq_i`.
2. Translation symmetry `G = ℝ^k` acting on the first `k` coordinates of
   `ℝ^{k+m}`: invariance of `α` and `ω`, and the momentum map equation
   `dJ_g = -ι_{(g,0)} ω` for `J_g(q, p) = ∑_{i<k} g_i p_i`.
3. Reduced Poisson bracket `{f, g}` on `Y = (T*ℝ^{k+m})/ℝ^k ≅ ℝ^k × T*ℝ^m`:
   skew-symmetry, bilinearity, Casimir invariance of momentum components,
   canonical coordinate brackets `{q_i, q_j} = {p_i, p_j} = 0`, `{p_i, q_j} = δ_ij`,
   exact Jacobi identity for the quadratic-Hamiltonian (`sp(2m)`) bracket
   `pbMat J A B = A J B - B J A`, and the reduced Cartan identity `dα_red = ω_red`.
4. Lifted orthogonal `O(n)` cotangent action `(q, p) ↦ (Aq, Ap)`:
   invariance of `α` and `ω`, infinitesimal momentum map
   `J_ξ(q, p) = p ⬝ᵥ (ξ q)` for skew-symmetric `ξ ∈ so(n)` satisfying
   `dJ_ξ = -ι_{(ξq, ξp)} ω`, and Lie-Poisson bracket identity
   `{J_ξ, J_η} = J_{[η, ξ]}`.

Not formalized: general smooth manifolds `X`, general free proper Lie group
actions `G ↷ X`, or global symplectic leaf foliation of `(T*X)/G`.

Credit: @yhay81
-/

namespace OMA.S_mo_265579

/-- Canonical Liouville one-form `α_{(q,p)}(u,v) = ∑ p_i u_i` on `T*ℝ^n`. -/
def canForm (n : ℕ) (q p u v : Fin n → ℝ) : ℝ :=
  let _ := q
  let _ := v
  ∑ i : Fin n, p i * u i

/-- Canonical symplectic two-form `ω((u₁,v₁),(u₂,v₂)) = ∑ (v₁_i u₂_i - v₂_i u₁_i)`. -/
def stdSymp (n : ℕ) (u₁ v₁ u₂ v₂ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v₁ i * u₂ i - v₂ i * u₁ i)

/-- Padding a vector in `ℝ^k` by zeros into `ℝ^{k+m}`. -/
def padLeft (k m : ℕ) (g : Fin k → ℝ) : Fin (k + m) → ℝ :=
  fun i => if h : i.val < k then g ⟨i.val, h⟩ else 0

/-- Restriction of a vector in `ℝ^{k+m}` to its first `k` coordinates. -/
def headVec (k m : ℕ) (x : Fin (k + m) → ℝ) : Fin k → ℝ :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k m)⟩

/-- Restriction of a vector in `ℝ^{k+m}` to its last `m` coordinates. -/
def tailVec (k m : ℕ) (x : Fin (k + m) → ℝ) : Fin m → ℝ :=
  fun j => x ⟨k + j.val, by omega⟩

/-- Reduced canonical Poisson bracket pairing on partial-derivative vectors. -/
def pbPair (m : ℕ) (dq₁ dp₁ dq₂ dp₂ : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (dp₁ j * dq₂ j - dq₁ j * dp₂ j)

/-- Infinitesimal momentum map `J_ξ(q, p) = p ⬝ᵥ (ξ *ᵥ q)` for `ξ ∈ so(n)`. -/
def momMap (n : ℕ) (ξ : Matrix (Fin n) (Fin n) ℝ) (q p : Fin n → ℝ) : ℝ :=
  dotProduct p (Matrix.mulVec ξ q)

/-- Quadratic-Hamiltonian Poisson bracket matrix `A * J * B - B * J * A` on `ℝ^{2m}`. -/
def pbMat (m : ℕ) (J A B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  let _ := m
  A * J * B - B * J * A

/-- Exact Cartan derivative, translation reduction, Poisson bracket algebra,
and `O(n)` momentum-map equivariance for `T*ℝ^n`. -/
theorem main : (∀ (n : ℕ) (q p u₁ v₁ u₂ v₂ : Fin n → ℝ), HasDerivAt (fun t : ℝ => canForm n (q + t • u₁) (p + t • v₁) u₂ v₂) (∑ i : Fin n, v₁ i * u₂ i) 0 ∧ (deriv (fun t : ℝ => canForm n (q + t • u₁) (p + t • v₁) u₂ v₂) 0 - deriv (fun t : ℝ => canForm n (q + t • u₂) (p + t • v₂) u₁ v₁) 0 = stdSymp n u₁ v₁ u₂ v₂) ∧ stdSymp n u₁ v₁ u₂ v₂ = -stdSymp n u₂ v₂ u₁ v₁ ∧ ((∀ u₂ v₂, stdSymp n u₁ v₁ u₂ v₂ = 0) → u₁ = 0 ∧ v₁ = 0)) ∧ (∀ (k m : ℕ) (q p u v : Fin (k + m) → ℝ) (g : Fin k → ℝ), canForm (k + m) (q + padLeft k m g) p u v = canForm (k + m) q p u v ∧ HasDerivAt (fun t : ℝ => dotProduct g (headVec k m (p + t • v))) (-stdSymp (k + m) (padLeft k m g) 0 u v) 0) ∧ (∀ (m : ℕ) (q₂ p₂ u₁ v₁ u₂ v₂ dq₁ dp₁ dq₂ dp₂ dq₃ dp₃ : Fin m → ℝ) (c₁ c₂ : ℝ), pbPair m dq₁ dp₁ dq₂ dp₂ = -pbPair m dq₂ dp₂ dq₁ dp₁ ∧ pbPair m (c₁ • dq₁ + c₂ • dq₂) (c₁ • dp₁ + c₂ • dp₂) dq₃ dp₃ = c₁ * pbPair m dq₁ dp₁ dq₃ dp₃ + c₂ * pbPair m dq₂ dp₂ dq₃ dp₃ ∧ pbPair m 0 0 dq₁ dp₁ = 0 ∧ (∀ (J A B C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ), Matrix.transpose J = -J → Matrix.transpose A = A → Matrix.transpose B = B → Matrix.transpose (pbMat m J A B) = pbMat m J A B ∧ pbMat m J A (pbMat m J B C) + pbMat m J B (pbMat m J C A) + pbMat m J C (pbMat m J A B) = 0) ∧ (∀ i j : Fin m, pbPair m (Pi.single i 1) 0 (Pi.single j 1) 0 = 0 ∧ pbPair m 0 (Pi.single i 1) 0 (Pi.single j 1) = 0 ∧ pbPair m 0 (Pi.single i 1) (Pi.single j 1) 0 = if i = j then 1 else 0) ∧ (deriv (fun t : ℝ => canForm m (q₂ + t • u₁) (p₂ + t • v₁) u₂ v₂) 0 - deriv (fun t : ℝ => canForm m (q₂ + t • u₂) (p₂ + t • v₂) u₁ v₁) 0 = stdSymp m u₁ v₁ u₂ v₂)) ∧ (∀ (n : ℕ) (A ξ η : Matrix (Fin n) (Fin n) ℝ) (q p u v : Fin n → ℝ), Matrix.transpose A * A = 1 → Matrix.transpose ξ = -ξ → Matrix.transpose η = -η → canForm n (Matrix.mulVec A q) (Matrix.mulVec A p) (Matrix.mulVec A u) (Matrix.mulVec A v) = canForm n q p u v ∧ HasDerivAt (fun t : ℝ => momMap n ξ (q + t • u) (p + t • v)) (-stdSymp n (Matrix.mulVec ξ q) (Matrix.mulVec ξ p) u v) 0 ∧ pbPair n (Matrix.mulVec (Matrix.transpose ξ) p) (Matrix.mulVec ξ q) (Matrix.mulVec (Matrix.transpose η) p) (Matrix.mulVec η q) = momMap n (η * ξ - ξ * η) q p) := by sorry

end OMA.S_mo_265579
