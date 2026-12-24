import Mathlib

/-!
# Unramified link between Satake parameters and Godement–Jacquet local L-factors

Source: https://mathoverflow.net/q/422152
Claim location: Question body (linking the polynomial in `p^{-s}` defining the Godement–Jacquet
local `L`-factor of an unramified representation of `GL_n(ℚ_p)` via the zeta integral of a
spherical matrix coefficient to the polynomial attached to the Satake parameter
`α = (α₁, ..., αₙ)` via the Satake isomorphism) and Will Sawin's comment `[0]` (pointing to
the unramified calculation).

Formalized claims:
1. For every `n : ℕ` and Satake parameter tuple `α : Fin n → ℂ`:
   - Weyl-group `S_n`-invariance of both the Satake polynomial
     `satakePoly α X = ∏ j : Fin n, (1 - α j * X)` and the complete homogeneous symmetric
     polynomials `hSym α k = ∑_{m : Fin n → ℕ, ∑ m_j = k} ∏ j, α_j^{m_j}` (the `k`-th
     spherical Hecke / unramified Godement–Jacquet matrix-coefficient shell sum).
   - Exact Vieta expansion `satakePoly α X = ∑ r ∈ range (n + 1), (-1)^r · eSym α r · X^r`,
     linking the polynomial coefficients to the elementary symmetric polynomials `e_r(α)`
     (the Satake transforms of the spherical Hecke operators).
   - Exact unramified Godement–Jacquet zeta-series identity: whenever `∀ j, ‖α j * X‖ < 1`,
     `HasSum (fun k : ℕ ↦ hSym α k * X^k) (satakePoly α X)⁻¹`.
   - Exact convolution-inverse (`e`–`h` orthogonality) identity for all `m : ℕ`:
     `∑_{r=0}^m (-1)^r · eSym α r · hSym α (m - r) = if m = 0 then 1 else 0`.
2. Explicit `GL₂` unramified calculation (`n = 2`):
   - `satakePoly ![α₁, α₂] X = 1 - (α₁ + α₂) X + α₁ α₂ X²`,
   - `hSym ![α₁, α₂] k = ∑ i ∈ range (k + 1), α₁^i · α₂^{k - i}` and
     `(α₁ - α₂) · hSym ![α₁, α₂] k = α₁^{k+1} - α₂^{k+1}`,
   - exact `GL₂` Hecke recurrence
     `hSym ![α₁, α₂] (k + 2) = (α₁ + α₂) · hSym ![α₁, α₂] (k + 1) - α₁ α₂ · hSym ![α₁, α₂] k`.

Not formalized: the `p`-adic Haar integral over `GL_n(F)` identifying the unramified spherical
matrix coefficient with `hSym α k` (Cartan decomposition / Macdonald formula) and the ramified
places or general reductive groups `G`.
Credit: @yhay81
-/

namespace OMA.S_mo_422152

/-- The Satake characteristic polynomial `∏_{j=1}^n (1 - α_j X)` in `X = p^{-s}`. -/
def satakePoly {n : ℕ} (α : Fin n → ℂ) (X : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - α j * X)

/-- The `r`-th elementary symmetric polynomial `e_r(α)` in `n` variables. -/
def eSym {n : ℕ} (α : Fin n → ℂ) (r : ℕ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ j ∈ s, α j

/-- The `k`-th complete homogeneous symmetric polynomial `h_k(α)` (sum over `m : Fin n → ℕ`
with `∑ m_j = k`). -/
def hSym {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
    (fun m : Fin n → ℕ ↦ (∑ j : Fin n, m j) = k), ∏ j : Fin n, α j ^ m j

theorem main :
    (∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (X : ℂ) (k : ℕ),
      satakePoly (α ∘ σ) X = satakePoly α X ∧ hSym (α ∘ σ) k = hSym α k) ∧
    (∀ (n : ℕ) (α : Fin n → ℂ) (X : ℂ),
      satakePoly α X = ∑ r ∈ Finset.range (n + 1), (-1 : ℂ) ^ r * eSym α r * X ^ r) ∧
    (∀ (n : ℕ) (α : Fin n → ℂ) (X : ℂ), (∀ j : Fin n, ‖α j * X‖ < 1) →
      HasSum (fun k : ℕ ↦ hSym α k * X ^ k) (satakePoly α X)⁻¹) ∧
    (∀ (n : ℕ) (α : Fin n → ℂ) (m : ℕ),
      ∑ r ∈ Finset.range (m + 1), (-1 : ℂ) ^ r * eSym α r * hSym α (m - r) =
        if m = 0 then 1 else 0) ∧
    (∀ (α₁ α₂ X : ℂ) (k : ℕ),
      satakePoly ![α₁, α₂] X = 1 - (α₁ + α₂) * X + α₁ * α₂ * X ^ 2 ∧
      hSym ![α₁, α₂] k = ∑ i ∈ Finset.range (k + 1), α₁ ^ i * α₂ ^ (k - i) ∧
      (α₁ - α₂) * hSym ![α₁, α₂] k = α₁ ^ (k + 1) - α₂ ^ (k + 1) ∧
      hSym ![α₁, α₂] (k + 2) =
        (α₁ + α₂) * hSym ![α₁, α₂] (k + 1) - α₁ * α₂ * hSym ![α₁, α₂] k) := by
  sorry

end OMA.S_mo_422152
