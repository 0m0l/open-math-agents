import Mathlib

/-!
# Production of H^s singularities in the strictly hyperbolic Cauchy problem

Source: https://mathoverflow.net/questions/294829/production-of-hs-singularities-in-the-strictly-hyperbolic-cauchy-problem
Author: Umberto Lupo (CC BY-SA 3.0)

Question: Let `P` be a linear second-order partial differential operator with smooth real
coefficients on `ℝ × ℝⁿ` (`n ≥ 1`), strictly hyperbolic with respect to the level sets of `t`,
and set `Σ = {t = 0}`. Let `u₀, u₁ ∈ ℰ'(Σ)` be compactly supported distributions, and let
`u ∈ 𝒟'(ℝ × ℝⁿ)` be a distributional solution of `P u = 0` whose Cauchy restrictions to `Σ` are
`u|_Σ = u₀` and `(∂_t u)|_Σ = u₁`. For `p ∈ Σ`, `ξ ∈ ℝⁿ \ {0}`, and `s ∈ ℝ`, suppose
`(p, ξ) ∈ WF^s(u₀) ∪ WF^{s-1}(u₁)`, and let `η± = (τ±, ξ)` be the two distinct real
characteristic covectors of `P` at `(0, p)` restricting to `ξ` on `Σ`. Must either `(p, η₊)` or
`(p, η₋)` belong to `WF^s(u)`?

Conventions:
* Spacetime `ℝ × ℝⁿ` is modeled as `ST n := EuclideanSpace ℝ (Fin (n + 1))` with index `0` as `t`
  and indices `1, ..., n` as the spatial coordinates `x ∈ Euc n := EuclideanSpace ℝ (Fin n)`.
* `P u = ∑ i j, a i j z * ∂_i ∂_j u + ∑ i, b i z * ∂_i u + c z * u` with smooth real coefficients
  `a, b, c` (`a i j = a j i`). Strict hyperbolicity w.r.t. `{t = const}` says `a 0 0 z ≠ 0` and
  for every `ξ ≠ 0` the principal symbol quadratic `τ ↦ p₂(z, (τ, ξ))` has two distinct real roots.
* `IsDist d T` encodes a complex-valued distribution `T ∈ 𝒟'(ℝ^d)` as a `ℂ`-linear functional on
  `C_c^∞(ℝ^d, ℂ)` continuous in the standard seminorm sense on every compact `K ⊂ ℝ^d`.
  `IsCompSuppDist d T` additionally requires `T` to vanish on test functions supported outside a
  fixed compact set `K ⊂ ℝ^d`.
* The distributional PDE `P u = 0` is expressed using the exact formal transpose `P^t` on
  `C_c^∞(ℝ × ℝⁿ, ℂ)`: `u (P^t φ) = 0`.
* The Cauchy data `u|_Σ = u₀`, `(∂_t u)|_Σ = u₁` are expressed via a family `t ↦ slice t` of
  distributions on `ℝⁿ` such that `t ↦ slice t φ` is `C¹` with `u ψ = ∫ t, slice t (fun x => ψ(t, x))`,
  `slice 0 = u₀`, and `deriv (fun t => slice t φ) 0 = u₁ φ` for all `φ ∈ C_c^∞(ℝⁿ, ℂ)`.
* The `H^s` wave front set `WF^s(T)` is defined by the standard microlocal Sobolev condition:
  `(x₀, ξ₀) ∉ WF^s(T)` iff there exist `φ ∈ C_c^∞(ℝ^d, ℂ)` with `φ x₀ ≠ 0` and an open cone `Γ`
  containing `ξ₀` (`0 ∉ Γ`) such that `η ↦ (1 + ‖η‖²)^s * ‖T (y ↦ φ y * e^{-i⟨y,η⟩})‖²` is
  `IntegrableOn` `Γ` w.r.t. Lebesgue measure.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_294829

open MeasureTheory
open scoped BigOperators ContDiff RealInnerProductSpace

/-- `d`-dimensional real Euclidean space. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Coordinate partial derivative `∂_i φ(z)` of a complex-valued function on `ℝ^d`. -/
noncomputable def pderivC {d : ℕ} (i : Fin d) (φ : Euc d → ℂ) (z : Euc d) : ℂ :=
  fderiv ℝ φ z (EuclideanSpace.single i 1)

/-- Formal transpose `P^t` of `P u = ∑ i j, a i j ∂_i ∂_j u + ∑ i, b i ∂_i u + c u`. -/
noncomputable def formalTranspose {d : ℕ}
    (a : Fin d → Fin d → Euc d → ℝ) (b : Fin d → Euc d → ℝ) (c : Euc d → ℝ)
    (φ : Euc d → ℂ) (z : Euc d) : ℂ :=
  (∑ i : Fin d, ∑ j : Fin d, pderivC i (pderivC j (fun w => (a i j w : ℂ) * φ w)) z) -
  (∑ i : Fin d, pderivC i (fun w => (b i w : ℂ) * φ w) z) +
  (c z : ℂ) * φ z

/-- Principal symbol `∑ i j, a i j z * η_i * η_j` at covector `η`. -/
noncomputable def principalSym {d : ℕ}
    (a : Fin d → Fin d → Euc d → ℝ) (z η : Euc d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, a i j z * η i * η j

/-- Embed `(t, x) ∈ ℝ × ℝⁿ` into `ℝ^{n+1}` with `t` as coordinate `0`. -/
noncomputable def joinST {n : ℕ} (t : ℝ) (x : Euc n) : Euc (n + 1) :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (Fin.cons t x)

/-- Smoothness and symmetry of coefficients of a second-order operator on `ℝ^{n+1}`. -/
def IsSmoothOp (n : ℕ)
    (a : Fin (n + 1) → Fin (n + 1) → Euc (n + 1) → ℝ)
    (b : Fin (n + 1) → Euc (n + 1) → ℝ) (c : Euc (n + 1) → ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (a i j) ∧ ∀ z, a i j z = a j i z) ∧
  (∀ i, ContDiff ℝ ∞ (b i)) ∧
  ContDiff ℝ ∞ c

/-- Strict hyperbolicity with respect to the level sets of coordinate `0` (`t`). -/
def IsStrictlyHyperbolic (n : ℕ)
    (a : Fin (n + 1) → Fin (n + 1) → Euc (n + 1) → ℝ) : Prop :=
  (∀ z : Euc (n + 1), a 0 0 z ≠ 0) ∧
  ∀ (z : Euc (n + 1)) (ξ : Euc n), ξ ≠ 0 →
    ∃ τ₁ τ₂ : ℝ, τ₁ < τ₂ ∧
      ∀ τ : ℝ, principalSym a z (joinST τ ξ) = 0 ↔ τ = τ₁ ∨ τ = τ₂

/-- Smooth compactly supported complex test function on `ℝ^d`. -/
def IsTestFun (d : ℕ) (φ : Euc d → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- `T` is a distribution in `𝒟'(ℝ^d)` (continuous linear functional on `C_c^∞(ℝ^d, ℂ)`). -/
def IsDist (d : ℕ) (T : (Euc d → ℂ) → ℂ) : Prop :=
  (∀ φ₁ φ₂, IsTestFun d φ₁ → IsTestFun d φ₂ → T (fun x => φ₁ x + φ₂ x) = T φ₁ + T φ₂) ∧
  (∀ (α : ℂ) φ, IsTestFun d φ → T (fun x => α * φ x) = α * T φ) ∧
  ∀ K : Set (Euc d), IsCompact K →
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ φ, IsTestFun d φ → tsupport φ ⊆ K →
        ‖T φ‖ ≤ C * ∑ k ∈ Finset.range (m + 1),
          ⨆ x : Euc d, ‖iteratedFDeriv ℝ k φ x‖

/-- `T ∈ ℰ'(ℝ^d)`: a distribution with compact support. -/
def IsCompSuppDist (d : ℕ) (T : (Euc d → ℂ) → ℂ) : Prop :=
  IsDist d T ∧
  ∃ K : Set (Euc d), IsCompact K ∧
    ∀ φ, IsTestFun d φ → Disjoint (tsupport φ) K → T φ = 0

/-- `(x₀, ξ₀) ∈ WF^s(T)` (`H^s` wave front set of a distribution `T ∈ 𝒟'(ℝ^d)`). -/
def InWFs (d : ℕ) (s : ℝ) (T : (Euc d → ℂ) → ℂ) (x₀ ξ₀ : Euc d) : Prop :=
  ξ₀ ≠ 0 ∧
  ¬ ∃ (φ : Euc d → ℂ) (Γ : Set (Euc d)),
    IsTestFun d φ ∧ φ x₀ ≠ 0 ∧
    IsOpen Γ ∧ ξ₀ ∈ Γ ∧ (0 : Euc d) ∉ Γ ∧
    (∀ (lam : ℝ), 0 < lam → ∀ η ∈ Γ, lam • η ∈ Γ) ∧
    IntegrableOn
      (fun η : Euc d =>
        (1 + ‖η‖ ^ 2) ^ s *
          ‖T (fun y => φ y * Complex.exp (- Complex.I * (inner ℝ y η : ℂ)))‖ ^ 2)
      Γ volume

theorem main :
    ∀ (n : ℕ)
      (a : Fin (n + 1) → Fin (n + 1) → Euc (n + 1) → ℝ)
      (b : Fin (n + 1) → Euc (n + 1) → ℝ) (c : Euc (n + 1) → ℝ)
      (u₀ u₁ : (Euc n → ℂ) → ℂ)
      (u : (Euc (n + 1) → ℂ) → ℂ)
      (slice : ℝ → (Euc n → ℂ) → ℂ)
      (p ξ : Euc n) (s τ₁ τ₂ : ℝ),
      1 ≤ n →
      IsSmoothOp n a b c →
      IsStrictlyHyperbolic n a →
      IsCompSuppDist n u₀ →
      IsCompSuppDist n u₁ →
      IsDist (n + 1) u →
      -- `P u = 0` in `𝒟'(ℝ × ℝⁿ)`
      (∀ ψ : Euc (n + 1) → ℂ, IsTestFun (n + 1) ψ → u (formalTranspose a b c ψ) = 0) →
      -- Cauchy restrictions `u|_Σ = u₀`, `(∂_t u)|_Σ = u₁`
      (∀ t : ℝ, IsDist n (slice t)) →
      (∀ φ : Euc n → ℂ, IsTestFun n φ → ContDiff ℝ 1 (fun t : ℝ => slice t φ)) →
      (∀ ψ : Euc (n + 1) → ℂ, IsTestFun (n + 1) ψ →
        u ψ = ∫ t : ℝ, slice t (fun x => ψ (joinST t x))) →
      (∀ φ : Euc n → ℂ, IsTestFun n φ → slice 0 φ = u₀ φ) →
      (∀ φ : Euc n → ℂ, IsTestFun n φ → deriv (fun t : ℝ => slice t φ) 0 = u₁ φ) →
      -- Characteristic covectors `η± = (τ±, ξ)` over `(p, ξ)`
      ξ ≠ 0 →
      (InWFs n s u₀ p ξ ∨ InWFs n (s - 1) u₁ p ξ) →
      τ₁ < τ₂ →
      (∀ τ : ℝ, principalSym a (joinST 0 p) (joinST τ ξ) = 0 ↔ τ = τ₁ ∨ τ = τ₂) →
      InWFs (n + 1) s u (joinST 0 p) (joinST τ₁ ξ) ∨
      InWFs (n + 1) s u (joinST 0 p) (joinST τ₂ ξ) := by
  sorry

end OMA.S_mo_294829
