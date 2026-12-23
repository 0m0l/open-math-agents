import Mathlib.Logic.Basic

/-!
# Problem mo-352598: Embedding of Verma modules in Kac-Moody Lie algebras

For a symmetrizable Kac-Moody Lie algebra `𝔤(A)` with non-critical weights
`𝒞 = {λ ∈ 𝔥* | 2(λ + ρ, β) ≠ (β, β) for all β ∈ Δ_im}`, consider the claim
`(*) dim Hom_{𝔤(A)}(M(w · λ), M(λ)) ≤ 1` for `w ∈ W`:
1. In the non-critical locus `λ ∈ 𝒞`, imaginary-shift singular vectors vanish.
2. In the critical locus `λ ∉ 𝒞`, `(*)` is **false**!

We formalize this from first principles on the canonical affine Kac-Moody Lie
algebra `𝔤(A₁⁽¹⁾) = sl₂^` (Cartan matrix `[[2, -2], [-2, 2]]`):

1. **Root system, bilinear form, non-criticality `𝒞`, Weyl group `W`, and dot-action**:
   Representing weights `λ = k Λ₀ + (ℓ/2) α₁ + d δ` by integer triples `(k, ℓ, d)`
   with exact scaled bilinear form `2(μ, ν) = 2(k₁ d₂ + d₁ k₂) + ℓ₁ ℓ₂`:
   - Simple roots `α₁ = (0, 2, 0)`, `α₀ = (0, -2, 1)`, null root `δ = (0, 0, 1)`,
     and Weyl vector `ρ = (2, 1, 0)` satisfy the exact Cartan matrix and
     `2(ρ, αᵢ) = (αᵢ, αᵢ)` for `i = 0, 1`.
   - Non-criticality characterization: `λ = (k, ℓ, d) ∈ 𝒞 ↔ k ≠ -2`.
   - Simple reflections `s₀, s₁` are involutions preserving the bilinear form,
     and the affine translation `t = s₀ ∘ s₁` has exact dot-action
     `t^m · (k, ℓ, d) = (k, ℓ + 2m(k+2), d - m²(k+2) - m(ℓ+1))` for all `m : Nat`.
   - Sharp dichotomy: for non-critical `k ≠ -2` and `m ≥ 1`, `t^m · λ` is never
     a pure imaginary shift; at critical weight `λ_crit = (-2, 0, 0) = -2Λ₀ ∉ 𝒞`,
     `t^m · λ_crit = (-2, 0, -m) = λ_crit - m δ` for every `m : Nat`.
2. **Non-critical injectivity of the Chevalley raising operator `(e₁, e₀)`**:
   On the exact PBW weight spaces `M(λ)_{λ - δ} ≅ ℤ²` (basis `h_{-1}, f₀ e_{-1}`)
   and `M(λ)_{λ - 2δ} ≅ ℤ⁶` (basis `h_{-2}, h_{-1}², f₀ e_{-2}, f_{-1} e_{-1},
   f₀ h_{-1} e_{-1}, f₀² e_{-1}²`), the singular-vector operators `singOp1 k ℓ`
   and `singOp2 k ℓ` are injective for every non-critical weight (`k ≠ -2`),
   forcing zero singular vectors of weights `λ - δ` and `λ - 2δ`.
3. **Explicit critical-level counterexample to `(*)` (`dim Hom ≥ 2 > 1`)**:
   At `λ_crit = (-2, 0, 0) ∉ 𝒞`:
   - For `w = s₀ s₁`, `w · λ_crit = λ_crit - δ` and `singOp1 (-2) 0` has a
     nonzero Sugawara singular vector `(1, 1)`.
   - For `w = (s₀ s₁)²`, `w · λ_crit = λ_crit - 2δ` and `singOp2 (-2) 0` has
     two linearly independent singular vectors `v₁, v₂ ∈ ℤ⁶` (the Feigin-Frenkel
     central Sugawara vectors), proving `dim Hom(M(w · λ_crit), M(λ_crit)) ≥ 2 > 1`.
-/

namespace OMA.S_mo_352598

/-- Weight `k Λ₀ + (ℓ/2) α₁ + d δ` in `𝔥*` of `sl₂^` represented as `(k, ℓ, d)`. -/
abbrev Wt := Int × Int × Int

/-- Scaled symmetric bilinear form `2(μ, ν) = 2(k₁ d₂ + d₁ k₂) + ℓ₁ ℓ₂`. -/
def bilin2 (μ ν : Wt) : Int :=
  2 * (μ.1 * ν.2.2 + μ.2.2 * ν.1) + μ.2.1 * ν.2.1

/-- Weight addition in `𝔥*`. -/
def wtAdd (μ ν : Wt) : Wt := (μ.1 + ν.1, μ.2.1 + ν.2.1, μ.2.2 + ν.2.2)

/-- Weight subtraction in `𝔥*`. -/
def wtSub (μ ν : Wt) : Wt := (μ.1 - ν.1, μ.2.1 - ν.2.1, μ.2.2 - ν.2.2)

/-- Scalar multiple of a weight in `𝔥*`. -/
def wtSmul (c : Int) (μ : Wt) : Wt := (c * μ.1, c * μ.2.1, c * μ.2.2)

/-- Simple root `α₁ = (0, 2, 0)`. -/
def alpha1 : Wt := (0, 2, 0)

/-- Simple root `α₀ = δ - α₁ = (0, -2, 1)`. -/
def alpha0 : Wt := (0, -2, 1)

/-- Primitive imaginary (null) root `δ = α₀ + α₁ = (0, 0, 1)`. -/
def delta : Wt := (0, 0, 1)

/-- Weyl vector `ρ = 2 Λ₀ + (1/2) α₁ = (2, 1, 0)`. -/
def rho : Wt := (2, 1, 0)

/-- Non-critical weight locus `𝒞`: `2(λ + ρ, m δ) ≠ (m δ, m δ)` for all `m ≠ 0`. -/
def IsNonCritical (lam : Wt) : Prop :=
  ∀ m : Int, m ≠ 0 → 2 * bilin2 (wtAdd lam rho) (wtSmul m delta) ≠ bilin2 (wtSmul m delta) (wtSmul m delta)

/-- Simple reflection `s₁(μ) = μ - ⟨μ, α₁^∨⟩ α₁`. -/
def refl1 (μ : Wt) : Wt := (μ.1, -μ.2.1, μ.2.2)

/-- Simple reflection `s₀(μ) = μ - ⟨μ, α₀^∨⟩ α₀`. -/
def refl0 (μ : Wt) : Wt := (μ.1, 2 * μ.1 - μ.2.1, μ.2.2 - μ.1 + μ.2.1)

/-- `m`-fold iterate of the affine Weyl translation `t = s₀ ∘ s₁`. -/
def iterTrans : Nat → Wt → Wt
  | 0, μ => μ
  | m + 1, μ => refl0 (refl1 (iterTrans m μ))

/-- Dot-action `t^m · λ = t^m(λ + ρ) - ρ` of the affine translation `t = s₀ ∘ s₁`. -/
def dotIterTrans (m : Nat) (lam : Wt) : Wt :=
  wtSub (iterTrans m (wtAdd lam rho)) rho

/-- PBW weight space `M(λ)_{λ - δ} ≅ ℤ²` (basis `h_{-1} v_λ, f₀ e_{-1} v_λ`). -/
abbrev Vec2 := Int × Int

/-- Chevalley raising operator `(e₁, e₀) : M(λ)_{λ - δ} → M(λ)_{λ - δ + α₁} ⊕ M(λ)_{λ - α₁}`
computed directly from the `sl₂^` commutation relations. -/
def singOp1 (k ell : Int) (v : Vec2) : Vec2 :=
  (-2 * v.1 + (ell + 2) * v.2, 2 * v.1 + (k - ell) * v.2)

/-- PBW weight space `M(λ)_{λ - 2δ} ≅ ℤ⁶` (basis `h_{-2}, h_{-1}², f₀ e_{-2},
f_{-1} e_{-1}, f₀ h_{-1} e_{-1}, f₀² e_{-1}²` acting on `v_λ`). -/
abbrev Vec6 := Int × Int × Int × Int × Int × Int

/-- Linear combination `c₁ v₁ + c₂ v₂` in `ℤ⁶`. -/
def linComb6 (c₁ : Int) (v₁ : Vec6) (c₂ : Int) (v₂ : Vec6) : Vec6 :=
  (c₁ * v₁.1 + c₂ * v₂.1,
   c₁ * v₁.2.1 + c₂ * v₂.2.1,
   c₁ * v₁.2.2.1 + c₂ * v₂.2.2.1,
   c₁ * v₁.2.2.2.1 + c₂ * v₂.2.2.2.1,
   c₁ * v₁.2.2.2.2.1 + c₂ * v₂.2.2.2.2.1,
   c₁ * v₁.2.2.2.2.2 + c₂ * v₂.2.2.2.2.2)

/-- Chevalley raising operator `(e₁, e₀) : M(λ)_{λ - 2δ} → M(λ)_{λ - 2δ + α₁} ⊕ M(λ)_{λ - δ - α₁}`
computed directly from the `sl₂^` PBW commutation relations. -/
def singOp2 (k ell : Int) (v : Vec6) : Vec6 :=
  let v0 := v.1
  let v1 := v.2.1
  let v2 := v.2.2.1
  let v3 := v.2.2.2.1
  let v4 := v.2.2.2.2.1
  let v5 := v.2.2.2.2.2
  (-2 * v0 + 4 * v1 + (ell + 2) * v2,
   -4 * v1 + v3 + (ell + 2) * v4,
   -2 * v4 + (2 * ell + 6) * v5,
   2 * v0 - 4 * v1 + (k - ell) * v3,
   4 * v1 - v2 + (k - ell) * v4,
   2 * v4 + (2 * k - 2 * ell - 2) * v5)

theorem main :
    -- (1) Affine `sl₂^` root system, Weyl vector `ρ`, non-criticality `𝒞`,
    --     Weyl reflections `s₀, s₁`, and exact affine translation dot-action.
    ((bilin2 alpha1 alpha1 = 4 ∧ bilin2 alpha0 alpha0 = 4 ∧ bilin2 alpha0 alpha1 = -4 ∧
        bilin2 delta delta = 0 ∧ bilin2 delta alpha1 = 0 ∧ bilin2 delta alpha0 = 0 ∧
        2 * bilin2 rho alpha1 = bilin2 alpha1 alpha1 ∧
        2 * bilin2 rho alpha0 = bilin2 alpha0 alpha0) ∧
      (∀ lam : Wt, IsNonCritical lam ↔ lam.1 ≠ -2) ∧
      (∀ μ ν : Wt,
        refl1 (refl1 μ) = μ ∧ refl0 (refl0 μ) = μ ∧
        bilin2 (refl1 μ) (refl1 ν) = bilin2 μ ν ∧
        bilin2 (refl0 μ) (refl0 ν) = bilin2 μ ν) ∧
      (∀ m : Nat, ∀ k ell d : Int,
        dotIterTrans m (k, ell, d) =
          (k, ell + 2 * (m : Int) * (k + 2),
           d - (m : Int) * (m : Int) * (k + 2) - (m : Int) * (ell + 1))) ∧
      (∀ lam : Wt, IsNonCritical lam → ∀ m : Nat, 1 ≤ m →
        ∀ r : Int, dotIterTrans m lam ≠ wtSub lam (wtSmul r delta)) ∧
      (∀ m : Nat, dotIterTrans m (-2, 0, 0) = wtSub (-2, 0, 0) (wtSmul (m : Int) delta))) ∧
    -- (2) Non-critical vanishing: for every `λ ∈ 𝒞` (`k ≠ -2`), the Chevalley
    --     raising operators on `M(λ)_{λ - δ}` and `M(λ)_{λ - 2δ}` are injective.
    ((∀ k ell : Int, k ≠ -2 → ∀ v : Vec2, singOp1 k ell v = (0, 0) → v = (0, 0)) ∧
      (∀ k ell : Int, k ≠ -2 → ∀ v : Vec6,
        singOp2 k ell v = (0, 0, 0, 0, 0, 0) → v = (0, 0, 0, 0, 0, 0))) ∧
    -- (3) Explicit critical-level counterexample (`λ_crit = -2Λ₀ = (-2, 0, 0) ∉ 𝒞`):
    --     at `w = (s₀ s₁)²`, `w · λ_crit = λ_crit - 2δ` admits two linearly
    --     independent singular vectors in `M(λ_crit)`, so `dim Hom ≥ 2 > 1`.
    (¬ IsNonCritical (-2, 0, 0) ∧
      (∃ u : Vec2, u ≠ (0, 0) ∧ singOp1 (-2) 0 u = (0, 0)) ∧
      (∃ v₁ v₂ : Vec6,
        singOp2 (-2) 0 v₁ = (0, 0, 0, 0, 0, 0) ∧
        singOp2 (-2) 0 v₂ = (0, 0, 0, 0, 0, 0) ∧
        ∀ c₁ c₂ : Int, linComb6 c₁ v₁ c₂ v₂ = (0, 0, 0, 0, 0, 0) → c₁ = 0 ∧ c₂ = 0)) := by
  sorry

end OMA.S_mo_352598
