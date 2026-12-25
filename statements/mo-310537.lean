import Mathlib

/-!
# Deformation complex and unobstructedness of `J`-holomorphic curves

Source: https://mathoverflow.net/q/310537 (question body: deformation complex
`L⁰ = Ω⁰(C, TC) → L¹ = Ω^{0,1}(C, TC) ⊕ Ω⁰(C, f^* TX) → L² = Ω^{0,1}(C, f^* TX)`
with `d₀(v) = (∂̄ v, -df(v))` and `d₁(α, ξ) = df(α) + D_f ∂̄_J(ξ)`, controlling
unobstructedness of the moduli space `ℳ̄_{g,n}(X, J, β)` at a stable map `(C, f)`).

Formalized results (finite-dimensional real linear-algebraic model of `L•`):
1. Chain-complex property `d₁ ∘ d₀ = 0`: whenever `Dbar ∘ df0 = df1 ∘ dbar`,
   the differential `d₀(v) = (dbar v, -df0 v)` and `d₁(α, ξ) = df1 α + Dbar ξ`
   satisfy `d₁ ∘ d₀ = 0`.
2. Unobstructedness criterion: `d₁` is surjective iff the second cohomology
   `H² = L² ⧸ im d₁` is trivial (`Subsingleton`), and surjectivity of `Dbar`
   alone implies surjectivity of `d₁`. Moreover, there is an explicit
   finite-dimensional example where `Dbar` is NOT surjective yet `d₁` IS
   surjective (so complex-structure deformations `df1` genuinely cure
   obstructions of the fixed-`j` operator `Dbar`).
3. Cohomological Euler characteristic of `L•`: for finite-dimensional real
   vector spaces with `d₁ ∘ d₀ = 0`,
   `dim H⁰ - dim H¹ + dim H² = dim L⁰ - dim L¹ + dim L²` (as integers), and
   when `H⁰ = 0` and `H² = 0`, `dim H¹ = dim L¹ - dim L⁰ - dim L²`.
4. Riemann–Roch virtual real dimension arithmetic: if
   `dim L⁰ - dim L¹a = 2(3 - 3g - n)` and `dim L¹b - dim L² = 2(m(1 - g) + c₁)`,
   then `dim L¹a + dim L¹b - dim L⁰ - dim L² = 2((m - 3)(1 - g) + c₁ + n)`.

Not formalized: elliptic Fredholm theory on Sobolev completions of `Ω^{0,q}` or
gluing for nodal Riemann surfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_310537

/-- First differential `d₀(v) = (dbar v, -df0 v)` of the `J`-holomorphic deformation complex. -/
def defD0 {L0 L1a L1b : Type} [AddCommGroup L0] [Module ℝ L0]
    [AddCommGroup L1a] [Module ℝ L1a] [AddCommGroup L1b] [Module ℝ L1b]
    (dbar : L0 →ₗ[ℝ] L1a) (df0 : L0 →ₗ[ℝ] L1b) : L0 →ₗ[ℝ] L1a × L1b :=
  dbar.prod (-df0)

/-- Second differential `d₁(α, ξ) = df1 α + Dbar ξ` of the `J`-holomorphic deformation complex. -/
def defD1 {L1a L1b L2 : Type} [AddCommGroup L1a] [Module ℝ L1a]
    [AddCommGroup L1b] [Module ℝ L1b] [AddCommGroup L2] [Module ℝ L2]
    (df1 : L1a →ₗ[ℝ] L2) (Dbar : L1b →ₗ[ℝ] L2) : L1a × L1b →ₗ[ℝ] L2 :=
  df1.coprod Dbar

/-- Chain-complex identity, unobstructedness equivalence and strict sufficiency separation, Euler characteristic identity for `L•`, and Riemann–Roch virtual real dimension formula for `ℳ_{g,n}(X, J, β)`. -/
theorem main : (∀ {L0 L1a L1b L2 : Type} [AddCommGroup L0] [Module ℝ L0] [AddCommGroup L1a] [Module ℝ L1a] [AddCommGroup L1b] [Module ℝ L1b] [AddCommGroup L2] [Module ℝ L2] (dbar : L0 →ₗ[ℝ] L1a) (df0 : L0 →ₗ[ℝ] L1b) (df1 : L1a →ₗ[ℝ] L2) (Dbar : L1b →ₗ[ℝ] L2), Dbar.comp df0 = df1.comp dbar → (defD1 df1 Dbar).comp (defD0 dbar df0) = 0 ∧ (Function.Surjective (defD1 df1 Dbar) ↔ Subsingleton (L2 ⧸ LinearMap.range (defD1 df1 Dbar))) ∧ (Function.Surjective Dbar → Function.Surjective (defD1 df1 Dbar))) ∧ (∃ (df1 Dbar : ℝ →ₗ[ℝ] ℝ), ¬ Function.Surjective Dbar ∧ Function.Surjective (defD1 df1 Dbar)) ∧ (∀ {L0 L1a L1b L2 : Type} [AddCommGroup L0] [Module ℝ L0] [FiniteDimensional ℝ L0] [AddCommGroup L1a] [Module ℝ L1a] [FiniteDimensional ℝ L1a] [AddCommGroup L1b] [Module ℝ L1b] [FiniteDimensional ℝ L1b] [AddCommGroup L2] [Module ℝ L2] [FiniteDimensional ℝ L2] (dbar : L0 →ₗ[ℝ] L1a) (df0 : L0 →ₗ[ℝ] L1b) (df1 : L1a →ₗ[ℝ] L2) (Dbar : L1b →ₗ[ℝ] L2), Dbar.comp df0 = df1.comp dbar → let d0 := defD0 dbar df0; let d1 := defD1 df1 Dbar; let h0 := Module.finrank ℝ (LinearMap.ker d0); let h1 := Module.finrank ℝ (LinearMap.ker d1 ⧸ (LinearMap.range d0).comap (LinearMap.ker d1).subtype); let h2 := Module.finrank ℝ (L2 ⧸ LinearMap.range d1); ((h0 : ℤ) - h1 + h2 = (Module.finrank ℝ L0 : ℤ) - (Module.finrank ℝ L1a + Module.finrank ℝ L1b) + Module.finrank ℝ L2) ∧ (h0 = 0 → h2 = 0 → (h1 : ℤ) = (Module.finrank ℝ L1a : ℤ) + Module.finrank ℝ L1b - Module.finrank ℝ L0 - Module.finrank ℝ L2)) ∧ (∀ (l0 l1a l1b l2 g n m c1 : ℤ), l0 - l1a = 2 * (3 - 3 * g - n) → l1b - l2 = 2 * (m * (1 - g) + c1) → l1a + l1b - l0 - l2 = 2 * ((m - 3) * (1 - g) + c1 + n)) := by sorry

end OMA.S_mo_310537
