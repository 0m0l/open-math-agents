import Mathlib

/-!
# Existence of holomorphic automorphic functions non-vanishing at a given point

Source: https://mathoverflow.net/q/488183
Claim location: Question body (explicit non-vanishing holomorphic / cuspidal classical modular
forms on `ℍ`), answer [0] (the `G`-translation and `K`-type Fourier-sum non-vanishing argument
for an automorphic form vanishing at `x₀`, and smooth periodic Fourier-series pointwise convergence
on `ℝ/ℤ`), and transitivity of `SL₂(ℝ)` on `ℍ`.

Conventions mapped to Mathlib:
- `CuspForm.discriminant : CuspForm 𝒮ℒ 12` (Ramanujan's weight-12 cusp form `Δ = η²⁴`),
  `ModularForm.eta` (Dedekind `η`), and `ModularForm.discriminant_eq_q_prod`.
- Continuous periodic functions on `K = AddCircle (1 : ℝ)` with `fourier` characters and
  `fourierCoeff`.
- General group `G` acting on a space `X` (`MulAction G X`) with a `G`-equivariant map
  `emb : V → (X → ℂ)` satisfying `emb (π g v) x = emb v (g⁻¹ • x)`.

What is proved:
1. Exact `G`-translation and `K`-type non-vanishing theorem (Answer [0]): if `f = emb v`
   satisfies `f (y⁻¹ • x₀) ≠ 0`, then `emb (π y v) x₀ ≠ 0`, and for ANY pointwise-convergent
   (`HasSum`) or finite (`Finset`) decomposition `emb (π y v) x₀ = ∑' τ, g τ x₀`, there exists
   `τ` such that `g τ x₀ ≠ 0`.
2. Transitivity of `SL₂(ℝ)` on the upper half-plane `ℍ`: for any `z₀, w₀ : ℍ`, there exists
   `y : SL(2, ℝ)` with `y⁻¹ • z₀ = w₀` (explicit Borel matrix `!![√t, x/√t; 0, 1/√t]` mapping
   `i ↦ x + it`); consequently, for ANY nonzero function `f : ℍ → ℂ` and ANY `z₀ : ℍ`, there
   exists `y : SL(2, ℝ)` with `f (y⁻¹ • z₀) ≠ 0`.
3. Smooth periodic Fourier-series non-vanishing (Answer [0]'s circle prototype): for any
   `f : C(AddCircle (1 : ℝ), ℂ)` with `Summable (fourierCoeff f)`, the Fourier series converges
   pointwise everywhere to `f`; moreover, for any `w₀, x₀ : AddCircle 1` with `f w₀ ≠ 0`,
   the translated function `g z = f (z + (w₀ - x₀))` satisfies `Summable (fourierCoeff g)`,
   `fourierCoeff g n = fourier n (w₀ - x₀) * fourierCoeff f n`, and
   `∃ n : ℤ, fourierCoeff g n • fourier n x₀ ≠ 0`.
4. Explicit holomorphic cuspidal classical modular form non-vanishing everywhere on `ℍ`:
   `CuspForm.discriminant : CuspForm 𝒮ℒ 12` satisfies `∀ z : ℍ, CuspForm.discriminant z ≠ 0`,
   `∀ z : ℍ, ModularForm.eta (z : ℂ) ≠ 0`, and its `q`-product identity
   `CuspForm.discriminant z = Function.Periodic.qParam 1 (z : ℂ) * ∏' n, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24`.

Not formalized: general higher-rank Hilbert, Siegel, or Hermitian Poincaré-Eisenstein series
(Baily-Borel 8.8-8.9) or preserving holomorphicity / lowest `K`-weight under `G`-translation.

Credit: @yhay81
-/

namespace OMA.S_mo_488183

open UpperHalfPlane hiding I
open Complex Filter
open scoped Topology ModularForm MatrixGroups

theorem main :
    -- 1. Answer [0]: G-translation and K-type non-vanishing theorem (HasSum and Finset)
    (∀ (G X V ι : Type) [Group G] [MulAction G X] [AddCommGroup V] [Module ℂ V]
      (π : G → V → V) (emb : V → (X → ℂ))
      (hequiv : ∀ (g : G) (v : V) (x : X), emb (π g v) x = emb v (g⁻¹ • x))
      (v : V) (x₀ : X) (y : G) (hwy : emb v (y⁻¹ • x₀) ≠ 0),
      emb (π y v) x₀ ≠ 0 ∧
      (∀ g : ι → X → ℂ, HasSum (fun τ ↦ g τ x₀) (emb (π y v) x₀) → ∃ τ : ι, g τ x₀ ≠ 0) ∧
      (∀ (S : Finset ι) (g : ι → X → ℂ),
        ∑ τ ∈ S, g τ x₀ = emb (π y v) x₀ → ∃ τ ∈ S, g τ x₀ ≠ 0)) ∧
    -- 2. Transitivity of SL₂(ℝ) on ℍ and nonzero translate at any target point z₀
    ((∀ z₀ w₀ : ℍ, ∃ y : Matrix.SpecialLinearGroup (Fin 2) ℝ, y⁻¹ • z₀ = w₀) ∧
      (∀ (f : ℍ → ℂ) (hf : ∃ w₀ : ℍ, f w₀ ≠ 0) (z₀ : ℍ),
        ∃ y : Matrix.SpecialLinearGroup (Fin 2) ℝ, f (y⁻¹ • z₀) ≠ 0)) ∧
    -- 3. Smooth periodic Fourier-series non-vanishing on K = AddCircle 1
    (∀ (f : C(AddCircle (1 : ℝ), ℂ)),
      Summable (fourierCoeff f) →
      (∀ x : AddCircle (1 : ℝ), HasSum (fun n : ℤ ↦ fourierCoeff f n • fourier n x) (f x)) ∧
      (∀ w₀ x₀ : AddCircle (1 : ℝ), f w₀ ≠ 0 →
        let gw : C(AddCircle (1 : ℝ), ℂ) := ⟨fun z ↦ f (z + (w₀ - x₀)), by fun_prop⟩
        (∀ n : ℤ, fourierCoeff gw n = fourier n (w₀ - x₀) * fourierCoeff f n) ∧
        Summable (fourierCoeff gw) ∧
        ∃ n : ℤ, fourierCoeff gw n • fourier n x₀ ≠ 0)) ∧
    -- 4. Classical holomorphic cuspidal modular form Δ = η²⁴ non-vanishing everywhere on ℍ
    ((∀ z : ℍ, CuspForm.discriminant z ≠ 0) ∧
      (∀ z : ℍ, ModularForm.eta (z : ℂ) ≠ 0) ∧
      (∀ z : ℍ, CuspForm.discriminant z =
        Function.Periodic.qParam 1 (z : ℂ) * ∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24)) := by
  sorry

end OMA.S_mo_488183
