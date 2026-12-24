import Mathlib

/-!
# Fourier Refinement and Tate-Weil Pairing Reduction for `SL_n` / `PGL_n` Mirror Symmetry

Source: https://arxiv.org/abs/2507.02588
Elsa Maneval, *Non-archimedean topological mirror symmetry for `SL_n` and `PGL_n` Higgs bundles*
(`main.tex`), Section 3 (`secondSYZ`), Remark `rmk weil pairing`, Theorem `fourier`
(Refinement), and Corollary `corTMScoprime`.

What is stated:
1. (Tate pairing reduction and finite-abelian Fourier refinement, Theorem `fourier`.)
   Let `Γ` be a finite commutative group (`[CommGroup Γ] [Fintype Γ]`), and let
   `pair : Γ →* (Γ →* ℂˣ)` be a nondegenerate alternating (skew-symmetric) bimultiplicative
   pairing (modeling the Weil pairing `(-, -) : Γ × Γ → μ_n(ℂ)` on `Γ = Pic^0(C)[n]`), i.e.,
   `∀ a b : Γ, (pair a b : ℂ) * (pair b a : ℂ) = 1` and
   `∀ a : Γ, a ≠ 1 → ∃ b : Γ, (pair a b : ℂ) ≠ 1`.
   - (Tate pairing decomposition.) For any additive group `A` and bilinear map
     `tate : (Γ × Γ) → (Γ × Γ) → A` (modeling `H¹(F, Γ) ≃ H¹_ur(F, Γ) ⊕ Γ`) vanishing on
     `(Γ × {1}) × (Γ × {1})` and `({1} × Γ) × ({1} × Γ)` and restricting on
     `({1} × Γ) × (Γ × {1})` to `w : Γ → Γ → A`, we have
     `tate (u, r) (u', r') = tate (u, 1) (1, r') + tate (1, r) (u', 1)` and in particular
     `tate (1, r) (u', 1) = w r u'`.
   - (Character orthogonality.) For every `a b : Γ`,
     `∑ ν : Γ, (pair a ν : ℂ) * (pair ν b : ℂ) = if a = b then (Fintype.card Γ : ℂ) else 0`.
   - (Theorem `fourier`.) Let `(X : Type)` be a measurable space with measure
     `μ : MeasureTheory.Measure X`, `s : X → Γ` a measurable specialization map,
     `g : X → ℂ` an integrable function (modeling `f_{α_N}^{d'}`), and `I : Γ → ℂ`
     (modeling the twisted `SL_n` `p`-adic integral `∫ f_α^{e'} μ_{can, SL_n}` for `N^d ⊗ L_ν`).
     If for every `ν : Γ`,
     `I ν = ∫ x, g x * (pair (s x) ν : ℂ) ∂μ`,
     then for every `γ : Γ`, with `κ := pair · γ` (i.e. `ω(γ)` under `pair`),
     `(Fintype.card Γ : ℂ)⁻¹ * ∑ ν : Γ, I ν * (pair ν γ : ℂ) = ∫ x in s ⁻¹' {γ}, g x ∂μ`.
2. (Coprime degree shift and modular inverse, Proposition `secondSYZ` & Corollary `corTMScoprime`.)
   For any `n ≥ 1`, `d, e, degD : ℤ`, define `shift d degD n := d - degD * (n * (n - 1) / 2)`.
   - `2 ∣ n * (n - 1)` so `2 * (d - shift d degD n) = degD * n * (n - 1)`.
   - If `2 ∣ degD`, then `shift d degD n ≡ d [ZMOD n]`.
   - If `IsCoprime d n`, there exists `q : ℤ` with `q * d ≡ 1 [ZMOD n]`, and for any `e, degD`,
     `(-q * shift d degD n) ≡ (-1 + q * degD * (n * (n - 1) / 2)) [ZMOD n]`, and whenever
     `2 ∣ degD` we have `-q * shift d degD n ≡ -1 [ZMOD n]` (so `κ^{-qd'} = κ^{-1}`, explaining
     Remark `inaccuracy` on the parity of `deg D`!).

Not stated:
- Moduli stacks of `SL_n` and `PGL_n` Higgs bundles, Hitchin fibrations, `p`-adic orbifold
  measures, gerbes `α` and `α_N`, `SYZ`-type torsor isomorphisms, Theorem `mainthm`,
  stringy twisted `E`-polynomials, Grothendieck-Lefschetz, and intersection cohomology.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2507_02588

open scoped BigOperators
open MeasureTheory

def shift (d degD n : ℤ) : ℤ :=
  d - degD * (n * (n - 1) / 2)

def MainClaim : Prop :=
  (∀ (Γ A : Type) [CommGroup Γ] [AddCommGroup A]
      (tate : (Γ × Γ) → (Γ × Γ) → A) (w : Γ → Γ → A),
      (∀ x y z, tate (x.1 * y.1, x.2 * y.2) z = tate x z + tate y z) →
      (∀ x y z, tate x (y.1 * z.1, y.2 * z.2) = tate x y + tate x z) →
      (∀ u u' : Γ, tate (u, 1) (u', 1) = 0) →
      (∀ r r' : Γ, tate (1, r) (1, r') = 0) →
      (∀ r u' : Γ, tate (1, r) (u', 1) = w r u') →
      ∀ u r u' r' : Γ,
        tate (u, r) (u', r') = tate (u, 1) (1, r') + tate (1, r) (u', 1) ∧
        tate (1, r) (u', 1) = w r u') ∧
  (∀ (Γ : Type) [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
      (pair : Γ →* (Γ →* ℂˣ)),
      (∀ a b : Γ, (pair a b : ℂ) * (pair b a : ℂ) = 1) →
      (∀ a : Γ, a ≠ 1 → ∃ b : Γ, (pair a b : ℂ) ≠ 1) →
      (∀ a b : Γ,
        ∑ ν : Γ, (pair a ν : ℂ) * (pair ν b : ℂ) =
          if a = b then (Fintype.card Γ : ℂ) else 0) ∧
      (∀ (X : Type) [MeasurableSpace X] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
        (μ : Measure X)
        (s : X → Γ) (g : X → ℂ) (I : Γ → ℂ),
        Measurable s →
        Integrable g μ →
        (∀ ν : Γ, I ν = ∫ x, g x * (pair (s x) ν : ℂ) ∂μ) →
        ∀ γ : Γ,
          (Fintype.card Γ : ℂ)⁻¹ * ∑ ν : Γ, I ν * (pair ν γ : ℂ) =
            ∫ x in s ⁻¹' {γ}, g x ∂μ)) ∧
  (∀ (n d degD : ℤ),
      (2 : ℤ) ∣ n * (n - 1) ∧
      2 * (d - shift d degD n) = degD * n * (n - 1) ∧
      ((2 : ℤ) ∣ degD → shift d degD n ≡ d [ZMOD n]) ∧
      (IsCoprime d n →
        ∃ q : ℤ,
          q * d ≡ 1 [ZMOD n] ∧
          (-q * shift d degD n) ≡ (-1 + q * degD * (n * (n - 1) / 2)) [ZMOD n] ∧
          ((2 : ℤ) ∣ degD → -q * shift d degD n ≡ -1 [ZMOD n])))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2507_02588
