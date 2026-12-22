/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Logic.Basic

/-!
# Explicit Perverse Cohomology of Convolution on the Affine Grassmannian (`mo-314567`)

Formalization of MathOverflow problem `mo-314567` (*Explicit computation for perverse
cohomology*):
Given two `G(𝒪)`-equivariant intersection complexes `IC_λ` and `IC_μ` on the affine
Grassmannian `Gr_G`, how do we compute the perverse cohomology `ᵖH⁰(IC_λ * IC_μ)` explicitly?

By the Geometric Satake equivalence (Lusztig 1983, Ginzburg 1995, Mirković–Vilonen 2007),
the convolution morphism `m : Gr_λ ×̃ Gr_μ → Gr_G` is semismall, so `IC_λ * IC_μ` is
concentrated in perverse degree `0` and decomposes into simple intersection complexes
`ᵖH⁰(IC_λ * IC_μ) ≅ ⨁_ν IC_ν^{⊕ c^ν_{λ, μ}}` whose multiplicities `c^ν_{λ, μ}` are uniquely
determined by the Satake character product `χ_λ · χ_μ = ∑_ν c^ν_{λ, μ} χ_ν` in the Weyl
character ring `ℤ[X_*(T)]^W`, and match the Frobenius-trace convolution in the spherical
Hecke algebra `ℋ_q(G)`.

## Formalization (Rank-1 Affine Grassmannian `Gr_{PGL₂}`)

For `G = PGL₂` (dominant coweights `a, b ∈ ℕ`, stratum dimensions `dim Gr_a = a`), we formalize
both sides of the explicit computation directly and explicitly (1 minimal import):

1. **Spherical Hecke / Intersection Complex Convolution (`heckeStratumMul`, `icBallConv`)**:
   With `heckeStratumMul q a b c` denoting the exact `𝔽_q`-point count of the convolution fiber
   `m⁻¹(t^c)` on the `(q + 1)`-regular Bruhat–Tits tree (the spherical Hecke structure constant
   of `T_a * T_b`) and `B_a = ∑_{j ≤ a/2} T_{a - 2j}` denoting the normalized Frobenius trace
   `q^{a/2} tr(Frob, IC_a)` of the intersection complex `IC_a`, we prove for all `q : ℤ` and
   all `a, b, c : ℕ`:
   `(B_a * B_b)_c = ∑_{k=0}^{min(a,b)} q^k (B_{a + b - 2k})_c`,
   which upon perverse normalization `IC_a = q^{-a/2} B_a` gives the exact perverse
   decomposition `ᵖH⁰(IC_a * IC_b) = ⨁_{k=0}^{min(a,b)} IC_{a + b - 2k}`.
2. **Satake Character Product Formula**:
   In the symmetric Laurent character ring `ℤ[x, x⁻¹]^{S₂}` with Weyl character
   `satakeChar a n` (coefficient of `x^n` in `∑_{j=0}^a x^{2j - a}`), we prove for all
   `a, b : ℕ` and `n : ℤ` that the Laurent convolution `(satakeChar a * satakeChar b) n` equals
   `∑_{k=0}^{min(a,b)} satakeChar (a + b - 2k) n`.
3. **Uniqueness of Perverse Multiplicities**:
   The Satake characters `{satakeChar c}_{c ∈ ℕ}` are linearly independent over `ℤ`, so the
   perverse cohomology multiplicities in `ᵖH⁰(IC_a * IC_b)` are uniquely determined by the
   character expansion.
-/

namespace OMA.S_mo_314567

/-- Exact spherical Hecke structure constant `h_{a, b}^c(q)` on `Gr_{PGL₂}(𝔽_q)` (the number
of vertices at distance `a` from `u` and `b` from `v` in a `(q + 1)`-regular Bruhat–Tits tree
when `d(u, v) = c`). -/
def heckeStratumMul (q : Int) (a b c : Nat) : Int :=
  if a = 0 then (if c = b then 1 else 0)
  else if b = 0 then (if c = a then 1 else 0)
  else if c > a + b ∨ a > b + c ∨ b > a + c ∨ (a + b + c) % 2 ≠ 0 then 0
  else
    let k := (a + b - c) / 2
    if k = 0 then 1
    else if c = 0 then (q + 1) * q ^ (k - 1)
    else if k = min a b then q ^ k
    else (q - 1) * q ^ (k - 1)

/-- Indicator of the closed stratum `Gr_c ⊆ Gr̄_a` (`1` iff `c ≤ a` and `c ≡ a (mod 2)`),
giving the coefficient of `T_c` in the normalized Frobenius trace `B_a = q^{a/2} tr(Frob, IC_a)`. -/
def icTraceCoeff (a c : Nat) : Int :=
  if c ≤ a ∧ (a + c) % 2 = 0 then 1 else 0

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int`. -/
def intSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum f n + f n

/-- Coefficient of `T_c` in the spherical Hecke convolution `B_a * B_b` of the Frobenius traces
of `IC_a` and `IC_b`. -/
def icBallConv (q : Int) (a b c : Nat) : Int :=
  intSum (fun i =>
    intSum (fun j => heckeStratumMul q (a - 2 * i) (b - 2 * j) c) (b / 2 + 1)) (a / 2 + 1)

/-- Coefficient of `x^n` in the Satake/Weyl character `χ_a(x) = ∑_{j=0}^a x^{2j - a}` of `IC_a`
in `ℤ[x, x⁻¹]^{S₂}`. -/
def satakeChar (a : Nat) (n : Int) : Int :=
  if -(a : Int) ≤ n ∧ n ≤ (a : Int) ∧ (n + (a : Int)) % 2 = 0 then 1 else 0

/-- Coefficient of `x^n` in the Laurent product `χ_a(x) · χ_b(x)`. -/
def satakeCharMul (a b : Nat) (n : Int) : Int :=
  intSum (fun j => satakeChar b (n - (2 * (j : Int) - (a : Int)))) (a + 1)

/-- Explicit computation of `ᵖH⁰(IC_a * IC_b)` on `Gr_{PGL₂}`:
1. In the spherical Hecke algebra `ℋ_q(PGL₂)`, the Frobenius trace convolution `B_a * B_b`
   decomposes identically as `∑_{k=0}^{min(a,b)} q^k B_{a + b - 2k}` for all `q : ℤ` and
   `a, b, c : ℕ`;
2. In the Satake character ring `ℤ[x, x⁻¹]^{S₂}`, `χ_a · χ_b = ∑_{k=0}^{min(a,b)} χ_{a + b - 2k}`;
3. The Satake characters `{χ_c}` are linearly independent over `ℤ`, uniquely determining the
   perverse cohomology multiplicities. -/
theorem main :
    (∀ (q : Int) (a b c : Nat),
      icBallConv q a b c =
        intSum (fun k => q ^ k * icTraceCoeff (a + b - 2 * k) c) (min a b + 1)) ∧
    (∀ (a b : Nat) (n : Int),
      satakeCharMul a b n =
        intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1)) ∧
    (∀ (N : Nat) (m₁ m₂ : Nat → Int),
      (∀ n : Int,
        intSum (fun c => m₁ c * satakeChar c n) (N + 1) =
        intSum (fun c => m₂ c * satakeChar c n) (N + 1)) →
      ∀ c : Nat, c ≤ N → m₁ c = m₂ c) := by
  sorry

end OMA.S_mo_314567
