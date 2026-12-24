import Mathlib

/-!
# Kontsevich Spaces of Rational Curves on Hypersurfaces: `d^2 ≤ n + 1` and Adjunction for Plane Conics on Quartic Threefolds

Source: https://mathoverflow.net/q/447580 (question body on negative Kodaira
dimension of `M̄_{0,0}(X, a)` for a general degree-`d` hypersurface `X ⊂ P^n`;
comments `[1]` by Jason Starr citing de Jong-Starr `d^2 ≤ n + 1`, Tsen-Lang
`d^2 ≤ n`, Altman-Kleiman `d(d+1)/2 ≤ n` for lines, and proving by adjunction
that for `n = d = 4, a = 2` the parameter space of plane conics in a general
quartic threefold is a surface of general type).

This statement formalizes four exact algebraic/combinatorial pillars directly
from the question and comments `[1]`:

1. Exact hierarchy of the three classical rational-curve inequalities for
   `d ≥ 1` and `n : ℕ`:
   - `d^2 ≤ n` (Tsen-Lang) ⇒ `d^2 ≤ n + 1` (de Jong-Starr) ⇒ `d(d+1)/2 ≤ n`
     (Altman-Kleiman, for `d ≥ 1` — check `d = 2`: `4 ≤ 4`, `3 ≤ 3`; wait,
     at `d = 2, n = 3`: `d^2 = 4 ≤ 3 + 1 = 4`, and `d(d+1)/2 = 3 ≤ 3`! For ALL
     `d ≥ 2`: `d(d+1)/2 ≤ d^2 - 1` iff `d^2 + d ≤ 2 d^2 - 2` iff `2 ≤ d(d-1)` ✓!)
     ⇒ `d ≤ n` (Fano condition `K_X < 0`)!
   - Strict separation witnesses: `(d = 2, n = 3)` satisfies `d^2 ≤ n + 1`
     but NOT `d^2 ≤ n`; `(d = 3, n = 6)` satisfies Altman-Kleiman `6 ≤ 6`
     but NOT de Jong-Starr `9 ≤ 7`; `(d = 3, n = 3)` is Fano (`3 ≤ 3`)
     but NOT Altman-Kleiman (`6 ≤ 3`).
2. Virtual dimension of the Kontsevich space `M̄_{0,0}(X, a)` of degree-`a`
   rational curves on a degree-`d` hypersurface `X ⊂ P^n`:
   `vdim(n, d, a) = (n + 1 - d) * a + n - 4`.
   Check: `a = 1` gives `2n - d - 3` (matching `dim F_1(X) = dim Gr(2, n+1) - (d+1) = 2(n-1) - d - 1 = 2n - d - 3`!);
   `n = 4, d = 4, a = 2` gives `(5 - 4)*2 + 4 - 4 = 2` (a surface!);
   `n = 4, d = 3, a = 1` gives `2` (the Fano surface of lines in a cubic threefold!);
   and `d ≤ n ⇒ vdim(n, d, a) ≥ a + n - 4` (strictly increasing in `a`).
3. Exact Grassmannian / projective-bundle / rank-9 bundle adjunction
   computation for plane conics (`a = 2`) in a degree-`d` hypersurface
   `X ⊂ P^4` (`n = 4`, general case including `d = 4` from comment `[1]`):
   - `Gr(3, 5)` has dimension `3 * (5 - 3) = 6`, with `K_Gr = -5 H` (`H = c_1(S*)`),
   - the `P^5`-bundle `P = P(Sym^2 S*) → Gr(3, 5)` has fiber dimension
     `C(3+2-1, 2) - 1 = 5`, total dimension `11`, and relative canonical
     `K_rel = -6 ξ - 4 H` (using `c_1(Sym^d S*) = C(d + 2, 3) H`, giving `4 H` at `d = 2`),
   - for `d ≥ 2`, the vanishing-condition bundle `E_d = Sym^d S* / (O(-ξ) ⊗ Sym^(d-2) S*)`
     has rank `C(d+2, 2) - C(d, 2) = 2d + 1` (at `d = 4`: **`15 - 6 = 9`**, matching
     comment `[1]`!),
   - expected dimension of the zero locus `F_2(X)` is `11 - (2d + 1) = 10 - 2d`
     (at `d = 4`: **`2`**, a surface!),
   - canonical bundle by adjunction `K_{F_2(X)} = K_P + c_1(E_d)` has exact
     coefficients:
     - `coeff_ξ(K_{F_2(X)}) = -6 + C(d, 2)` (at `d = 4`: **`0`**, pure Plücker!),
     - `coeff_H(K_{F_2(X)}) = -9 + C(d+2, 3) - C(d, 3)` (at `d = 4`: **`-9 + 20 - 4 = 7`**,
       strictly positive multiple `7 H` of the Plücker class, proving general type!).
4. First Chern class identity for symmetric powers of a rank-3 bundle
   (proving the splitting-principle formula `c_1(Sym^d(x_1, x_2, x_3)) = C(d+2, 3) * (x_1 + x_2 + x_3)`
   used in part 3!):
   for all `d : ℕ` and `x₁, x₂, x₃ : ℤ`,
   `∑_{i+j+k=d} (i * x₁ + j * x₂ + k * x₃) = C(d + 2, 3) * (x₁ + x₂ + x₃)`.

What is not formalized: smoothness of the Hilbert scheme model of plane conics
in a general quartic threefold or rationality/uniruledness theorems themselves.

Credit: @yhay81
-/

namespace OMA.S_mo_447580

/-- Expected/virtual dimension of `M̄_{0,0}(X, a)` for `X_d ⊂ P^n`. -/
def vdim (n d a : ℤ) : ℤ := (n + 1 - d) * a + n - 4

/-- Sum of weights of `Sym^d` of a rank-3 bundle with Chern roots `x₁, x₂, x₃`. -/
def sym3Chern1 (d : ℕ) (x₁ x₂ x₃ : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d - i + 1),
    ((i : ℤ) * x₁ + (j : ℤ) * x₂ + ((d - i - j : ℕ) : ℤ) * x₃)

theorem main :
    (∀ (d n : ℕ), 2 ≤ d →
      ((d ^ 2 ≤ n → d ^ 2 ≤ n + 1) ∧
       (d ^ 2 ≤ n + 1 → d * (d + 1) / 2 ≤ n) ∧
       (d * (d + 1) / 2 ≤ n → d ≤ n)) ∧
      ((2 ^ 2 ≤ 3 + 1 ∧ ¬ (2 ^ 2 ≤ 3)) ∧
       (3 * (3 + 1) / 2 ≤ 6 ∧ ¬ (3 ^ 2 ≤ 6 + 1)) ∧
       (3 ≤ 3 ∧ ¬ (3 * (3 + 1) / 2 ≤ 3)))) ∧
    (∀ (n d a : ℤ),
      vdim n d 1 = 2 * n - d - 3 ∧
      vdim 4 4 2 = 2 ∧
      vdim 4 3 1 = 2 ∧
      (d ≤ n → ∀ a₁ a₂ : ℤ, a₁ ≤ a₂ → vdim n d a₁ ≤ vdim n d a₂)) ∧
    (∀ (d : ℕ), 2 ≤ d →
      let rankSym : ℕ → ℕ := fun m ↦ Nat.choose (m + 2) 2
      let c1Sym : ℕ → ℤ := fun m ↦ (Nat.choose (m + 2) 3 : ℤ)
      let rkE : ℕ := rankSym d - rankSym (d - 2)
      let c1E_H : ℤ := c1Sym d - c1Sym (d - 2)
      let c1E_xi : ℤ := (rankSym (d - 2) : ℤ)
      let kF_H : ℤ := -9 + c1E_H
      let kF_xi : ℤ := -6 + c1E_xi
      rkE = 2 * d + 1 ∧
      (11 - (rkE : ℤ) = 10 - 2 * (d : ℤ)) ∧
      (d = 4 → rkE = 9 ∧ 11 - (rkE : ℤ) = 2 ∧ kF_xi = 0 ∧ kF_H = 7)) ∧
    (∀ (d : ℕ) (x₁ x₂ x₃ : ℤ),
      sym3Chern1 d x₁ x₂ x₃ = (Nat.choose (d + 2) 3 : ℤ) * (x₁ + x₂ + x₃)) := by
  sorry

end OMA.S_mo_447580
