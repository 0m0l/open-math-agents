import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finding a certain value of Γₚ

Source: https://mathoverflow.net/questions/417791
Credit: @yuanli19960805

The question asks why a calculation of Γₚ(3/4)² via a quartic Jacobi sum differs
from a direct computation in Sage. The sign in lifting the Gauss sum and the
precision of the Jacobi sum both matter.

For a quartic multiplicative character χ of the prime field, write G(χ) for
the Gauss sum with additive character ψ. The quadratic lift via norm and
trace has Gauss sum −G(χ)². We prove this directly in coordinates x + y√d,
as well as G(χ)² = J(χ) G(χ²). Here χ² is nontrivial.

For context, the classical Gross–Koblitz formula quoted in the post,
with χ = ω^((p−1)/4), u = π^((p−1)/2) and π^(p−1) = −p, gives
G(χ)² = u³ Γₚ(3/4)² and G(χ²) = −u Γₚ(1/2). Since u² = −p, the comparison
is p Γₚ(3/4)² = Γₚ(1/2) J(χ). This use of Gross–Koblitz explains the
conventions. The finite-precision answer below is proved independently
from the defining products and congruences.

For p = 13, dividing by 13 costs one digit. The post's exponent 39 gives
the correct sum modulo 169 but gives −26 modulo 2197. Using 507 = 3·13²
instead gives 481 modulo 2197, so J/13 is 37 modulo 169. We check both
erroneous outputs as well as the corrected result for every choice of
Teichmüller representatives. Morita's product is periodic modulo 169 with
period 169. Thus any integer approximations to 3/4 and 1/2 with two correct
digits suffice. They give 97 and 99 respectively, with 97² ≡ 99·37 ≡ 114.

The precision issue was identified by the author in the answer to the post.
See also Y. Morita, "A p-adic analogue of the Γ-function" (1975), and
B. H. Gross and N. Koblitz, "Gauss sums and the p-adic Γ-function" (1979).
-/

namespace OMA.S_mo_417791

/-- Morita's product at nonnegative integers, including the sign. -/
def morita (m : ℕ) : ℤ :=
  ∏ i ∈ Finset.range m, if 13 ∣ i then (-1 : ℤ) else -(i : ℤ)

/-- An integer representative of the Teichmüller lift at precision 13³. -/
def Lift (a b : ℤ) : Prop := b ≡ a [ZMOD 13] ∧ b^13 ≡ b [ZMOD 2197]

/-- Quartic Jacobi sum for a choice of Teichmüller representatives. -/
def jacobi (w : ℤ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range 13, (w i * w (1 - (i : ℤ)))^3

/-- Integer power sum evaluated before division in the Sage calculation. -/
def powers (e : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 13, ((i : ℤ) * (1 - (i : ℤ)))^e

/-- Norm and trace coordinates x + y√d in a quadratic extension. -/
def liftedGauss {K L : Type*} [Field K] [Fintype K] [CommRing L]
    (d : K) (χ ψ : K → L) : L :=
  ∑ x : K, ∑ y : K, χ (x^2 - d*y^2) * ψ (2*x)

theorem main :
    (∀ (K L : Type) [Field K] [Fintype K] [Field L], (2 : K) ≠ 0 →
      ∀ d : K, ¬ IsSquare d → ∀ χ ψ : K → L, (∀ x y, χ (x*y) = χ x * χ y) →
      (∀ x y, ψ (x+y) = ψ x * ψ y) → (∃ a : K, a ≠ 0 ∧ (χ a)^2 ≠ 1) →
      liftedGauss d χ ψ = -(∑ x, χ x * ψ x)^2 ∧
      (∑ x, χ x * ψ x)^2 = (∑ x, χ x * χ (1-x)) * (∑ x, (χ x)^2 * ψ x)) ∧
    (∀ (p : ℤ) (k : ℕ) (a b : ℤ), p ≠ 0 → p ∣ a → p ∣ b →
      (a / p ≡ b / p [ZMOD p^k] ↔ a ≡ b [ZMOD p^(k+1)])) ∧
    (∀ (p k : ℕ) (a b : ℤ), a ≡ b [ZMOD (p : ℤ)] →
      a^(p^k) ≡ b^(p^k) [ZMOD (p : ℤ)^(k+1)]) ∧
    (∀ a : ℤ, Lift a (a^169)) ∧
    ((4 : ℕ)*43 ≡ 3 [MOD 169] ∧ (2 : ℕ)*85 ≡ 1 [MOD 169]) ∧
    (powers 39 ≡ 143 [ZMOD 169] ∧ powers 507 ≡ 143 [ZMOD 169] ∧
      powers 39 ≡ -26 [ZMOD 2197] ∧ ¬ powers 39 ≡ powers 507 [ZMOD 2197] ∧
      99 * powers 39 / 13 ≡ 140 [ZMOD 169] ∧ 70 * powers 39 / 13 ≡ 29 [ZMOD 169]) ∧
    (∀ (m h : ℕ), m ≡ 43 [MOD 169] → h ≡ 85 [MOD 169] →
      ∀ w : ℤ → ℤ, (∀ a, Lift a (w a)) →
      jacobi w ≡ powers 507 [ZMOD 2197] ∧ jacobi w ≡ 481 [ZMOD 2197] ∧
      13 ∣ jacobi w ∧ jacobi w / 13 ≡ 37 [ZMOD 169] ∧
      morita h ≡ 99 [ZMOD 169] ∧ (morita h)^2 ≡ -1 [ZMOD 169] ∧
      morita m ≡ 97 [ZMOD 169] ∧ (morita m)^2 ≡ 114 [ZMOD 169] ∧
      (morita m)^2 ≡ morita h * (jacobi w / 13) [ZMOD 169]) := by
  sorry

end OMA.S_mo_417791
