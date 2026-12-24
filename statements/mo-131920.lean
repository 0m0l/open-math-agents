import Mathlib

/-!
# Nontrivial Singular Points on the Eigencurve: Weight-2/Weight-4 Discriminants and Smooth Ramified Families

Source: https://mathoverflow.net/q/131920 (question body on singular points of
the Coleman-Mazur-Buzzard eigencurve lying on a unique irreducible component,
comment `[1]` by SR on the `N = 11, p = 3` ordinary Hida family with
discriminant specializing to `9 * unit` in weight `2` and `3 * unit` in weight `4`,
comment `[1]` on Stevens' check `Delta(t_0) = 0, Delta'(t_0) ≠ 0`, and
comment `[0]` by Matthew Emerton on `T = Z_p[[k]][X^2 - (15 - 3k)] ≅ Z_p[[X]]`).

This statement formalizes five exact algebraic facts directly from the thread:

1. Weight-2 ordinary Hecke algebra `T_2 = {(a, b) ∈ Z x Z | a ≡ b (mod 3)}`:
   it is a subring of `Z x Z` with `Z`-basis `e₁ = (1, 1), e₂ = (0, 3)`, and its
   trace-pairing discriminant `det([[Tr(e₁^2), Tr(e₁ e₂)], [Tr(e₂ e₁), Tr(e₂^2)]])`
   equals `9` (`3`-adic valuation `2`).
2. Weight-4 ordinary Hecke algebra `Z[sqrt d]` for `d ∈ {3, -3}`:
   with basis `(1, 0), (0, 1)`, its trace-pairing discriminant equals `4 * d`
   (`12` or `-12`), which has `3`-adic valuation `1` (odd!) and is therefore
   not a square in `Z` (nor in `Q`).
3. Specialization non-constancy and non-squareness: if a family discriminant
   `Delta` specializes to `9 * u₁` (`3 ∤ u₁`) at weight `2` and to `3 * u₂`
   (`3 ∤ u₂`) at weight `4`, then `9 * u₁ ≠ 3 * u₂` (non-constant) and `3 * u₂`
   is not a square in `Z` (so `Delta` cannot be a square).
4. Emerton's ramified smooth model `F(k, X) = X^2 - (15 - 3 * k)`:
   for `k = (15 - X^2) / 3` over `Q`, `F(k, X) = 0`; for any `k ∈ Z` with
   `X^2 = 15 - 3 * k`, we have `3 ∣ X` (corresponding to `|X| ≤ |3|^(1/2)`,
   in fact `|X| ≤ |3|` over `Z`), and the Jacobian `(d_k F, d_X F) = (3, 2 * X)`
   never vanishes in characteristic `≠ 3` (smooth total space, ramified only
   at `X = 0` where `d_X F = 0`).
5. Simple-root smoothness criterion (Stevens/SR): over any field `K`, if
   `Delta : Polynomial K` satisfies `Delta.eval t₀ = 0` and
   `Delta.derivative.eval t₀ ≠ 0`, then the Jacobian of `y^2 - Delta(t)` at
   `(t₀, 0)` is `(-Delta'(t₀), 0) ≠ (0, 0)`.

What is not formalized: Coleman-Mazur-Buzzard eigencurve construction,
Weierstrass preparation in `Z_3[[T]]`, or the modularity/trace computation
identifying the weight-2 and weight-4 ordinary Hecke algebras of level `N = 11, p = 3`.

Credit: @yhay81
-/

namespace OMA.S_mo_131920

/-- Weight-2 ordinary Hecke algebra `{(a, b) ∈ Z x Z | a ≡ b (mod 3)}`. -/
def heckeWt2 : Subring (ℤ × ℤ) where
  carrier := {p | 3 ∣ p.2 - p.1}
  mul_mem' {x y} hx hy := by
    change 3 ∣ x.2 * y.2 - x.1 * y.1
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u * y.2 + x.1 * v, by linear_combination y.2 * hu + x.1 * hv⟩
  one_mem' := by change 3 ∣ (1 : ℤ) - 1; simp
  add_mem' {x y} hx hy := by
    change 3 ∣ (x.2 + y.2) - (x.1 + y.1)
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by omega⟩
  zero_mem' := by change 3 ∣ (0 : ℤ) - 0; simp
  neg_mem' {x} hx := by
    change 3 ∣ (-x.2) - (-x.1)
    obtain ⟨u, hu⟩ := hx
    exact ⟨-u, by omega⟩

/-- Trace of an element `(a, b) ∈ Z x Z` in `Z x Z` over `Z`. -/
def tracePair (p : ℤ × ℤ) : ℤ := p.1 + p.2

/-- Trace-pairing discriminant of a pair of basis elements. -/
def disc2 {α : Type} (tr : α → ℤ) (mul : α → α → α) (e₁ e₂ : α) : ℤ :=
  tr (mul e₁ e₁) * tr (mul e₂ e₂) - tr (mul e₁ e₂) * tr (mul e₂ e₁)

/-- Multiplication in `Z[sqrt d]` represented as pairs `(a, b) = a + b sqrt d`. -/
def quadMul (d : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 + d * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Trace `2a` in `Z[sqrt d]`. -/
def quadTrace (u : ℤ × ℤ) : ℤ := 2 * u.1

theorem main :
    ((∀ p : ℤ × ℤ, p ∈ heckeWt2 ↔ ∃ c₁ c₂ : ℤ, p = (c₁, c₁ + 3 * c₂)) ∧
      disc2 tracePair (· * ·) (1, 1) (0, 3) = 9 ∧
      padicValInt 3 9 = 2) ∧
    (∀ d : ℤ, d = 3 ∨ d = -3 →
      disc2 quadTrace (quadMul d) (1, 0) (0, 1) = 4 * d ∧
      padicValInt 3 (4 * d) = 1 ∧
      ¬ ∃ r : ℤ, r ^ 2 = 4 * d) ∧
    (∀ u₁ u₂ : ℤ, ¬ (3 ∣ u₁) → ¬ (3 ∣ u₂) →
      9 * u₁ ≠ 3 * u₂ ∧
      ¬ ∃ r : ℤ, r ^ 2 = 3 * u₂) ∧
    ((∀ X : ℚ, let k := (15 - X ^ 2) / 3; X ^ 2 - (15 - 3 * k) = 0 ∧ (3 : ℚ) ≠ 0) ∧
      (∀ k X : ℤ, X ^ 2 = 15 - 3 * k → 3 ∣ X ∧ 9 ∣ X ^ 2) ∧
      (∀ (K : Type) [Field K], (3 : K) ≠ 0 → ∀ k X : K, ((3 : K), 2 * X) ≠ (0, 0))) ∧
    (∀ (K : Type) [Field K] (Δ : Polynomial K) (t₀ : K),
      Δ.eval t₀ = 0 → Δ.derivative.eval t₀ ≠ 0 →
      (-(Δ.derivative.eval t₀), (0 : K)) ≠ (0, 0)) := by
  sorry

end OMA.S_mo_131920
