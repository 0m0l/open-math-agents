import Mathlib

/-!
# Weil Pairing Properties, Compatibility for `m ∣ n`, and Symplectic Realization on `(Z/nZ)^2`

Source: https://mathoverflow.net/questions/371424 (question body and comments
on the Weil pairing `e_n` and compatibility for `m ∣ n` in Deligne-Rapoport).

This statement formalizes three exact algebraic pillars of the Weil pairing:
1. **Alternating bimultiplicative pairing consequences:**
   for any additive abelian group `A`, commutative group `M`, and
   bimultiplicative alternating map `e : A →+ Additive (A →+ Additive M)`
   — stated directly as `e : A → A → M` satisfying `e (x + y) z = e x z * e y z`,
   `e x (y + z) = e x y * e x z`, and `e x x = 1` — we have skew-symmetry
   `e x y = (e y x)⁻¹`, `e 0 y = 1`, `e x 0 = 1`, and for any `n : ℕ`,
   `e (n • x) y = (e x y) ^ n = e x (n • y)` (so `n • x = 0 → (e x y) ^ n = 1`).
2. **Compatibility across `m ∣ n` (`n = d * m`):**
   if `e_n` satisfies `e_n x y ^ n = 1` and `e_m (d • x) y = e_n x y ^ d`, then
   `(e_m (d • x) y) ^ m = 1` (lands in `μ_m`).
3. **Explicit nondegenerate Weil pairing on `(ZMod n × ZMod n)`:**
   for every `n : ℕ` with `0 < n`, letting `ζ = Complex.exp (2 * π * I / n)`,
   `e_n((a, b), (c, d)) = ζ ^ (a * d - b * c).val` is bimultiplicative,
   alternating (`e_n p p = 1`), lands in `μ_n` (`(e_n p q) ^ n = 1`), and is
   **nondegenerate** (`(∀ q, e_n p q = 1) → p = 0`).

What is not formalized: generalized elliptic curves, Neron `m`-gons, or moduli
schemes `M_n`.

Credit: @yhay81
-/

namespace OMA.S_mo_371424

theorem main : (∀ (A M : Type) [AddCommGroup A] [CommGroup M] (e : A → A → M), (∀ x y z, e (x + y) z = e x z * e y z) → (∀ x y z, e x (y + z) = e x y * e x z) → (∀ x, e x x = 1) → (∀ x y, e x y = (e y x)⁻¹) ∧ (∀ x y (n : ℕ), e (n • x) y = (e x y) ^ n ∧ e x (n • y) = (e x y) ^ n) ∧ (∀ x y (n : ℕ), n • x = 0 → (e x y) ^ n = 1)) ∧ (∀ (n m d : ℕ) (z w : ℂ), n = d * m → z ^ n = 1 → w = z ^ d → w ^ m = 1) ∧ (∀ (n : ℕ), 0 < n → let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)); let e : (ZMod n × ZMod n) → (ZMod n × ZMod n) → ℂ := fun p q ↦ ζ ^ (p.1 * q.2 - p.2 * q.1).val; (∀ p q, (e p q) ^ n = 1) ∧ (∀ p, e p p = 1) ∧ (∀ p q r, e (p + q) r = e p r * e q r) ∧ (∀ p, (∀ q, e p q = 1) → p = 0)) := by sorry

end OMA.S_mo_371424
