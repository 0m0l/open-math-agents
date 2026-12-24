import Mathlib

/-!
# Isotrivial Elliptic K3 Surfaces with `j = 0`: Order-3 Non-Symplectic Automorphism and Picard Rank Lattice Bounds

Source: https://mathoverflow.net/q/487681 (question body asking for all
Picard numbers `rho(X)` occurring for an isotrivial elliptic K3 surface
`pi : X → P^1` with section and `j = 0`; comments `[3]` proving the fiberwise
order-3 automorphism on a `j = 0` elliptic curve is non-symplectic and places
`X` in Artebani-Sarti's classification).

This statement formalizes four exact algebraic pillars from the question and
comments `[3]`:

1. Explicit fiberwise order-3 automorphism of the `j = 0` Weierstrass curve
   `y^2 = x^3 + b` over any field `K` with a primitive cube root of unity
   `omega` (`omega^2 + omega + 1 = 0`, `omega ≠ 1`):
   - `sigma (x, y) = (omega * x, y)` preserves `y^2 = x^3 + b`, has exact order
     `3`, and fixes `(0, y)` (the 3-torsion/ramification locus);
   - on the holomorphic 2-form `dx/(2y) ∧ dt`, `sigma` multiplies by `omega`
     (non-symplectic!).
2. Exact transcendental lattice rank parity from the order-3 non-symplectic
   action on `H^2(X, Z)` of rank `22`:
   if `T` is a free `Z`-module of rank `t` admitting an automorphism `phi` with
   `phi^2 + phi + 1 = 0` (i.e., a `Z[omega]`-module), then `t` is **even**,
   and consequently `rho(X) = 22 - t` is **even** with `2 ≤ rho(X) ≤ 20`
   (matching Artebani-Sarti Table 2: all occurring Picard numbers are even!).
3. Exact Tate-Shioda-Kodaira constraints for an elliptic K3 with `j = 0`:
   the allowed Kodaira singular fibers of `j = 0` have Euler numbers
   `e ∈ {2, 3, 4, 8, 9, 10}` (`II, III, IV, IV*, III*, II*`) with
   `∑ e_v = 24` (note `III, III*` actually have `j = 1728`, so pure `j = 0`
   uses `{II, IV, IV*, II*}` with `e ∈ {2, 4, 8, 10}` and component counts
   `m_v - 1 ∈ {0, 2, 6, 8}`!). For any multiset of fibers in `{2, 4, 8, 10}`
   summing to `24`:
   - `m_v - 1 = e_v - 2`, so `∑ (m_v - 1) = 24 - 2 * #fibers` is **always even**,
   - if `n_II, n_IV, n_IV*, n_II*` denote their multiplicities, then
     `2*n_II + 4*n_IV + 8*n_IV* + 10*n_II* = 24`,
     `2 ≤ 2 + (2*n_IV + 6*n_IV* + 8*n_II*) ≤ 20`,
     and every **even** integer `2k` in `{2, 4, 6, 8, 10, 12, 14, 16, 18, 20}`
     is achieved by a valid fiber combination (in fact `6 * IV` gives `14`,
     `2 * II* + 2 * II` gives `18`, `3 * IV*` gives `20`, `12 * II` gives `2`, etc. —
     let's prove the exact achievable set for `2 + 2*n_IV + 6*n_IV* + 8*n_II*`!).
4. Exact lattice invariant relations for Artebani-Sarti Table 2:
   for an order-3 isometry of `L_{K3}` (rank 22) with fixed lattice rank `r`
   and coinvariant rank `22 - r = 2 m`: `1 ≤ m ≤ 10`, `r = 22 - 2 m`,
   and the Lefschetz trace is `tr = r - m = 22 - 3 m` (since `zeta_3 + zeta_3^2 = -1`).

What is not formalized: the full Nikulin lattice-gluing classification of
Artebani-Sarti Table 2 (including which `rho = 2k` occur with `MW` rank `> 0`,
and excluding `rho = 4` or `rho = 6` without extra sections if applicable).

Credit: @yhay81
-/

namespace OMA.S_mo_487681

/-- Sum of `m_v - 1` for `{II, IV, IV*, II*}` fiber multiplicities. -/
def shiodaContrib (nII nIV nIVs nIIs : ℕ) : ℕ :=
  0 * nII + 2 * nIV + 6 * nIVs + 8 * nIIs

/-- Topological Euler characteristic sum for `{II, IV, IV*, II*}` fibers. -/
def eulerSum (nII nIV nIVs nIIs : ℕ) : ℕ :=
  2 * nII + 4 * nIV + 8 * nIVs + 10 * nIIs

theorem main :
    (∀ (K : Type) [Field K] (ω b x y : K),
      ω ^ 2 + ω + 1 = 0 → ω ≠ 1 →
      (y ^ 2 = x ^ 3 + b ↔ y ^ 2 = (ω * x) ^ 3 + b) ∧
      ω ^ 3 = 1 ∧
      (∀ z : K, ω * z = z ↔ z = 0) ∧
      ω * (ω * (ω * x)) = x) ∧
    (∀ (t : ℕ) (M : Matrix (Fin t) (Fin t) ℝ),
      M ^ 2 + M + 1 = 0 → Even t) ∧
    (∀ (nII nIV nIVs nIIs : ℕ),
      eulerSum nII nIV nIVs nIIs = 24 →
      Even (2 + shiodaContrib nII nIV nIVs nIIs) ∧
      2 ≤ 2 + shiodaContrib nII nIV nIVs nIIs ∧
      2 + shiodaContrib nII nIV nIVs nIIs ≤ 20 ∧
      2 + shiodaContrib nII nIV nIVs nIIs = 26 - 2 * (nII + nIV + nIVs + nIIs)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 10 →
      ∃ nII nIV nIVs nIIs : ℕ,
        eulerSum nII nIV nIVs nIIs = 24 ∧
        2 + shiodaContrib nII nIV nIVs nIIs = 2 * k) ∧
    (∀ (m : ℕ), 1 ≤ m → m ≤ 10 →
      (2 * ((22 - 2 * m : ℤ) * 1) + (2 * m : ℤ) * (-1) = 2 * (22 - 3 * m)) ∧
      Even (22 - 2 * m)) := by
  sorry

end OMA.S_mo_487681
