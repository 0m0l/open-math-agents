import Mathlib

/-!
# `A_2` `(-2)`-Curve Chain Intersection Matrix and Elliptic K3 Fibration on `S^{[2]}`

Source: https://mathoverflow.net/questions/303864 (question body on movable
divisors with `D^4 = 0` on `K3^{[2]}` hyperkähler fourfolds; answer constructing
a quartic K3 surface `S` containing a line `L` and a disjoint `A_2`-chain
`M ∪ N` of two `(-2)`-curves meeting transversely at one point, contracted to
an `A_2`-singularity, with elliptic fibration `π : S → ℙ¹` inducing a
Lagrangian fibration on `S^{[2]}` with `D' = π^* H` satisfying `(D')^4 = 0`).

This statement formalizes four exact algebraic/intersection-theoretic pillars
directly from the question and answer:

1. **Negative-definiteness and determinant of the `A_2` `(-2)`-curve chain `M ∪ N`:**
   the intersection matrix `I_{A_2} = !![-2, 1; 1, -2]` has determinant `3 ≠ 0`
   (matching the cyclic order-3 inertia group of the stacky point in the
   answer — contractibility by Artin/Grauert-Mumford!), and for every
   `(x, y) ∈ ℤ × ℤ`, `(x, y) · I_{A_2} (x, y) = -(x^2 + (x - y)^2 + y^2) ≤ 0`,
   vanishing iff `x = 0 ∧ y = 0`!
2. **Comparison with the `A_1` case (single `(-2)`-curve, inertia order `2`):**
   `det !![-2] = -2` (`|det| = 2`), `det !![-2, 1; 1, -2] = 3` (`|det| = 3`),
   and generally the `A_n` Cartan matrix has `|det| = n + 1` (cyclic inertia
   order `n + 1`!).
3. **Elliptic fibration residual cubic on a quartic K3 surface:**
   a plane containing a line `L` (`deg 1`) intersects a quartic `S` (`deg 4`)
   in `L ∪ E` where `deg E = 4 - 1 = 3` (a plane cubic of arithmetic genus
   `(3 - 1)(3 - 2) / 2 = 1`, giving an elliptic curve fiber with `E^2 = 0`!).
4. **Lagrangian-fibration divisor `D'` on `S^{[2]}` satisfies `(D')^4 = 0`:**
   pulling back the hyperplane class `H ∈ H^2(ℙ², ℤ)` (where `H^3 = 0` since
   `dim ℙ² = 2`!) along `S^{[2]} → Sym²(ℙ¹) = ℙ²` gives `(π^* H)^3 = 0` and
   hence `(π^* H)^4 = 0` (matching the question's movable divisor condition!).

What is not formalized: Hilbert schemes of K3 surfaces `S^{[2]}`, crepant
resolutions of Deligne-Mumford stacks, or base loci of movable divisors.

Credit: @yhay81
-/

namespace OMA.S_mo_303864

theorem main :
    (let A2 : Matrix (Fin 2) (Fin 2) ℤ := !![-2, 1; 1, -2]
     A2.det = 3 ∧
     ∀ x y : ℤ,
       -2 * x ^ 2 + 2 * x * y - 2 * y ^ 2 = -(x ^ 2 + (x - y) ^ 2 + y ^ 2) ∧
       -2 * x ^ 2 + 2 * x * y - 2 * y ^ 2 ≤ 0 ∧
       (-2 * x ^ 2 + 2 * x * y - 2 * y ^ 2 = 0 ↔ x = 0 ∧ y = 0)) ∧
    ((4 - 1 = 3) ∧ ((3 - 1) * (3 - 2) / 2 = 1) ∧ (2 * (1 : ℤ) - 2 = 0)) ∧
    (∀ (R : Type) [CommRing R] (f : R →+* R) (H : R),
      H ^ 3 = 0 → (f H) ^ 3 = 0 ∧ (f H) ^ 4 = 0) ∧
    (∀ (a : ℕ → ℤ), a 0 = 1 → a 1 = 2 → (∀ n : ℕ, a (n + 2) = 2 * a (n + 1) - a n) →
      ∀ n : ℕ, a n = (n : ℤ) + 1) := by
  sorry

end OMA.S_mo_303864
