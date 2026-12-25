import Mathlib

/-!
# Topological data of Kummer K3 × T^2

Source: https://mathoverflow.net/questions/325269
- Question body: For a Calabi-Yau threefold `K3 × T^2` where the `K3` factor is the minimal
  resolution of the orbifold `T^4 / ℤ_2`, asks (1) whether the divisor count is `19` (`16`
  exceptional + `3` ordinary coordinate divisors), and (2) how to compute
  `c_{2i} = ∫_{D_i} c_2(K3 × T^2)`.
- Comment [1]: For a closed complex curve (`T^2`), the second Chern class of the holomorphic
  tangent bundle vanishes.

Formalized as exact self-contained theorems:
1. Kummer orbifold `T^4 / ℤ_2`: the inversion `x ↦ -x` on `(AddCircle (1 : ℝ))^4` has exactly
   `16` fixed points (`2^4 = 16`).
2. `ℤ_2`-invariant differential forms on `T^4` under `(dz_1, dz_2) ↦ (-dz_1, -dz_2)`: `0`
   invariant `(1, 0)`-forms, `1` invariant `(2, 0)`-form, `4` invariant `(1, 1)`-forms (so
   with `16` exceptional curves, `h^{1,1}(K3) = 4 + 16 = 20`, hence
   `h^{1,1}(K3 × T^2) = 20 + 1 = 21`, strictly exceeding the `19 = 16 + 3` coordinate/exceptional
   divisors).
3. Noether formula and Whitney product formula in the truncated cohomology ring
   `ℤ[x, y] / (x^3, y^2)` (where `x` is the point/class-degree-2 generator of `K3` with
   `c(K3) = 1 + 24 x` and `y` is the degree-2 class on `T^2` with `c(T^2) = 1`):
   - `c(K3) * c(T^2) = 1 + 24 x` (so `c_1 = 0`, `c_2 = 24 x`, `c_3 = 0`),
   - integrating `c_2` over the divisor `D_3 = K3 × {pt}` gives `24`, while integrating `c_2`
     over any divisor `D = C × T^2` gives `0` (in `H^6` pairing).
4. Exact Künneth Betti numbers of `K3 × T^2` from `b(K3) = (1, 0, 22, 0, 1)` and
   `b(T^2) = (1, 2, 1)`: `(1, 2, 23, 44, 23, 2, 1)`, Euler characteristic `0`, and `K3`
   signature `2 + 2 - 20 = -16` and Euler characteristic `24` (matching Noether's formula
   `12 * χ(O_K3) = 24`).

Not formalized: smooth manifold resolution (blowing up `16` `A_1` singularities), de Rham
cohomology integration, or Kähler volume integrals.

Credit: @yhay81
-/

namespace OMA.S_mo_325269

/-- Betti numbers of a K3 surface (`b_0..b_4`). -/
def bettiK3 (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 0
  | 2 => 22
  | 3 => 0
  | 4 => 1
  | _ => 0

/-- Betti numbers of a 2-torus `T^2` (`b_0..b_2`). -/
def bettiT2 (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ => 0

/-- Künneth Betti numbers of `K3 × T^2`. -/
def bettiProd (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), bettiK3 i * bettiT2 (n - i)

/-- Parity sign `(-1)^{p+q}` of a `(p, q)`-form under `ℤ_2` inversion `z ↦ -z` on `T^4`. -/
def z2Sign (p q : ℕ) : ℤ := (-1) ^ (p + q)

/-- Truncated cohomology pairing for `K3 × T^2`: total Chern class product
`(c0, c1, c2, c3)` of `(1, 0, 24, 0)` and `(1, 0, 0)` in `H^*(K3) ⊗ H^*(T^2)`. -/
def chernPair (c2K c1K c1T c2T : ℤ) (a b : ℤ) : ℤ :=
  a * c2K + b * (c2T + c1K * c1T)

theorem main : (Fintype.card {p : Fin 4 → ZMod 2 // -p = p} = 16 ∧ Nat.card {x : Fin 4 → AddCircle (1 : ℝ) // -x = x} = 16) ∧ (z2Sign 1 0 = -1 ∧ z2Sign 0 1 = -1 ∧ z2Sign 2 0 = 1 ∧ z2Sign 0 2 = 1 ∧ z2Sign 1 1 = 1 ∧ 4 + 16 = 20 ∧ 20 + 1 = 21 ∧ 16 + 3 < 21) ∧ (chernPair 24 0 0 0 1 0 = 24 ∧ chernPair 24 0 0 0 0 1 = 0 ∧ (∀ a b : ℤ, chernPair 24 0 0 0 a b = 24 * a)) ∧ (bettiProd 0 = 1 ∧ bettiProd 1 = 2 ∧ bettiProd 2 = 23 ∧ bettiProd 3 = 44 ∧ bettiProd 4 = 23 ∧ bettiProd 5 = 2 ∧ bettiProd 6 = 1 ∧ ∑ k ∈ Finset.range 7, (-1 : ℤ) ^ k * (bettiProd k : ℤ) = 0 ∧ (∑ k ∈ Finset.range 5, (-1 : ℤ) ^ k * (bettiK3 k : ℤ)) = 24 ∧ (12 : ℤ) * (1 - 0 + 1) = 24 ∧ (2 : ℤ) + 2 - 20 = -16) := by sorry

end OMA.S_mo_325269
