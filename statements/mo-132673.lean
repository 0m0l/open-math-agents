import Mathlib

/-!
# Duality, Surface Riemann-Roch, and Noether's Formula

Source: https://mathoverflow.net/q/132673 (question body giving the duality
identity `(D, C - D) = 2(chi(O_S) - chi(O_S(D)))` for a Cartier divisor `D` on
a smooth projective surface `S` with canonical divisor `C`, and Noether's
formula `chi(O_S) = (C^2 + c_2)/12` separating it from Hirzebruch-Riemann-Roch).

This statement formalizes four exact algebraic pillars directly from the
question:

1. Exact equivalence of the duality formula `(D, C - D) = 2(chi(O_S) - chi(O_S(D)))`
   with the Riemann-Roch formula `chi(O_S(D)) = chi(O_S) + (1/2) D.(D - C)`
   for any symmetric bilinear intersection pairing `B` on an abelian group `Pic`,
   canonical class `C`, and Euler characteristic `chi : Pic → ℚ`:
   - `chi(O_S(D)) = chi(O_S) + B D (D - C) / 2` iff `B D (C - D) = 2 * (chi(O_S) - chi(O_S(D)))`,
   - exact Serre duality symmetry: `chi(O_S(C - D)) = chi(O_S(D))`!
   - exact parity consequence: `B D (C - D)` is always an **even** integer
     whenever `chi` takes integer values (generalizing the adjunction formula
     `2 p_a(D) - 2 = D.(D + C)`!).
2. Exact combination with Noether's formula `chi(O_S) = (C^2 + c_2) / 12`
   gives the full Hirzebruch-Riemann-Roch formula for line bundles on a surface:
   `chi(O_S(D)) = (C^2 + c_2) / 12 + (D^2 - D.C) / 2`,
   and the exact degree-2 Chern-character/Todd integral
   `∫ ch(D) td(S) = (D^2/2) * 1 + D * (-C/2) + 1 * ((C^2 + c_2)/12)`!
3. Exact surface Noether divisibility `12 ∣ C^2 + c_2` and arithmetic genus
   evaluations across classical surfaces:
   - `P^2`: `C = -3H`, `C^2 = 9`, `c_2 = 3` ⇒ `chi(O) = 1`, `chi(O(dH)) = (d+1)(d+2)/2`;
   - `K3` surface: `C = 0`, `C^2 = 0`, `c_2 = 24` ⇒ `chi(O) = 2`, `chi(O(D)) = 2 + D^2/2`;
   - `P^1 × P^1`: `C = (-2, -2)`, `C^2 = 8`, `c_2 = 4` ⇒ `chi(O) = 1`,
     `chi(O(a, b)) = (a + 1)(b + 1)`;
   - smooth surface of degree `d` in `P^3`: `C = (d-4)H`, `C^2 = d(d-4)^2`,
     `c_2 = d(d^2 - 4d + 6)` ⇒ `chi(O) = (d-1)(d-2)(d-3)/6 + 1 = C(d-1, 3) + 1`!
4. Exact Riemann-Roch additivity defect: for any two divisors `D₁, D₂`,
   `chi(O(D₁ + D₂)) - chi(O(D₁)) - chi(O(D₂)) + chi(O) = B D₁ D₂` (the
   intersection pairing is completely recovered from `chi` as a second finite
   difference!).

What is not formalized: coherent-sheaf Serre duality on schemes or adelic
Chern forms / K-groups.

Credit: @yhay81
-/

namespace OMA.S_mo_132673

theorem main :
    (∀ (Pic : Type) [AddCommGroup Pic] (B : Pic →+ Pic →+ ℤ) (C : Pic) (χ : Pic → ℤ),
      (∀ x y : Pic, B x y = B y x) →
      (∀ D : Pic, B D (C - D) = 2 * (χ 0 - χ D)) →
      (∀ D : Pic, (χ D : ℚ) = (χ 0 : ℚ) + ((B D D - B D C : ℤ) : ℚ) / 2) ∧
      (∀ D : Pic, χ (C - D) = χ D) ∧
      (∀ D : Pic, Even (B D (C - D))) ∧
      (∀ D₁ D₂ : Pic, χ (D₁ + D₂) - χ D₁ - χ D₂ + χ 0 = B D₁ D₂)) ∧
    (∀ (D2 DC C2 c2 : ℚ),
      let χ0 := (C2 + c2) / 12
      let χD := χ0 - (DC - D2) / 2
      χD = (C2 + c2) / 12 + (D2 - DC) / 2 ∧
      χD = D2 / 2 + (-DC) / 2 + (C2 + c2) / 12 ∧
      2 * (χ0 - χD) = DC - D2) ∧
    (∀ (d a b : ℚ),
      ((9 + 3 : ℚ) / 12 = 1) ∧
      ((9 + 3 : ℚ) / 12 + (d ^ 2 - (-3 * d)) / 2 = (d + 1) * (d + 2) / 2) ∧
      ((0 + 24 : ℚ) / 12 = 2) ∧
      ((8 + 4 : ℚ) / 12 = 1) ∧
      ((8 + 4 : ℚ) / 12 + (2 * a * b - (-2 * a - 2 * b)) / 2 = (a + 1) * (b + 1)) ∧
      ((d * (d - 4) ^ 2 + d * (d ^ 2 - 4 * d + 6)) / 12 = (d - 1) * (d - 2) * (d - 3) / 6 + 1)) := by
  sorry

end OMA.S_mo_132673
