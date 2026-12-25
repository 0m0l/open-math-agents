/-
Intersection homology h- and g-polynomials of toric varieties of 2- and 3-polytopes (Stanley's formula)

Source: https://mathoverflow.net/questions/372997
Let P be a rational convex polytope with proper faces F, and X_P the toric
variety associated to the fan of cones over faces of P. The dimensions of the
intersection homology groups IH_{2k}(X_P) are encoded by Stanley's toric
h-polynomial h(t, P), defined recursively via the primitive g-polynomials
g(t, F) of the proper faces F of P.

We formalize the exact Stanley h- and g-polynomial identities for polygons and
ALL 3-polytopes (both simplicial and non-simplicial!), proving palindromicity
(Poincare duality for intersection homology!):
1. Polygons (2-polytopes, m >= 3 vertices and m edges):
   - h(t, m) = (t - 1)^2 + m * (t - 1) + m = t^2 + (m - 2) * t + 1;
   - Palindromic: coeff 0 = coeff 2 = 1;
   - Total IH dimension: h(1, m) = m;
   - Primitive g-polynomial: g(t, m) = 1 + (m - 3) * t
     (equals 1 for a triangle m = 3, and 1 + t for a square m = 4!).
2. Stanley's universal 3-polytope h-polynomial (simplicial OR non-simplicial!):
   For ANY 3-polytope with f-vector (1, V, E, F) satisfying Euler's formula
   V - E + F = 2 and face sizes m : Fin F -> N satisfying the handshaking
   identity sum_{i=1}^F m_i = 2 * E (with m_i >= 3):
     h_3(t) = (t - 1)^3 + V * (t - 1)^2 + E * (t - 1) + sum_{i=1}^F g(t, m_i)
            = 1 + (V - 3) * t + (V - 3) * t^2 + t^3!
   - Palindromic (IH_0 = IH_6 = 1, IH_2 = IH_4 = V - 3, Poincare duality!);
   - Total IH dimension: h_3(1) = 2 * V - 4;
   - Primitive g-polynomial: g_3(t) = 1 + (V - 4) * t!
   - Note that replacing every non-triangular face by its triangulation
     keeps V fixed while increasing E and F, explaining why h_3(t) for a
     non-simplicial polytope uses g(t, F) rather than plain face counts!
3. Canonical 3-polytope evaluations:
   - Tetrahedron (V=4, E=6, F=4, triangles): h = (1+t)(1+t^2) = 1 + t + t^2 + t^3, g = 1;
   - Octahedron  (V=6, E=12, F=8, triangles): h = (1+t)^3 = 1 + 3t + 3t^2 + t^3, g = 1 + 2t;
   - Square pyramid (V=5, E=8, F=5, one square + four triangles):
     h = 1 + 2t + 2t^2 + t^3, g = 1 + t;
   - Cube (V=8, E=12, F=6, six squares):
     h = 1 + 5t + 5t^2 + t^3, g = 1 + 4t!
4. Sharpness of omitting g(t, F) on non-simplicial polytopes:
   The naive simplicial formula (t - 1)^3 + 8 (t - 1)^2 + 12 (t - 1) + 6 for the
   cube evaluates to 1 - t + 5 t^2 + t^3, which is NOT palindromic (coeff 1 = -1 != 5 = coeff 2!),
   proving why the g(t, F) correction is strictly necessary!

Not formalized: general d-dimensional proof of non-negativity of g(t, P)
(Karu's Hard Lefschetz theorem for non-rational polytopes / BBDG decomposition).

Conventions: polynomials live in Polynomial Z; face sizes live in N.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_372997

open Polynomial

/-- Toric h-polynomial of an m-gon: (X - 1)^2 + m (X - 1) + m. -/
noncomputable def hPoly2 (m : ℕ) : Polynomial ℤ :=
  (X - 1) ^ 2 + C (m : ℤ) * (X - 1) + C (m : ℤ)

/-- Primitive g-polynomial of an m-gon: 1 + (m - 3) X. -/
noncomputable def gPoly2 (m : ℕ) : Polynomial ℤ :=
  1 + C ((m : ℤ) - 3) * X

/-- Stanley's toric h-polynomial of a 3-polytope with f-vector (1, V, E, F) and face sizes m. -/
noncomputable def hPoly3 (V E : ℕ) {F : ℕ} (m : Fin F → ℕ) : Polynomial ℤ :=
  (X - 1) ^ 3 + C (V : ℤ) * (X - 1) ^ 2 + C (E : ℤ) * (X - 1) + ∑ i : Fin F, gPoly2 (m i)

/-- Naive simplicial h-polynomial (without g(t, F) correction). -/
noncomputable def naiveH3 (V E F : ℕ) : Polynomial ℤ :=
  (X - 1) ^ 3 + C (V : ℤ) * (X - 1) ^ 2 + C (E : ℤ) * (X - 1) + C (F : ℤ)

theorem main : (∀ m : ℕ, hPoly2 m = 1 + C ((m : ℤ) - 2) * X + X ^ 2 ∧ (hPoly2 m).eval 1 = (m : ℤ) ∧ (hPoly2 m).coeff 0 = (hPoly2 m).coeff 2) ∧ (gPoly2 3 = 1 ∧ gPoly2 4 = 1 + X) ∧ (∀ (V E F : ℕ) (m : Fin F → ℕ), (V : ℤ) - (E : ℤ) + (F : ℤ) = 2 → (∑ i : Fin F, (m i : ℤ)) = 2 * (E : ℤ) → hPoly3 V E m = 1 + C ((V : ℤ) - 3) * X + C ((V : ℤ) - 3) * X ^ 2 + X ^ 3 ∧ (hPoly3 V E m).coeff 0 = (hPoly3 V E m).coeff 3 ∧ (hPoly3 V E m).coeff 1 = (hPoly3 V E m).coeff 2 ∧ (hPoly3 V E m).eval 1 = 2 * (V : ℤ) - 4) ∧ (hPoly3 4 6 (fun _ : Fin 4 => 3) = 1 + X + X ^ 2 + X ^ 3 ∧ hPoly3 6 12 (fun _ : Fin 8 => 3) = (1 + X) ^ 3 ∧ hPoly3 5 8 ![4, 3, 3, 3, 3] = 1 + 2 * X + 2 * X ^ 2 + X ^ 3 ∧ hPoly3 8 12 (fun _ : Fin 6 => 4) = 1 + 5 * X + 5 * X ^ 2 + X ^ 3) ∧ (naiveH3 8 12 6 = 1 - X + 5 * X ^ 2 + X ^ 3 ∧ (naiveH3 8 12 6).coeff 1 ≠ (naiveH3 8 12 6).coeff 2) := by sorry

end OMA.S_mo_372997
