import Mathlib

/-!
# Hodge decomposition and intersection lattice of the Kummer K3 surface `Km(E_1 × E_2)`

Source: https://mathoverflow.net/questions/115634
- Question body: Asks for an explicit basis of the Hodge decomposition `H^{p,q}` of a smooth
  elliptic K3 surface over `ℂ`.
- Comments [1], [0], [0], [0]: Give the Kummer surface `X = Bl_{16}((E_1 × E_2) / (-1))`
  associated to a product of elliptic curves `A = E_1 × E_2`, whose `H^{1,1}(X)` is spanned
  by the `4` `(-1)`-invariant `(1, 1)`-forms `dz_1 ∧ dz̄_1, dz_1 ∧ dz̄_2, dz_2 ∧ dz̄_1,
  dz_2 ∧ dz̄_2` pulled back from `A` together with the `16` exceptional rational curve classes,
  and `H^{2,0}(X)` by `dz_1 ∧ dz_2`.

Formalized as exact self-contained theorems:
1. Exterior-algebra involution action on `⋀^{p,q}(ℂ^2)`: indexing basis wedges of
   `{dz_1, dz_2, dz̄_1, dz̄_2}` by subsets `S ⊆ Fin 4` (with `p = |S ∩ {0, 1}|`,
   `q = |S ∩ {2, 3}|`), the involution `ι(z_1, z_2) = (-z_1, -z_2)` acts by `(-1)^{|S|}`,
   so the `ι`-invariant Hodge numbers `hInv p q` are exactly `(1, 0, 0, 1, 4, 1, 0, 0, 1)`.
2. Exact count of fixed points of `x ↦ -x` on `(ℝ/ℤ)^4`: `Nat.card = 16`.
3. Adding the `16` exceptional classes yields the K3 Hodge diamond
   `h^{1,1} = 4 + 16 = 20`, `b_2 = 1 + 20 + 1 = 22`, `χ = 24`.
4. Exact real intersection pairing on the `4`-dimensional invariant `H^{1,1}(A)` basis
   `(e_0 = i dz_1 ∧ dz̄_1, e_1 = i dz_2 ∧ dz̄_2, e_2 = i(dz_1 ∧ dz̄_2 + dz_2 ∧ dz̄_1),
   e_3 = dz_1 ∧ dz̄_2 - dz_2 ∧ dz̄_1)` with respect to the Kähler volume `dvol = -dz_1∧dz̄_1∧dz_2∧dz̄_2`:
   Gram matrix `h11Gram = ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -2, 0], ![0, 0, 0, -2]]`
   is symmetric, nondegenerate (`det = -4`), and has exact signature `(1, 3)`
   (`x^T h11Gram x = (1/2)(x_0 + x_1)^2 - (1/2)(x_0 - x_1)^2 - 2 x_2^2 - 2 x_3^2`).
   Together with `H^{2,0} ⊕ H^{0,2}` (`b^+ = 2`) and the `16` exceptional `(-2)`-curves (`b^- = 16`),
   this gives the K3 signature `(b_2^+, b_2^-, σ) = (3, 19, -16)`.

Not formalized: elliptic fibrations on `Km(E_1 × E_2)`, blowup resolutions of `A_1`
singularities, or the Torelli theorem for K3 surfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_115634

/-- Count of `(-1)`-invariant basis forms of bidegree `(p, q)` on `A = E_1 × E_2`. -/
def hInv (p q : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin 4))).filter fun S =>
    (S.filter (fun i => i.1 < 2)).card = p ∧
    (S.filter (fun i => 2 ≤ i.1)).card = q ∧
    Even S.card).card

/-- Intersection matrix of the `4` real `(-1)`-invariant `(1, 1)`-classes on `E_1 × E_2`. -/
def h11Gram : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, -2, 0],
    ![0, 0, 0, -2]]

theorem main : (hInv 0 0 = 1 ∧ hInv 1 0 = 0 ∧ hInv 0 1 = 0 ∧ hInv 2 0 = 1 ∧ hInv 1 1 = 4 ∧ hInv 0 2 = 1 ∧ hInv 2 1 = 0 ∧ hInv 1 2 = 0 ∧ hInv 2 2 = 1) ∧ (∀ (S : Finset (Fin 4)), ((-1 : ℤ) ^ S.card = 1 ↔ Even S.card)) ∧ Nat.card {x : Fin 4 → AddCircle (1 : ℝ) // -x = x} = 16 ∧ (hInv 1 1 + 16 = 20 ∧ hInv 2 0 + (hInv 1 1 + 16) + hInv 0 2 = 22 ∧ hInv 0 0 + (hInv 2 0 + (hInv 1 1 + 16) + hInv 0 2) + hInv 2 2 = 24) ∧ (h11Gram.transpose = h11Gram ∧ h11Gram.det = -4) ∧ (∀ x : Fin 4 → ℝ, ∑ i : Fin 4, ∑ j : Fin 4, x i * (h11Gram i j : ℝ) * x j = (1 / 2 : ℝ) * (x 0 + x 1) ^ 2 - (1 / 2 : ℝ) * (x 0 - x 1) ^ 2 - 2 * x 2 ^ 2 - 2 * x 3 ^ 2) ∧ (1 + 2 = 3 ∧ 3 + 16 = 19 ∧ (3 - 19 : ℤ) = -16) := by sorry

end OMA.S_mo_115634
