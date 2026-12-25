import Mathlib

/-!
# Enriques surface, `E(1)` (`1/2 K3`), K3 invariants, and the `I_9` (`Ã_8`) fiber matrix

Source: https://mathoverflow.net/questions/455899
- Question body: Contrasts the Enriques surface `X` (`π_1(X) ≅ ℤ/2ℤ`, universal double cover
  is `K3`) with the rational elliptic surface `E(1) ≅ ℂℙ^2 # 9 ℂℙ^2̄` (`1/2 K3`), and
  describes an elliptic configuration with an `I_9` singular fiber (9 rational curves in a
  cycle) and a nodal fiber `F` (`I_1`).

Formalized as exact self-contained theorems:
1. Noether's formula `12 χ_h = c₁² + c₂` and Hirzebruch signature `3 σ = c₁² - 2 c₂`:
   - `E(1)` and the Enriques surface share `(c₁², c₂, σ, χ_h, b₂) = (0, 12, -8, 1, 10)`
     (with `b₂⁺ = 1, b₂⁻ = 9`), matching `ℂℙ^2 # 9 ℂℙ^2̄` (`c₁² = 9 - 9 = 0`, `c₂ = 3 + 9 = 12`,
     `σ = 1 - 9 = -8`).
   - Any unramified double cover doubles `(c₁², c₂, σ, χ_h)` (here sending `(0, 12, -8, 1)`
     to the K3 invariants `(0, 24, -16, 2)`, with `b₂ = 22, b₂⁺ = 3, b₂⁻ = 19`).
   - Euler characteristic of the `I_9 + 3 I_1` singular-fiber decomposition: `9 + 1 + 1 + 1 = 12`.
2. Intersection matrix `affineA8` of the `I_9` singular fiber (the negative affine `Ã_8` Cartan
   matrix, a `9×9` symmetric matrix with `-2` on the diagonal and `+1` on adjacent cyclic
   indices mod `9`):
   - symmetric;
   - quadratic form identity `x^T (affineA8) x = -∑_{i ∈ Fin 9} (x i - x (i + 1))^2`;
   - negative semidefinite, with kernel equal to the 1-dimensional span of `fun _ => 1`
     (the fiber class `F`, with `F · F = 0`);
   - deleting vertex `8` leaves the `8×8` matrix `negA8`, which is negative definite with
     `det (negA8) = 9` (the order of `ℤ/9ℤ`, matching the `I_9` discriminant group).

Not formalized: Kirby diagrams, handlebody decompositions, or Kondō's classification of
finite automorphism groups of Enriques surfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_455899

/-- Intersection matrix of the `I_9` elliptic fiber (negative affine `Ã_8` Cartan matrix). -/
def affineA8 : Matrix (Fin 9) (Fin 9) ℤ :=
  fun i j =>
    if i = j then -2
    else if (i.val + 1) % 9 = j.val ∨ (j.val + 1) % 9 = i.val then 1
    else 0

/-- The `8×8` minor obtained by deleting vertex `8` from `affineA8` (negative `A_8` Cartan matrix). -/
def negA8 : Matrix (Fin 8) (Fin 8) ℤ :=
  affineA8.submatrix Fin.castSucc Fin.castSucc

/-- Predicate encoding Noether's formula and Hirzebruch's signature formula for a complex surface. -/
def SurfaceInvariants (c1sq c2 sig chih : ℤ) : Prop :=
  12 * chih = c1sq + c2 ∧ 3 * sig = c1sq - 2 * c2

theorem main : (SurfaceInvariants 0 12 (-8) 1 ∧ SurfaceInvariants 0 24 (-16) 2) ∧ (∀ c1sq c2 sig chih : ℤ, SurfaceInvariants c1sq c2 sig chih → SurfaceInvariants (2 * c1sq) (2 * c2) (2 * sig) (2 * chih)) ∧ ((9 - 9 : ℤ) = 0 ∧ (3 + 9 : ℤ) = 12 ∧ (1 - 9 : ℤ) = -8 ∧ (12 - 2 : ℤ) = 10 ∧ (24 - 2 : ℤ) = 22 ∧ 1 + 9 = 10 ∧ 3 + 19 = 22 ∧ 9 + 1 + 1 + 1 = 12) ∧ affineA8.transpose = affineA8 ∧ (∀ x : Fin 9 → ℝ, ∑ i : Fin 9, ∑ j : Fin 9, x i * (affineA8 i j : ℝ) * x j = -∑ i : Fin 9, (x i - x (i + 1)) ^ 2) ∧ (∀ x : Fin 9 → ℝ, (∑ i : Fin 9, ∑ j : Fin 9, x i * (affineA8 i j : ℝ) * x j) ≤ 0 ∧ ((∑ i : Fin 9, ∑ j : Fin 9, x i * (affineA8 i j : ℝ) * x j) = 0 ↔ ∀ i : Fin 9, x i = x 0)) ∧ affineA8.mulVec (fun _ => 1) = 0 ∧ negA8.det = 9 ∧ (∀ y : Fin 8 → ℝ, (∑ i : Fin 8, ∑ j : Fin 8, y i * (negA8 i j : ℝ) * y j) ≤ 0 ∧ ((∑ i : Fin 8, ∑ j : Fin 8, y i * (negA8 i j : ℝ) * y j) = 0 → y = 0)) := by sorry

end OMA.S_mo_455899
