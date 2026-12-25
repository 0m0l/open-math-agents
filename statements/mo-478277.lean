import Mathlib

/-!
# Contact surgery diagram for `(S^3, ξ_{-1})` and `(S^3, ξ_1)`: blowdown and Gompf's `d_3`

Source: https://mathoverflow.net/questions/478277
- Question body: Studies the Ozbagci-Stipsicz contact surgery diagrams for the overtwisted
  contact structures `(S^3, ξ_{-1})` (`d_3(ξ_{-1}) = -3/2`) and `(S^3, ξ_1)` (`d_3(ξ_1) = 1/2`),
  with smooth Seifert framings `-1` and `-5` on `L_+` and `L_-`.
- Answer [2]: Shows that after smoothly blowing down `L_+` (framing `-1`), `K` and `L_-`
  cobound an annulus whose capped-off disk yields an overtwisted disk after surgery on `L_-`.

Formalized as exact self-contained theorems:
1. Smooth Kirby blowdown of a `-1`-framed unknot in any `3×3` linking matrix
   `M = ![![a, b, ℓ_1], ![b, c, ℓ_2], ![ℓ_1, ℓ_2, -1]]`:
   blowing down transforms the remaining `2×2` linking matrix to
   `![![a + ℓ_1^2, b + ℓ_1 ℓ_2], ![b + ℓ_1 ℓ_2, c + ℓ_2^2]]` and satisfies
   `M.det = -(blowdownMatrix).det` (so `|M.det| = |det|` identically for all integers).
2. Explicit linking matrix `surgMat = ![![-1, 2], ![2, -5]]` for the `(-1, -5)` pair `(L_+, L_-)`:
   - unimodular (`surgMat.det = 1`, modeling `H_1(S^3) = 0`), negative definite
     (`x^T surgMat x = -(x_0 - 2 x_1)^2 - x_1^2`), hence `σ = -2` and `χ = 3`;
   - blowing down `L_+` (`-1`-framed, `lk = 2`) turns the framing of `L_-` from `-5` to
     `-5 + 2^2 = -1` (again a `-1`-framed unknot presenting `S^3`);
   - explicit inverse `surgMatInv = ![![-5, -2], ![-2, -1]]` with `surgMat * surgMatInv = 1`.
3. Ozbagci-Stipsicz / Gompf `d_3` invariant `contactD3 c1sq sig chi q = (c1sq - 3 sig - 2 chi) / 4 + q`:
   - For the standard tight `S^3` bounding `B^4` (`c1sq = 0, sig = 0, chi = 1, q = 0`): `d_3 = -1/2`.
   - For `M = surgMat` with `q = 1` (one `+1` contact surgery) and characteristic rotation vector
     `c = (1, 1)` (`c^T M^{-1} c = -10`): `d_3(ξ_{-1}) = -3/2`!
   - For `M = surgMat` with `q = 1` and characteristic rotation vector
     `c = (1, -1)` (`c^T M^{-1} c = -2`): `d_3(ξ_1) = 1/2`!
   - Also for the single `+1`-contact surgery on a `tb = -2, rot = 1` unknot (`M = [[-1]]`,
     `sig = -1, chi = 2, c1sq = -1, q = 1`): `d_3(ξ_1) = 1/2`.
   - Characteristic parity check: both `c = (1, 1)` and `c = (1, -1)` satisfy
     `∀ x, x^T M x ≡ c · x (mod 2)`.

Not formalized: smooth 3-manifold diffeomorphisms, embedded overtwisted disks, or Legendrian
front projections / Thurston-Bennequin computations.

Credit: @yhay81
-/

namespace OMA.S_mo_478277

/-- `3×3` linking matrix containing a `-1`-framed unknot in the last row/column. -/
def preBlowdown (a b c l1 l2 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![a, b, l1], ![b, c, l2], ![l1, l2, -1]]

/-- `2×2` linking matrix after smoothly blowing down the `-1`-framed unknot. -/
def postBlowdown (a b c l1 l2 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![a + l1 ^ 2, b + l1 * l2], ![b + l1 * l2, c + l2 ^ 2]]

/-- Smooth `(-1, -5)` linking matrix with linking number `2`. -/
def surgMat : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![-1, 2], ![2, -5]]

/-- Inverse of `surgMat` over `ℤ`. -/
def surgMatInv : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![-5, -2], ![-2, -1]]

/-- Gompf-Ozbagci-Stipsicz `d_3` invariant for a contact surgery diagram with `q` `(+1)`-surgeries. -/
def contactD3 (c1sq sig chi q : ℤ) : ℚ :=
  ((c1sq - 3 * sig - 2 * chi : ℤ) : ℚ) / 4 + (q : ℚ)

theorem main : (∀ a b c l1 l2 : ℤ, (preBlowdown a b c l1 l2).det = -(postBlowdown a b c l1 l2).det) ∧ (surgMat.det = 1 ∧ surgMat * surgMatInv = 1 ∧ surgMatInv * surgMat = 1) ∧ (∀ x : Fin 2 → ℝ, ∑ i : Fin 2, ∑ j : Fin 2, x i * (surgMat i j : ℝ) * x j = -(x 0 - 2 * x 1) ^ 2 - x 1 ^ 2) ∧ (∀ x : Fin 2 → ℝ, (∑ i : Fin 2, ∑ j : Fin 2, x i * (surgMat i j : ℝ) * x j) = 0 → x = 0) ∧ ((-5 : ℤ) + 2 ^ 2 = -1) ∧ (contactD3 0 0 1 0 = -1 / 2 ∧ contactD3 (-10) (-2) 3 1 = -3 / 2 ∧ contactD3 (-2) (-2) 3 1 = 1 / 2 ∧ contactD3 (-1) (-1) 2 1 = 1 / 2) ∧ ((dotProduct ![1, 1] (surgMatInv.mulVec ![1, 1]) = -10) ∧ (dotProduct ![1, -1] (surgMatInv.mulVec ![1, -1]) = -2)) ∧ (∀ x : Fin 2 → ℤ, dotProduct x (surgMat.mulVec x) ≡ dotProduct ![1, 1] x [ZMOD 2] ∧ dotProduct x (surgMat.mulVec x) ≡ dotProduct ![1, -1] x [ZMOD 2]) := by sorry

end OMA.S_mo_478277
