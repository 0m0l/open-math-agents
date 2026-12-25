import Mathlib

/-!
# Hyperbolic Euler characteristic and Schottky doubling for a disk with holes and boundary punctures

Source: https://mathoverflow.net/questions/264176 (question body and comments:
Teichmüller space `T_{h,n}(D)` of a disk `D` with `h` holes and `n` boundary
punctures, condition on `(h, n)` for hyperbolicity, attaching a surface of
genus `g` with `m` punctures to one hole, and the Schottky double).

Formalized results (exact orbifold/topological formulas for all `h, n, g, m : ℕ`):
1. Rational Euler characteristic `χ(D_{h,n}) = 1 - h - n / 2` and Schottky
   double `Σ_{h,n} = D_{h,n} ∪_∂ D̄_{h,n}` of genus `h` with `n` punctures:
   - `2 * χ(D_{h,n}) = χ(Σ_{h,n}) = 2 - 2h - n`.
2. Exact hyperbolicity classification:
   - `χ(D_{h,n}) < 0 ↔ 2 * h + n ≥ 3`,
   - exact enumeration of ALL non-hyperbolic pairs `(h, n) ∈ ℕ × ℕ`:
     `(0, 0)` (disk), `(0, 1)` (half-plane), `(0, 2)` (strip), `(1, 0)` (annulus)!
   - boundary hyperbolic base cases: `(0, 3)` (ideal triangle, `dim = 0`),
     `(0, 4)` (ideal quadrilateral, `dim = 1`), `(1, 1)` (punctured annulus,
     `dim = 1`), `(2, 0)` (pair of pants, `dim = 3`).
3. Real dimension of the involution-invariant Teichmüller space:
   - `dim T(Σ_{h,n}) = 6h - 6 + 2n` for `2h + n ≥ 3`,
   - `dim T(D_{h,n}) = (1/2) dim T(Σ_{h,n}) = 3h - 3 + n ≥ 0`,
   - `dim T(D_{h,n}) = 0 ↔ (h, n) = (0, 3)` (rigid ideal triangle!).
4. Exact gluing formula when attaching a compact surface `S_{g,m}` (with one
   hole removed, `χ = 1 - 2g - m`) along one hole of `D_{h,n}` (`h ≥ 1`):
   `χ_glued = χ(D_{h,n}) + (1 - 2g - m) = 1 - (h - 1) - 2g - n/2 - m`, whose
   doubled Euler characteristic equals `χ(Σ_{h - 1 + 2g, n + 2m})`.

Not formalized: uniformization theorem for open bordered Riemann surfaces,
explicit Fenchel–Nielsen equations on the doubled Teichmüller space, and
mapping class group presentations.

Credit: @yhay81
-/

namespace OMA.S_mo_264176

/-- Orbifold/doubled Euler characteristic `χ(D_{h,n}) = 1 - h - n/2` of a disk with `h` holes and `n` boundary punctures. -/
noncomputable def chiDisk (h n : ℕ) : ℝ := 1 - (h : ℝ) - (n : ℝ) / 2

/-- Euler characteristic `χ(Σ_{g,n}) = 2 - 2g - n` of an orientable surface of genus `g` with `n` punctures. -/
def chiSurf (g n : ℕ) : ℝ := 2 - 2 * (g : ℝ) - (n : ℝ)

/-- Real dimension `3h - 3 + n` of the Teichmüller space `T_{h,n}(D)`. -/
def dimTeichDisk (h n : ℕ) : ℤ := 3 * (h : ℤ) - 3 + (n : ℤ)

/-- Schottky doubling formula, exact hyperbolicity classification `2h + n ≥ 3` (excluding `(0,0),(0,1),(0,2),(1,0)`), Teichmüller dimension halving and rigidity `(0,3)`, and hole-gluing Euler characteristic additivity. -/
theorem main : (∀ (h n : ℕ), 2 * chiDisk h n = chiSurf h n ∧ (chiDisk h n < 0 ↔ 3 ≤ 2 * h + n) ∧ (¬ chiDisk h n < 0 ↔ (h = 0 ∧ n = 0) ∨ (h = 0 ∧ n = 1) ∨ (h = 0 ∧ n = 2) ∨ (h = 1 ∧ n = 0))) ∧ (∀ (h n : ℕ), 3 ≤ 2 * h + n → 2 * dimTeichDisk h n = 6 * (h : ℤ) - 6 + 2 * (n : ℤ) ∧ 0 ≤ dimTeichDisk h n ∧ (dimTeichDisk h n = 0 ↔ h = 0 ∧ n = 3)) ∧ (dimTeichDisk 0 3 = 0 ∧ dimTeichDisk 0 4 = 1 ∧ dimTeichDisk 1 1 = 1 ∧ dimTeichDisk 2 0 = 3) ∧ (∀ (h n g m : ℕ), 1 ≤ h → chiDisk h n + (1 - 2 * (g : ℝ) - (m : ℝ)) = 1 - ((h - 1 : ℕ) : ℝ) - 2 * (g : ℝ) - (n : ℝ) / 2 - (m : ℝ) ∧ 2 * (chiDisk h n + (1 - 2 * (g : ℝ) - (m : ℝ))) = chiSurf (h - 1 + 2 * g) (n + 2 * m)) := by sorry

end OMA.S_mo_264176
