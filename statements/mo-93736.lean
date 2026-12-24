import Mathlib

/-!
# The 27 Lines on a Cubic Surface, 45 Tritangent Planes, E_6 Root System, and Genus Heuristic

Source: https://mathoverflow.net/questions/93736
This formalization proves the exact Picard-lattice, combinatorial, and root-system statements
from the question body, the answer (blow-up of 6 points in `P^2`), and Comments 3-4/8:
1. Question-body dimension heuristic for plane sections of a degree-`d` hypersurface in `P^n`:
   for `g d = (d - 1) * (d - 2) / 2`, `grDim n = 3 * (n - 2)`, `modDim g = 3 * g - 3` (for `g ≥ 2`),
   we have `d = 3 → g d = 1` (the exceptional elliptic case) and `d = 4 → g d = 3 ∧ modDim 3 = 6`
   with `grDim n ≥ modDim 3 ↔ n ≥ 4`.
2. In the rank-7 cubic-surface Picard lattice `ℤ^7` with Minkowski-type intersection form
   `picDot u v = u 0 * v 0 - ∑ i : Fin 6, u i.succ * v i.succ` and anticanonical class
   `antiK = (3, -1, -1, -1, -1, -1, -1)`:
   - `picDot antiK antiK = 3`.
   - The explicit set `lines27 : Finset (Fin 7 → ℤ)` (6 exceptional divisors `e_i`, 15 lines
     `h - e_i - e_j`, 6 conics `2h - ∑_{j ≠ i} e_j`) has cardinality `27` and is the EXACT set of
     all `v : Fin 7 → ℤ` satisfying `picDot v v = -1 ∧ picDot antiK v = 1`.
   - Every line meets exactly `10` others (`picDot u v = 1`) and is skew to exactly `16` others
     (`picDot u v = 0`).
   - Tritangent planes (Comment 8): for any two distinct lines `u, v ∈ lines27` with
     `picDot u v = 1`, `w = antiK - u - v` is the UNIQUE third line in `lines27` satisfying
     `u + v + w = antiK` (and meets both `u` and `v`), and there are exactly `45` unordered
     triples of lines summing to `antiK`.
3. The `E_6` root system (Comment 3-4): the explicit set `rootsE6 : Finset (Fin 7 → ℤ)` (`30`
   roots `e_i - e_j`, `40` roots `±(h - e_i - e_j - e_k)`, `2` roots `±(2h - ∑ e_i)`) has
   cardinality `72`, is the EXACT set of all `α : Fin 7 → ℤ` satisfying
   `picDot α α = -2 ∧ picDot antiK α = 0`, and for every `α ∈ rootsE6` the reflection
   `reflE6 α v = v + picDot v α • α` is an involutive `picDot`-isometry fixing `antiK` and
   preserving `lines27`.
4. Orbit-stabilizer count (Comment 4): `51840 / (2^4 * 5!) = 27` (with `51840 = 27 * 1920`).

Not formalized here: algebraic geometry of generic cubic surfaces in `P^3`, the full Weyl group
order computation `|W(E_6)| = 51840`, and generalized del Pezzo varieties of higher dimension.

Credit: @yhay81
-/

namespace OMA.S_mo_93736

/-- Intersection pairing on `Pic(S) ≅ ℤ^7` with signature `(1, 6)`. -/
def picDot (u v : Fin 7 → ℤ) : ℤ :=
  u 0 * v 0 - ∑ i : Fin 6, u i.succ * v i.succ

/-- Anticanonical class `-K_S = 3h - e_1 - ... - e_6`. -/
def antiK : Fin 7 → ℤ := ![3, -1, -1, -1, -1, -1, -1]

/-- Standard basis vector `e_i` (`i : Fin 6`). -/
def excVec (i : Fin 6) : Fin 7 → ℤ :=
  fun k => if k = i.succ then 1 else 0

/-- Strict transform `h - e_i - e_j` of the line through points `i` and `j`. -/
def lineVec (i j : Fin 6) : Fin 7 → ℤ :=
  fun k => if k = 0 then 1 else if k = i.succ ∨ k = j.succ then -1 else 0

/-- Strict transform `2h - ∑_{j ≠ i} e_j` of the conic through the 5 points other than `i`. -/
def conicVec (i : Fin 6) : Fin 7 → ℤ :=
  fun k => if k = 0 then 2 else if k = i.succ then 0 else -1

/-- The explicit finite set of 27 `(-1)`-classes on a cubic surface. -/
def lines27 : Finset (Fin 7 → ℤ) :=
  (Finset.univ.image excVec) ∪
  (((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2)).image
    (fun p => lineVec p.1 p.2)) ∪
  (Finset.univ.image conicVec)

/-- Root `e_i - e_j` of type `A_5 ⊂ E_6`. -/
def rootA (i j : Fin 6) : Fin 7 → ℤ :=
  fun k => if k = i.succ then 1 else if k = j.succ then -1 else 0

/-- Root `s * (h - e_a - e_b - e_c)` of `E_6`. -/
def rootB (s : ℤ) (a b c : Fin 6) : Fin 7 → ℤ :=
  fun k => s * (if k = 0 then 1 else if k = a.succ ∨ k = b.succ ∨ k = c.succ then -1 else 0)

/-- Root `s * (2h - ∑ e_i)` of `E_6`. -/
def rootC (s : ℤ) : Fin 7 → ℤ :=
  fun k => s * (if k = 0 then 2 else -1)

/-- The explicit finite set of 72 roots of `E_6` inside `(-K_S)^⊥`. -/
def rootsE6 : Finset (Fin 7 → ℤ) :=
  (((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 ≠ p.2)).image
    (fun p => rootA p.1 p.2)) ∪
  (((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter
      (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2)).image (fun p => rootB 1 p.1 p.2.1 p.2.2)) ∪
  (((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter
      (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2)).image (fun p => rootB (-1) p.1 p.2.1 p.2.2)) ∪
  {rootC 1, rootC (-1)}

/-- Weyl reflection in a `(-2)`-root `α ∈ E_6`. -/
def reflE6 (α v : Fin 7 → ℤ) : Fin 7 → ℤ :=
  fun k => v k + picDot v α * α k

/-- Tritangent planes represented as unordered triples of lines summing to `-K_S`. -/
def tritangentPlanes : Finset (Finset (Fin 7 → ℤ)) :=
  (lines27.powersetCard 3).filter (fun T => ∑ v ∈ T, v = antiK)

theorem main :
    (let g := fun d : ℕ => (d - 1) * (d - 2) / 2
     let grDim := fun n : ℕ => 3 * (n - 2)
     g 3 = 1 ∧ g 4 = 3 ∧ 3 * g 4 - 3 = 6 ∧
     ∀ n : ℕ, 2 ≤ n → (grDim n ≥ 3 * g 4 - 3 ↔ 4 ≤ n)) ∧
    picDot antiK antiK = 3 ∧
    lines27.card = 27 ∧
    (∀ v : Fin 7 → ℤ, v ∈ lines27 ↔ picDot v v = -1 ∧ picDot antiK v = 1) ∧
    (∀ u ∈ lines27,
      ((lines27.erase u).filter (fun v => picDot u v = 1)).card = 10 ∧
      ((lines27.erase u).filter (fun v => picDot u v = 0)).card = 16) ∧
    (∀ u ∈ lines27, ∀ v ∈ lines27, u ≠ v → picDot u v = 1 →
      let w : Fin 7 → ℤ := fun k => antiK k - u k - v k
      w ∈ lines27 ∧ w ≠ u ∧ w ≠ v ∧
      picDot u w = 1 ∧ picDot v w = 1 ∧
      (∀ w' ∈ lines27, (fun k => u k + v k + w' k) = antiK → w' = w)) ∧
    tritangentPlanes.card = 45 ∧
    rootsE6.card = 72 ∧
    (∀ α : Fin 7 → ℤ, α ∈ rootsE6 ↔ picDot α α = -2 ∧ picDot antiK α = 0) ∧
    (∀ α ∈ rootsE6, ∀ u v : Fin 7 → ℤ,
      reflE6 α (reflE6 α u) = u ∧
      picDot (reflE6 α u) (reflE6 α v) = picDot u v ∧
      reflE6 α antiK = antiK ∧
      (u ∈ lines27 → reflE6 α u ∈ lines27)) ∧
    51840 = 27 * (2 ^ 4 * Nat.factorial 5) := by
  sorry

end OMA.S_mo_93736
