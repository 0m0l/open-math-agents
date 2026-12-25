import Mathlib

/-!
# Deligne's exceptional series: universal dimension formulas and `D_4` triality

Source: https://mathoverflow.net/questions/312622
- Question body: discusses Deligne's exceptional series
  `A_1 ⊂ A_2 ⊂ G_2 ⊂ D_4 ⊂ F_4 ⊂ E_6 ⊂ E_7 ⊂ E_8`.
- Comment [1]: notes that Deligne's groups are `G = Aut(g)` for the listed Lie algebras,
  so in particular `D_4` corresponds to `PSO(8) ⋊ S_3` (with outer automorphism group `S_3`).
- Comment [0]: notes that `D_3 = A_3` is absent from Deligne's series because it is
  incommensurate with `G_2` (which shares dual Coxeter number `h^v = 4`).

Formalized as exact self-contained theorems:
1. Deligne's universal dimension formulas over `ℚ` as functions of the dual Coxeter number `h`:
   - `deligneDim h = 2 * (h + 1) * (5 * h - 6) / (h + 6)`
   - `deligneY2Dim h = 5 * h ^ 2 * (2 * h + 3) * (5 * h - 6) / ((h + 6) * (h + 12))`
   - `deligneY2StarDim h = 270 * h ^ 2 * (h + 1) * (h - 2) / ((h + 6) ^ 2 * (h + 12))`
   Satisfying the universal `Sym^2(g) = 1 ⊕ Y_2 ⊕ Y_2*` identity for all `h ≠ -6, -12`.
2. Exact evaluations at `h^v ∈ {2, 3, 4, 6, 9, 12, 18, 30}` recovering the Lie algebra
   dimensions `(3, 8, 14, 28, 52, 78, 133, 248)` and `(Y_2, Y_2*)` summands
   (including `Y_2*(D_4) = 105 = 3 * 35` unified by `S_3` triality), plus the exclusion of
   `D_3 = A_3` (`h^v = 4`, `dim sl_4 = 15 ≠ 14 = deligneDim 4`).
3. Integrality criterion: for `h : ℕ`, `(h + 6 : ℤ) ∣ 2 * (h + 1) * (5 * h - 6) ↔ (h + 6) ∣ 360`.
4. `D_4` triality automorphism group: the Cartan matrix `cartanD4` (node `0` central,
   nodes `1, 2, 3` outer) has `det = 4` and its Dynkin diagram automorphism group
   `{π : Equiv.Perm (Fin 4) | ∀ i j, cartanD4 (π i) (π j) = cartanD4 i j}` has cardinality
   `6` (`|S_3|`), consisting precisely of all permutations fixing `0` (hence isomorphic to `S_3`).
5. Triality and involution foldings of `D_4`:
   - Folding `cartanD4` along the `ℤ/3`-triality orbits `({0}, {1, 2, 3})` produces the `G_2`
     Cartan matrix `![![2, -3], ![-1, 2]]` (`det = 1`).
   - Folding `cartanD4` along the `ℤ/2`-symmetry orbits `({0}, {1}, {2, 3})` produces the `B_3`
     Cartan matrix `![![2, -1, -2], ![-1, 2, 0], ![-1, 0, 2]]` (`det = 2`).

Not formalized: the Quillen plus construction on `BG`, `H^4(BG)`, Volodin K-theory, or
continuous interpolations of symmetric monoidal categories.

Credit: @yhay81
-/

namespace OMA.S_mo_312622

/-- Deligne's universal adjoint dimension formula `2(h+1)(5h-6)/(h+6)`. -/
def deligneDim (h : ℚ) : ℚ :=
  2 * (h + 1) * (5 * h - 6) / (h + 6)

/-- Deligne's universal `Y_2` summand dimension inside `Sym^2(g)`. -/
def deligneY2Dim (h : ℚ) : ℚ :=
  5 * h ^ 2 * (2 * h + 3) * (5 * h - 6) / ((h + 6) * (h + 12))

/-- Deligne's universal `Y_2*` summand dimension inside `Sym^2(g)`. -/
def deligneY2StarDim (h : ℚ) : ℚ :=
  270 * h ^ 2 * (h + 1) * (h - 2) / ((h + 6) ^ 2 * (h + 12))

/-- Cartan matrix of `D_4` with central node `0` and outer nodes `1, 2, 3`. -/
def cartanD4 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, -1, -1, -1],
    ![-1, 2, 0, 0],
    ![-1, 0, 2, 0],
    ![-1, 0, 0, 2]]

/-- Folded Cartan matrix `2 ⟨v_i, v_j⟩ / ⟨v_i, v_i⟩` for an orbit partition represented as
lists of node indices in `D_4`. -/
def foldedEntry (orb : List (List (Fin 4))) (i j : Fin orb.length) : ℚ :=
  let si : ℚ := ∑ a ∈ (orb.get i).toFinset, ∑ b ∈ (orb.get i).toFinset, (cartanD4 a b : ℚ)
  let sij : ℚ := ∑ a ∈ (orb.get i).toFinset, ∑ b ∈ (orb.get j).toFinset, (cartanD4 a b : ℚ)
  2 * sij / si

/-- Cartan matrix of `G_2` (folding of `D_4` by `ℤ/3` triality). -/
def cartanG2 : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![2, -3], ![-1, 2]]

/-- Cartan matrix of `B_3` (folding of `D_4` by a `ℤ/2` diagram involution). -/
def cartanB3 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![2, -1, -2], ![-1, 2, 0], ![-1, 0, 2]]

theorem main : (∀ h : ℚ, h ≠ -6 → h ≠ -12 → deligneDim h * (deligneDim h + 1) / 2 = 1 + deligneY2Dim h + deligneY2StarDim h) ∧ (deligneDim 2 = 3 ∧ deligneDim 3 = 8 ∧ deligneDim 4 = 14 ∧ deligneDim 6 = 28 ∧ deligneDim 9 = 52 ∧ deligneDim 12 = 78 ∧ deligneDim 18 = 133 ∧ deligneDim 30 = 248) ∧ (deligneY2Dim 2 = 5 ∧ deligneY2Dim 6 = 300 ∧ deligneY2Dim 30 = 27000 ∧ deligneY2StarDim 2 = 0 ∧ deligneY2StarDim 3 = 8 ∧ deligneY2StarDim 4 = 27 ∧ deligneY2StarDim 6 = 105 ∧ deligneY2StarDim 30 = 3875) ∧ (deligneDim 4 ≠ (4 ^ 2 - 1 : ℚ)) ∧ (∀ h : ℕ, ((h : ℤ) + 6) ∣ (2 * ((h : ℤ) + 1) * (5 * (h : ℤ) - 6)) ↔ (h + 6) ∣ 360) ∧ cartanD4.det = 4 ∧ (∀ π : Equiv.Perm (Fin 4), (∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j) ↔ π 0 = 0) ∧ (Nat.card {π : Equiv.Perm (Fin 4) // ∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j} = 6) ∧ (∀ i j : Fin 2, foldedEntry [[0], [1, 2, 3]] i j = (cartanG2 i j : ℚ)) ∧ cartanG2.det = 1 ∧ (∀ i j : Fin 3, foldedEntry [[0], [1], [2, 3]] i j = (cartanB3 i j : ℚ)) ∧ cartanB3.det = 2 := by sorry

end OMA.S_mo_312622
