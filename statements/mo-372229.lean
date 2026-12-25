import Mathlib

/-!
# Cubic fourfolds containing a plane and their two associated K3 surfaces

Source: https://mathoverflow.net/questions/372229
- Question body: A cubic fourfold `X ⊂ P^5` containing a plane `P = {L_1 = L_2 = L_3 = 0}` has
  equation `F = L_1 Q_1 + L_2 Q_2 + L_3 Q_3 = 0` (`deg L_i = 1, deg Q_i = 2`), so `X` contains
  `S = {Q_1 = Q_2 = Q_3 = 0}` (an octic K3 complete intersection `V(2, 2, 2) ⊂ P^5`). Projecting
  off `P` yields a quadric fibration `Bl_P(X) → P^2` whose discriminant curve is a plane sextic,
  giving a degree-2 K3 double cover.
- Comments [2] and [1]: The octic `S` is not uniquely determined by `(X, P)` because choosing
  different `Q_i` representing the same cubic `F` changes `S`.
- Comments [0] and [0]: For a polarized K3 surface of even degree `d`, the sectional genus is
  `(d + 2) / 2` (so `d = 8 ⇒ g = 5`), correcting the typo `2d - 2` (which equals `14` at `d = 8`).

Formalized as exact algebraic theorems over any commutative ring `R` (and `ℚ`/`ℤ`):
1. Any cubic `F = L_1 Q_1 + L_2 Q_2 + L_3 Q_3` vanishes on both `P = {L_1 = L_2 = L_3 = 0}` and
   `S = {Q_1 = Q_2 = Q_3 = 0}`, is invariant under Koszul skew-syzygy shifts
   `Q_i ↦ Q_i + ∑_{j,k} ε_{ijk} M_j L_k`, and is invariant under `GL(3, R)` changes of `(L, Q)`.
2. Explicit non-uniqueness witness over `ℚ`: for `X : x_0 y_0^2 + x_1 y_1^2 + x_2 y_2^2 = 0`
   containing `P : x_0 = x_1 = x_2 = 0`, shifting `Q` by a Koszul syzygy `(M_1, M_2, M_3) = (y_0, 0, 0)`
   gives a different triple `(Q_1', Q_2', Q_3')` defining the exact same cubic `F` yet a strictly
   different zero locus (the point `(x, y) = (0, 0, 1, 0, 0, 0)` lies on `S` but not on `S'`).
3. Quadric-fibration discriminant degree 6: for any symmetric `4×4` matrix `M(t_0, t_1, t_2)`
   whose entries are homogeneous in `t` of degrees `1` on the `3×3` block, `2` on the border
   row/column, and `3` at `(3, 3)`, `det(M(t))` is homogeneous of degree `6` in `t`.
4. Degree-8 K3 complete intersection `V(2, 2, 2) ⊂ P^5` invariants (`deg = 8, K = 0`) and the
   exact sectional-genus formula `g = (d + 2) / 2` versus the typo `2d - 2` (agreeing iff `d = 2`,
   giving `5 ≠ 14` at `d = 8`).

Not formalized: Brauer-Severi varieties, derived categories / Fourier-Mukai partners, or
moduli spaces of K3 surfaces.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_372229

/-- Koszul skew-syzygy shift of `(Q_1, Q_2, Q_3)` along `(L_1, L_2, L_3)` with parameter `(M_1, M_2, M_3)`. -/
def koszulShift {R : Type u} [CommRing R] (L M Q : Fin 3 → R) : Fin 3 → R :=
  ![Q 0 + M 1 * L 2 - M 2 * L 1,
    Q 1 + M 2 * L 0 - M 0 * L 2,
    Q 2 + M 0 * L 1 - M 1 * L 0]

/-- Entry-degree profile of the `4×4` symmetric quadric-fibration matrix over `P^2`
obtained by projecting a cubic fourfold containing a plane off that plane. -/
def fibEntryDeg (i j : Fin 4) : ℕ :=
  if i.1 < 3 then (if j.1 < 3 then 1 else 2) else (if j.1 < 3 then 2 else 3)

theorem main : (∀ (R : Type u) [CommRing R] (L Q : Fin 3 → R), (∀ i, L i = 0) → ∑ i : Fin 3, L i * Q i = 0) ∧ (∀ (R : Type u) [CommRing R] (L Q : Fin 3 → R), (∀ i, Q i = 0) → ∑ i : Fin 3, L i * Q i = 0) ∧ (∀ (R : Type u) [CommRing R] (L M Q : Fin 3 → R), ∑ i : Fin 3, L i * koszulShift L M Q i = ∑ i : Fin 3, L i * Q i) ∧ (∀ (R : Type u) [CommRing R] (g : GL (Fin 3) R) (L Q : Fin 3 → R), ∑ i : Fin 3, (g.1.mulVec L) i * (((g⁻¹).1.transpose).mulVec Q) i = ∑ i : Fin 3, L i * Q i) ∧ (∃ (L Q Q' : Fin 3 → (Fin 6 → ℚ) → ℚ), (∀ p, ∑ i : Fin 3, L i p * Q i p = p 0 * p 3 ^ 2 + p 1 * p 4 ^ 2 + p 2 * p 5 ^ 2) ∧ (∀ p, ∑ i : Fin 3, L i p * Q' i p = p 0 * p 3 ^ 2 + p 1 * p 4 ^ 2 + p 2 * p 5 ^ 2) ∧ (∃ p : Fin 6 → ℚ, (∀ i, Q i p = 0) ∧ ¬ (∀ i, Q' i p = 0))) ∧ ((∀ σ : Equiv.Perm (Fin 4), ∑ i : Fin 4, fibEntryDeg (σ i) i = 6) ∧ (∀ (R : Type u) [CommRing R] (M : (Fin 3 → R) → Matrix (Fin 4) (Fin 4) R), (∀ i j : Fin 4, ∀ (c : R) (t : Fin 3 → R), M (c • t) i j = c ^ fibEntryDeg i j * M t i j) → ∀ (c : R) (t : Fin 3 → R), (M (c • t)).det = c ^ 6 * (M t).det)) ∧ (2 * 2 * 2 = 8 ∧ (2 + 2 + 2 : ℤ) - (5 + 1) = 0 ∧ (∀ d : ℕ, Even d → 2 ≤ d → ((d + 2) / 2 = 2 * d - 2 ↔ d = 2)) ∧ (8 + 2) / 2 = 5 ∧ 2 * 8 - 2 = 14) := by sorry

end OMA.S_mo_372229
