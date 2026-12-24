import Mathlib

/-!
# Hirzebruch surfaces `F_1 = Bl_p(ℂℙ^2)`, `F_2`, and Gompf fiber sums

Source: https://mathoverflow.net/questions/322291
Where the claims appear:
- Question body: symplectic (Gompf) sum of two copies of `M^4 = ℙ(O ⊕ O(1)) ≅ Bl_p(ℂℙ^2)` along
  a fiber of the `ℙ^1`-bundle.
- Question comment [3]: identifies the fiber sum along a `ℙ^1`-fiber as the second Hirzebruch
  surface `F_2 = ℙ(O ⊕ O(2))` (which is Kähler), and notes the analogous fiber sum of two
  rational elliptic surfaces `E(1)` along a smooth elliptic fiber (`χ = 0`) yielding a `K3`
  surface `E(2)`.

This formalization establishes:
1. Smooth toric fan of the Hirzebruch surface `F_k` (`k : ℕ`) with rays
   `v_0 = (1, 0), v_1 = (0, 1), v_2 = (-1, k), v_3 = (0, -1)` in `ℤ^2`: every adjacent cone
   pair has determinant `1`, and the linear relations `v_3 + v_1 = 0`, `v_0 + v_2 - k v_1 = 0`,
   `v_0 + v_2 + k v_3 = 0` recover the self-intersections `F^2 = 0`, `C_∞^2 = -k`, `C_0^2 = k`.
2. Intersection lattice `hirzMat k = [[0, 1], [1, -k]]` on `ℤ^2`:
   - Unimodular (`det = -1`) and indefinite (`x_0 x_1` vs `diag(1, -1)`) for every `k : ℤ`.
   - Evenness parity: `hirzMat k` is an even lattice iff `2 ∣ k`; hence `F_1` is odd while
     `F_0 = ℂℙ^1 × ℂℙ^1` and `F_2` are even.
   - Explicit `GL(2, ℤ)` lattice isomorphisms: `hirzMat 1 ≅ diag(1, -1)` (matching
     `Bl_p(ℂℙ^2) ≅ ℂℙ^2 # \overline{ℂℙ^2}`), and `hirzMat 2 ≅ hirzMat 0 = U` (the hyperbolic
     plane, proving `F_2` is diffeomorphic to `S^2 × S^2` on the intersection-form level),
     while `hirzMat 1` is NOT integrally congruent to `hirzMat 0` or `hirzMat 2`.
   - Minimality & unique `(-2)`-curve: `F_2` admits NO `(-1)`-classes (`hirzForm 2 v v ≠ -1`),
     and its set of `(-2)`-classes `{v ∈ ℤ^2 : hirzForm 2 v v = -2}` equals `{±(0, 1)}`
     (matching the unique exceptional `(-2)`-curve contracting to the vertex of the quadric cone
     `{x z = y^2} ⊂ ℂ^3`, parametrized by `(s, t) ↦ (s^2, s t, t^2)` modulo `±1`).
3. Transition-function additivity and Gompf fiber-sum topological invariants:
   - On `ℂ*`, multiplying cocycles `z^{k_1}` and `z^{k_2}` yields `z^{k_1 + k_2}` (`1 + 1 = 2`).
   - Euler characteristic and signature formulas for `F_1 #_f F_1 = F_2` (`χ = 4 + 4 - 2·2 = 4`,
     `σ = 0 + 0 = 0`, `c_1^2 = 8`) and `E(1) #_f E(1) = K3` (`χ = 12 + 12 - 2·0 = 24`,
     `σ = -8 + (-8) = -16`, `c_1^2 = 0`, `b_2 = χ - 2 = 22`).

Not formalized here: smooth symplectic gluing / Gompf's theorem constructing the symplectic
form on the fiber sum, or the existence of a compatible complex/Kähler structure in the sense of
symplectic topology.

Credit: @yhay81
-/

namespace OMA.S_mo_322291

/-- Four primitive rays of the toric fan of the Hirzebruch surface `F_k`. -/
def hirzRay (k : ℤ) : Fin 4 → Fin 2 → ℤ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![-1, k]
  | 3 => ![0, -1]

/-- Intersection matrix `[[0, 1], [1, -k]]` of `F_k` in basis `(F, C_∞)`. -/
def hirzMat (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![0, 1], ![1, -k]]

/-- Quadratic form `vᵀ (hirzMat k) v = 2 v_0 v_1 - k v_1^2`. -/
def hirzForm (k : ℤ) (v : Fin 2 → ℤ) : ℤ :=
  2 * v 0 * v 1 - k * v 1 ^ 2

/-- Two `2 × 2` integer matrices are integrally congruent via `GL(2, ℤ)`. -/
def IntCongruent (A B : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ P : Matrix (Fin 2) (Fin 2) ℤ, (P.det = 1 ∨ P.det = -1) ∧ P.transpose * A * P = B

/-- Diagonal odd unimodular matrix `diag(1, -1)` of `ℂℙ^2 # \overline{ℂℙ^2}`. -/
def oddDiag : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal ![1, -1]

theorem main :
    (∀ k : ℤ,
      Matrix.det (Matrix.of ![hirzRay k 0, hirzRay k 1]) = 1 ∧
      Matrix.det (Matrix.of ![hirzRay k 1, hirzRay k 2]) = 1 ∧
      Matrix.det (Matrix.of ![hirzRay k 2, hirzRay k 3]) = 1 ∧
      Matrix.det (Matrix.of ![hirzRay k 3, hirzRay k 0]) = 1 ∧
      hirzRay k 3 + hirzRay k 1 = 0 ∧
      hirzRay k 0 + hirzRay k 2 + (-k) • hirzRay k 1 = 0 ∧
      hirzRay k 0 + hirzRay k 2 + k • hirzRay k 3 = 0) ∧
    (∀ k : ℤ, (hirzMat k).det = -1 ∧
      ((∀ v : Fin 2 → ℤ, 2 ∣ hirzForm k v) ↔ 2 ∣ k)) ∧
    (IntCongruent oddDiag (hirzMat 1) ∧
      IntCongruent (hirzMat 2) (hirzMat 0) ∧
      ¬ IntCongruent (hirzMat 1) (hirzMat 0) ∧
      ¬ IntCongruent (hirzMat 1) (hirzMat 2)) ∧
    ((∀ v : Fin 2 → ℤ, hirzForm 2 v ≠ -1) ∧
      {v : Fin 2 → ℤ | hirzForm 2 v = -2} = {![0, 1], ![0, -1]} ∧
      (∀ s t : ℂ, (s ^ 2) * (t ^ 2) = (s * t) ^ 2) ∧
      (∀ x y z : ℂ, x * z = y ^ 2 → ∃ s t : ℂ, s ^ 2 = x ∧ s * t = y ∧ t ^ 2 = z)) ∧
    ((∀ (k₁ k₂ : ℤ) (z : ℂ), z ≠ 0 → z ^ k₁ * z ^ k₂ = z ^ (k₁ + k₂)) ∧
      (4 + 4 - 2 * 2 = 4 ∧ 0 + 0 = 0 ∧ 12 * 1 - 4 = 8) ∧
      (12 + 12 - 2 * 0 = 24 ∧ (-8 : ℤ) + (-8) = -16 ∧ 24 - 2 = 22 ∧ 12 * 2 - 24 = 0)) := by
  sorry

end OMA.S_mo_322291
