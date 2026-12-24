import Mathlib

/-!
# The Veronese surface `ν_2(ℙ^2) ⊂ ℙ^5` and its `2`-planes of rank-`4` quadrics (genus `6`)

Source: https://mathoverflow.net/questions/211303
Where the claims appear:
- Question body: generic curve `C` of genus `6` and the singular locus `Θ_{sing}` of its theta
  divisor.
- Question comments [0], [1], [2]: for a smooth plane quintic `C` of genus `g = 6`, the canonical
  model lies on the Veronese surface `ν_2(ℙ^2) ⊂ ℙ^5`, which lies on `2`-planes of rank-`4`
  quadrics in `ℙ^5`, while `h^2(C × C, O_{C × C}) = g^2 = 36`, `h^2(X, O_X) = 36 + 1 = 37`, and
  `dim R^1 p_* O_{C × C} = g + 1 = 7`.

This formalization establishes:
1. Smooth plane quintic genus and cohomology numbers: `(5 - 1) * (5 - 2) / 2 = 6`, `6^2 = 36`,
   `36 + 1 = 37`, `6 + 1 = 7`, and the dimension count `dim Sym^2((ℂ^6)*) - dim Sym^4((ℂ^3)*) =
   21 - 15 = 6` for the space `I_2(ν_2)` of quadrics containing the Veronese surface.
2. Exact quadratic equations of `ν_2 : ℂ^3 → ℂ^6`, `v ↦ (v_0^2, v_1^2, v_2^2, v_0 v_1, v_0 v_2,
   v_1 v_2)`: the `6` distinct `2 × 2` minors of the symmetric `3 × 3` matrix
   `[[z_0, z_3, z_4], [z_3, z_1, z_5], [z_4, z_5, z_2]]` are linearly independent in the space of
   quadratic forms on `ℂ^6`, vanish identically on `ν_2(ℂ^3)`, and cut out the exact image
   `ν_2(ℂ^3)` over `ℂ`: `(∀ i : Fin 6, veroneseQ i z = 0) ↔ ∃ v : Fin 3 → ℂ, z = veronese2 v`.
3. Exact `2`-plane of rank-`≤ 4` quadrics containing `ν_2(ℙ^2)`: for every `(a, b, c) ∈ ℂ^3`,
   the quadric `Q_{a,b,c} = a q_0 + b q_1 + 2 c q_5` in `I_2(ν_2)` vanishes on `ν_2(ℂ^3)`, has
   associated symmetric `6 × 6` matrix `veronesePlaneMat a b c` whose kernel has dimension `≥ 2`
   (so `det = 0` and rank `≤ 4`), equals `4` at `(1, 1, 0)` (exact kernel dimension `2`), while
   the generic quadric `q_0 + q_1 + q_2 ∈ I_2(ν_2)` has exact rank `6` (`det ≠ 0`).

Not formalized here: the description of `Θ_{sing}` for a generic genus-`6` curve as an étale
double cover of the residual component of rank-`4` quadrics, or the Leray spectral sequence /
semicontinuity argument computing `h^2(X, O_X) = 37`.

Credit: @yhay81
-/

namespace OMA.S_mo_211303

/-- The Veronese map `ν_2 : ℂ^3 → ℂ^6`, `(x, y, z) ↦ (x^2, y^2, z^2, x y, x z, y z)`. -/
def veronese2 (v : Fin 3 → ℂ) : Fin 6 → ℂ :=
  ![v 0 ^ 2, v 1 ^ 2, v 2 ^ 2, v 0 * v 1, v 0 * v 2, v 1 * v 2]

/-- The six `2 × 2` minors of `[[z_0, z_3, z_4], [z_3, z_1, z_5], [z_4, z_5, z_2]]`. -/
def veroneseQ : Fin 6 → (Fin 6 → ℂ) → ℂ
  | 0, z => z 1 * z 2 - z 5 ^ 2
  | 1, z => z 0 * z 2 - z 4 ^ 2
  | 2, z => z 0 * z 1 - z 3 ^ 2
  | 3, z => z 3 * z 4 - z 0 * z 5
  | 4, z => z 3 * z 5 - z 1 * z 4
  | 5, z => z 4 * z 5 - z 2 * z 3

/-- Symmetric `6 × 6` matrix of `Q_{a,b,c} = a q_0 + b q_1 + 2 c q_5` (times `2`). -/
def veronesePlaneMat (a b c : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 2 => b | 2, 0 => b
    | 1, 2 => a | 2, 1 => a
    | 2, 3 => -2 * c | 3, 2 => -2 * c
    | 4, 4 => -2 * b
    | 5, 5 => -2 * a
    | 4, 5 => 2 * c | 5, 4 => 2 * c
    | _, _ => 0

/-- Symmetric `6 × 6` matrix of `q_0 + q_1 + q_2` (times `2`). -/
def veroneseSumMat : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 1 => 1 | 1, 0 => 1
    | 0, 2 => 1 | 2, 0 => 1
    | 1, 2 => 1 | 2, 1 => 1
    | 3, 3 => -2 | 4, 4 => -2 | 5, 5 => -2
    | _, _ => 0

theorem main :
    ((5 - 1) * (5 - 2) / 2 = 6 ∧ 6 ^ 2 = 36 ∧ 36 + 1 = 37 ∧ 6 + 1 = 7 ∧
      Nat.choose 7 2 - Nat.choose 6 2 = 6) ∧
    ((∀ c : Fin 6 → ℂ, (∀ z : Fin 6 → ℂ, ∑ i : Fin 6, c i * veroneseQ i z = 0) → c = 0) ∧
      ∀ z : Fin 6 → ℂ, (∀ i : Fin 6, veroneseQ i z = 0) ↔ ∃ v : Fin 3 → ℂ, z = veronese2 v) ∧
    ((∀ (a b c : ℂ) (z : Fin 6 → ℂ),
        ∑ i : Fin 6, ∑ j : Fin 6, z i * veronesePlaneMat a b c i j * z j =
          2 * (a * veroneseQ 0 z + b * veroneseQ 1 z + 2 * c * veroneseQ 5 z)) ∧
      (∀ (a b c : ℂ), (veronesePlaneMat a b c).transpose = veronesePlaneMat a b c ∧
        (veronesePlaneMat a b c).det = 0 ∧
        2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (veronesePlaneMat a b c)))) ∧
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (veronesePlaneMat 1 1 0))) = 2 ∧
      veroneseSumMat.transpose = veroneseSumMat ∧
      veroneseSumMat.det ≠ 0) := by
  sorry

end OMA.S_mo_211303
