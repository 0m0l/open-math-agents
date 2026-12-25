import Mathlib

/-!
# Total space of the canonical bundle on the 5 smooth toric del Pezzo surfaces

Source: https://mathoverflow.net/questions/264017
- Question body: Studies a smooth toric del Pezzo surface `X` together with a full cyclic strong
  exceptional collection of line bundles `(E_1, ..., E_n)` and the total space `Tot(ω_X)` of
  its canonical bundle, noting that in special cases `Tot(ω_X)` is a crepant resolution of a
  quotient singularity `ℂ^3 / G` for a finite abelian group `G`.

Formalized as exact self-contained theorems on the `5` smooth reflexive lattice polygons in
`ℤ^2` (the ray generators of `ℙ^2`, `ℙ^1 × ℙ^1`, `Bl_1 ℙ^2`, `Bl_2 ℙ^2`, `Bl_3 ℙ^2`):
1. Smoothness (unimodularity): every consecutive pair of ray generators `(v_i, v_{i+1})`
   satisfies `det(v_i, v_{i+1}) = 1` (so every 2D cone of the fan is smooth!).
2. Reflexivity (canonical/del Pezzo Gorenstein condition): every edge `(v_i, v_{i+1})` lies on
   a lattice line `⟨m_i, v_i⟩ = ⟨m_i, v_{i+1}⟩ = -1` for some `m_i ∈ ℤ^2` (defining the dual
   anticanonical lattice polygon `P^*`), with the origin `(0, 0)` in the strict interior
   (`⟨m_i, v_j⟩ ≥ -1` for all `j`).
3. Crepant / local Calabi-Yau condition on `Tot(ω_X)`: lifting every ray `v_i ∈ ℤ^2` to
   `w_i = (v_i.1, v_i.2, 1) ∈ ℤ^3`, every ray satisfies `⟨(0, 0, 1), w_i⟩ = 1` (the exact
   toric condition `K_{Tot(ω_X)} = 0`), and every lifted 3D cone `⟨w_i, w_{i+1}, (0, 0, 1)⟩`
   is smooth (`det = 1`)!
4. Noether / Picard-rank / degree identities for all `5` smooth toric del Pezzo surfaces:
   - `K_X^2 = 12 - r` (where `r` is the number of rays, `3, 4, 4, 5, 6` giving `9, 8, 8, 7, 6`),
   - Picard rank `ρ(X) = r - 2` (`1, 2, 2, 3, 4`),
   - `K_X^2 + ρ(X) = 10` for all `5` surfaces!
   - Full exceptional collection length equals `r = χ(X) = ρ(X) + 2` (`3, 4, 4, 5, 6`).
5. Quotient-singularity realization `Tot(ω_{ℙ^2}) ≅ Bl(ℂ^3 / ℤ_3)`: the `3` lifted rays
   `w_0 = (1, 0, 1), w_1 = (0, 1, 1), w_2 = (-1, -1, 1)` satisfy `w_0 + w_1 + w_2 = 3 * (0, 0, 1)`,
   with `det(w_0, w_1, w_2) = 3` (the order of `ℤ_3 = {(ζ, ζ, ζ)} ⊂ SL(3, ℂ)`!).

Not formalized: derived categories of coherent sheaves, tilting bundles, or non-toric
del Pezzo surfaces (`Bl_k ℙ^2` for `4 ≤ k ≤ 8`).

Credit: @yhay81
-/

namespace OMA.S_mo_264017

/-- `2×2` determinant of lattice vectors in `ℤ^2`. -/
def det2 (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- `3×3` determinant of lattice vectors in `ℤ^3`. -/
def det3 (u v w : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

/-- Ray list of a smooth toric surface is smooth and reflexive (Fano / del Pezzo). -/
def IsSmoothReflexive (rays : List (ℤ × ℤ)) : Prop :=
  ∃ hlen : 3 ≤ rays.length,
  (∀ i : Fin rays.length, det2 (rays.get i) (rays.get ⟨(i.1 + 1) % rays.length, Nat.mod_lt _ (by omega)⟩) = 1) ∧
  (∀ i : Fin rays.length, ∃ m : ℤ × ℤ,
    m.1 * (rays.get i).1 + m.2 * (rays.get i).2 = -1 ∧
    m.1 * (rays.get ⟨(i.1 + 1) % rays.length, Nat.mod_lt _ (by omega)⟩).1 +
      m.2 * (rays.get ⟨(i.1 + 1) % rays.length, Nat.mod_lt _ (by omega)⟩).2 = -1 ∧
    ∀ j : Fin rays.length, -1 ≤ m.1 * (rays.get j).1 + m.2 * (rays.get j).2)

/-- Lifting a 2D ray `v` to `(v.1, v.2, 1)` for the toric fan of `Tot(ω_X)`. -/
def liftRay (v : ℤ × ℤ) : ℤ × ℤ × ℤ := (v.1, v.2, 1)

/-- The `5` smooth toric del Pezzo fans: `ℙ^2`, `ℙ^1 × ℙ^1`, `Bl_1 ℙ^2`, `Bl_2 ℙ^2`, `Bl_3 ℙ^2`. -/
def dpFans : List (List (ℤ × ℤ)) :=
  [[(1, 0), (0, 1), (-1, -1)],
   [(1, 0), (0, 1), (-1, 0), (0, -1)],
   [(1, 0), (0, 1), (-1, 0), (-1, -1)],
   [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1)],
   [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]]

theorem main : (∀ rays ∈ dpFans, IsSmoothReflexive rays) ∧ (∀ rays ∈ dpFans, (∀ v ∈ rays, 0 * (liftRay v).1 + 0 * (liftRay v).2.1 + 1 * (liftRay v).2.2 = 1) ∧ (∀ i : Fin rays.length, ∀ h : 0 < rays.length, det3 (liftRay (rays.get i)) (liftRay (rays.get ⟨(i.1 + 1) % rays.length, Nat.mod_lt _ h⟩)) (0, 0, 1) = 1)) ∧ (dpFans.map List.length = [3, 4, 4, 5, 6] ∧ dpFans.map (fun rs => 12 - rs.length) = [9, 8, 8, 7, 6] ∧ ∀ rays ∈ dpFans, (12 - rays.length) + (rays.length - 2) = 10) ∧ (let w0 := liftRay (1, 0); let w1 := liftRay (0, 1); let w2 := liftRay (-1, -1); (w0.1 + w1.1 + w2.1, w0.2.1 + w1.2.1 + w2.2.1, w0.2.2 + w1.2.2 + w2.2.2) = (0, 0, 3) ∧ det3 w0 w1 w2 = 3) := by sorry

end OMA.S_mo_264017
