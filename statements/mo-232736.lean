import Mathlib

/-!
# Hard Lefschetz determinant on `ℝ^4`, Kähler cone convexity, and symplectic rank drop

Source: https://mathoverflow.net/q/232736 (question body: interpolating from a
Hard Lefschetz symplectic form to a Kähler form on a compact smooth manifold,
citing Ugarte–Rudyak–Tralle–Ibáñez on Lefschetz rank changes along paths of
symplectic forms and Draghici on paths leaving the Kähler cone on 4-manifolds).

Formalized results:
1. Exact Hard Lefschetz determinant formula on `Λ^*(ℝ^4)`: for any 2-form
   `ω = (ω_0, ω_1, ω_2, ω_3, ω_4, ω_5)` in basis `(01, 02, 03, 12, 13, 23)`,
   define the Lefschetz wedge operator `L_ω : Λ^1(ℝ^4) → Λ^3(ℝ^4)` (`α ↦ ω ∧ α`)
   in the dual basis `(012, 013, 023, 123)` and the Pfaffian
   `Pf(ω) = ω_0 ω_5 - ω_1 ω_4 + ω_2 ω_3` (so `ω ∧ ω = 2 Pf(ω) vol`). Then:
   - `det(L_ω) = (Pf(ω))^2` identically!
   - `L_ω` is invertible (Hard Lefschetz on `Λ^1 → Λ^3`) iff `Pf(ω) ≠ 0` iff
     `ω ∧ ω ≠ 0`!
2. Convexity of the Kähler / positive-definite Hermitian cone: for any two
   positive-definite Hermitian matrices `H_0, H_1 ∈ M_n(ℂ)` and any `t ∈ [0, 1]`,
   the linear path `H_t = (1 - t) H_0 + t H_1` remains Hermitian and strictly
   positive definite.
3. Opposite-orientation linear interpolation degenerates (Lefschetz rank drop):
   between `ω_0 = e_0 ∧ e_1 + e_2 ∧ e_3` (`Pf = +1`, Hard Lefschetz) and
   `ω_1 = e_0 ∧ e_1 - e_2 ∧ e_3` (`Pf = -1`, Hard Lefschetz), the midpoint
   `ω_{1/2} = e_0 ∧ e_1` satisfies `Pf(ω_{1/2}) = 0` and `det(L_{ω_{1/2}}) = 0`
   (losing both nondegeneracy and Hard Lefschetz!).
4. Nondegenerate circular Hard Lefschetz interpolation: between
   `ω_0 = e_0 ∧ e_1 + e_2 ∧ e_3` and `ω_1 = e_0 ∧ e_3 + e_1 ∧ e_2`, the path
   `ω_t = cos(π t / 2) ω_0 + sin(π t / 2) ω_1` satisfies `Pf(ω_t) = 1` and
   `det(L_{ω_t}) = 1` for ALL `t ∈ ℝ` (staying symplectic and Hard Lefschetz
   everywhere!).

Not formalized: global existence of paths from arbitrary cohomological Hard
Lefschetz symplectic forms to Kähler forms on compact manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_232736

/-- Pfaffian `ω_0 ω_5 - ω_1 ω_4 + ω_2 ω_3` of a 2-form on `ℝ^4` (`ω ∧ ω = 2 Pf(ω) vol`). -/
noncomputable def pfaff4 (ω : Fin 6 → ℝ) : ℝ :=
  ω 0 * ω 5 - ω 1 * ω 4 + ω 2 * ω 3

/-- Matrix of the Lefschetz wedge operator `L_ω : Λ^1(ℝ^4) → Λ^3(ℝ^4)` from basis `(0, 1, 2, 3)` to `(012, 013, 023, 123)`. -/
noncomputable def lefMat (ω : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![ω 3, -ω 1, ω 0, 0],
    ![ω 4, -ω 2, 0, ω 0],
    ![ω 5, 0, -ω 2, ω 1],
    ![0, ω 5, -ω 4, ω 3]]

/-- Hard Lefschetz determinant `det(L_ω) = Pf(ω)^2` on `ℝ^4`, convexity of the positive-definite Hermitian cone, linear symplectic degeneracy at `t = 1/2`, and a globally Hard Lefschetz circular path. -/
theorem main : (∀ ω : Fin 6 → ℝ, (lefMat ω).det = (pfaff4 ω) ^ 2 ∧ (IsUnit (lefMat ω).det ↔ pfaff4 ω ≠ 0)) ∧ (∀ (n : ℕ) (H₀ H₁ : Matrix (Fin n) (Fin n) ℂ) (t : ℝ), H₀.conjTranspose = H₀ → H₁.conjTranspose = H₁ → (∀ v : Fin n → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (H₀.mulVec v)).re) → (∀ v : Fin n → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (H₁.mulVec v)).re) → 0 ≤ t → t ≤ 1 → let Ht := ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁; Ht.conjTranspose = Ht ∧ ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (Ht.mulVec v)).re) ∧ (let ω₀ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1]; let ω₁ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, -1]; let ωm : Fin 6 → ℝ := fun i => (1 / 2 : ℝ) * ω₀ i + (1 / 2 : ℝ) * ω₁ i; pfaff4 ω₀ = 1 ∧ pfaff4 ω₁ = -1 ∧ pfaff4 ωm = 0 ∧ (lefMat ωm).det = 0) ∧ (∀ t : ℝ, let ω₀ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1]; let ω₁ : Fin 6 → ℝ := ![0, 0, 1, 1, 0, 0]; let ωt : Fin 6 → ℝ := fun i => Real.cos (Real.pi * t / 2) * ω₀ i + Real.sin (Real.pi * t / 2) * ω₁ i; pfaff4 ωt = 1 ∧ (lefMat ωt).det = 1) := by sorry

end OMA.S_mo_232736
