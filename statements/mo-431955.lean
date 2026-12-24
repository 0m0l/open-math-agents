import Mathlib

/-!
# Outer-automorphism foldings, Langlands duals, and the product `h^∨_G · d_G`

Source: https://mathoverflow.net/questions/431955
Where the claims appear:
- Question body: for a simply-laced simple Lie algebra `G` with outer automorphism folding to `H`
  and Langlands dual `H^∨`, the product of dual Coxeter number and dimension satisfies
  `h^∨_{H^∨} · d_{H^∨} = (h^∨_G · d_G) / n_G`, with `n_G ∈ {2, 3, 4}` (specifically `n_G = 2` for
  `A_{2r-1} → C_r` (`H^∨ = B_r`), `D_{r+1} → B_r` (`H^∨ = C_r`), `E_6 → F_4`; `n_G = 3` for
  `D_4 → G_2`; and `n_G = 4` for `A_{2r} → B_r` (`H^∨ = C_r`)).
- Question comment [2]: points out that in `A_{2r}` the pairing `(H = C_r, H^∨ = B_r)` behaves
  differently from `(H = B_r, H^∨ = C_r)`.

This formalization establishes:
1. Actual classical matrix Lie algebras `sl(m)`, `so(m)`, `sp(2r)` over `ℝ` with exact dimensions
   (`m^2 - 1`, `m(m-1)/2`, `r(2r+1)`).
2. Explicit involutive Lie algebra outer automorphisms realizing the three infinite folding
   families:
   - `A_{2r-1} → C_r`: `θ_sp(X) = -J Xᵀ J⁻¹` on `sl(2r)` with fixed-point subalgebra `sp(2r)` of
     dimension `r(2r+1)`.
   - `A_{2r} → B_r`: `θ_so(X) = -Xᵀ` on `sl(2r+1)` with fixed-point subalgebra `so(2r+1)` of
     dimension `r(2r+1)`.
   - `D_{r+1} → B_r`: `θ_D(X) = S X S` (reflection in coordinate `0`) on `so(2r+2)` with
     fixed-point subalgebra isomorphic to `so(2r+1)` of dimension `r(2r+1)`.
3. Direct Killing-form verification of the dual Coxeter numbers via `tr(ad(H)^2) / tr(H^2)` on
   standard long-root coroots: `2m` on `sl(m)` (`h^∨ = m`), `m - 2` on `so(m)` (`h^∨ = m - 2`),
   and `2(r + 1)` on `sp(2r)` (`h^∨ = r + 1`).
4. Exact folding identities `n_G · (h^∨_{H^∨} · d_{H^∨}) = h^∨_G · d_G` for all five families
   `A_{2r-1}`, `D_{r+1}`, `A_{2r}`, `D_4`, `E_6`, together with the `A_{2r}` comparison showing
   that `H^∨ = C_r` satisfies the `n_G = 4` identity for all `r ≥ 1` while `H^∨ = B_r` (with
   `h^∨ = 2r - 1`) fails it for all `r ≥ 3` (agreeing at `r = 2`, where `B_2 ≅ C_2`).

Not formalized here: 6d `(2,0)` superconformal field theory, black-hole entropy, or explicit
constructions of the exceptional Lie algebras `E_6`, `F_4`, `G_2` (their standard `(h^∨, d)`
values `(12, 78)`, `(9, 52)`, `(4, 14)` are recorded directly in `dualCoxeter` and `lieDim`).

Credit: @yhay81
-/

namespace OMA.S_mo_431955

/-- Simple Lie algebra types occurring in the outer-automorphism folding table. -/
inductive SimpleType
  | A (r : ℕ)
  | B (r : ℕ)
  | C (r : ℕ)
  | D (r : ℕ)
  | E6
  | F4
  | G2

/-- Standard dual Coxeter number `h^∨_G`. -/
def dualCoxeter : SimpleType → ℕ
  | .A r => r + 1
  | .B r => 2 * r - 1
  | .C r => r + 1
  | .D r => 2 * r - 2
  | .E6 => 12
  | .F4 => 9
  | .G2 => 4

/-- Standard dimension `d_G = dim G`. -/
def lieDim : SimpleType → ℕ
  | .A r => (r + 1) ^ 2 - 1
  | .B r => r * (2 * r + 1)
  | .C r => r * (2 * r + 1)
  | .D r => r * (2 * r - 1)
  | .E6 => 78
  | .F4 => 52
  | .G2 => 14

/-- Langlands dual type `G^∨`. -/
def langlandsDual : SimpleType → SimpleType
  | .A r => .A r
  | .B r => .C r
  | .C r => .B r
  | .D r => .D r
  | .E6 => .E6
  | .F4 => .F4
  | .G2 => .G2

/-- The traceless Lie algebra `sl(m, ℝ)`. -/
def slSub (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {X | X.trace = 0}
  add_mem' := fun ha hb => by simp [Matrix.trace_add, Set.mem_setOf_eq.mp ha, Set.mem_setOf_eq.mp hb]
  zero_mem' := by simp
  smul_mem' := fun r _ ha => by simp [Matrix.trace_smul, Set.mem_setOf_eq.mp ha]

/-- The orthogonal Lie algebra `so(m, ℝ)`. -/
def soSub (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {X | X.transpose = -X}
  add_mem' := fun ha hb => by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Matrix.transpose_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' := fun r _ ha => by
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [Matrix.transpose_smul, ha, smul_neg]

/-- Standard symplectic matrix `J = [[0, I_r], [-I_r, 0]]` on `Fin (r + r)`. -/
def sympJ (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The symplectic Lie algebra `sp(2r, ℝ)`. -/
def spSub (r : ℕ) : Submodule ℝ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) where
  carrier := {X | X.transpose * sympJ r + sympJ r * X = 0}
  add_mem' := fun {X Y} ha hb => by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc (X.transpose * sympJ r + Y.transpose * sympJ r) + (sympJ r * X + sympJ r * Y)
        = (X.transpose * sympJ r + sympJ r * X) + (Y.transpose * sympJ r + sympJ r * Y) := by abel
      _ = 0 := by rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c _ ha => by
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]

/-- Traceless `2r × 2r` matrices indexed by `Fin r ⊕ Fin r`. -/
def slBlock (r : ℕ) : Submodule ℝ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) where
  carrier := {X | X.trace = 0}
  add_mem' := fun ha hb => by simp [Matrix.trace_add, Set.mem_setOf_eq.mp ha, Set.mem_setOf_eq.mp hb]
  zero_mem' := by simp
  smul_mem' := fun c _ ha => by simp [Matrix.trace_smul, Set.mem_setOf_eq.mp ha]

/-- Outer involution `θ_sp(X) = J Xᵀ J` on `sl(2r, ℝ)` (since `J⁻¹ = -J`, this is `-J Xᵀ J⁻¹`). -/
def thetaSp (r : ℕ) (X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
  sympJ r * X.transpose * sympJ r

/-- Outer involution `θ_so(X) = -Xᵀ` on `sl(m, ℝ)`. -/
def thetaSo (m : ℕ) (X : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  -X.transpose

/-- Reflection matrix `diag(-1, 1, ..., 1)` on `Fin (m + 1)`. -/
def reflMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal fun i => if i = 0 then -1 else 1

/-- Outer involution `θ_D(X) = S X S` on `so(m + 1, ℝ)`. -/
def thetaD (m : ℕ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  reflMat m * X * reflMat m

/-- Fixed-point subalgebra of `θ_D` in `so(2r + 2, ℝ)`, isomorphic to `so(2r + 1, ℝ)`. -/
def fixedDSub (r : ℕ) : Submodule ℝ (soSub (2 * r + 2)) where
  carrier := {X | thetaD (2 * r + 1) X.1 = X.1}
  add_mem' := fun {X Y} ha hb => by
    simp only [Set.mem_ofPred_eq, thetaD] at ha hb ⊢
    change reflMat (2 * r + 1) * (X.1 + Y.1) * reflMat (2 * r + 1) = X.1 + Y.1
    rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
  zero_mem' := by simp [thetaD]
  smul_mem' := fun c {X} ha => by
    simp only [Set.mem_ofPred_eq, thetaD] at ha ⊢
    change reflMat (2 * r + 1) * (c • X.1) * reflMat (2 * r + 1) = c • X.1
    rw [Matrix.mul_smul, Matrix.smul_mul, ha]

/-- Standard long-root coroot `E_{00} - E_{11}` in `sl(m, ℝ)` (`m ≥ 2`). -/
def corootSl (m : ℕ) (hm : 2 ≤ m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 - Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1

/-- Standard rotation generator `E_{01} - E_{10}` in `so(m, ℝ)` (`m ≥ 3`). -/
def corootSo (m : ℕ) (hm : 3 ≤ m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 - Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1

theorem main : (∀ (m : ℕ), 2 ≤ m → Module.finrank ℝ (slSub m) = m ^ 2 - 1 ∧ (∀ X, X ∈ slSub m → thetaSo m X ∈ slSub m) ∧ (∀ X, thetaSo m (thetaSo m X) = X) ∧ (∀ X Y, thetaSo m (X * Y - Y * X) = thetaSo m X * thetaSo m Y - thetaSo m Y * thetaSo m X) ∧ (∀ X, X ∈ slSub m → (thetaSo m X = X ↔ X ∈ soSub m))) ∧ (∀ (m : ℕ), Module.finrank ℝ (soSub m) = m * (m - 1) / 2) ∧ (∀ (r : ℕ), 1 ≤ r → Module.finrank ℝ (slBlock r) = (2 * r) ^ 2 - 1 ∧ Module.finrank ℝ (spSub r) = r * (2 * r + 1) ∧ (∀ X, X ∈ slBlock r → thetaSp r X ∈ slBlock r) ∧ (∀ X, thetaSp r (thetaSp r X) = X) ∧ (∀ X Y, thetaSp r (X * Y - Y * X) = thetaSp r X * thetaSp r Y - thetaSp r Y * thetaSp r X) ∧ (∀ X, X ∈ slBlock r → (thetaSp r X = X ↔ X ∈ spSub r))) ∧ (∀ (r : ℕ), 1 ≤ r → (∀ X, X ∈ soSub (2 * r + 2) → thetaD (2 * r + 1) X ∈ soSub (2 * r + 2)) ∧ (∀ X, thetaD (2 * r + 1) (thetaD (2 * r + 1) X) = X) ∧ (∀ X Y, thetaD (2 * r + 1) (X * Y - Y * X) = thetaD (2 * r + 1) X * thetaD (2 * r + 1) Y - thetaD (2 * r + 1) Y * thetaD (2 * r + 1) X) ∧ Module.finrank ℝ (fixedDSub r) = r * (2 * r + 1)) ∧ (∀ (m : ℕ) (hm : 2 ≤ m), let Hsl := corootSl m hm; (∑ a : Fin m, ∑ b : Fin m, ((Hsl a a - Hsl b b) ^ 2 : ℝ)) = 2 * m * (Hsl * Hsl).trace) ∧ (∀ (m : ℕ) (hm : 3 ≤ m), let Hso := corootSo m hm; (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), ((Hso * (Hso * ((Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) : Matrix (Fin m) (Fin m) ℝ) - ((Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) : Matrix (Fin m) (Fin m) ℝ) * Hso) - (Hso * ((Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) : Matrix (Fin m) (Fin m) ℝ) - ((Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) : Matrix (Fin m) (Fin m) ℝ) * Hso) * Hso) p.1 p.2)) = -((m : ℝ) - 2) * (-(Hso * Hso).trace)) ∧ (∀ (r : ℕ), 2 ≤ r → 2 * (dualCoxeter (langlandsDual (.C r)) * lieDim (langlandsDual (.C r))) = dualCoxeter (.A (2 * r - 1)) * lieDim (.A (2 * r - 1)) ∧ 2 * (dualCoxeter (langlandsDual (.B r)) * lieDim (langlandsDual (.B r))) = dualCoxeter (.D (r + 1)) * lieDim (.D (r + 1))) ∧ (∀ (r : ℕ), 1 ≤ r → 4 * (dualCoxeter (langlandsDual (.B r)) * lieDim (langlandsDual (.B r))) = dualCoxeter (.A (2 * r)) * lieDim (.A (2 * r))) ∧ (∀ (r : ℕ), 3 ≤ r → 4 * (dualCoxeter (langlandsDual (.C r)) * lieDim (langlandsDual (.C r))) ≠ dualCoxeter (.A (2 * r)) * lieDim (.A (2 * r))) ∧ 3 * (dualCoxeter (langlandsDual .G2) * lieDim (langlandsDual .G2)) = dualCoxeter (.D 4) * lieDim (.D 4) ∧ 2 * (dualCoxeter (langlandsDual .F4) * lieDim (langlandsDual .F4)) = dualCoxeter .E6 * lieDim .E6 := by sorry

end OMA.S_mo_431955
