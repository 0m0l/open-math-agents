import Mathlib

/-!
# Torsion-free level-3 congruence subgroup, polar quotient of SL(n, R), and tangent field on SO(n, R)

Source: https://mathoverflow.net/questions/366213
The answer and its final comment analyze `SL_n(R) / SL_n(Z)` via three ingredients:
1. A principal congruence subgroup of level 3 in `SL_n(Z)` is torsion-free and of finite index
   (Minkowski's lemma; final comment on the answer).
2. `SL_n(R)` fibers over the symmetric space `SO(n, R) \ SL_n(R) = SPD_1(n, R)` of real symmetric
   positive-definite matrices of determinant `1` with fiber `SO(n, R)` (answer).
3. For every `n >= 2`, `SO(n, R)` admits a nowhere-vanishing tangent vector field realized as the
   velocity at `t = 0` of a smooth curve in `SO(n, R)` (answer, cited for `chi(SO(n, R)) = 0`).

Conventions mapped to Mathlib:
- `level3 n` is the kernel of reduction modulo `3`, `SL(n, Z) ->* SL(n, ZMod 3)`, characterized by
  `3 | (g i j - (1 : Matrix) i j)` for all `i j`.
- `pi g = (g : Matrix)^T * g` maps `SL(n, R)` onto `{S | S.PosDef /\ S.det = 1}` with exact
  left-`SO(n, R)` fibers (`k^T * k = 1 /\ k.det = 1`) and a unique polar decomposition `g = k * S`
  with `k in SO(n, R)` and `S in SPD_1(n, R)`.
- For `n >= 2`, `rotMat n hn t` is the planar rotation in the `(0, 1)` coordinates inside `SO(n, R)`,
  and `k |-> k * (single 0 1 1 - single 1 0 1)` is a nowhere-vanishing tangent vector field on
  `SO(n, R)` obtained as `deriv (fun t => k * rotMat n hn t) 0`.

Note: this formalizes Minkowski's level-3 torsion-freeness theorem, the polar decomposition and
symmetric-space quotient `SO(n, R) \ SL(n, R) ~= SPD_1(n, R)`, and the nowhere-vanishing vector
field on `SO(n, R)` for `n >= 2`. It does not formalize the Borel-Serre bordification,
Lefschetz duality, or the compactly supported Euler characteristic `chi_c = 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_366213

open Matrix

/-- The principal congruence subgroup of level `3` in `SL_n(ℤ)`. -/
def level3 (n : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))).ker

/-- The Gram map `g ↦ gᵀ g` from `SL_n(ℝ)` to real `n × n` matrices. -/
noncomputable def gram (n : ℕ) (g : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)

/-- Membership predicate for `SO(n, ℝ)`. -/
def isSO (n : ℕ) (k : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  kᵀ * k = 1 ∧ k.det = 1

/-- Planar rotation by angle `t` in the `(0, 1)` coordinates of `ℝ^n` for `n ≥ 2`. -/
noncomputable def rotMat (n : ℕ) (hn : 2 ≤ n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide) hn⟩
  fun i j =>
    if i = i0 ∧ j = i0 then Real.cos t
    else if i = i0 ∧ j = i1 then Real.sin t
    else if i = i1 ∧ j = i0 then -Real.sin t
    else if i = i1 ∧ j = i1 then Real.cos t
    else if i = j then 1
    else 0

/-- The skew-symmetric infinitesimal generator `E_{01} - E_{10}` in `so(n)` for `n ≥ 2`. -/
noncomputable def genMat (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide) hn⟩
  Matrix.single i0 i1 (1 : ℝ) - Matrix.single i1 i0 (1 : ℝ)

/-- (1) For every `n`, the level-3 principal congruence subgroup `Γ(3) ◁ SL_n(ℤ)` has finite index
and is torsion-free. (2) For every `n`, `g ↦ gᵀ g` surjects `SL_n(ℝ)` onto `SPD_1(n, ℝ)` with
exact left-`SO(n, ℝ)` fibers, free left `SO(n, ℝ)` action, and unique polar decomposition
`g = k * S`. (3) For every `n ≥ 2`, `k ↦ k * (E_{01} - E_{10})` is a nowhere-vanishing tangent
vector field along `SO(n, ℝ)` realized as `deriv (fun t => k * rotMat n hn t) 0`. -/
theorem main : (∀ n : ℕ, (level3 n).Normal ∧ (level3 n).FiniteIndex ∧ (∀ g : Matrix.SpecialLinearGroup (Fin n) ℤ, g ∈ level3 n → ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1)) ∧ (∀ n : ℕ, (∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ, (gram n g).PosDef ∧ (gram n g).det = 1) ∧ (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef → S.det = 1 → ∃ g : Matrix.SpecialLinearGroup (Fin n) ℝ, gram n g = S) ∧ (∀ g h : Matrix.SpecialLinearGroup (Fin n) ℝ, gram n g = gram n h ↔ ∃ k : Matrix (Fin n) (Fin n) ℝ, isSO n k ∧ (h : Matrix (Fin n) (Fin n) ℝ) = k * (g : Matrix (Fin n) (Fin n) ℝ)) ∧ (∀ k : Matrix (Fin n) (Fin n) ℝ, ∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ, isSO n k → k * (g : Matrix (Fin n) (Fin n) ℝ) = (g : Matrix (Fin n) (Fin n) ℝ) → k = 1) ∧ (∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ, ∃! p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ, isSO n p.1 ∧ p.2.PosDef ∧ p.2.det = 1 ∧ (g : Matrix (Fin n) (Fin n) ℝ) = p.1 * p.2)) ∧ (∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ k : Matrix (Fin n) (Fin n) ℝ, isSO n k → k * genMat n hn ≠ 0 ∧ kᵀ * (k * genMat n hn) + (k * genMat n hn)ᵀ * k = 0 ∧ (∀ t : ℝ, isSO n (k * rotMat n hn t)) ∧ k * rotMat n hn 0 = k ∧ (∀ i j : Fin n, HasDerivAt (fun t => (k * rotMat n hn t) i j) ((k * genMat n hn) i j) 0)) := by
  sorry

end OMA.S_mo_366213
