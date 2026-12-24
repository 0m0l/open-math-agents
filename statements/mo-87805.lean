import Mathlib

/-!
# Anosov Suspension of the Arnold Cat Map and the Figure-Eight Knot Complement

Source: https://mathoverflow.net/questions/87805
This formalization captures the exact algebraic, dynamical, and homological properties of the
Franks-Williams example in the question body (the suspension of the torus automorphism
`f = [[2, 1], [1, 1]] ∈ SL(2, ℤ)` and the complement of the closed orbit of `0`, homeomorphic
to the figure-eight knot complement `S^3 \ 4_1`):
1. `catMat = [[2, 1], [1, 1]] ∈ SL(2, ℤ)` has determinant `1`, trace `3`, explicit integer
   inverse `[[1, -1], [-1, 2]]`, characteristic (Alexander) polynomial `t^2 - 3t + 1`
   (symmetric and irreducible over `ℚ`), and `catMat - I` is unimodular (`det = -1`), so the
   Wang exact sequence yields `coker(catMat - I) = 0` and hence `H_1(S^3 \ 4_1; ℤ) ≅ ℤ`.
2. Over `ℝ`, `catMatR` is hyperbolic with positive eigenvalues `λ_+ = (3 + √5) / 2 = φ^2 > 1`
   and `λ_- = (3 - √5) / 2 = φ^{-2} ∈ (0, 1)` (`λ_+ λ_- = 1`, `φ = (1 + √5) / 2`) and linearly
   independent eigenvectors `v_+ = (φ, 1)` and `v_- = (-φ^{-1}, 1)`.
3. The induced torus automorphism `catTorus : T^2 ≃+ T^2` (`T^2 = AddCircle 1 × AddCircle 1`) is
   continuous with continuous inverse, fixes `0`, and its stable and unstable affine lines
   `p + ℝ v_-` and `p + ℝ v_+` are preserved, uniformly contracted by `λ_- < 1` (resp. expanded
   by `λ_+ > 1`), and inject into `T^2` without closing (irrational slope).
4. On the projective/oriented unit tangent circle around the fixed point `0`, the induced action
   of `catMatR` preserves both rays `ℝ_{>0} • v_+` and `ℝ_{>0} • (-v_+)` (and both rays `±v_-`),
   giving exactly `4` invariant rays (`2` expanding, `2` contracting) — matching the two parallel
   1-dimensional Reeb components on the boundary torus `∂N` of a tube around the closed orbit of `0`.
5. Uniqueness of the fixed point `0` on `ℝ^2` (and `det(catMat + I) = 5 ≠ 0`, so `-1` is not an
   eigenvalue).

Not formalized here: the homeomorphism between the punctured suspension manifold and the
figure-eight knot complement in `S^3`, Gabai's theorem on taut foliations and Thurston norm,
and the classification of all foliations on `S^3 \ 4_1` with Reeb boundary curves.

Credit: @yhay81
-/

namespace OMA.S_mo_87805

/-- Monodromy matrix `f = [[2, 1], [1, 1]] ∈ SL(2, ℤ)` of the figure-eight knot complement. -/
def catMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![1, 1]]

/-- Explicit integer inverse `[[1, -1], [-1, 2]]` of `catMat`. -/
def catMatInv : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![-1, 2]]

/-- Real action of `catMat` on `ℝ^2`. -/
noncomputable def catMatR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenPhi : ℝ := (1 + Real.sqrt 5) / 2

/-- Expanding eigenvalue `λ_+ = (3 + √5) / 2`. -/
noncomputable def lamPlus : ℝ := (3 + Real.sqrt 5) / 2

/-- Contracting eigenvalue `λ_- = (3 - √5) / 2`. -/
noncomputable def lamMinus : ℝ := (3 - Real.sqrt 5) / 2

/-- Unstable eigenvector `v_+ = (φ, 1)`. -/
noncomputable def vecPlus : Fin 2 → ℝ := ![goldenPhi, 1]

/-- Stable eigenvector `v_- = (-φ⁻¹, 1)`. -/
noncomputable def vecMinus : Fin 2 → ℝ := ![-goldenPhi⁻¹, 1]

/-- Two-torus `T^2 = (ℝ/ℤ) × (ℝ/ℤ)`. -/
abbrev Torus2 := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- Continuous torus automorphism induced by `catMat = [[2, 1], [1, 1]]`. -/
def catTorus : Torus2 →+ Torus2 where
  toFun p := ((2 : ℤ) • p.1 + p.2, p.1 + p.2)
  map_zero' := by simp
  map_add' p q := Prod.ext (by simp [zsmul_add]; abel) (by simp; abel)

/-- Inverse torus automorphism induced by `catMatInv = [[1, -1], [-1, 2]]`. -/
def catTorusInv : Torus2 →+ Torus2 where
  toFun p := (p.1 - p.2, -p.1 + (2 : ℤ) • p.2)
  map_zero' := by simp
  map_add' p q := Prod.ext (by simp; abel) (by simp [zsmul_add]; abel)

/-- Projection `ℝ^2 → T^2` modulo `ℤ^2`. -/
def toTorus2 (v : Fin 2 → ℝ) : Torus2 :=
  ((v 0 : AddCircle (1 : ℝ)), (v 1 : AddCircle (1 : ℝ)))

theorem main :
    (catMat.det = 1 ∧ catMat.trace = 3 ∧ catMat * catMatInv = 1 ∧ catMatInv * catMat = 1) ∧
    (∀ t : ℝ, (t • (1 : Matrix (Fin 2) (Fin 2) ℝ) - catMatR).det = t ^ 2 - 3 * t + 1) ∧
    Irreducible (Polynomial.X ^ 2 - 3 * Polynomial.X + 1 : Polynomial ℚ) ∧
    ((catMat - 1).det = -1 ∧ ∀ v : Fin 2 → ℤ, ∃ u : Fin 2 → ℤ, (catMat - 1).mulVec u = v) ∧
    ((1 < lamPlus ∧ 0 < lamMinus ∧ lamMinus < 1 ∧ lamPlus * lamMinus = 1 ∧
      lamPlus + lamMinus = 3 ∧ lamPlus = goldenPhi ^ 2 ∧ lamMinus = (goldenPhi⁻¹) ^ 2) ∧
     catMatR.mulVec vecPlus = lamPlus • vecPlus ∧
     catMatR.mulVec vecMinus = lamMinus • vecMinus ∧
     LinearIndependent ℝ ![vecPlus, vecMinus]) ∧
    (Continuous catTorus ∧ Continuous catTorusInv ∧
     (∀ p : Torus2, catTorusInv (catTorus p) = p) ∧
     (∀ p : Torus2, catTorus (catTorusInv p) = p) ∧
     catTorus 0 = 0 ∧
     (∀ v : Fin 2 → ℝ, catTorus (toTorus2 v) = toTorus2 (catMatR.mulVec v))) ∧
    (∀ (p : Fin 2 → ℝ) (t : ℝ),
      catMatR.mulVec (p + t • vecMinus) = catMatR.mulVec p + (lamMinus * t) • vecMinus ∧
      catMatR.mulVec (p + t • vecPlus) = catMatR.mulVec p + (lamPlus * t) • vecPlus ∧
      Function.Injective (fun s : ℝ => toTorus2 (p + s • vecMinus)) ∧
      Function.Injective (fun s : ℝ => toTorus2 (p + s • vecPlus))) ∧
    (∀ v : Fin 2 → ℝ, v ≠ 0 →
      ((∃ c : ℝ, 0 < c ∧ catMatR.mulVec v = c • v) ↔
        (∃ a : ℝ, a ≠ 0 ∧ (v = a • vecPlus ∨ v = a • vecMinus)))) ∧
    (∀ v : Fin 2 → ℝ, (catMatR.mulVec v = v ∨ catMatR.mulVec v = -v) → v = 0) ∧
    (catMat + 1).det = 5 := by
  sorry

end OMA.S_mo_87805
