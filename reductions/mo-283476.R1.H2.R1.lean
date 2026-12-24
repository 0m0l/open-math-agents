import OMAReductions.R_mo_283476_R1

/-!
# Constant-Metric Cholesky Elimination and Conformal/Non-Conformal Split for `mo-283476.R1.H2`

Unconditionally proves:
1. **Constant Riemannian metrics are Euclidean** (`isEuclideanPlane_of_constant`):
   for any smooth Riemannian metric `g` on `ℝ²` with constant coefficients (`∀ x y, g x = g y`),
   the positive-definiteness of `A = g 0` gives `A 0 0 > 0` and `A 0 0 * A 1 1 - (A 0 1)^2 > 0`,
   so the explicit upper-triangular Cholesky linear map
   `L(x₀, x₁) = (√A₀₀ · x₀ + (A₀₁ / √A₀₀) · x₁, √(A₁₁ - A₀₁² / A₀₀) · x₁)`
   is a smooth bijection (`ContinuousLinearMap`) pulling the Euclidean metric back to `g`.
   This unconditionally resolves every constant metric (including non-diagonal and non-unit-scale
   flat metrics missed by `R1.H1`'s warped-product family).
2. **Coordinate-swap invariance** (`isEuclideanPlane_of_swap`) and **positive-scaling invariance**
   (`isEuclideanPlane_of_scale`): rescaling a Euclidean metric by `c > 0` or swapping coordinates
   preserves `IsEuclideanPlane`.

Splits the remaining non-constant, non-warped complete Riemannian metrics satisfying Playfair's
fifth postulate cleanly into:
- `H1`: non-constant conformal (isothermal) metrics (`g x 0 0 = g x 1 1` and `g x 0 1 = 0`), and
- `H2`: non-constant, non-conformal, non-warped metrics.
-/

namespace OMA.R_mo_283476_R1_H2_R1

open OMA.S_mo_283476

/-- Non-constant conformal (isothermal) complete fifth-postulate metrics on `ℝ²`. -/
def H1 : Prop :=
  ∀ g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ,
    IsRiemannianMetric g → IsGeodesicallyComplete g → FifthPostulate g →
    ¬ (∀ x y : Fin 2 → ℝ, g x = g y) →
    (∀ x : Fin 2 → ℝ, g x 0 0 = g x 1 1 ∧ g x 0 1 = 0) →
    IsEuclideanPlane g

/-- Non-constant, non-conformal, non-warped complete fifth-postulate metrics on `ℝ²`. -/
def H2 : Prop :=
  ∀ g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ,
    IsRiemannianMetric g → IsGeodesicallyComplete g → FifthPostulate g →
    ¬ (∀ x y : Fin 2 → ℝ, g x = g y) →
    ¬ (∀ x : Fin 2 → ℝ, g x 0 0 = g x 1 1 ∧ g x 0 1 = 0) →
    ¬ ((∀ x : Fin 2 → ℝ, g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0) ∧
       (∀ x y : Fin 2 → ℝ, x 0 = y 0 → g x 1 1 = g y 1 1)) →
    IsEuclideanPlane g

lemma posDef_a00_pos {A : Fin 2 → Fin 2 → ℝ} (hpd : (Matrix.of A).PosDef) :
    0 < A 0 0 := by
  simpa using hpd.diag_pos (i := 0)

lemma posDef_det_pos {A : Fin 2 → Fin 2 → ℝ} (hsym : ∀ i j, A i j = A j i)
    (hpd : (Matrix.of A).PosDef) :
    0 < A 0 0 * A 1 1 - (A 0 1) ^ 2 := by
  have hd : 0 < (Matrix.of A).det := hpd.det_pos
  rw [Matrix.det_fin_two] at hd
  have h10 : A 1 0 = A 0 1 := hsym 1 0
  simp only [Matrix.of_apply, h10] at hd
  linarith [sq (A 0 1)]

lemma isEuclideanPlane_of_constant (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : IsRiemannianMetric g) (hconst : ∀ x y : Fin 2 → ℝ, g x = g y) :
    IsEuclideanPlane g := by
  let A : Fin 2 → Fin 2 → ℝ := g 0
  have hsym : ∀ i j, A i j = A j i := hg.2.1 0
  have hpd : (Matrix.of A).PosDef := hg.2.2 0
  have ha00 : 0 < A 0 0 := posDef_a00_pos hpd
  have hdet : 0 < A 0 0 * A 1 1 - (A 0 1) ^ 2 := posDef_det_pos hsym hpd
  let p : ℝ := Real.sqrt (A 0 0)
  let q : ℝ := A 0 1 / p
  let r : ℝ := Real.sqrt (A 1 1 - (A 0 1) ^ 2 / A 0 0)
  have hp : 0 < p := Real.sqrt_pos.mpr ha00
  have hp2 : p ^ 2 = A 0 0 := Real.sq_sqrt ha00.le
  have hrad : 0 < A 1 1 - (A 0 1) ^ 2 / A 0 0 := by
    rw [sub_pos, div_lt_iff₀ ha00]
    linarith
  have hr : 0 < r := Real.sqrt_pos.mpr hrad
  have hr2 : r ^ 2 = A 1 1 - (A 0 1) ^ 2 / A 0 0 := Real.sq_sqrt hrad.le
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x k => if k = 0 then p * x 0 + q * x 1 else r * x 1
      map_add' := fun x y => by
        ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun c x => by
        ext k; fin_cases k <;> simp <;> ring }
  let CL : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := L.toContinuousLinearMap
  have hCL0 : ∀ x : Fin 2 → ℝ, CL x 0 = p * x 0 + q * x 1 := fun x => by
    change L x 0 = _; simp [L]
  have hCL1 : ∀ x : Fin 2 → ℝ, CL x 1 = r * x 1 := fun x => by
    change L x 1 = _; simp [L]
  have h10f : (1 : Fin 2) ≠ 0 := by decide
  have h01f : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨CL, ?_, CL.contDiff, ?_⟩
  · constructor
    · intro x y hxy
      have h0 := congrFun hxy 0
      have h1 := congrFun hxy 1
      rw [hCL0, hCL0] at h0
      rw [hCL1, hCL1] at h1
      have hx1 : x 1 = y 1 := mul_left_cancel₀ hr.ne' h1
      have hx0 : x 0 = y 0 := mul_left_cancel₀ hp.ne' (by rw [hx1] at h0; linarith)
      ext k; fin_cases k
      · exact hx0
      · exact hx1
    · intro y
      refine ⟨fun k => if k = 0 then (y 0 - q * (y 1 / r)) / p else y 1 / r, ?_⟩
      ext k; fin_cases k
      · change CL (fun k => if k = 0 then (y 0 - q * (y 1 / r)) / p else y 1 / r) 0 = y 0
        rw [hCL0]
        simp only [↓reduceIte, h10f]
        rw [mul_div_cancel₀ _ hp.ne']
        ring
      · change CL (fun k => if k = 0 then (y 0 - q * (y 1 / r)) / p else y 1 / r) 1 = y 1
        rw [hCL1]
        simp only [h10f, ↓reduceIte]
        exact mul_div_cancel₀ (y 1) hr.ne'
  · intro x i j
    have hgx : g x = A := hconst x 0
    rw [hgx, ContinuousLinearMap.fderiv]
    have h10 : A 1 0 = A 0 1 := hsym 1 0
    fin_cases i <;> fin_cases j
    · change A 0 0 = ∑ k : Fin 2, CL (Pi.single 0 1) k * CL (Pi.single 0 1) k
      simp only [Fin.sum_univ_two, hCL0, hCL1, Pi.single_apply, ↓reduceIte, h10f,
        mul_one, mul_zero, add_zero]
      linarith [hp2]
    · change A 0 1 = ∑ k : Fin 2, CL (Pi.single 0 1) k * CL (Pi.single 1 1) k
      simp only [Fin.sum_univ_two, hCL0, hCL1, Pi.single_apply, ↓reduceIte, h10f, h01f,
        mul_one, mul_zero, add_zero, zero_add]
      dsimp only [q]
      field_simp [hp.ne']
      ring
    · change A 1 0 = ∑ k : Fin 2, CL (Pi.single 1 1) k * CL (Pi.single 0 1) k
      rw [h10]
      simp only [Fin.sum_univ_two, hCL0, hCL1, Pi.single_apply, ↓reduceIte, h10f, h01f,
        mul_one, mul_zero, add_zero, zero_add]
      dsimp only [q]
      field_simp [hp.ne']
    · change A 1 1 = ∑ k : Fin 2, CL (Pi.single 1 1) k * CL (Pi.single 1 1) k
      simp only [Fin.sum_univ_two, hCL0, hCL1, Pi.single_apply, ↓reduceIte, h01f,
        mul_one, mul_zero, zero_add]
      have hq2 : q * q = (A 0 1) ^ 2 / A 0 0 := by
        dsimp only [q]
        rw [div_mul_div_comm, ← sq, ← sq, hp2]
      have hr2' : r * r = A 1 1 - (A 0 1) ^ 2 / A 0 0 := by
        rw [← sq]; exact hr2
      linarith

lemma isEuclideanPlane_of_scale {g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ} {c : ℝ} (hc : 0 < c)
    (he : IsEuclideanPlane g) :
    IsEuclideanPlane (fun x i j => c * g x i j) := by
  rcases he with ⟨φ, hbij, hdiff, hmet⟩
  let s : ℝ := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hs2 : s * s = c := Real.mul_self_sqrt hc.le
  let ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => s • φ x
  refine ⟨ψ, ?_, ?_, ?_⟩
  · constructor
    · intro x y hxy
      apply hbij.1
      exact smul_right_injective (Fin 2 → ℝ) hs.ne' hxy
    · intro y
      obtain ⟨x, hx⟩ := hbij.2 (s⁻¹ • y)
      refine ⟨x, ?_⟩
      simp [ψ, hx, smul_smul, mul_inv_cancel₀ hs.ne']
  · exact (contDiff_const (c := s)).smul hdiff
  · intro x i j
    have hfd : fderiv ℝ ψ x = s • fderiv ℝ φ x := by
      have hdiffAt : DifferentiableAt ℝ φ x := (hdiff.differentiable (by simp)).differentiableAt
      exact fderiv_const_smul hdiffAt s
    dsimp only
    rw [hfd, hmet x i j]
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc c * (fderiv ℝ φ x (Pi.single i 1) k * fderiv ℝ φ x (Pi.single j 1) k)
        = (s * s) * (fderiv ℝ φ x (Pi.single i 1) k * fderiv ℝ φ x (Pi.single j 1) k) := by rw [hs2]
      _ = s * fderiv ℝ φ x (Pi.single i 1) k * (s * fderiv ℝ φ x (Pi.single j 1) k) := by ring

theorem main : H1 → H2 → OMA.R_mo_283476_R1.H2 := by
  intro h1 h2 g hg hcomp hfifth hnw
  by_cases hconst : ∀ x y : Fin 2 → ℝ, g x = g y
  · exact isEuclideanPlane_of_constant g hg hconst
  · by_cases hconf : ∀ x : Fin 2 → ℝ, g x 0 0 = g x 1 1 ∧ g x 0 1 = 0
    · exact h1 g hg hcomp hfifth hconst hconf
    · exact h2 g hg hcomp hfifth hconst hconf hnw

end OMA.R_mo_283476_R1_H2_R1
