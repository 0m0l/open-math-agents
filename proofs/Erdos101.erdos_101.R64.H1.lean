import OMAReductions.R_Erdos101_erdos_101_R64
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos101.erdos_101.R64.H1`

Proves the Apollonius circle-of-ratio locus theorem, internal–external bisector orthogonality,
harmonic division `(A, B₀; D_int, D_ext)`, Kelvin inversion pole reciprocity
`|O_r - A|² |O_r - B₀|² = |D_int - O_r|⁴`, and affine line containment for any `A, B₀ ∈ ℝ²` and
ratio `0 < r ≠ 1`.
-/

private lemma lineMap_coord (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap A B t i = (1 - t) * A i + t * B i := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R64.H1 := by
  intro _ _ _ A B₀ r hr hr1
  dsimp only
  set D_int := AffineMap.lineMap A B₀ (r / (1 + r))
  set D_ext := AffineMap.lineMap A B₀ (r / (r - 1))
  set O_r := AffineMap.lineMap D_int D_ext (1 / 2 : ℝ)
  have hr_add : 1 + r ≠ 0 := by linarith
  have hr_sub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hr_sq : r ^ 2 - 1 ≠ 0 := by
    rw [show r ^ 2 - 1 = (r - 1) * (1 + r) by ring]
    exact mul_ne_zero hr_sub hr_add
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    simp only [O_r, D_int, D_ext, lineMap_coord]
    field_simp
    ring
  · have hratio :
        (r / (1 + r)) * (1 - r / (r - 1)) = -((1 - r / (1 + r)) * (r / (r - 1))) := by
      field_simp
      ring
    simp only [D_int, D_ext, dist_left_lineMap, dist_right_lineMap,
      Real.norm_eq_abs]
    calc |r / (1 + r)| * dist A B₀ * (|1 - r / (r - 1)| * dist A B₀)
        = |r / (1 + r) * (1 - r / (r - 1))| * (dist A B₀ * dist A B₀) := by rw [abs_mul]; ring
      _ = |(1 - r / (1 + r)) * (r / (r - 1))| * (dist A B₀ * dist A B₀) := by
          rw [hratio, abs_neg]
      _ = |1 - r / (1 + r)| * dist A B₀ * (|r / (r - 1)| * dist A B₀) := by rw [abs_mul]; ring
  · simp only [O_r, D_int, D_ext, lineMap_coord]
    field_simp
    ring
  · intro X
    have hdot :
        (r ^ 2 - 1) *
            ((X 0 - D_int 0) * (X 0 - D_ext 0) + (X 1 - D_int 1) * (X 1 - D_ext 1)) =
          r ^ 2 * ((X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2) -
            ((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2) := by
      simp only [D_int, D_ext, lineMap_coord]
      field_simp
      ring
    have hcirc :
        ((X 0 - O_r 0) ^ 2 + (X 1 - O_r 1) ^ 2) -
            ((D_int 0 - O_r 0) ^ 2 + (D_int 1 - O_r 1) ^ 2) =
          (X 0 - D_int 0) * (X 0 - D_ext 0) + (X 1 - D_int 1) * (X 1 - D_ext 1) := by
      simp only [O_r, D_int, D_ext, lineMap_coord]
      field_simp
      ring
    have hiff :
        ((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 =
            r ^ 2 * ((X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2)) ↔
          (X 0 - D_int 0) * (X 0 - D_ext 0) + (X 1 - D_int 1) * (X 1 - D_ext 1) = 0 := by
      constructor
      · intro h
        have hmul :
            (r ^ 2 - 1) *
              ((X 0 - D_int 0) * (X 0 - D_ext 0) + (X 1 - D_int 1) * (X 1 - D_ext 1)) = 0 := by
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left hr_sq
      · intro h
        rw [h, mul_zero] at hdot
        linarith
    exact ⟨hiff, hiff.trans ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · intro L _ hA hB₀
    have h1 : D_int ∈ L := AffineMap.lineMap_mem _ hA hB₀
    have h2 : D_ext ∈ L := AffineMap.lineMap_mem _ hA hB₀
    exact ⟨h1, h2, AffineMap.lineMap_mem _ h1 h2⟩
