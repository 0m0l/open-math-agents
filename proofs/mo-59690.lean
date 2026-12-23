import OMAStatements.S_mo_59690
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_59690.main := by
  intro N hN
  rintro ⟨C, hC⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (0 : ℝ) < 4 / (N : ℝ) := by positivity
  generalize hsdef : 4 / (N : ℝ) = s at hC hs
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := default
  have hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ : EuclideanSpace ℝ (Fin N) → ℝ) := φ.contDiff
  have hφc : HasCompactSupport (φ : EuclideanSpace ℝ (Fin N) → ℝ) := φ.hasCompactSupport
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])
  -- the two integrals for the bump
  have hApos : 0 < ∫ x, |φ x| ^ (2 + s) := by
    have hcont : Continuous (fun x => |φ x| ^ (2 + s)) :=
      (continuous_abs.comp φ.continuous).rpow_const (fun x => Or.inr (by linarith))
    have hcomp : HasCompactSupport (fun x => |φ x| ^ (2 + s)) := by
      have h := hφc.comp_left (g := fun t : ℝ => |t| ^ (2 + s))
        (by simp [Real.zero_rpow (by linarith : (2 + s) ≠ 0)])
      exact h
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp
      (fun x => Real.rpow_nonneg (abs_nonneg _) _) (x := 0) ?_
    simp [hφ0]
  generalize hA : ∫ x, |φ x| ^ (2 + s) = A at hApos
  generalize hB : ∫ x, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ 2 = B
  -- scaling
  have hscale : ∀ t : ℝ, 0 < t → t ^ (2 + s) * A ≤ C * (t ^ 2 * B) := by
    intro t ht
    have h := hC (fun x => t * φ x) (contDiff_const.mul hφs) (hφc.mul_left (f := fun _ => t))
    have h1 : ∫ x, |t * φ x| ^ (2 + s) = t ^ (2 + s) * A := by
      rw [← hA, ← integral_const_mul]
      congr 1
      ext x
      rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
    have h2 : ∫ x, ‖fderiv ℝ (fun x => t * φ x) x‖ ^ 2 = t ^ 2 * B := by
      rw [← hB, ← integral_const_mul]
      congr 1
      ext x
      rw [fderiv_const_mul (φ.contDiff (n := 1)).differentiable_one.differentiableAt, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      ring
    rw [h1, h2] at h
    exact h
  -- choose t
  set K := C * B with hK
  have hbase : 0 < |K| / A + 1 := by positivity
  set t := (|K| / A + 1) ^ s⁻¹ with ht
  have htpos : 0 < t := Real.rpow_pos_of_pos hbase _
  have hts : t ^ s = |K| / A + 1 := Real.rpow_inv_rpow hbase.le hs.ne'
  have h := hscale t htpos
  rw [Real.rpow_add htpos, Real.rpow_two, hts] at h
  have ht2 : 0 < t ^ 2 := by positivity
  have h3 : t ^ 2 * ((|K| / A + 1) * A) ≤ t ^ 2 * K := by
    calc t ^ 2 * ((|K| / A + 1) * A) = t ^ 2 * (|K| / A + 1) * A := by ring
      _ ≤ C * (t ^ 2 * B) := h
      _ = t ^ 2 * K := by rw [hK]; ring
  have h4 := le_of_mul_le_mul_left h3 ht2
  have h5 : (|K| / A + 1) * A = |K| + A := by field_simp
  rw [h5] at h4
  have := le_abs_self K
  linarith
