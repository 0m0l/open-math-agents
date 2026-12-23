import OMAStatements.S_mo_471711
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x y z X Y Z hx hy hX hY ha hb u v w
  let t := -(y⁻¹ * x * u + y⁻¹ * z)
  have hu : (Y⁻¹ * X - y⁻¹ * x) * u = -(Y⁻¹ * Z - y⁻¹ * z) := by
    dsimp [u]
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have h1 : x * u + y * t + z = 0 := by
    simp [t, mul_add, ← mul_assoc, hy]
  have h2' : Y⁻¹ * X * u + t + Y⁻¹ * Z = 0 := by
    dsimp [t]
    rw [sub_mul] at hu
    linear_combination (norm := abel) hu 
  have h2 := congrArg (Y * ·) h2'
  simp [mul_add, ← mul_assoc, hY] at h2
  have p := congrArg (x⁻¹ * ·) h1
  have q := congrArg (X⁻¹ * ·) h2
  simp [mul_add, ← mul_assoc, hx] at p
  simp [mul_add, ← mul_assoc, hX] at q
  have ht : (X⁻¹ * Y - x⁻¹ * y) * t = -(X⁻¹ * Z - x⁻¹ * z) := by
    rw [sub_mul]
    linear_combination (norm := abel) q - p
  have hv := congrArg ((X⁻¹ * Y - x⁻¹ * y)⁻¹ * ·) ht
  rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul, mul_neg] at hv
  change t = v at hv
  simpa [w, ← hv] using And.intro h1 h2
