import OMAStatements.S_mo_316034
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace OMA.Mo316034Proof

open OMA.S_mo_316034

private theorem scale (u v : Fin 3 → ℝ) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) :
    lambdaLen (c • u) (d • v) = Real.sqrt c * Real.sqrt d * lambdaLen u v := by
  have h : lorentz (c • u) (d • v) = (c * d) * lorentz u v := by
    simp only [lorentz, Pi.smul_apply, smul_eq_mul]
    ring
  unfold lambdaLen
  rw [h, Real.sqrt_mul (mul_nonneg hc.le hd.le), Real.sqrt_mul hc.le]

private theorem gram_det (k : Fin 4 → Fin 3 → ℝ) :
    (Matrix.of fun i j => lorentz (k i) (k j)).det = 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i => ![k i 0, -(k i 1), -(k i 2), 0]
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i => ![k i 0, k i 1, k i 2, 0]
  have h : A * B.transpose = Matrix.of fun i j => lorentz (k i) (k j) := by
    ext i j
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_succ, lorentz]
    ring
  rw [← h, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero 3 (fun _ => rfl), zero_mul]

private theorem symmetric (u v : Fin 3 → ℝ) : lorentz u v = lorentz v u := by
  unfold lorentz
  ring

private theorem det_formula (a b c d e f : ℝ) :
    (!![0, a, b, c; a, 0, d, e; b, d, 0, f; c, e, f, 0] :
        Matrix (Fin 4) (Fin 4) ℝ).det =
      (a * f + c * d - b * e) ^ 2 - 4 * a * f * c * d := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    show (1 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
    show (2 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
    show (3 : Fin 4).succAbove (2 : Fin 3) = 2 by decide]
  ring

private theorem squared (u v w z : Fin 3 → ℝ)
    (hu : isLightlike u) (hv : isLightlike v)
    (hw : isLightlike w) (hz : isLightlike z) :
    (lorentz u v * lorentz w z + lorentz u z * lorentz v w -
      lorentz u w * lorentz v z) ^ 2 =
      4 * lorentz u v * lorentz w z * lorentz u z * lorentz v w := by
  have h := gram_det ![u, v, w, z]
  have hm : (Matrix.of fun i j => lorentz (![u, v, w, z] i) (![u, v, w, z] j)) =
      !![0, lorentz u v, lorentz u w, lorentz u z;
        lorentz u v, 0, lorentz v w, lorentz v z;
        lorentz u w, lorentz v w, 0, lorentz w z;
        lorentz u z, lorentz v z, lorentz w z, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact hu | exact hv | exact hw | exact hz | apply symmetric
  rw [hm, det_formula] at h
  exact sub_eq_zero.mp h

end OMA.Mo316034Proof

open OMA.S_mo_316034 OMA.Mo316034Proof

theorem OMA.solution : type_of% @OMA.S_mo_316034.main := by
  refine ⟨?_, squared, ?_⟩
  · intro u v w z a b c d ha hb hc hd
    unfold crossRatio
    rw [scale u v a b ha hb, scale w z c d hc hd,
      scale u z a d ha hd, scale v w b c hb hc]
    let t := Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d
    have ht : t ≠ 0 := by
      exact ne_of_gt (mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr ha)
        (Real.sqrt_pos.mpr hb)) (Real.sqrt_pos.mpr hc)) (Real.sqrt_pos.mpr hd))
    have hn : Real.sqrt a * Real.sqrt b * lambdaLen u v *
        (Real.sqrt c * Real.sqrt d * lambdaLen w z) =
        t * (lambdaLen u v * lambdaLen w z) := by
      dsimp [t]
      ring
    have he : Real.sqrt a * Real.sqrt d * lambdaLen u z *
        (Real.sqrt b * Real.sqrt c * lambdaLen v w) =
        t * (lambdaLen u z * lambdaLen v w) := by
      dsimp [t]
      ring
    rw [hn, he, mul_div_mul_left _ _ ht]
  · intro u v w z hu hv hw hz huv hwz huz hvw huw hvz
    have h := squared u v w z hu hv hw hz
    unfold lambdaLen
    let a := Real.sqrt (lorentz u v)
    let b := Real.sqrt (lorentz w z)
    let c := Real.sqrt (lorentz u z)
    let d := Real.sqrt (lorentz v w)
    let e := Real.sqrt (lorentz u w)
    let f := Real.sqrt (lorentz v z)
    change (a * b + c * d - e * f) * (a * b - c * d + e * f) *
      (-a * b + c * d + e * f) * (a * b + c * d + e * f) = 0
    calc
      _ = 4 * a^2 * b^2 * c^2 * d^2 - (a^2 * b^2 + c^2 * d^2 - e^2 * f^2)^2 := by
        ring
      _ = 0 := by
        dsimp only [a, b, c, d, e, f]
        rw [Real.sq_sqrt huv, Real.sq_sqrt hwz, Real.sq_sqrt huz,
          Real.sq_sqrt hvw, Real.sq_sqrt huw, Real.sq_sqrt hvz, h, sub_self]
