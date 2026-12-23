import OMAStatements.S_mo_294004

open OMA.S_mo_294004
open Matrix Real
open scoped Matrix

namespace OMA.P_mo_294004

lemma outer_mul {n : ℕ} (a b c d : V n) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

lemma projector {n : ℕ} (a b : V n) (ha : a ⬝ᵥ a = 1)
    (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    minors a b * (minors a b).transpose = vecMulVec a a + vecMulVec b b := by
  have hba : b ⬝ᵥ a = 0 := by rwa [dotProduct_comm]
  simp [minors, Matrix.transpose_sub, transpose_vecMulVec, mul_sub, sub_mul,
    outer_mul, ha, hb, hab, hba]

lemma weight (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < π / 2) :
    angleWeight (cos θ ^ 2) * cos θ = θ / sin θ := by
  have hp : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hsq : 1 - cos θ ^ 2 = sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  unfold angleWeight
  rw [sqrt_sq hp.le, arccos_cos h0 (by linarith [pi_pos]), hsq, sqrt_sq hs]
  by_cases h : sin θ = 0
  · simp [h]
  · field_simp

lemma deriv_column {n : ℕ} (θ : ℝ) (a b : V n) (i : Fin n) :
    HasDerivAt (fun t => column θ t a b i)
      (θ / sin θ * (b i - cos θ * a i)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => t * θ) θ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const θ
  have hc := (Real.hasDerivAt_cos (0 * θ)).comp 0 ht
  have hs := (Real.hasDerivAt_sin (0 * θ)).comp 0 ht
  simpa [column, Function.comp_def, Pi.add_def] using
    (hc.mul_const (a i)).add ((hs.div_const (sin θ)).mul_const (b i - cos θ * a i))

end OMA.P_mo_294004

open OMA.P_mo_294004

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_294004.main := by
  intro n F i j
  have hyx : F.y ⬝ᵥ F.x = 0 := by rw [dotProduct_comm, F.xy]
  have hvu : F.v ⬝ᵥ F.u = 0 := by rw [dotProduct_comm, F.uv]
  have hux : F.u ⬝ᵥ F.x = cos F.α := by rw [dotProduct_comm, F.xu]
  have hvy : F.v ⬝ᵥ F.y = cos F.β := by rw [dotProduct_comm, F.yv]
  have hvx : F.v ⬝ᵥ F.x = 0 := by rw [dotProduct_comm, F.xv]
  have huy : F.u ⬝ᵥ F.y = 0 := by rw [dotProduct_comm, F.yu]
  have ha : F.α < π / 2 := lt_of_le_of_lt F.angle_order F.angle_short
  have hb : 0 ≤ F.β := le_trans F.angle_zero F.angle_order
  have hca : 0 < cos F.α := cos_pos_of_mem_Ioo ⟨by linarith [F.angle_zero, pi_pos], ha⟩
  have hcb : 0 < cos F.β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], F.angle_short⟩
  have hcos := cos_le_cos_of_nonneg_of_le_pi F.angle_zero (by linarith [F.angle_short, pi_pos]) F.angle_order
  have horder : cos F.β ^ 2 ≤ cos F.α ^ 2 := by nlinarith
  let T : M n := cos F.α • vecMulVec F.x F.u + cos F.β • vecMulVec F.y F.v
  have hT : (vecMulVec F.x F.x + vecMulVec F.y F.y) *
      (vecMulVec F.u F.u + vecMulVec F.v F.v) = T := by
    simp [T, add_mul, mul_add, outer_mul, F.xu, F.xv, F.yu, F.yv]
  have htr : T.trace = cos F.α ^ 2 + cos F.β ^ 2 := by
    simp [T, trace_vecMulVec, F.xu, F.yv, pow_two, smul_eq_mul]
  have ht2 : T*T = cos F.α ^ 3 • vecMulVec F.x F.u +
      cos F.β ^ 3 • vecMulVec F.y F.v := by
    simp only [T, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, outer_mul,
      hux, hvy, huy, hvx]
    ext a b
    simp [vecMulVec_apply, smul_eq_mul]
    ring
  have httr : (T*T).trace = cos F.α ^ 4 + cos F.β ^ 4 := by
    rw [ht2]
    simp [trace_vecMulVec, F.xu, F.yv, smul_eq_mul]
    ring
  have hd : sqrt (2*(T*T).trace - T.trace^2) = cos F.α ^ 2 - cos F.β ^ 2 := by
    rw [htr, httr, show 2*(cos F.α^4 + cos F.β^4) - (cos F.α^2 + cos F.β^2)^2 =
      (cos F.α^2 - cos F.β^2)^2 by ring, sqrt_sq (sub_nonneg.mpr horder)]
  have hz : (T.trace + sqrt (2*(T*T).trace - T.trace^2))/2 = cos F.α^2 := by
    rw [hd, htr] <;> ring
  have hw : (T.trace - sqrt (2*(T*T).trace - T.trace^2))/2 = cos F.β^2 := by
    rw [hd, htr] <;> ring
  let A := minors F.x F.y
  let wa := angleWeight (cos F.α^2)
  let wb := angleWeight (cos F.β^2)
  let m := (wa-wb)/(cos F.α^2-cos F.β^2)
  have hinterp : wa + m * (cos F.β^2-cos F.α^2) = wb := by
    by_cases h : cos F.α^2 = cos F.β^2
    · have hh : wa = wb := by simp [wa, wb, h]
      simp [m, h, hh]
    · dsimp [m]
      field_simp [sub_ne_zero.mpr h]
      <;> ring
  have hTA : T*A = cos F.α^2 • vecMulVec F.x F.y -
      cos F.β^2 • vecMulVec F.y F.x := by
    simp only [T, A, minors, add_mul, mul_sub, Matrix.smul_mul, outer_mul, hux, hvy, huy, hvx]
    ext a b
    simp [vecMulVec_apply, smul_eq_mul]
    ring
  have hW : wa • A + m • (T*A - cos F.α^2 • A) =
      wa • vecMulVec F.x F.y - wb • vecMulVec F.y F.x := by
    rw [hTA]
    ext a b
    simp only [A, minors, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
    linear_combination -(F.y a * F.x b) * hinterp
  have hwa : wa * cos F.α = F.α / sin F.α := weight _ F.angle_zero ha
  have hwb : wb * cos F.β = F.β / sin F.β := weight _ hb F.angle_short
  have hK : (vecMulVec F.u F.u + vecMulVec F.v F.v - T) *
      (wa • vecMulVec F.x F.y - wb • vecMulVec F.y F.x) =
      (F.α / sin F.α) • (vecMulVec F.u F.y - cos F.α • vecMulVec F.x F.y) -
      (F.β / sin F.β) • (vecMulVec F.v F.x - cos F.β • vecMulVec F.y F.x) := by
    simp only [T, add_mul, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      outer_mul, hux, hvy, huy, hvx]
    ext a b
    simp [vecMulVec_apply, smul_eq_mul]
    rw [← hwa, ← hwb]
    ring
  have D := ((deriv_column F.α F.x F.u i).mul (deriv_column F.β F.y F.v j)).sub
    ((deriv_column F.β F.y F.v i).mul (deriv_column F.α F.x F.u j))
  simp only [column, zero_mul, cos_zero, sin_zero, zero_div, one_mul, zero_add, mul_zero, add_zero] at D
  unfold endpointVelocity
  simp only [projector _ _ F.xx F.yy F.xy, projector _ _ F.uu F.vv F.uv, hT, hz, hw]
  change HasDerivAt _ ((((vecMulVec F.u F.u + vecMulVec F.v F.v - T) *
    (wa • A + m • (T*A - cos F.α^2 • A))) - ((vecMulVec F.u F.u + vecMulVec F.v F.v - T) *
    (wa • A + m • (T*A - cos F.α^2 • A))).transpose) i j) 0
  rw [hW, hK]

  have hval :
      (((F.α / sin F.α) • (vecMulVec F.u F.y - cos F.α • vecMulVec F.x F.y) -
      (F.β / sin F.β) • (vecMulVec F.v F.x - cos F.β • vecMulVec F.y F.x)) -
      ((F.α / sin F.α) • (vecMulVec F.u F.y - cos F.α • vecMulVec F.x F.y) -
      (F.β / sin F.β) • (vecMulVec F.v F.x - cos F.β • vecMulVec F.y F.x)).transpose) i j =
      F.α / sin F.α * (F.u i - cos F.α * F.x i) * F.y j +
      F.x i * (F.β / sin F.β * (F.v j - cos F.β * F.y j)) -
      (F.β / sin F.β * (F.v i - cos F.β * F.y i) * F.x j +
      F.y i * (F.α / sin F.α * (F.u j - cos F.α * F.x j))) := by
    simp [Matrix.transpose_apply, vecMulVec_apply, smul_eq_mul]
    ring
  rw [hval]
  simpa [minors, column, vecMulVec_apply, Pi.mul_def, Pi.sub_def] using D
