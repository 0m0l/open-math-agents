import OMAStatements.S_mo_486632
import Mathlib.Tactic

namespace OMA.P_mo_486632

open OMA.S_mo_486632
open Real

/-- Horizontal distance from the base point at horizontal parameter `s`. -/
private noncomputable def radius (s : ℝ) : ℝ :=
  arcosh (√10 * cosh s)

/-- Horizontal unit directions in terms of their slopes along the geodesic. -/
private noncomputable def horizontalCos (s : ℝ) : ℝ :=
  (9 + tanh (-10) * tanh s) / (√(9 + tanh (-10) ^ 2) * √(9 + tanh s ^ 2))

private noncomputable def angleCos (t : ℝ) : ℝ :=
  (radius (-10) * radius (t - 10) * horizontalCos (t - 10) + (path t).z) /
    (√(radius (-10) ^ 2 + 1) * √(radius (t - 10) ^ 2 + (path t).z ^ 2))

private theorem plane_norm (s : ℝ) :
    √(sinh s ^ 2 + (3 * cosh s) ^ 2) = cosh s * √(9 + tanh s ^ 2) := by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (cosh_pos s).le (sqrt_nonneg _))).mp
  rw [sq_sqrt (by positivity), mul_pow (cosh s) (√(9 + tanh s ^ 2)) 2,
    sq_sqrt (by positivity), tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos s).ne']
  ring

private theorem horizontalCos_path (t : ℝ) :
    horizontalCosAtOrigin (path 0) (path t) = horizontalCos (t - 10) := by
  simp only [horizontalCosAtOrigin, horizontalCos, path, zero_sub, plane_norm]
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh (x := t - 10)]
  have h₀ : cosh (-10 : ℝ) ≠ 0 := (cosh_pos _).ne'
  have ht : cosh (t - 10) ≠ 0 := (cosh_pos _).ne'
  field_simp [h₀, ht]
  ring

private theorem cosine_path (t : ℝ) : cosineAtOrigin (path 0) (path t) = angleCos t := by
  unfold cosineAtOrigin angleCos
  rw [horizontalCos_path]
  simp [path, radius]

private theorem c_sq : (√(10 : ℝ)) ^ 2 = 10 := sq_sqrt (by norm_num)

private theorem c_one : 1 ≤ √(10 : ℝ) := by
  rw [← sq_le_sq₀ (by norm_num) (sqrt_nonneg _), c_sq]
  norm_num

private theorem speed_pos : 0 < speed := by unfold speed; positivity

private theorem radius_cosh (s : ℝ) : cosh (radius s) = √10 * cosh s := by
  apply cosh_arcosh
  exact one_le_mul_of_one_le_of_one_le c_one (one_le_cosh s)

private theorem radius_nonneg (s : ℝ) : 0 ≤ radius s :=
  arcosh_nonneg (one_le_mul_of_one_le_of_one_le c_one (one_le_cosh s))

private theorem radius_lower (s : ℝ) : |s| ≤ radius s := by
  rw [← abs_of_nonneg (radius_nonneg s), ← cosh_le_cosh, radius_cosh]
  exact le_mul_of_one_le_left (cosh_pos s).le c_one

private theorem radius_upper (s : ℝ) : radius s ≤ |s| + 3 := by
  rw [← abs_of_nonneg (radius_nonneg s), ← abs_of_nonneg (show 0 ≤ |s| + 3 by positivity),
    ← cosh_le_cosh, radius_cosh]
  have hc : √(10 : ℝ) ≤ cosh 3 := by
    rw [← sq_le_sq₀ (sqrt_nonneg _) (cosh_pos _).le, c_sq, cosh_sq]
    have hs : (3 : ℝ) ≤ sinh 3 := self_le_sinh_iff.mpr (by norm_num)
    nlinarith
  rw [cosh_add, cosh_abs]
  calc
    √10 * cosh s ≤ cosh s * cosh 3 := by
      rw [mul_comm (√(10 : ℝ))]
      exact mul_le_mul_of_nonneg_left hc (cosh_pos _).le
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg
      (sinh_nonneg_iff.mpr (abs_nonneg _)) (sinh_nonneg_iff.mpr (by norm_num)))

private theorem radius_approach (t : ℝ) (ht : 0 ≤ t) : radius (-10) ≤ radius (t - 10) + t := by
  have hs (s : ℝ) : √10 * |sinh s| ≤ sinh (radius s) := by
    rw [← sq_le_sq₀ (by positivity) (sinh_nonneg_iff.mpr (radius_nonneg s)),
      mul_pow, c_sq, sq_abs, sinh_sq, sinh_sq, radius_cosh, mul_pow, c_sq, cosh_sq]
    linarith
  rw [← abs_of_nonneg (radius_nonneg (-10)),
    ← abs_of_nonneg (add_nonneg (radius_nonneg _) ht), ← cosh_le_cosh, radius_cosh, cosh_add,
    radius_cosh]
  calc
    √10 * cosh (-10) = √10 * cosh ((t - 10) - t) := by
      rw [show t - 10 - t = -10 by ring]
    _ = √10 * cosh (t - 10) * cosh t + (-(√10 * sinh (t - 10))) * sinh t := by
      rw [cosh_sub (x := t - 10) (y := t)]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_trans (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (sqrt_nonneg _))
        (hs (t - 10))) (sinh_nonneg_iff.mpr ht))

private theorem path_hyperboloid (t : ℝ) : onHyperboloid (path t) := by
  unfold onHyperboloid path
  refine ⟨mul_pos (by positivity) (cosh_pos _), ?_⟩
  dsimp
  rw [mul_pow, c_sq, mul_pow]
  nlinarith [cosh_sq_sub_sinh_sq (t - 10)]

private theorem path_distance (s t : ℝ) :
    productDistance (path s) (path t) = speed * |s - t| := by
  have hc :
      (√10 * cosh (s - 10)) * (√10 * cosh (t - 10)) -
        sinh (s - 10) * sinh (t - 10) - (3 * cosh (s - 10)) * (3 * cosh (t - 10)) =
        cosh (s - t) := by
    have hdiff : cosh (s - t) = cosh (s - 10) * cosh (t - 10) -
        sinh (s - 10) * sinh (t - 10) :=
      (congrArg cosh (show s - t = (s - 10) - (t - 10) by ring)).trans (cosh_sub (s - 10) (t - 10))
    rw [hdiff]
    linear_combination (cosh (s - 10) * cosh (t - 10)) * c_sq
  unfold productDistance path
  dsimp
  rw [hc, ← cosh_abs, arcosh_cosh (abs_nonneg _), sq_abs]
  rw [show (s - t) ^ 2 + (1 + 100 * s - (1 + 100 * t)) ^ 2 =
    10001 * (s - t) ^ 2 by ring, sqrt_mul (by norm_num), sqrt_sq_eq_abs]
  rfl

private theorem ray_distance (s t : ℝ) :
    productDistance (ray s) (ray t) = |s - t| := by
  unfold ray
  rw [path_distance, ← sub_div, abs_div, abs_of_pos speed_pos, mul_div_cancel₀]
  exact speed_pos.ne'

private theorem origin_distance (t : ℝ) :
    productDistance origin (path t) = √(radius (t - 10) ^ 2 + (1 + 100 * t) ^ 2) := by
  simp only [productDistance, origin, path, radius, one_mul, zero_mul, sub_zero, zero_sub, neg_sq]

private theorem nearest_on_path (t : ℝ) (ht : 0 ≤ t) :
    productDistance origin (path 0) ≤ productDistance origin (path t) := by
  rw [origin_distance, origin_distance]
  apply sqrt_le_sqrt
  have hpre := radius_approach t ht
  have h0 := radius_nonneg (-10)
  have h0upper := radius_upper (-10)
  norm_num at h0upper
  have hsq : radius (-10) ^ 2 ≤ radius (t - 10) ^ 2 + 2 * radius (-10) * t := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hpre), sq_nonneg (radius (t - 10) - radius (-10))]
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr h0upper) ht, sq_nonneg t]

private theorem horizontal_bounds (s : ℝ) : (4 / 5 : ℝ) ≤ horizontalCos s ∧ horizontalCos s ≤ 1 := by
  let a := tanh (-10 : ℝ)
  let b := tanh s
  let A := √(9 + a ^ 2)
  let B := √(9 + b ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : |a| ≤ 1 := (abs_tanh_lt_one _).le
  have hb : |b| ≤ 1 := (abs_tanh_lt_one _).le
  have hab : |a * b| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul ha hb (abs_nonneg b) (show (0 : ℝ) ≤ 1 by norm_num)
  have hn : 8 ≤ 9 + a * b := by linarith [neg_le_of_abs_le hab]
  have ha2 : a ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hb2 : b ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hd : A * B ≤ 10 := calc
    A * B ≤ √10 * √10 :=
      mul_le_mul (sqrt_le_sqrt (by linarith)) (sqrt_le_sqrt (by linarith)) hB.le (sqrt_nonneg _)
    _ = 10 := by nlinarith [c_sq]
  have hd2 : (9 + a * b) ^ 2 ≤ (A * B) ^ 2 := by
    dsimp [A, B]
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a - b)]
  change 4 / 5 ≤ (9 + a * b) / (A * B) ∧ (9 + a * b) / (A * B) ≤ 1
  constructor
  · rw [le_div_iff₀ (mul_pos hA hB)]
    linarith
  · rw [div_le_iff₀ (mul_pos hA hB), one_mul]
    exact (sq_le_sq₀ (by linarith) (mul_pos hA hB).le).mp hd2

private noncomputable def scaledCos (t : ℝ) : ℝ :=
  (radius (-10) * radius (t - 10) * horizontalCos (t - 10) + (path t).z) /
    √(radius (t - 10) ^ 2 + (path t).z ^ 2)

private theorem angleCos_scaled (t : ℝ) :
    angleCos t = scaledCos t / √(radius (-10) ^ 2 + 1) := by
  unfold angleCos scaledCos
  rw [div_div, mul_comm (√(radius (-10) ^ 2 + 1))]

private theorem angleCos_range (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ angleCos t ∧ angleCos t ≤ 1 := by
  let r₀ := radius (-10)
  let r := radius (t - 10)
  let z := (path t).z
  let c := horizontalCos (t - 10)
  let L := √(r₀ ^ 2 + 1)
  let D := √(r ^ 2 + z ^ 2)
  have hz : 0 < z := by dsimp [z, path]; linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hc := horizontal_bounds (t - 10)
  have hr : 0 ≤ r := radius_nonneg _
  have hr₀ : 0 ≤ r₀ := radius_nonneg _
  have hn : 0 ≤ r₀ * r * c + z :=
    add_nonneg (mul_nonneg (mul_nonneg hr₀ hr) (by dsimp [c]; linarith [hc.1])) hz.le
  change 0 ≤ (r₀ * r * c + z) / (L * D) ∧ (r₀ * r * c + z) / (L * D) ≤ 1
  refine ⟨div_nonneg hn (mul_pos hL hD).le, ?_⟩
  rw [div_le_iff₀ (mul_pos hL hD), one_mul]
  calc
    _ ≤ r₀ * r + z := add_le_add (mul_le_of_le_one_right (mul_nonneg hr₀ hr) hc.2) le_rfl
    _ ≤ L * D := by
      apply (sq_le_sq₀ (by positivity) (mul_pos hL hD).le).mp
      dsimp [L, D]
      rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (r₀ * z - r)]

private theorem cosine_increase : angleCos 20 < angleCos 100 := by
  let r₀ := radius (-10)
  let cut := 1 + 13 * r₀ / 2000
  have hr₀ : 0 ≤ r₀ := radius_nonneg _
  have hr₀low : 10 ≤ r₀ := by simpa using radius_lower (-10)
  have hcut : 0 ≤ cut := by dsimp [cut]; positivity
  have h20 : scaledCos 20 ≤ cut := by
    have hr := radius_upper 10
    norm_num at hr
    have hD : (2000 : ℝ) ≤ √(radius 10 ^ 2 + 2001 ^ 2) := by
      apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
      rw [sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (radius 10)]
    have hD' : (2001 : ℝ) ≤ √(radius 10 ^ 2 + 2001 ^ 2) := by
      apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
      rw [sq_sqrt (by positivity)]
      linarith [sq_nonneg (radius 10)]
    have hn : r₀ * radius 10 * horizontalCos 10 ≤ 13 * r₀ := calc
      _ ≤ r₀ * radius 10 :=
        mul_le_of_le_one_right (mul_nonneg hr₀ (radius_nonneg _)) (horizontal_bounds _).2
      _ ≤ _ := by rw [mul_comm (13 : ℝ)]; exact mul_le_mul_of_nonneg_left hr hr₀
    unfold scaledCos
    rw [show (20 : ℝ) - 10 = 10 by norm_num, show (path 20).z = 2001 by norm_num [path]]
    change (r₀ * radius 10 * horizontalCos 10 + 2001) / √(radius 10 ^ 2 + 2001 ^ 2) ≤ cut
    rw [div_le_iff₀ (by positivity)]
    have hscaled := mul_le_mul_of_nonneg_left hD (show 0 ≤ 13 * r₀ / 2000 by positivity)
    dsimp [cut]
    calc
      _ ≤ 13 * r₀ + 2001 := add_le_add hn le_rfl
      _ = (13 * r₀ / 2000) * 2000 + 2001 := by ring
      _ ≤ (13 * r₀ / 2000) * √(radius 10 ^ 2 + 2001 ^ 2) +
          √(radius 10 ^ 2 + 2001 ^ 2) := add_le_add hscaled hD'
      _ = _ := by ring
  have h100 : cut < scaledCos 100 := by
    have hlow : 90 ≤ radius 90 := by simpa using radius_lower 90
    have hhigh := radius_upper 90
    norm_num at hhigh
    have hs : radius 90 ^ 2 ≤ (93 : ℝ) ^ 2 :=
      (sq_le_sq₀ (radius_nonneg _) (by norm_num)).mpr hhigh
    have hD : √(radius 90 ^ 2 + 10001 ^ 2) ≤ (10002 : ℝ) := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by norm_num)).mp
      rw [sq_sqrt (by positivity)]
      linarith
    have hn : 72 * r₀ ≤ r₀ * radius 90 * horizontalCos 90 := calc
      _ = (r₀ * 90) * (4 / 5) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hlow hr₀) (horizontal_bounds _).1
        (by norm_num) (mul_nonneg hr₀ (radius_nonneg _))
    unfold scaledCos
    rw [show (100 : ℝ) - 10 = 90 by norm_num, show (path 100).z = 10001 by norm_num [path]]
    change cut < (r₀ * radius 90 * horizontalCos 90 + 10001) / √(radius 90 ^ 2 + 10001 ^ 2)
    rw [lt_div_iff₀ (by positivity)]
    have hscaled := mul_le_mul_of_nonneg_left hD hcut
    dsimp [cut] at hscaled ⊢
    nlinarith only [hscaled, hn, hr₀low]
  rw [angleCos_scaled, angleCos_scaled]
  exact div_lt_div_of_pos_right (h20.trans_lt h100) (by positivity)

end OMA.P_mo_486632

open OMA.S_mo_486632 OMA.P_mo_486632 in
theorem OMA.solution : type_of% @OMA.S_mo_486632.main := by
  refine ⟨by norm_num [onHyperboloid, origin], fun t ↦ path_hyperboloid (t / speed),
    ray_distance, ?_, ?_, 20 * speed, 100 * speed, mul_pos (by norm_num) speed_pos, ?_, ?_⟩
  · simp only [ray, zero_div, origin_distance]
    norm_num
    positivity
  · intro t ht
    simpa only [ray, zero_div] using nearest_on_path (t / speed) (div_nonneg ht speed_pos.le)
  · exact mul_lt_mul_of_pos_right (by norm_num) speed_pos
  · unfold viewingAngle
    simp only [ray, zero_div, mul_div_cancel_right₀ _ speed_pos.ne', cosine_path]
    exact Real.arccos_lt_arccos (by linarith [(angleCos_range 20 (by norm_num)).1])
      cosine_increase (angleCos_range 100 (by norm_num)).2
