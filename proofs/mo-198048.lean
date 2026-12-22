import OMAStatements.S_mo_198048
import Mathlib

open MeasureTheory Metric Polynomial Set
open scoped Pointwise
open OMA.S_mo_198048

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private abbrev ballR (r : ℝ) := closedBall (0 : Plane) r

private noncomputable def c : ℝ := vol (ballR 1)

private lemma bodyR {r : ℝ} (hr : 0 < r) : IsConvexBody (ballR r) := by
  exact ⟨isCompact_closedBall .., convex_closedBall .., ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩⟩

private lemma cpos : 0 < c := by
  exact ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' (measure_closedBall_lt_top ..).ne

private lemma sumR {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : ballR r + t • ballR 1 = ballR (r+t) := by
  unfold ballR
  rw [_root_.smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_nonneg ht, mul_one, closedBall_add_closedBall hr.le ht _ _, add_zero]

private lemma volR {r : ℝ} (hr : 0 < r) : vol (ballR r) = c*r^2 := by
  unfold vol c
  rw [Measure.addHaar_closedBall' volume 0 hr.le]
  simp [Plane, vol, ballR, finrank_euclideanSpace, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r), mul_comm]

private lemma wR {r : ℝ} (hr : 0 < r) : W 1 (ballR r) = c*r := by
  classical
  let p : Polynomial ℝ := C c * (C r + X)^2
  have hp : IsSteinerPolynomial (ballR r) p := by
    intro t ht
    rw [sumR hr ht, volR (by linarith)]
    simp [p]
  have he := Exists.intro p hp
  rw [W, dif_pos he]
  have eqp : Classical.choose he = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ici_infinite (0:ℝ)).mono
    intro t ht
    exact ((Classical.choose_spec he) t ht).symm.trans (hp t ht)
  rw [eqp]
  have hz : (C r ^ 2 : Polynomial ℝ).coeff 1 = 0 := by rw [← C_pow, coeff_C]; rfl
  simp [p, add_sq, mul_add, coeff_add, C_mul, Nat.choose, hz] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198048.main) := by
  intro h
  obtain ⟨f,hf,H⟩ := h 2 1 (by decide)
  have h1 := hf c cpos
  let r := c / f c + 1
  have hr : 0 < r := by dsimp [r]; linarith [div_pos cpos h1]
  let s := Real.sqrt (r^2+1)
  have hs : s^2 = r^2+1 := Real.sq_sqrt (by positivity)
  have hsr : r < s := by nlinarith [Real.sqrt_nonneg (r^2+1)]
  have hs0 := hr.trans hsr
  have hv : vol (ballR s) - vol (ballR r) = c := by rw [volR hs0, volR hr, hs]; ring
  have hh := H _ _ (bodyR hr) (bodyR hs0) (closedBall_subset_closedBall hsr.le) (by linarith [cpos])
  rw [hv, wR hs0, wR hr] at hh
  have hr' : r * f c = c + f c := by dsimp [r]; field_simp <;> ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hs0.le hr.le), mul_pos h1 hs0, congrArg (fun z : ℝ => c*z) hs]
