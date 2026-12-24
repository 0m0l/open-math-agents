import OMAStatements.S_mo_206864
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.P206864

noncomputable def bump (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) : ContDiffBump c :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def F (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  |t| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) * min 1 (max 0 ((‖x‖ + 1) * (t - 1)))

lemma hp {N : ℕ} (hN : 3 ≤ N) : 0 < 2 * (N : ℝ) / ((N : ℝ) - 2) := by
  have : (3 : ℝ) ≤ N := by exact_mod_cast hN
  apply div_pos <;> linarith

lemma F_cont {N : ℕ} (hN : 3 ≤ N) :
    Continuous (fun q : EuclideanSpace ℝ (Fin N) × ℝ => F N q.1 q.2) := by
  unfold F
  exact (continuous_snd.abs.rpow_const (fun _ => Or.inr (hp hN).le)).mul
    (continuous_const.min (continuous_const.max
      ((continuous_fst.norm.add continuous_const).mul (continuous_snd.sub continuous_const))))

lemma F_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) {t : ℝ} (ht : t ≤ 1) : F N x t = 0 := by
  have h : (‖x‖ + 1) * (t - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  simp [F, max_eq_left h]

lemma F_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : 0 ≤ F N x t :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _) (le_min zero_le_one (le_max_left _ _))

lemma F_le {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    |F N x t| ≤ |t| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) := by
  rw [abs_of_nonneg (F_nonneg x t)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg t) _) (min_le_left _ _)

lemma F_one_le {N : ℕ} (hN : 3 ≤ N) (x : EuclideanSpace ℝ (Fin N)) {t : ℝ} (ht : 1 ≤ t)
    (h : 1 ≤ (‖x‖ + 1) * (t - 1)) : 1 ≤ F N x t := by
  have h1 : (1 : ℝ) ≤ |t| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) :=
    Real.one_le_rpow (by rw [abs_of_nonneg (by linarith)]; exact ht) (hp hN).le
  have h2 : min 1 (max 0 ((‖x‖ + 1) * (t - 1))) = 1 :=
    min_eq_left (le_trans h (le_max_right _ _))
  rw [F, h2, mul_one]; exact h1

lemma grad {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) :
    ∫ x, ‖fderiv ℝ (bump N c) x‖ ^ 2 = ∫ x, ‖fderiv ℝ (bump N 0) x‖ ^ 2 := by
  have h : (⇑(bump N c)) = fun x => bump N 0 (x - c) := by
    ext x; simp [ContDiffBump.apply, bump]
  rw [h]
  simp_rw [fderiv_comp_sub]
  exact integral_sub_right_eq_self (fun y => ‖fderiv ℝ (bump N 0) y‖ ^ 2) c

lemma scal {N : ℕ} (a : ℝ) (c : EuclideanSpace ℝ (Fin N)) :
    ∫ x, ‖fderiv ℝ (fun y => a * bump N c y) x‖ ^ 2
      = a ^ 2 * ∫ x, ‖fderiv ℝ (bump N 0) x‖ ^ 2 := by
  have h : ∀ x, fderiv ℝ (fun y => a * bump N c y) x = a • fderiv ℝ (bump N c) x := fun x =>
    fderiv_const_mul (((bump N c).contDiff (n := 1)).differentiable (by simp) x) a
  simp_rw [h, norm_smul, mul_pow, integral_const_mul, grad, Real.norm_eq_abs, sq_abs]

end OMA.P206864

open OMA.P206864 in
theorem OMA.solution : type_of% @OMA.S_mo_206864.main := by
  intro N hN
  let i0 : Fin N := ⟨0, by omega⟩
  let c : ℕ → EuclideanSpace ℝ (Fin N) := fun k => EuclideanSpace.single i0 ((k : ℝ) + 2)
  let a : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  have ha1 : ∀ k, 1 ≤ a k := fun k => le_add_of_nonneg_right (by positivity)
  have ha2 : ∀ k, a k ≤ 2 := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [a]; linarith
  set A : ℝ := ∫ x, ‖fderiv ℝ (bump N 0) x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => by positivity
  have hzero : ∀ k, (fun x => F N x (bump N (c k) x)) = fun _ => 0 := fun k =>
    funext fun x => F_zero x (bump N (c k)).le_one
  have hint : ∀ k, Integrable (fun x => F N x (a k * bump N (c k) x)) := fun k => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (F_cont hN).comp (continuous_id.prodMk (continuous_const.mul (bump N (c k)).continuous))
    · refine (bump N (c k)).hasCompactSupport.mono ?_
      intro x hx
      by_contra h0
      rw [Function.mem_support, not_not] at h0
      exact hx (by simp [h0, F_zero x (zero_le_one)])
  refine ⟨F N, fun x => (F_cont hN).comp (continuous_const.prodMk continuous_id),
    fun t => ((F_cont hN).comp (continuous_id.prodMk continuous_const)).measurable, F_le,
    fun k => bump N (c k), fun k x => a k * bump N (c k) x, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(bump N (c k)).contDiff, (bump N (c k)).hasCompactSupport,
      contDiff_const.mul (bump N (c k)).contDiff,
      (bump N (c k)).hasCompactSupport.mono (fun x hx h0 => hx (by simp [h0]))⟩
  · intro k
    refine ⟨?_, hint k⟩
    rw [hzero k]; exact integrable_zero _ _ _
  · refine ⟨4 * A, fun k => ⟨?_, ?_⟩⟩
    · rw [grad]; linarith
    · rw [scal]
      have : a k ^ 2 ≤ 4 := by nlinarith [ha1 k, ha2 k]
      nlinarith
  · have h1 : ∀ k : ℕ, (∫ x, ‖fderiv ℝ (fun y => bump N (c k) y - a k * bump N (c k) y) x‖ ^ 2)
        = (1 / ((k : ℝ) + 1)) ^ 2 * A := fun k => by
      have : (fun y => bump N (c k) y - a k * bump N (c k) y)
          = fun y => (1 - a k) * bump N (c k) y := by funext y; ring
      rw [this, scal]; simp only [a]; ring
    simp_rw [h1]
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mul_const A
    simpa using h
  · have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ ⊤ :=
      measure_ball_lt_top.ne
    refine ⟨(volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal,
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' hfin, fun k => ?_⟩
    rw [hzero k, integral_zero, zero_sub, abs_neg]
    refine le_trans ?_ (le_abs_self _)
    have hfin' : volume (Metric.ball (c k) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have h2 : ∫ x in Metric.ball (c k) 1, (1 : ℝ) ≤
        ∫ x in Metric.ball (c k) 1, F N x (a k * bump N (c k) x) := by
      refine setIntegral_mono_on (integrableOn_const hfin') (hint k).integrableOn
        Metric.isOpen_ball.measurableSet (fun x hx => ?_)
      have hb : bump N (c k) x = 1 :=
        (bump N (c k)).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      rw [hb, mul_one]
      refine F_one_le hN x (ha1 k) ?_
      have hck : ‖c k‖ = (k : ℝ) + 2 := by
        simp only [c]; rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
      have hx' : ‖x - c k‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
      have hxn : (k : ℝ) + 1 ≤ ‖x‖ := by
        have := norm_sub_norm_le (c k) x
        rw [norm_sub_rev] at hx'
        linarith
      have : (‖x‖ + 1) * (a k - 1) = (‖x‖ + 1) / ((k : ℝ) + 1) := by simp only [a]; ring
      rw [this, le_div_iff₀ (by positivity)]; linarith
    have h3 : ∫ x in Metric.ball (c k) 1, (1 : ℝ)
        = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.addHaar_ball_center]
    rw [← h3]
    exact le_trans h2 (setIntegral_le_integral (hint k) (ae_of_all _ fun x => F_nonneg x _))
