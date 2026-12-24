import OMAStatements.S_mo_506535
import Mathlib

open Asymptotics Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_506535.main := by
  intro n m U f a hU ha hdiff hcont
  set D : Fin n → (Fin n → ℝ) → (Fin m → ℝ) :=
    fun i x => deriv (fun t : ℝ => f (Function.update x i t)) (x i) with hD
  let P : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k y j => if (j : ℕ) < k then y j else a j
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (D i a)
  refine ⟨L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO]
  have hP0 : ∀ y, P 0 y = a := fun y => by funext j; simp [P]
  have hPn : ∀ y, P n y = y := fun y => by funext j; simp [P, j.isLt]
  have hPs : ∀ (i : Fin n) y, Function.update (P i y) i (y i) = P (i + 1) y := by
    intro i y; funext j
    by_cases hj : j = i
    · subst hj; simp [P]
    · rw [Function.update_of_ne hj]
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp only [P]
      by_cases h1 : (j : ℕ) < i
      · simp [h1, show (j : ℕ) < i + 1 by omega]
      · simp [h1, show ¬ (j : ℕ) < i + 1 by omega]
  have hPa : ∀ (i : Fin n) y, Function.update (P i y) i (a i) = P i y := by
    intro i y
    rw [Function.update_eq_iff]; exact ⟨by simp [P], fun _ _ => rfl⟩
  have key : ∀ y, f y - f a - L (y - a) =
      ∑ i : Fin n, (f (P (i + 1) y) - f (P i y) - (y i - a i) • D i a) := by
    intro y
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, (f (P (i + 1) y) - f (P i y)) = f y - f a := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f (P (k + 1) y) - f (P k y)) n,
        Finset.sum_range_sub (fun k => f (P k y)), hPn, hP0]
    rw [h1]
    congr 1
    simp [L]
  have hterm : ∀ i : Fin n, (fun y => f (P (i + 1) y) - f (P i y) - (y i - a i) • D i a)
      =o[𝓝 a] fun y => y - a := by
    intro i
    rw [isLittleO_iff]
    intro ε hε
    obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.1 (hcont i) ε hε
    obtain ⟨δ2, hδ2, hδ2'⟩ := Metric.isOpen_iff.1 hU a ha
    have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
    filter_upwards [Metric.ball_mem_nhds a hδ] with y hy
    rw [Metric.mem_ball] at hy
    have hyi : |y i - a i| ≤ dist y a := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist y a i
    have hq : ∀ t ∈ Set.uIcc (a i) (y i), dist (Function.update (P i y) i t) a < min δ1 δ2 := by
      intro t ht
      rw [dist_pi_lt_iff hδ]
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Real.dist_eq]
        have := Set.abs_sub_left_of_mem_uIcc ht
        linarith
      · rw [Function.update_of_ne hj]
        simp only [P]
        split_ifs
        · exact lt_of_le_of_lt (dist_le_pi_dist y a j) hy
        · simpa using hδ
    have hderiv : ∀ t ∈ Set.uIcc (a i) (y i), HasDerivWithinAt
        (fun s => f (Function.update (P i y) i s) - s • D i a)
        (D i (Function.update (P i y) i t) - D i a) (Set.uIcc (a i) (y i)) t := by
      intro t ht
      have hmem : Function.update (P i y) i t ∈ U :=
        hδ2' (lt_of_lt_of_le (hq t ht) (min_le_right _ _))
      have hd := hdiff _ hmem i
      simp only [Function.update_idem, Function.update_self] at hd
      have h2 : HasDerivAt (fun s => f (Function.update (P i y) i s))
          (D i (Function.update (P i y) i t)) t := by
        have := hd.hasDerivAt
        simpa [hD, Function.update_idem] using this
      exact (h2.sub (hasDerivAt_id t |>.smul_const (D i a) |>.congr_deriv (by simp))).hasDerivWithinAt
    have hb : ∀ t ∈ Set.uIcc (a i) (y i), ‖D i (Function.update (P i y) i t) - D i a‖ ≤ ε := by
      intro t ht
      have := hδ1' (lt_of_lt_of_le (hq t ht) (min_le_left _ _))
      rw [dist_eq_norm] at this
      exact this.le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hb
      (convex_uIcc (a i) (y i)) Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [hPs, hPa] at hmv
    have e1 : f (P (i + 1) y) - f (P i y) - (y i - a i) • D i a =
        f (P (↑i + 1) y) - y i • D i a - (f (P (↑i) y) - a i • D i a) := by
      rw [sub_smul]; abel
    rw [e1]
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rw [Real.norm_eq_abs]
    exact norm_le_pi_norm (y - a) i |>.trans' (by simp)
  simp_rw [key]
  exact IsLittleO.fun_sum fun i _ => hterm i
