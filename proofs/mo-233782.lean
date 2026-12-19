import OMAStatements.S_mo_233782
import Mathlib

open Filter MeasureTheory Metric
open scoped Topology

namespace P233782

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def B : ℝ := (4 * Real.pi / 3) ^ (1 / 3 : ℝ)
noncomputable def R : ℝ := B⁻¹
noncomputable def a : ℝ := 2 * Real.pi / 3

theorem B_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _

theorem B_cube : B ^ 3 = 4 * Real.pi / 3 := by
  unfold B
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem R_pos : 0 < R := inv_pos.mpr B_pos

theorem a_pos : 0 < a := by unfold a; positivity

theorem aR2 : a * R ^ 2 = B / 2 := by
  unfold R
  have h := B_cube
  have hb := B_pos.ne'
  rw [inv_pow]
  have : a = B ^ 3 / 2 := by unfold a; rw [h]; ring
  rw [this]
  field_simp

theorem vol_eq : 4 * Real.pi / 3 * R ^ 3 = 1 := by
  unfold R; rw [inv_pow, B_cube]; field_simp

theorem R2_pos : 0 < R ^ 2 := by have := R_pos; positivity

theorem R2_rpow (p : ℝ) : (R ^ 2) ^ p = B ^ (-2 * p) := by
  unfold R
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr B_pos).le, Real.inv_rpow B_pos.le,
    ← Real.rpow_neg B_pos.le]
  congr 1; push_cast; ring

theorem R2_half : (R ^ 2) ^ (-(1 / 2 : ℝ)) = B := by
  rw [R2_rpow]; norm_num

theorem R2_threehalf : (1 / 2 : ℝ) * (R ^ 2) ^ (-(3 / 2 : ℝ)) = a := by
  rw [R2_rpow]
  norm_num
  rw [B_cube]
  unfold a; ring

noncomputable def Ψ (s : ℝ) : ℝ :=
  if s ≤ R ^ 2 then a * s - 3 * B / 2 else -((max s (R ^ 2)) ^ (-(1 / 2 : ℝ)))

noncomputable def Ψ' (s : ℝ) : ℝ :=
  if s ≤ R ^ 2 then a else (1 / 2) * (max s (R ^ 2)) ^ (-(3 / 2 : ℝ))

theorem out_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => -(s ^ (-(1 / 2 : ℝ)))) ((1 / 2) * s ^ (-(3 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')
  have h2 : HasDerivAt (fun s : ℝ => -(s ^ (-(1 / 2 : ℝ))))
      (-(-(1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ) - 1))) s := h.neg
  refine h2.congr_deriv ?_
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]
  ring

theorem Ψ_hasDeriv (s : ℝ) : HasDerivAt Ψ (Ψ' s) s := by
  rcases lt_trichotomy s (R ^ 2) with h | h | h
  · have hd : HasDerivAt (fun s : ℝ => a * s - 3 * B / 2) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).sub_const (3 * B / 2)
    have hΨ' : Ψ' s = a := by simp [Ψ', h.le]
    rw [hΨ']
    apply hd.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [Ψ, (Set.mem_Iio.mp hy).le]
  · subst h
    have hΨ' : Ψ' (R ^ 2) = a := by simp [Ψ']
    rw [hΨ']
    have h1 : HasDerivWithinAt Ψ a (Set.Iic (R ^ 2)) (R ^ 2) := by
      have hd : HasDerivAt (fun s : ℝ => a * s - 3 * B / 2) a (R ^ 2) := by
        simpa using ((hasDerivAt_id (R ^ 2)).const_mul a).sub_const (3 * B / 2)
      apply hd.hasDerivWithinAt.congr
      · intro y hy; simp [Ψ, Set.mem_Iic.mp hy]
      · simp [Ψ]
    have h2 : HasDerivWithinAt Ψ a (Set.Ici (R ^ 2)) (R ^ 2) := by
      have hd := out_deriv R2_pos
      rw [R2_threehalf] at hd
      apply hd.hasDerivWithinAt.congr
      · intro y hy
        rcases (Set.mem_Ici.mp hy).lt_or_eq with hlt | heq
        · simp [Ψ, not_le.mpr hlt, max_eq_left hlt.le]
        · subst heq
          simp only [Ψ, le_refl, if_true]
          rw [R2_half, aR2]; ring
      · simp only [Ψ, le_refl, if_true]
        rw [R2_half, aR2]; ring
    have := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · have hs : 0 < s := lt_trans R2_pos h
    have hd := out_deriv hs
    have hΨ' : Ψ' s = (1 / 2) * s ^ (-(3 / 2 : ℝ)) := by
      simp [Ψ', not_le.mpr h, max_eq_left h.le]
    rw [hΨ']
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    have hy' : R ^ 2 < y := hy
    simp [Ψ, not_le.mpr hy', max_eq_left hy'.le]

theorem Ψ_contDiff : ContDiff ℝ 1 Ψ := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (Ψ_hasDeriv s).differentiableAt, ?_⟩
  have : deriv Ψ = Ψ' := funext fun s => (Ψ_hasDeriv s).deriv
  rw [this]
  unfold Ψ'
  apply Continuous.if_le continuous_const _ continuous_id continuous_const
  · intro x hx
    simp only [id] at hx
    rw [hx, max_self, R2_threehalf]
  · apply Continuous.mul continuous_const
    apply Continuous.rpow_const (continuous_id.max continuous_const)
    intro x; left
    exact (lt_of_lt_of_le R2_pos (le_max_right _ _)).ne'

noncomputable def φ (x : E3) : ℝ := Ψ (‖x‖ ^ 2)

theorem φ_contDiff : ContDiff ℝ 1 φ := Ψ_contDiff.comp (contDiff_norm_sq ℝ)

theorem norm_line (x : E3) (i : Fin 3) (t : ℝ) :
    ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x i + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, EuclideanSpace.inner_single_right,
    PiLp.norm_single]
  simp
  ring

theorem sum_sq (x : E3) : ∑ i, (x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

theorem q_deriv (n2 xi t : ℝ) :
    HasDerivAt (fun s : ℝ => n2 + 2 * s * xi + s ^ 2) (2 * xi + 2 * t) t := by
  have h := ((((hasDerivAt_id t).const_mul 2).mul_const xi).const_add n2).add (hasDerivAt_pow 2 t)
  refine h.congr_deriv ?_
  norm_num

theorem lap_aux (f : E3 → ℝ) (x : E3) (i : Fin 3) (V : Set ℝ) (hV : IsOpen V) (h0 : (0 : ℝ) ∈ V)
    (c D1 : ℝ → ℝ) (d2 : ℝ)
    (hc : ∀ t ∈ V, f (x + t • EuclideanSpace.single i (1 : ℝ)) = c t)
    (hD1 : ∀ t ∈ V, HasDerivAt c (D1 t) t) (hD2 : HasDerivAt D1 d2 0) :
    HasDerivAt (deriv (fun t : ℝ => f (x + t • EuclideanSpace.single i (1 : ℝ)))) d2 0 := by
  apply hD2.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds h0] with t ht
  apply HasDerivAt.deriv
  apply (hD1 t ht).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds ht] with s hs
  exact hc s hs

theorem line_open (x : E3) (i : Fin 3) (U : Set E3) (hU : IsOpen U) :
    IsOpen {t : ℝ | x + t • EuclideanSpace.single i (1 : ℝ) ∈ U} :=
  hU.preimage (continuous_const.add (continuous_id.smul continuous_const))

theorem lap_in (x : E3) (hx : x ∈ ball (0 : E3) R) :
    OMA.S_mo_233782.hasLaplacianAt φ x (4 * Real.pi) := by
  refine ⟨fun _ => 2 * a, fun i => ?_, ?_⟩
  · apply lap_aux φ x i _ (line_open x i _ isOpen_ball)
      (by show x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ ball (0 : E3) R
          rw [zero_smul, add_zero]; exact hx)
      (fun t => a * (‖x‖ ^ 2 + 2 * t * x i + t ^ 2) - 3 * B / 2)
      (fun t => a * (2 * x i + 2 * t))
    · intro t ht
      rw [Set.mem_setOf_eq, mem_ball_zero_iff] at ht
      have hle : ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ht.le 2
      simp only [φ, Ψ, if_pos hle]
      rw [norm_line]
    · intro t _
      exact ((q_deriv (‖x‖ ^ 2) (x i) t).const_mul a).sub_const _
    · have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x i)).const_mul a
      exact h.congr_deriv (by ring)
  · simp [Fin.sum_univ_three]; unfold a; ring

theorem lap_out (x : E3) (hx : x ∉ closedBall (0 : E3) R) :
    OMA.S_mo_233782.hasLaplacianAt φ x 0 := by
  have hxR : R < ‖x‖ := by simpa using hx
  set n2 := ‖x‖ ^ 2 with hn2
  have hn2R : R ^ 2 < n2 := pow_lt_pow_left₀ hxR R_pos.le (by norm_num)
  have hn2p : 0 < n2 := lt_trans R2_pos hn2R
  refine ⟨fun i => n2 ^ (-(3 / 2 : ℝ)) - 3 * (x i) ^ 2 * n2 ^ (-(5 / 2 : ℝ)), fun i => ?_, ?_⟩
  · have hU : IsOpen (closedBall (0 : E3) R)ᶜ := isClosed_closedBall.isOpen_compl
    let q : ℝ → ℝ := fun t => n2 + 2 * t * x i + t ^ 2
    have hqV : ∀ t ∈ {t : ℝ | x + t • EuclideanSpace.single i (1 : ℝ) ∈ (closedBall (0 : E3) R)ᶜ},
        R ^ 2 < q t := by
      intro t ht
      rw [Set.mem_setOf_eq, Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at ht
      have := pow_lt_pow_left₀ ht R_pos.le (by norm_num : (2 : ℕ) ≠ 0)
      simp only [q, hn2]; rw [← norm_line]; exact this
    apply lap_aux φ x i _ (line_open x i _ hU)
      (by show x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ (closedBall (0 : E3) R)ᶜ
          rw [zero_smul, add_zero]; exact hx)
      (fun t => -((q t) ^ (-(1 / 2 : ℝ))))
      (fun t => (x i + t) * (q t) ^ (-(3 / 2 : ℝ)))
    · intro t ht
      have h := hqV t ht
      have hle : ¬ ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ≤ R ^ 2 := by
        rw [norm_line]; exact not_le.mpr h
      simp only [φ, Ψ, if_neg hle]
      rw [norm_line, max_eq_left h.le]
    · intro t ht
      have h := hqV t ht
      have hq0 : 0 < q t := lt_trans R2_pos h
      have hd := (q_deriv n2 (x i) t).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hq0.ne')
      have hd2 := hd.neg
      refine hd2.congr_deriv ?_
      rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by norm_num]
      ring
    · have hq0 : q 0 = n2 := by simp [q]
      have hqd := (q_deriv n2 (x i) 0).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (by simp only [q]; norm_num; exact hn2p.ne'))
      refine (((hasDerivAt_id (0 : ℝ)).const_add (x i)).mul hqd).congr_deriv ?_
      rw [show (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) by norm_num]
      simp only [id, mul_zero, zero_mul, add_zero]
      norm_num
      ring
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sq, ← hn2]
    have e : n2 ^ (-(3 / 2 : ℝ)) = n2 * n2 ^ (-(5 / 2 : ℝ)) := by
      rw [show (-(3 / 2 : ℝ)) = 1 + (-(5 / 2 : ℝ)) by norm_num, Real.rpow_add hn2p, Real.rpow_one]
    rw [e]; push_cast; ring

theorem φ_decay : Tendsto φ (cocompact E3) (𝓝 0) := by
  have h1 : Tendsto (fun y : E3 => ‖y‖ ^ 2) (cocompact E3) atTop :=
    (tendsto_pow_atTop (by norm_num)).comp tendsto_norm_cocompact_atTop
  have h2 : Tendsto (fun y : E3 => -((‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)))) (cocompact E3) (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1).neg
    simpa using this
  apply h2.congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)] with y hy
  have h : R ^ 2 < ‖y‖ ^ 2 := pow_lt_pow_left₀ hy R_pos.le (by norm_num)
  simp [φ, Ψ, not_le.mpr h, max_eq_left h.le]

theorem φ_le (y : E3) (hy : y ∈ closedBall (0 : E3) R) : φ y ≤ -B := by
  have hy' : ‖y‖ ≤ R := by simpa using hy
  have hle : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy' 2
  simp only [φ, Ψ, if_pos hle]
  have := aR2
  nlinarith [a_pos]

end P233782

open P233782 in
theorem OMA.solution : type_of% @OMA.S_mo_233782.main := by
  intro H
  have hR := R_pos
  have hcl : closure (ball (0 : E3) R) = closedBall 0 R := closure_ball 0 hR.ne'
  haveI : ContractibleSpace (ball (0 : E3) R) :=
    (convex_ball (0 : E3) R).contractibleSpace ⟨0, mem_ball_self hR⟩
  have hvol : volume (closure (ball (0 : E3) R)) = 1 := by
    rw [hcl, EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (by positivity)]
    rw [show R ^ 3 * (Real.pi * 4 / 3) = 4 * Real.pi / 3 * R ^ 3 by ring, vol_eq, ENNReal.ofReal_one]
  have hint := H (ball (0 : E3) R) φ isOpen_ball inferInstance hvol φ_contDiff φ_decay
    (fun x hx => lap_out x (by rwa [hcl] at hx))
    (fun x hx => lap_in x hx)
  rw [hcl] at hint
  have hcont : Continuous φ := φ_contDiff.continuous
  have hle : ∫ x in closedBall (0 : E3) R, φ x ≤ ∫ x in closedBall (0 : E3) R, (-B) :=
    setIntegral_mono_on (hf := hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
      (hg := integrableOn_const measure_closedBall_lt_top.ne)
      isClosed_closedBall.measurableSet φ_le
  rw [setIntegral_const] at hle
  have hv1 : volume.real (closedBall (0 : E3) R) = 1 := by
    rw [measureReal_def, ← hcl, hvol, ENNReal.toReal_one]
  rw [hv1, one_smul] at hle
  have hB := B_pos
  have : (4 * Real.pi / 3) ^ (1 / 3 : ℝ) = B := rfl
  rw [this] at hint
  linarith
