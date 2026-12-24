import OMAStatements.S_mo_269433

open OMA.S_mo_269433

namespace OMA.P_mo_269433

private noncomputable def p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0

private lemma norm_eq_abs_zero (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma fderiv_norm_single_of_pos (y : EuclideanSpace ℝ (Fin 1)) (hy : 0 < y 0) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖) y (EuclideanSpace.single 0 1) = 1 := by
  have hmem : {z : EuclideanSpace ℝ (Fin 1) | 0 < p0 z} ∈ nhds y :=
    (isOpen_lt continuous_const p0.continuous).mem_nhds hy
  have hev : (fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖) =ᶠ[nhds y] (fun z => p0 z) := by
    filter_upwards [hmem] with z hz
    rw [norm_eq_abs_zero]
    exact abs_of_pos hz
  rw [hev.fderiv_eq, p0.hasFDerivAt.fderiv]
  simp [p0]

private noncomputable def f (M t : ℝ) : ℝ :=
  (3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.sin (M * (t - 1))

private lemma one_le_f (M t : ℝ) : 1 ≤ f M t := by
  unfold f
  linarith [Real.neg_one_le_sin (M * (t - 1))]

private lemma f_le_two (M t : ℝ) : f M t ≤ 2 := by
  unfold f
  linarith [Real.sin_le_one (M * (t - 1))]

private lemma contDiff_f (M : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f M) := by
  unfold f
  exact contDiff_const.add
    (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

private lemma hasDerivAt_f (M : ℝ) : HasDerivAt (f M) (M / 2) 1 := by
  have h1 : HasDerivAt (fun t : ℝ => M * (t - 1)) M 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul M
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (M * (t - 1))) (Real.cos (M * (1 - 1)) * M) 1 :=
    h1.sin
  have h3 : HasDerivAt (f M) (0 + (1 / 2 : ℝ) * (Real.cos (M * (1 - 1)) * M)) 1 :=
    (hasDerivAt_const (1 : ℝ) (3 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ))
  convert h3 using 1
  simp [sub_self, mul_zero, Real.cos_zero]
  ring

private noncomputable def A (M : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => f M (x 0)

end OMA.P_mo_269433

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269433.main) := by
  intro hmain
  obtain ⟨K₁, K₂, hK⟩ := hmain 1 1 2 (le_refl 1) (by norm_num) (by norm_num)
  set M : ℝ := 2 * (K₁ + K₂ + 1)
  have hsmooth : ∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 1) => OMA.P_mo_269433.A M x i j) := by
    intro i j
    exact (OMA.P_mo_269433.contDiff_f M).comp OMA.P_mo_269433.p0.contDiff
  have hsymm : ∀ x, (OMA.P_mo_269433.A M x).IsSymm := by
    intro x
    ext i j
    rfl
  have hupper : ∀ x (v w : EuclideanSpace ℝ (Fin 1)),
      ∑ i, ∑ j, v i * OMA.P_mo_269433.A M x i j * w j ≤ 2 * ‖v‖ * ‖w‖ := by
    intro x v w
    simp only [Fin.sum_univ_one, OMA.P_mo_269433.A, OMA.P_mo_269433.norm_eq_abs_zero]
    have h1 := OMA.P_mo_269433.one_le_f M (x 0)
    have h2 := OMA.P_mo_269433.f_le_two M (x 0)
    have h3 : v 0 * OMA.P_mo_269433.f M (x 0) * w 0 ≤ |v 0 * OMA.P_mo_269433.f M (x 0) * w 0| :=
      le_abs_self _
    have hf0 : 0 ≤ OMA.P_mo_269433.f M (x 0) := by linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hf0] at h3
    nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (w 0))]
  have hlower : ∀ x (v : EuclideanSpace ℝ (Fin 1)),
      1 * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, v i * OMA.P_mo_269433.A M x i j * v j := by
    intro x v
    simp only [Fin.sum_univ_one, OMA.P_mo_269433.A, OMA.P_mo_269433.norm_eq_abs_zero, sq_abs]
    have h1 := OMA.P_mo_269433.one_le_f M (x 0)
    nlinarith [sq_nonneg (v 0)]
  let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx0_coord : x0 0 = 1 := by simp [x0]
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    have : x0 0 = 0 := by simp [h0]
    linarith
  have hx0_norm : ‖x0‖ = 1 := by
    rw [OMA.P_mo_269433.norm_eq_abs_zero, hx0_coord]
    norm_num
  have hbound := hK (OMA.P_mo_269433.A M) hsmooth hsymm hupper hlower x0 hx0_ne
  rw [hx0_norm, div_one] at hbound
  have hdiv : divAGradDist 1 (OMA.P_mo_269433.A M) x0 = M / 2 := by
    unfold divAGradDist
    simp only [Fin.sum_univ_one]
    have hmem : {y : EuclideanSpace ℝ (Fin 1) | 0 < OMA.P_mo_269433.p0 y} ∈ nhds x0 :=
      (isOpen_lt continuous_const OMA.P_mo_269433.p0.continuous).mem_nhds
        (by simpa [OMA.P_mo_269433.p0] using (by linarith : (0 : ℝ) < x0 0))
    have hev : (fun y : EuclideanSpace ℝ (Fin 1) =>
        OMA.P_mo_269433.A M y 0 0 *
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖) y (EuclideanSpace.single 0 1)) =ᶠ[nhds x0]
        (fun y => OMA.P_mo_269433.f M (OMA.P_mo_269433.p0 y)) := by
      filter_upwards [hmem] with y hy
      rw [OMA.P_mo_269433.fderiv_norm_single_of_pos y hy, mul_one]
      rfl
    rw [hev.fderiv_eq]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) =>
        OMA.P_mo_269433.f M (OMA.P_mo_269433.p0 y))
        ((M / 2 : ℝ) • OMA.P_mo_269433.p0) x0 := by
      have hp0 : OMA.P_mo_269433.p0 x0 = 1 := by simp [OMA.P_mo_269433.p0, x0]
      have h1 : HasDerivAt (OMA.P_mo_269433.f M) (M / 2) (OMA.P_mo_269433.p0 x0) := by
        rw [hp0]
        exact OMA.P_mo_269433.hasDerivAt_f M
      exact h1.comp_hasFDerivAt x0 OMA.P_mo_269433.p0.hasFDerivAt
    rw [hfd.fderiv]
    simp [OMA.P_mo_269433.p0]
  linarith
