import OMAStatements.S_mse_191023

open OMA.S_mse_191023 MeasureTheory Set

namespace OMA.P_mse_191023

noncomputable def d (x : ℝ) := 1 + x ^ 2
noncomputable def u (x : ℝ) := x / d x
noncomputable def p (x : ℝ) := (1 - x ^ 2) / d x ^ 2
noncomputable def V (x : ℝ) := (x ^ 2 - 3) / d x ^ 2
noncomputable def F (x : ℝ) := x ^ 3 / 3 + 2 * x - 1 / x

theorem dp (x : ℝ) : 0 < d x := by unfold d; positivity

theorem hd (x : ℝ) : HasDerivAt d (2 * x) x := by
  refine ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).congr_deriv ?_
  simp [id]

theorem hu (x : ℝ) : HasDerivAt u (p x) x := by
  refine ((hasDerivAt_id x).div (hd x) (dp x).ne').congr_deriv ?_
  simp [p, id, d]
  congr 1
  ring

theorem hp (x : ℝ) : HasDerivAt p (2 * V x * u x) x := by
  refine (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).div
    ((hd x).pow 2) (pow_ne_zero 2 (dp x).ne')).congr_deriv ?_
  simp [V, u, id]
  field_simp [(dp x).ne']
  unfold d
  ring

theorem eqn (x : ℝ) : deriv (deriv u) x = 2 * V x * u x := by
  rw [show deriv u = p from funext fun y => (hu y).deriv]
  exact (hp x).deriv

theorem hF {x : ℝ} (hx : 0 < x) : HasDerivAt F (1 / u x ^ 2) x := by
  refine (((((hasDerivAt_id x).pow 3).div_const 3).add
    ((hasDerivAt_id x).const_mul 2)).sub
    ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx.ne')).congr_deriv ?_
  simp [u, id, div_pow, inv_div]
  field_simp [hx.ne']
  unfold d
  ring

theorem vanish {v : ℝ → ℝ} (hv : IsL2Eigenfunction V 0 v) : v 0 = 0 := by
  have hv₁ := hv.1.differentiable (by norm_num)
  have hv₂ := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) v from hv.1)).2.2.differentiable (by norm_num)
  let W : ℝ → ℝ := fun x => u x * deriv v x - p x * v x
  have hW (x : ℝ) : HasDerivAt W 0 x := by
    have he : deriv (deriv v) x = 2 * V x * v x := by linarith [hv.2.2 x]
    refine (((hu x).mul ((hv₂ x).hasDerivAt)).sub
      ((hp x).mul ((hv₁ x).hasDerivAt))).congr_deriv ?_
    rw [he]
    ring
  have hWc (x : ℝ) : W x = W 0 :=
    is_const_of_deriv_eq_zero (fun y => (hW y).differentiableAt)
      (fun y => (hW y).deriv) x 0
  suffices hz : W 0 = 0 by simpa [W, u, p, d] using hz
  by_contra hw
  let g : ℝ → ℝ := fun x => v x / u x - W 0 * F x
  have hg (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt g 0 x := by
    have hx' : 0 < x := hx
    have hux : u x ≠ 0 := div_ne_zero hx'.ne' (dp x).ne'
    refine ((((hv₁ x).hasDerivAt).div (hu x) hux).sub
      ((hF hx').const_mul (W 0))).congr_deriv ?_
    have he : deriv v x * u x - v x * p x = W 0 := by
      rw [← hWc x]
      dsimp [W]
      ring
    rw [he]
    ring
  obtain ⟨k, hk⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).deriv)
  let b := max 3 ((|k| + 2) / |W 0|)
  have hbound (x : ℝ) (hx : x ∈ Ioi b) : 1 ≤ v x ^ 2 := by
    have hx3 : 3 ≤ x := (le_max_left _ _).trans hx.le
    have hx0 : 0 < x := by linarith
    have hwabs : 0 < |W 0| := abs_pos.mpr hw
    have hxw : |k| + 2 ≤ |W 0| * x := by
      rw [mul_comm, ← div_le_iff₀ hwabs]
      exact (le_max_right _ _).trans hx.le
    let P := x ^ 4 / 3 + 2 * x ^ 2 - 1
    have hP : x ^ 3 ≤ P := by
      dsimp [P]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx3) (show 0 ≤ x ^ 3 by positivity)]
    have hlarge : |k| * x + d x ≤ |W 0| * P := by
      calc
        _ ≤ (|k| + 2) * x ^ 2 := by
          unfold d
          nlinarith [mul_nonneg (abs_nonneg k) (show 0 ≤ x ^ 2 - x by nlinarith)]
        _ ≤ (|W 0| * x) * x ^ 2 := by gcongr
        _ = |W 0| * x ^ 3 := by ring
        _ ≤ _ := by gcongr
    have he : v x * d x - k * x = W 0 * P := by
      have h := hk x hx0
      dsimp [g, u, F] at h
      have hn := (dp x).ne'
      field_simp [hx0.ne', hn] at h
      dsimp [P]
      nlinarith
    have ht := abs_sub (v x * d x) (k * x)
    rw [he, abs_mul, abs_mul, abs_mul, abs_of_pos (dp x), abs_of_pos hx0,
      abs_of_nonneg (show 0 ≤ P from (by positivity : 0 ≤ x ^ 3).trans hP)] at ht
    have ha : 1 ≤ |v x| := by
      apply (le_of_mul_le_mul_right _ (dp x))
      nlinarith
    nlinarith [sq_abs (v x)]
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi b) :=
    (show Integrable (fun x => v x ^ 2) (volume.restrict (Ioi b)) from
      hv.2.1.integrableOn).mono (by fun_prop) <| (ae_restrict_iff' measurableSet_Ioi).2 <|
      Filter.Eventually.of_forall fun x hx => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (v x))] using hbound x hx
  simpa [Real.volume_Ioi] using hone

end OMA.P_mse_191023

open OMA.P_mse_191023
theorem OMA.solution : type_of% @OMA.S_mse_191023.main := by
  refine ⟨V, 0, 0, ?_, ⟨3, ?_⟩, ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩, fun v hv => vanish hv⟩
  · unfold V d
    exact (by fun_prop : Continuous (fun x : ℝ => x ^ 2 - 3)).div
      (by fun_prop) (fun x => pow_ne_zero 2 (dp x).ne')
  · intro x
    have h : |x ^ 2 - 3| ≤ 3 * d x ^ 2 := by
      rw [abs_le]
      unfold d
      constructor <;> nlinarith [sq_nonneg (x ^ 2)]
    rw [V, abs_div, abs_of_nonneg (sq_nonneg (d x)), div_le_iff₀ (pow_pos (dp x) 2)]
    exact h
  · unfold u
    exact contDiff_id.div (by unfold d; fun_prop) (fun x => (dp x).ne')
  · refine integrable_inv_one_add_sq.mono' (by
      have hc : Continuous u := continuous_id.div (by unfold d; fun_prop) (fun x => (dp x).ne')
      exact (hc.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (x / d x) ^ 2 ≤ (d x)⁻¹
    rw [div_pow, div_le_iff₀ (pow_pos (dp x) 2), show d x ^ 2 = d x * d x by ring, ← mul_assoc,
      inv_mul_cancel₀ (dp x).ne', one_mul]
    unfold d
    linarith
  · intro x
    rw [eqn]
    ring
  · intro h
    have he := congrFun h 1
    norm_num [u, d] at he
