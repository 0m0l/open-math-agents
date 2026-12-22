import OMAStatements.S_mo_297566

-- Adapted from the Apache-2.0 open batch PR #192093 by xor2k.

/-! The equation `x² uₓₓ + uₓᵧ = 0` on the whole plane has no solution with
a positive definite Hessian everywhere. -/

open Set

namespace OMA.P297566

private theorem hasDerivAt_along_gradient
    {u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) (γ t)) (hγ : HasDerivAt γ v t)
    (w : ℝ × ℝ) :
    HasDerivAt (fun s => fderiv ℝ u (γ s) w)
      (fderiv ℝ (fderiv ℝ u) (γ t) v w) t := by
  simpa only [Function.comp_apply, mul_zero, ContinuousLinearMap.map_zero, add_zero] using
    (hu.hasFDerivAt.comp_hasDerivAt t hγ).clm_apply (hasDerivAt_const t w)

/- adapted from `supporting` in proofs/mo-486704.lean -/
private theorem supporting_plane {u : ℝ × ℝ → ℝ}
    (hu : Differentiable ℝ u) (hDu : Differentiable ℝ (fderiv ℝ u))
    (hH : ∀ p w, 0 ≤ fderiv ℝ (fderiv ℝ u) p w w) (p q : ℝ × ℝ) :
    fderiv ℝ u p (q - p) ≤ u q - u p := by
  let l : ℝ →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.lineMap p q
  have hl (t : ℝ) : HasDerivAt l (q - p) t := AffineMap.hasDerivAt_lineMap
  have h₁ (t : ℝ) : HasDerivAt (u ∘ l) (fderiv ℝ u (l t) (q - p)) t :=
    (hu (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h₂ (t : ℝ) : HasDerivAt (deriv (u ∘ l))
      (fderiv ℝ (fderiv ℝ u) (l t) (q - p) (q - p)) t := by
    convert hasDerivAt_along_gradient (hDu (l t)) (hl t) (q - p) using 1
    funext s
    exact (h₁ s).deriv
  have hc := convexOn_univ_of_deriv2_nonneg
    (fun t => (h₁ t).differentiableAt) (fun t => (h₂ t).differentiableAt)
    (fun t => by
      change 0 ≤ deriv (deriv (u ∘ l)) t
      rw [(h₂ t).deriv]
      exact hH (l t) (q - p))
  have h₀ : HasDerivAt (u ∘ l) (fderiv ℝ u p (q - p)) 0 := by simpa [l] using h₁ 0
  simpa [slope, l] using
    hc.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one h₀

end OMA.P297566

open OMA.P297566 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297566.main) := by
  intro h
  obtain ⟨u, hu, hDu, h⟩ :=
    h univ univ_nonempty isOpen_univ convex_univ
      (fun p => p.1 ^ 2) (fun _ => 1 / 2) (fun _ => 0)
      (fun n => ⟨by fun_prop, by fun_prop, by fun_prop⟩) (by norm_num)
  let ex : ℝ × ℝ := (1, 0)
  let ey : ℝ × ℝ := (0, 1)
  let H := fderiv ℝ (fderiv ℝ u)
  let v := fun p => fderiv ℝ u p ex
  have hu' : Differentiable ℝ u := differentiableOn_univ.mp hu
  have hDu' : Differentiable ℝ (fderiv ℝ u) := differentiableOn_univ.mp hDu
  have hPDE (p : ℝ × ℝ) : p.1 ^ 2 * H p ex ex + H p ey ex = 0 := by
    simpa [H, ex, ey] using (h p (mem_univ p)).1
  have hpos (p : ℝ × ℝ) (w : ℝ × ℝ) (hw : w ≠ 0) : 0 < H p w w :=
    (h p (mem_univ p)).2 w hw
  have hex : ex ≠ 0 := by simp [ex, Prod.ext_iff]
  have hline (y : ℝ) : HasDerivAt (fun y : ℝ => v (1, y)) (H (1, y) ey ex) y := by
    exact hasDerivAt_along_gradient (hDu' (1, y))
      ((hasDerivAt_const y (1 : ℝ)).prodMk (hasDerivAt_id' y)) ex
  have hanti : StrictAnti (fun y : ℝ => v (1, y)) := by
    apply strictAnti_of_deriv_neg
    intro y
    rw [(hline y).deriv]
    have hp := hPDE (1, y)
    norm_num at hp
    linarith [hpos (1, y) ex hex]
  -- The characteristic through (x, 0) has equation y + 1/x = constant.
  have hchar (x : ℝ) (hx : 0 < x) : v (x, 0) = v (1, x⁻¹ - 1) := by
    let γ : ℝ → ℝ × ℝ := fun t => (t⁻¹, x⁻¹ - t)
    have hγ (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun s => v (γ s)) 0 t := by
      have ht' : t ≠ 0 := (mem_Ioi.mp ht).ne'
      have hd : HasDerivAt γ (-((t⁻¹)^2 • ex + ey)) t := by
        simpa [γ, ex, ey, inv_pow] using
          (hasDerivAt_inv ht').prodMk ((hasDerivAt_id' t).const_sub x⁻¹)
      refine (hasDerivAt_along_gradient (hDu' (γ t)) hd ex).congr_deriv ?_
      simp only [map_neg, map_add, map_smul, neg_apply, add_apply, smul_apply,
        smul_eq_mul, neg_eq_zero]
      exact hPDE (γ t)
    -- adapted from `phi_const` in proofs/mo-173492.lean
    have hc := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hγ t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hγ t ht).deriv)
      (mem_Ioi.mpr (inv_pos.mpr hx)) (mem_Ioi.mpr zero_lt_one)
    simpa [γ] using hc
  have hvBound (x : ℝ) (hx : 1 ≤ x) : v (x, 0) ≤ v (1, -1) := by
    have hx' : 0 < x := zero_lt_one.trans_le hx
    rw [hchar x hx']
    exact hanti.antitone (by linarith [inv_pos.mpr hx'] : -1 ≤ x⁻¹ - 1)
  have huLine (x : ℝ) : HasDerivAt (fun t : ℝ => u (t, 0)) (v (x, 0)) x :=
    (hu' (x, 0)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : ℝ)))
  have hupper (x : ℝ) (hx : 1 ≤ x) :
      u (x, 0) - u (1, 0) ≤ v (1, -1) * (x - 1) := by
    have hd : Differentiable ℝ (fun t : ℝ => u (t, 0)) :=
      fun t => (huLine t).differentiableAt
    refine (convex_Ici (1 : ℝ)).image_sub_le_mul_sub_of_deriv_le
      hd.continuous.continuousOn hd.differentiableOn ?_ 1 (by simp) x hx hx
    intro t ht
    rw [(huLine t).deriv]
    exact hvBound t (interior_subset ht)
  have hnonneg (p w : ℝ × ℝ) : 0 ≤ H p w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hpos p w hw).le
  -- The supporting plane at (1, -2) has strictly larger horizontal slope.
  have hlower (x : ℝ) :
      v (1, -2) * (x - 1) + 2 * fderiv ℝ u (1, -2) ey ≤ u (x, 0) - u (1, -2) := by
    have hs := supporting_plane hu' hDu' hnonneg (1, -2) (x, 0)
    have hvec : (x, (0 : ℝ)) - (1, -2) = (x - 1) • ex + (2 : ℝ) • ey := by
      ext <;> norm_num [ex, ey]
    rw [hvec, map_add, map_smul, map_smul] at hs
    simpa only [smul_eq_mul, mul_comm (x - 1), v] using hs
  let gap := v (1, -2) - v (1, -1)
  have hgap : 0 < gap := sub_pos.mpr (hanti (by norm_num : (-2 : ℝ) < -1))
  let C := u (1, 0) - u (1, -2) - 2 * fderiv ℝ u (1, -2) ey
  have hbound (x : ℝ) (hx : 1 ≤ x) : gap * (x - 1) ≤ C := by
    dsimp [gap, C]
    linarith [hlower x, hupper x hx]
  let x := 1 + (max C 0 + 1) / gap
  have hx : 1 ≤ x := le_add_of_nonneg_right (div_nonneg (by positivity) hgap.le)
  have hval : gap * (x - 1) = max C 0 + 1 := by
    dsimp [x]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hgap.ne']
  linarith [hbound x hx, le_max_left C 0]
