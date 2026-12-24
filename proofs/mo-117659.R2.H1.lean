import OMAReductions.R_mo_117659_R2

/- Credit: @bigdegenenergy. -/

private theorem affine_unit_sphere_isometry {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (A : E →ₗ[ℝ] E) (b : E) (hf : ∃ x y, f x ≠ f y)
    (ha : ∀ x, (f x : E) = A (x : E) + b) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x, (f x : E) = U (x : E) := by
  have hunit (u : E) (hu : ‖u‖ = 1) : ‖A u + b‖ = 1 := by
    let x : Metric.sphere (0 : E) 1 := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    simpa only [ha x] using (mem_sphere_zero_iff_norm.mp (f x).property)
  -- Applying the norm condition to antipodal points separates the cross term.
  have hdata (u : E) (hu : ‖u‖ = 1) :
      inner ℝ (A u) b = 0 ∧ ‖A u‖ ^ 2 = 1 - ‖b‖ ^ 2 := by
    have hminus : ‖A u - b‖ = 1 := by
      calc
        ‖A u - b‖ = ‖-(A u - b)‖ := (norm_neg _).symm
        _ = ‖A (-u) + b‖ := by rw [neg_sub, A.map_neg, sub_eq_add_neg, add_comm b]
        _ = 1 := hunit (-u) (by simpa only [norm_neg] using hu)
    have hp := norm_add_sq_real (A u) b
    have hm := norm_sub_sq_real (A u) b
    rw [hunit u hu] at hp
    rw [hminus] at hm
    constructor <;> linarith only [hp, hm]
  have hnormalized (x : E) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let k := Real.sqrt (1 - ‖b‖ ^ 2)
  have hscale (x : E) : ‖A x‖ = k * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have h : ‖A (‖x‖⁻¹ • x)‖ = k := by
      dsimp [k]
      rw [← (hdata _ (hnormalized x hx)).2, Real.sqrt_sq (norm_nonneg _)]
    rw [A.map_smul, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg x), inv_mul_eq_div] at h
    exact (div_eq_iff (norm_ne_zero_iff.mpr hx)).mp h
  have hk : k ≠ 0 := by
    intro hk0
    have hzero (x : E) : A x = 0 := norm_eq_zero.mp (by rw [hscale, hk0, zero_mul])
    obtain ⟨x, y, hxy⟩ := hf
    apply hxy
    apply Subtype.ext
    simp only [ha, hzero]
  have hinj : Function.Injective A := by
    intro x y hxy
    have h : A (x - y) = 0 := by rw [A.map_sub, hxy, sub_self]
    have hz : k * ‖x - y‖ = 0 := (hscale (x - y)).symm.trans (by simp [h])
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hk))
  have hsurj : Function.Surjective A := LinearMap.surjective_of_injective hinj
  -- Surjectivity lets us test the orthogonality condition against b itself.
  have hb : b = 0 := by
    by_contra hb
    obtain ⟨x, hx⟩ := hsurj b
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hb (hx.symm.trans A.map_zero)
    have ho := (hdata _ (hnormalized x hx0)).1
    rw [A.map_smul, hx, real_inner_smul_left, real_inner_self_eq_norm_sq] at ho
    exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx0))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hb))) ho
  have hnorm (x : E) : ‖A x‖ = ‖x‖ := by
    simpa [k, hb] using hscale x
  let U : E ≃ₗᵢ[ℝ] E := ⟨LinearEquiv.ofBijective A ⟨hinj, hsurj⟩, hnorm⟩
  refine ⟨U, fun x => ?_⟩
  change (f x : E) = A (x : E)
  simpa only [hb, add_zero] using ha x

theorem OMA.solution : OMA.R_mo_117659_R2.H1 := by
  intro n
  dsimp only
  intro f A b hf ha
  exact affine_unit_sphere_isometry f A b hf ha
