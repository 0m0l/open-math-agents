import OMAStatements.S_mo_344237

open OMA.S_mo_344237 Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

-- The scalar counterexample also appears in PR #194589.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344237.main) := by
  intro H
  let A : M 1 := fun _ _ => -Complex.I
  let v := Pi.basisFun ℂ (Fin 1)
  have hA : A.conjTranspose = -A := by
    ext i j
    change star (-Complex.I) = -(-Complex.I)
    simp
  have hev (j : Fin 1) : A.mulVec (v j) = (-Complex.I) • v j := by
    ext i
    simp [A, v, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Subsingleton.elim i (0 : Fin 1)]
  obtain ⟨x, _, hx, hl⟩ := H 1 1 zero_lt_one A (fun _ => 0) hA
    (by simp) analyticOnNhd_const (fun _ => -Complex.I) v
    (fun _ _ _ => Subsingleton.elim _ _) hev
  let f : ℝ → ℂ := fun t => x 0 t 0
  let g : ℝ → ℂ := fun t => f t / (t : ℂ)
  have hg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt g 0 t := by
    have hf : HasDerivAt f (f t / (t : ℂ)) t := by
      have hd := (hasDerivAt_pi.mp (hx 0 t ht)) 0
      have he : -(Complex.I / (t : ℂ) * (Complex.I * f t)) = f t / (t : ℂ) := by
        rw [div_mul_eq_mul_div, ← mul_assoc, Complex.I_mul_I]
        simp [neg_div]
      simpa [f, A, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← he] using hd
    have ht' := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa [g, div_mul_cancel₀ _ ht'] using hf.fun_div hc ht'
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hg t ht).deriv)
  have h₁ : Tendsto (fun t : ℝ => ‖(t : ℂ) ^ Complex.I * f t‖) (𝓝[>] 0) (𝓝 1) := by
    simpa [f, v, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul] using
      ((tendsto_pi_nhds.mp (hl 0)) 0).norm
  have h₀ : Tendsto (fun t : ℝ => ‖c‖ * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).const_mul ‖c‖
  refine one_ne_zero (tendsto_nhds_unique (h₁.congr' ?_) h₀)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have he : f t = c * (t : ℂ) :=
    (div_eq_iff (Complex.ofReal_ne_zero.mpr ht.1.ne')).mp (hc t ht)
  simp [he, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, abs_of_pos ht.1]
