import OMAStatements.S_mo_113979
import Mathlib

open Matrix

/-- A real valued function that is complex differentiable has derivative zero. -/
private lemma deriv_zero_of_real {f : ℂ → ℂ} {z d : ℂ} (hf : ∀ w, (f w).im = 0)
    (h : HasDerivAt f d z) : d = 0 := by
  have key : ∀ c : ℂ, (d * c).im = 0 := by
    intro c
    have hl : HasDerivAt (fun s : ℝ => z + (s : ℂ) * c) c 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).const_add z
      simpa using this
    have hz : z + ((0 : ℝ) : ℂ) * c = z := by simp
    have hc : HasDerivAt (f ∘ fun s : ℝ => z + (s : ℂ) * c) (d * c) 0 := by
      have h' : HasDerivAt f d (z + ((0 : ℝ) : ℂ) * c) := by rw [hz]; exact h
      exact h'.comp (0 : ℝ) hl
    have him : HasDerivAt (fun s : ℝ => (Complex.imCLM ((f ∘ fun s : ℝ => z + (s : ℂ) * c) s)))
        (Complex.imCLM (d * c)) 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    have h0 : (fun s : ℝ => (Complex.imCLM ((f ∘ fun s : ℝ => z + (s : ℂ) * c) s))) =
        fun _ => (0 : ℝ) := by
      funext s; simp [hf]
    rw [h0] at him
    have := him.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa using this
  have h1 := key 1
  have h2 := key Complex.I
  simp at h1 h2
  exact Complex.ext h2 h1

private lemma not_diff_of_real {F : ℂ → ℂ} (hF : ∀ w, (F w).im = 0) {g : ℝ → ℂ} {c : ℂ}
    (hp : HasDerivAt g c 1) (hev : g =ᶠ[nhds (1 : ℝ)] fun s : ℝ => F s) (hc : c ≠ 0) :
    ¬ DifferentiableAt ℂ F 1 := by
  intro hd
  have h1 : HasDerivAt F (deriv F 1) ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]; exact hd.hasDerivAt
  have hr := h1.comp_ofReal
  have := (hp.congr_of_eventuallyEq hev.symm).unique hr
  rw [deriv_zero_of_real hF hd.hasDerivAt] at this
  exact hc this

private lemma det_smul_one (n : ℕ) (t : ℂ) :
    (t • (1 : Matrix (Fin n) (Fin n) ℂ)).det = t ^ n := by
  simp [Matrix.det_smul]

theorem OMA.solution : type_of% @OMA.S_mo_113979.main := by
  intro n hn
  refine ⟨⟨Units.map
      { toFun := fun M : Matrix (Fin n) (Fin n) ℂ => ((‖M.det‖ : ℝ) : ℂ)
        map_one' := by simp
        map_mul' := fun M N => by simp [Matrix.det_mul] }, fun A => rfl⟩,
    ⟨MonoidHom.toHomUnits
      { toFun := fun A : GL (Fin n) ℂ =>
          !![1, ((Real.log ‖(A : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ); 0, 1]
        map_one' := by simp [Matrix.one_fin_two]
        map_mul' := fun A B => by
          have hA : (A : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := (Matrix.isUnits_det_units A).ne_zero
          have hB : (B : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := (Matrix.isUnits_det_units B).ne_zero
          simp only [Units.val_mul, Matrix.det_mul, norm_mul]
          rw [Real.log_mul (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hB)]
          simp [Matrix.mul_fin_two, add_comm]
          }, fun A => rfl⟩, ?_, ?_⟩
  · refine not_diff_of_real (fun w => Complex.ofReal_im _) (g := fun s : ℝ => ((s ^ n : ℝ) : ℂ)) (hp := ?_) (hev := ?_) (c := (n : ℂ)) ?_
    · have := ((hasDerivAt_pow n (1 : ℝ)).ofReal_comp)
      simpa using this
    · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
      rw [det_smul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    · exact_mod_cast (show n ≠ 0 by omega)
  · refine not_diff_of_real (fun w => Complex.ofReal_im _) (g := fun s : ℝ => (((n : ℝ) * Real.log s : ℝ) : ℂ)) (hp := ?_) (hev := ?_) (c := (n : ℂ)) ?_
    · have := (((Real.hasDerivAt_log (one_ne_zero)).const_mul (n : ℝ)).ofReal_comp)
      simpa using this
    · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
      rw [det_smul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
        Real.log_pow]
    · exact_mod_cast (show n ≠ 0 by omega)
