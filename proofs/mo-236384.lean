import OMAStatements.S_mo_236384
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236384.main) := by
  intro h
  obtain ⟨φ, -, hφ⟩ := h (ℂ × ℂ) (fun x => (star x.2, star x.1))
    (by intro x; simp) (by intro x y; ext <;> simp)
    (by intro x y; ext <;> simp [mul_comm]) (by intro c x; ext <;> simp)
    (by intro x; simp only [Prod.norm_def, norm_star]; exact max_comm _ _) (Complex.I, -Complex.I) (by ext <;> simp)
  have hE : IsEmpty (spectrum ℝ ((Complex.I, -Complex.I) : ℂ × ℂ)) := by
    refine ⟨fun ⟨r, hr⟩ => ?_⟩
    rw [spectrum.mem_iff, Prod.isUnit_iff] at hr
    apply hr
    constructor
    · rw [isUnit_iff_ne_zero]
      intro h0
      have := congrArg Complex.im h0
      simp at this
    · rw [isUnit_iff_ne_zero]
      intro h0
      have := congrArg Complex.im h0
      simp at this
  have h0 : (⟨fun t => (t.val : ℂ), by fun_prop⟩ : C(spectrum ℝ ((Complex.I, -Complex.I) : ℂ × ℂ), ℂ)) = 0 := by
    ext t; exact (hE.false t).elim
  have h2 : φ 0 = (Complex.I, -Complex.I) := by
    exact (congrArg φ h0).symm.trans hφ
  rw [map_zero] at h2
  have h4 := congrArg (fun p : ℂ × ℂ => p.1.im) h2
  simp at h4
