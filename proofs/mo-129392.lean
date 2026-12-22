import OMAStatements.S_mo_129392

open MeasureTheory OMA.S_mo_129392

theorem OMA.solution : type_of% @OMA.S_mo_129392.main := by
  intro α _ ⟨W, hW⟩
  let f : L2T := MemLp.toLp (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) (memLp_const (1 : ℂ))
  have hf_coe : (f : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume] fun _ => (1 : ℂ) :=
    MemLp.coeFn_toLp (memLp_const (1 : ℂ))
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h0 : (f : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume] 0 := by
      rw [hf0]
      exact Lp.coeFn_zero ℂ 2 volume
    have hae : ∀ᵐ (_ : AddCircle (1 : ℝ)) ∂volume, (1 : ℂ) = 0 :=
      hf_coe.symm.trans h0
    rw [ae_iff] at hae
    have huniv : {a : AddCircle (1 : ℝ) | ¬ (1 : ℂ) = 0} = Set.univ := by
      ext a
      simp
    rw [huniv] at hae
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _) hae
  have hVf : V α f = f := by
    apply Lp.ext
    have hg : MeasurePreserving (fun t : AddCircle (1 : ℝ) => t + (α : AddCircle (1 : ℝ)))
        volume volume := measurePreserving_add_right volume (α : AddCircle (1 : ℝ))
    have h1 : (V α f : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume]
        (f : AddCircle (1 : ℝ) → ℂ) ∘ (fun t => t + (α : AddCircle (1 : ℝ))) :=
      Lp.coeFn_compMeasurePreserving f hg
    have h2 : (f : AddCircle (1 : ℝ) → ℂ) ∘ (fun t => t + (α : AddCircle (1 : ℝ))) =ᵐ[volume]
        (fun _ => (1 : ℂ)) ∘ (fun t => t + (α : AddCircle (1 : ℝ))) :=
      hg.quasiMeasurePreserving.ae_eq_comp hf_coe
    exact h1.trans (h2.trans hf_coe.symm)
  let x : L2Z := W.symm f
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hf_ne
    calc f = W x := (W.apply_symm_apply f).symm
      _ = W 0 := by rw [hx0]
      _ = 0 := map_zero W
  have hUx : U x = x := by
    apply W.injective
    rw [hW x]
    change V α (W (W.symm f)) = W (W.symm f)
    rw [W.apply_symm_apply, hVf]
  have hconst : ∀ n : ℤ, x n = x 0 := by
    have hstep : ∀ n : ℤ, x (n - 1) = x n := fun n =>
      congr_arg (fun y : L2Z => (y : ℤ → ℂ) n) hUx
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      have h1 := (hstep (↑k + 1)).symm
      rw [add_sub_cancel_right] at h1
      exact h1.trans ih
    | pred k ih =>
      have := hstep (-k)
      simpa [sub_eq_add_neg, add_comm] using this.trans ih
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    apply hx_ne
    ext n
    simp [hconst n, h0]
  have hmem := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num)] at hmem
  have hsum : Summable (fun _ : ℤ => ‖x 0‖ ^ (2 : ℝ)) := by
    convert hmem using 1
    ext n
    simp [hconst n]
  rw [summable_const_iff] at hsum
  have hnorm : ‖x 0‖ = 0 := by
    by_contra hn
    have : ‖x 0‖ ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0_ne) 2).ne'
    exact this hsum
  exact hx0_ne (norm_eq_zero.mp hnorm)
