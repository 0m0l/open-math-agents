import OMAStatements.S_mo_222829

open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_222829.main := by
  intro h
  obtain ⟨pt, hpt⟩ : ∃ pt : Fin 1 → ℝ, pt = fun _ => 2 := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : Set (Fin 1 → ℝ),
      X = Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-1 : ℝ) 1) ∪ {pt} := ⟨_, rfl⟩
  have hXc : IsCompact X := by
    rw [hXdef]
    exact (isCompact_univ_pi (fun _ => isCompact_Icc)).union isCompact_singleton
  have hptX : pt ∈ X := by
    rw [hXdef]
    exact Or.inr rfl
  have hfc : Continuous (fun x : Fin 1 → ℝ => max 0 (x 0 - 1)) := by fun_prop
  have hae : ∀ᵐ x ∂(volume : Measure (Fin 1 → ℝ)), x ≠ pt := by
    rw [ae_iff]
    simp
  have hzero : ∫ x, |MvPolynomial.eval x (0 : MvPolynomial (Fin 1) ℝ) - max 0 (x 0 - 1)|
      ∂(volume.restrict X) = 0 := by
    apply integral_eq_zero_of_ae
    rw [Filter.EventuallyEq, ae_restrict_iff' hXc.measurableSet]
    filter_upwards [hae] with x hx hxX
    rw [hXdef] at hxX
    rcases hxX with hx1 | hx2
    · have h1 := hx1 0 (Set.mem_univ 0)
      have h2 : max 0 (x 0 - 1) = 0 := max_eq_left (by linarith [h1.2])
      simp [h2]
    · exact absurd hx2 hx
  have hconv := h 1 X hXc (fun x => max 0 (x 0 - 1)) hfc.continuousOn (fun _ => 0)
    (fun n _ => ⟨by simp, fun q _ =>
      hzero.trans_le (integral_nonneg (fun x => abs_nonneg _))⟩)
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  obtain ⟨n, hn⟩ := (hconv (1 / 2) (by norm_num)).exists
  have h1 := hn pt hptX
  have hfpt : max (0 : ℝ) (pt 0 - 1) = 1 := by
    rw [hpt]
    show max (0 : ℝ) ((2 : ℝ) - 1) = 1
    rw [max_eq_right (by norm_num)]
    norm_num
  have e : MvPolynomial.eval pt (0 : MvPolynomial (Fin 1) ℝ) = 0 := map_zero _
  change dist (max (0 : ℝ) (pt 0 - 1)) (MvPolynomial.eval pt (0 : MvPolynomial (Fin 1) ℝ)) <
    1 / 2 at h1
  rw [hfpt, e, Real.dist_eq] at h1
  norm_num at h1
