import OMAStatements.S_arxiv_2302_03433

open OMA.S_arxiv_2302_03433

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03433.main := by
  classical
  intro X _ _ _ A hsep htrunc F hF x hxF
  have exists_real_sep : ∀ y : X, y ≠ x →
      ∃ r ∈ A, (∀ z, (r z).im = 0) ∧ (r x).re ≠ (r y).re := by
    intro y hyx
    obtain ⟨_, ⟨g, hgA, rfl⟩, hgne⟩ := hsep hyx.symm
    have hgA' : g ∈ A := hgA
    have hgstar : star g ∈ A := star_mem hgA'
    by_cases hre : (g x).re = (g y).re
    · refine ⟨Complex.I • (g - star g), A.smul_mem (A.sub_mem hgA' hgstar) Complex.I, ?_, ?_⟩
      · intro z
        simp [Complex.mul_im]
      · intro h
        apply hgne
        apply Complex.ext hre
        have him : -2 * (g x).im = -2 * (g y).im := by
          simpa [Complex.mul_re, Complex.star_def, two_mul] using h
        linarith
    · refine ⟨g + star g, A.add_mem hgA' hgstar, ?_, ?_⟩
      · intro z
        simp
      · intro h
        apply hre
        have hre2 : 2 * (g x).re = 2 * (g y).re := by
          simpa [Complex.star_def, two_mul] using h
        linarith
  have exists_loc_zero : ∀ y ∈ F,
      ∃ u ∈ A, u x = 1 ∧ ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, u z = 0 := by
    intro y hyF
    have hyx : y ≠ x := fun h => hxF (h ▸ hyF)
    obtain ⟨r, hrA, hrim, hrne⟩ := exists_real_sep y hyx
    set a : ℝ := (r x).re
    set b : ℝ := (r y).re
    have hab : a - b ≠ 0 := sub_ne_zero.mpr hrne
    set h : C(X, ℂ) := (((a - b)⁻¹ : ℝ) : ℂ) • (r - (b : ℂ) • (1 : C(X, ℂ)))
    have hhA : h ∈ A := by
      refine A.smul_mem (A.sub_mem hrA (A.smul_mem A.one_mem _)) _
    have hhim : ∀ z, (h z).im = 0 := by
      intro z
      simp [h, Complex.mul_im, hrim z]
    have hhx : (h x).re = 1 := by
      have hx1 : h x = 1 := by
        change (((a - b)⁻¹ : ℝ) : ℂ) * (r x - (b : ℂ) * 1) = 1
        rw [mul_one, show r x - (b : ℂ) = ((a - b : ℝ) : ℂ) by
          apply Complex.ext <;> simp [a, b, hrim x],
          ← Complex.ofReal_mul, inv_mul_cancel₀ hab, Complex.ofReal_one]
      simp [hx1]
    have hhy : (h y).re = 0 := by
      simp [h, b]
    set f : C(X, ℂ) := (2 : ℂ) • h - (1 : C(X, ℂ))
    have hfA : f ∈ A := A.sub_mem (A.smul_mem hhA 2) A.one_mem
    have hfim : ∀ z, (f z).im = 0 := by
      intro z
      simp [f, Complex.mul_im, hhim z]
    have hfx : (f x).re = 1 := by
      simp [f, hhx]
      norm_num
    have hfy : (f y).re = -1 := by
      simp [f, hhy]
    set g : C(X, ℂ) := (1 : C(X, ℂ)) - f
    have hgA : g ∈ A := A.sub_mem A.one_mem hfA
    have hgim : ∀ z, (g z).im = 0 := by
      intro z
      simp [g, hfim z]
    set u : C(X, ℂ) := (1 : C(X, ℂ)) - truncate g
    have huA : u ∈ A := A.sub_mem A.one_mem (htrunc g hgA hgim)
    refine ⟨u, huA, ?_, { z : X | (f z).re < 0 }, ?_, ?_, ?_⟩
    · apply Complex.ext
      · simp [u, truncate, g, hfx]
      · simp [u, truncate]
    · exact isOpen_lt (Complex.continuous_re.comp f.continuous) continuous_const
    · change (f y).re < 0
      linarith
    · intro z hz
      have hfz : (f z).re < 0 := hz
      have h1 : 1 ≤ (g z).re := by
        simp only [g, ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.one_apply, Complex.sub_re,
          Complex.one_re]
        linarith
      apply Complex.ext
      · simp [u, truncate, min_eq_right h1]
      · simp [u, truncate]
  choose u huA hux U hUopen hyU hUz using fun y : F => exists_loc_zero y.1 y.2
  have hFcomp : IsCompact F := hF.isCompact
  have hcov : F ⊆ ⋃ y : F, U y := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hFcomp.elim_finite_subcover U hUopen hcov
  refine ⟨∏ y ∈ s, u y, A.prod_mem (fun y _ => huA y), ?_, ?_⟩
  · simp [hux]
  · intro y hyF
    have hycov : y ∈ ⋃ i ∈ s, U i := hs hyF
    simp only [Set.mem_iUnion, exists_prop] at hycov
    obtain ⟨i, his, hyUi⟩ := hycov
    have huiz : (u i) y = 0 := hUz i y hyUi
    have hprod : (∏ j ∈ s, u j) y = ∏ j ∈ s, u j y := by
      clear huA hux hUopen hyU hUz hs hyF his hyUi huiz
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih => simp [Finset.prod_insert hat, ih]
    rw [hprod]
    exact Finset.prod_eq_zero his huiz
