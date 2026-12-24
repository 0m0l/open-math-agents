import OMAStatements.S_mo_160618

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_160618.main := by
  intro G M _ _ _ _ _ _ _ μ _ _ _ _ _ _ f φ hf hφ hφ_nn hsupp_anti hsupp_inter hφ_int
  have hint_φ : ∀ n, Integrable (φ n) μ := fun n =>
    (hφ n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_prod : ∀ n (x : M), Integrable (fun g : G => f (g⁻¹ • x) * φ n g) μ := fun n x =>
    ((hf.comp ((continuous_inv.smul continuous_const))).mul (hφ n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcont_act : Continuous (fun p : G × M => f (p.1⁻¹ • p.2)) :=
    hf.comp ((continuous_inv.comp continuous_fst).smul continuous_snd)
  constructor
  · intro n
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let U : Set (G × M) := {p | |f (p.1⁻¹ • p.2) - f (p.1⁻¹ • x₀)| < ε / 2}
    have hU_open : IsOpen U :=
      isOpen_lt ((hcont_act.sub (hf.comp (continuous_inv.comp continuous_fst |>.smul continuous_const))).abs)
        continuous_const
    have hU_sub : (Set.univ : Set G) ×ˢ ({x₀} : Set M) ⊆ U := by
      rintro ⟨g, x⟩ ⟨_, rfl⟩
      dsimp only [U]
      rw [Set.mem_setOf_eq, sub_self, abs_zero]
      linarith
    obtain ⟨W, V, _, hV_open, hW_sub, hV_sub, hWV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hU_open hU_sub
    have hx₀V : x₀ ∈ V := hV_sub rfl
    refine Filter.mem_of_superset (hV_open.mem_nhds hx₀V) fun x hxV => ?_
    show dist (∫ g, f (g⁻¹ • x) * φ n g ∂μ) (∫ g, f (g⁻¹ • x₀) * φ n g ∂μ) < ε
    rw [Real.dist_eq, ← integral_sub (hint_prod n x) (hint_prod n x₀)]
    have hpoint : ∀ g : G, |f (g⁻¹ • x) * φ n g - f (g⁻¹ • x₀) * φ n g| ≤ (ε / 2) * φ n g := by
      intro g
      rw [← sub_mul, abs_mul, abs_of_nonneg (hφ_nn n g)]
      have hgx : (g, x) ∈ U := hWV ⟨hW_sub (Set.mem_univ g), hxV⟩
      exact mul_le_mul_of_nonneg_right (le_of_lt hgx) (hφ_nn n g)
    have habs_int : Integrable (fun g : G => |f (g⁻¹ • x) * φ n g - f (g⁻¹ • x₀) * φ n g|) μ :=
      ((hint_prod n x).sub (hint_prod n x₀)).abs
    calc |∫ g, (f (g⁻¹ • x) * φ n g - f (g⁻¹ • x₀) * φ n g) ∂μ|
        ≤ ∫ g, |f (g⁻¹ • x) * φ n g - f (g⁻¹ • x₀) * φ n g| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ g, (ε / 2) * φ n g ∂μ :=
          integral_mono habs_int ((hint_φ n).const_mul (ε / 2)) hpoint
      _ = (ε / 2) * ∫ g, φ n g ∂μ := integral_const_mul _ _
      _ = ε / 2 := by rw [hφ_int n, mul_one]
      _ < ε := by linarith
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let U : Set (G × M) := {p | |f (p.1⁻¹ • p.2) - f p.2| < ε / 2}
    have hU_open : IsOpen U :=
      isOpen_lt ((hcont_act.sub (hf.comp continuous_snd)).abs) continuous_const
    have hU_sub : ({1} : Set G) ×ˢ (Set.univ : Set M) ⊆ U := by
      rintro ⟨g, x⟩ ⟨rfl, _⟩
      dsimp only [U]
      rw [Set.mem_setOf_eq, inv_one, one_smul, sub_self, abs_zero]
      linarith
    obtain ⟨W, V, hW_open, _, hW_sub, hV_sub, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hU_open hU_sub
    have h1W : (1 : G) ∈ W := hW_sub rfl
    have hanti : Antitone (fun n => tsupport (φ n)) :=
      antitone_nat_of_succ_le hsupp_anti
    have hinter_empty : (⋂ n : ℕ, tsupport (φ n) ∩ Wᶜ) = ∅ := by
      rw [← Set.iInter_inter, hsupp_inter]
      ext g
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]
      rintro rfl
      exact h1W
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed
      (fun n : ℕ => tsupport (φ n) ∩ Wᶜ)
      (fun n => (isClosed_tsupport (φ n)).inter hW_open.isClosed_compl)
      (by rw [Set.univ_inter]; exact hinter_empty)
    let N : ℕ := t.sup id
    have hKN : tsupport (φ N) ⊆ W := by
      intro g hg
      by_contra hgW
      have hmem : g ∈ Set.univ ∩ ⋂ n ∈ t, (tsupport (φ n) ∩ Wᶜ) := by
        refine ⟨Set.mem_univ g, Set.mem_iInter₂.mpr fun n hn => ?_⟩
        exact ⟨hanti (Finset.le_sup (f := id) hn) hg, hgW⟩
      rw [ht] at hmem
      exact hmem
    filter_upwards [eventually_ge_atTop N] with n hn x
    have hfx : f x = ∫ g, f x * φ n g ∂μ := by
      rw [integral_const_mul, hφ_int n, mul_one]
    rw [dist_comm, Real.dist_eq, hfx, ← integral_sub (hint_prod n x) ((hint_φ n).const_mul (f x))]
    have hpoint : ∀ g : G, |f (g⁻¹ • x) * φ n g - f x * φ n g| ≤ (ε / 2) * φ n g := by
      intro g
      by_cases hg : g ∈ tsupport (φ n)
      · rw [← sub_mul, abs_mul, abs_of_nonneg (hφ_nn n g)]
        have hgW : g ∈ W := hKN (hanti hn hg)
        have hgx : (g, x) ∈ U := hWV ⟨hgW, hV_sub (Set.mem_univ x)⟩
        exact mul_le_mul_of_nonneg_right (le_of_lt hgx) (hφ_nn n g)
      · have h0 : φ n g = 0 := image_eq_zero_of_notMem_tsupport hg
        simp [h0]
    have habs_int : Integrable (fun g : G => |f (g⁻¹ • x) * φ n g - f x * φ n g|) μ :=
      ((hint_prod n x).sub ((hint_φ n).const_mul (f x))).abs
    calc |∫ g, (f (g⁻¹ • x) * φ n g - f x * φ n g) ∂μ|
        ≤ ∫ g, |f (g⁻¹ • x) * φ n g - f x * φ n g| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ g, (ε / 2) * φ n g ∂μ :=
          integral_mono habs_int ((hint_φ n).const_mul (ε / 2)) hpoint
      _ = (ε / 2) * ∫ g, φ n g ∂μ := integral_const_mul _ _
      _ = ε / 2 := by rw [hφ_int n, mul_one]
      _ < ε := by linarith
