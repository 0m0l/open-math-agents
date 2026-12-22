import OMAStatements.S_mo_509270

open OMA.S_mo_509270 MvPolynomial
open scoped Manifold ContDiff Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509270.main) := by
  intro h
  have hpiece : ∀ s : Set (Fin 2 → ℝ), ChartedSpace (Fin 0 → ℝ) s → s.Countable := by
    intro s c
    let _ := c
    have : DiscreteTopology s := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro x
      have hsrc : (chartAt (Fin 0 → ℝ) x).source = {x} := by
        ext y
        constructor
        · intro hy
          exact (chartAt (Fin 0 → ℝ) x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)
        · intro hy; rw [Set.mem_singleton_iff] at hy; rw [hy]; exact mem_chart_source _ x
      rw [← hsrc]; exact (chartAt (Fin 0 → ℝ) x).open_source
    have : Countable s := countable_of_Lindelof_of_discrete
    exact Set.countable_coe_iff.mp this
  have hcd : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => ![x 0 - x 1 ^ 2, x 0 ^ 2 - x 1 ^ 4]) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simp <;> fun_prop
  have htay : ∀ i, TaylorTruncation 2
      (fun x => (fun x : Fin 2 → ℝ => ![x 0 - x 1 ^ 2, x 0 ^ 2 - x 1 ^ 4]) x i)
      (![X 0 - X 1 ^ 2, X 0 ^ 2] i : MvPolynomial (Fin 2) ℝ) := by
    intro i
    fin_cases i
    · show TaylorTruncation 2 (fun x : Fin 2 → ℝ => x 0 - x 1 ^ 2) (X 0 - X 1 ^ 2)
      unfold TaylorTruncation
      refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp)), ?_⟩
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
      have e : (x 0 - x 1 ^ 2) - MvPolynomial.eval x (X 0 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)
          = 0 := by simp
      simp only [e, norm_zero]; positivity
    · show TaylorTruncation 2 (fun x : Fin 2 → ℝ => x 0 ^ 2 - x 1 ^ 4) (X 0 ^ 2)
      unfold TaylorTruncation
      refine ⟨by simp, ?_⟩
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) one_pos] with x hx
      have hx1 : ‖x‖ < 1 := by simpa using hx
      have h1 : |x 1| ≤ ‖x‖ := by
        have := norm_le_pi_norm x 1; rwa [Real.norm_eq_abs] at this
      have e : (x 0 ^ 2 - x 1 ^ 4) - MvPolynomial.eval x (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ)
          = -(x 1 ^ 4) := by simp
      simp only [e, norm_neg, norm_pow, Real.norm_eq_abs, one_mul, abs_norm]
      calc |x 1| ^ 4 ≤ ‖x‖ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h1 4
        _ ≤ ‖x‖ ^ (2 + 1) := pow_le_pow_of_le_one (norm_nonneg _) hx1.le (by norm_num)
  have hkrull : ringKrullDim (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span (Set.range (![X 0 - X 1 ^ 2, X 0 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ))) ≤
      ((2 - 2 : ℕ) : WithBot ℕ∞) := by
    have hK : Ring.KrullDimLE 0 (MvPolynomial (Fin 2) ℝ ⧸
        Ideal.span (Set.range (![X 0 - X 1 ^ 2, X 0 ^ 2] :
          Fin 2 → MvPolynomial (Fin 2) ℝ))) := Ring.krullDimLE_zero_iff.mpr fun J hJ => by
      apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := MvPolynomial (Fin 2) ℝ)
      have hP := hJ.comap (algebraMap (MvPolynomial (Fin 2) ℝ) _)
      have hmem : ∀ q ∈ Set.range (![X 0 - X 1 ^ 2, X 0 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ),
          q ∈ J.comap (algebraMap (MvPolynomial (Fin 2) ℝ) _) := by
        intro q hq
        rw [Ideal.mem_comap, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hq)]
        exact J.zero_mem
      have hX0 : (X 0 : MvPolynomial (Fin 2) ℝ) ∈ J.comap (algebraMap _ _) :=
        hP.mem_of_pow_mem 2 (hmem _ ⟨1, rfl⟩)
      have hX1 : (X 1 : MvPolynomial (Fin 2) ℝ) ∈ J.comap (algebraMap _ _) := by
        apply hP.mem_of_pow_mem 2
        have h0 := hmem _ ⟨0, rfl⟩
        convert Ideal.sub_mem _ hX0 h0 using 1
        simp
      have hM : (RingHom.ker (MvPolynomial.constantCoeff :
          MvPolynomial (Fin 2) ℝ →+* ℝ)).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _ (fun r => ⟨C r, by simp⟩)
      have hle : RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℝ →+* ℝ) ≤
          J.comap (algebraMap _ _) := by
        intro q hq
        have hq' : q ∈ idealOfVars (Fin 2) ℝ := by
          rw [← pow_one (idealOfVars (Fin 2) ℝ), mem_pow_idealOfVars_iff']
          intro x hx
          have : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
          subst this
          have := RingHom.mem_ker.mp hq
          rwa [MvPolynomial.constantCoeff_eq] at this
        refine (Ideal.span_le.mpr ?_) hq'
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hX0
        · exact hX1
      rw [← hM.eq_of_le hP.ne_top hle]; exact hM
    exact Ring.krullDimLE_iff.mp hK
  obtain ⟨U, hU, h0U, pieces, dims, hunion, hdims⟩ :=
    h 2 2 2 (fun x : Fin 2 → ℝ => ![x 0 - x 1 ^ 2, x 0 ^ 2 - x 1 ^ 4])
      ![X 0 - X 1 ^ 2, X 0 ^ 2] le_rfl two_pos hcd htay hkrull
  have hcount : ({x | (fun x : Fin 2 → ℝ => ![x 0 - x 1 ^ 2, x 0 ^ 2 - x 1 ^ 4]) x = 0} ∩ U).Countable := by
    rw [hunion]
    refine Set.countable_iUnion fun i => ?_
    obtain ⟨hd, hsp⟩ := hdims i
    have h0 : dims i = 0 := by omega
    rw [h0] at hsp
    obtain ⟨c, -⟩ := hsp
    exact hpiece _ c
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have hsub : Set.Ioo (-min ε 1) (min ε 1) ⊆ (fun x : Fin 2 → ℝ => x 1) ''
      ({x | (fun x : Fin 2 → ℝ => ![x 0 - x 1 ^ 2, x 0 ^ 2 - x 1 ^ 4]) x = 0} ∩ U) := by
    intro y hy
    have hy' : |y| < min ε 1 := abs_lt.mpr ⟨hy.1, hy.2⟩
    have hyε : |y| < ε := lt_of_lt_of_le hy' (min_le_left _ _)
    have hy1 : |y| < 1 := lt_of_lt_of_le hy' (min_le_right _ _)
    refine ⟨![y ^ 2, y], ⟨?_, hball ?_⟩, by simp⟩
    · show ![(![y ^ 2, y] : Fin 2 → ℝ) 0 - (![y ^ 2, y] : Fin 2 → ℝ) 1 ^ 2,
        (![y ^ 2, y] : Fin 2 → ℝ) 0 ^ 2 - (![y ^ 2, y] : Fin 2 → ℝ) 1 ^ 4] = 0
      ext i; fin_cases i <;> simp <;> ring
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
      intro i
      fin_cases i
      · have : |y| ^ 2 ≤ |y| := by nlinarith [abs_nonneg y]
        simp only [Real.norm_eq_abs]
        simp
        nlinarith [sq_abs y, abs_nonneg y]
      · simpa [Real.norm_eq_abs] using hyε
  have hc2 := (hcount.image (fun x : Fin 2 → ℝ => x 1)).mono hsub
  have hlt : -min ε 1 < min ε 1 := by
    have : 0 < min ε 1 := lt_min hε one_pos
    linarith
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hlt] at hc2
  exact absurd hc2 (not_le.mpr Cardinal.aleph0_lt_continuum)
