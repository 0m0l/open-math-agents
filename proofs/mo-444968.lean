import OMAStatements.S_mo_444968

-- Problem: mo-444968
-- Statement: statements/mo-444968.lean (declaration OMA.S_mo_444968.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_444968.main := by
  open MeasureTheory in
  intro k d hk hkd
  have hFpos : ∀ x : ℝ, 0 < Real.exp x / (1 + Real.exp x) := fun x =>
    div_pos (Real.exp_pos x) (by linarith [Real.exp_pos x])
  have hν : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ x : ℝ, ν (Set.Iic x) = ENNReal.ofReal (Real.exp x / (1 + Real.exp x)) := by
    have hmeas : Measurable (fun u : ℝ => Real.log (u / (1 - u))) :=
      Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))
    refine ⟨(volume.restrict (Set.Ioo (0:ℝ) 1)).map (fun u : ℝ => Real.log (u / (1 - u))), ?_, ?_⟩
    · constructor
      rw [Measure.map_apply hmeas MeasurableSet.univ]
      simp
    · intro x
      rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply (hmeas measurableSet_Iic)]
      have hset : (fun u : ℝ => Real.log (u / (1 - u))) ⁻¹' Set.Iic x ∩ Set.Ioo (0:ℝ) 1
          = Set.Ioc 0 (Real.exp x / (1 + Real.exp x)) := by
        ext u
        have he := Real.exp_pos x
        have h1e : 0 < 1 + Real.exp x := by linarith
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have h4 : 0 < 1 - u := by linarith
          rw [Real.log_le_iff_le_exp (div_pos h2 h4), div_le_iff₀ h4] at h1
          refine ⟨h2, ?_⟩
          rw [le_div_iff₀ h1e]
          nlinarith
        · rintro ⟨h2, h3⟩
          rw [le_div_iff₀ h1e] at h3
          have h5 : u < 1 := by
            by_contra hcon
            have hcon' : 1 ≤ u := not_lt.mp hcon
            have h6 := mul_le_mul_of_nonneg_right hcon' h1e.le
            linarith
          have h4 : 0 < 1 - u := by linarith
          refine ⟨?_, h2, h5⟩
          rw [Real.log_le_iff_le_exp (div_pos h2 h4), div_le_iff₀ h4]
          nlinarith
      rw [hset, Real.volume_Ioc, sub_zero]
  obtain ⟨ν, hνp, hνI⟩ := hν
  haveI := hνp
  obtain ⟨μ, hμp, hμ⟩ : ∃ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ ∧
      ∀ s : Fin d → Set ℝ, μ (Set.univ.pi s) = ∏ i, ν (s i) :=
    ⟨Measure.pi (fun _ : Fin d => ν), inferInstance, fun s => Measure.pi_pi _ s⟩
  haveI := hμp
  obtain ⟨l, hl⟩ : ∃ l : Fin d, l.val = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : Fin k → Fin d, ∀ j, (ι j).val = j.val :=
    ⟨fun j => ⟨j.val, lt_trans j.isLt hkd⟩, fun j => rfl⟩
  obtain ⟨j0, -⟩ : ∃ j0 : Fin k, True := ⟨⟨0, by omega⟩, trivial⟩
  have hιl : ∀ j, ι j ≠ l := by
    intro j h
    have h1 := hι j
    rw [h, hl] at h1
    have h2 := j.isLt
    omega
  have hιinj : ∀ j j', ι j = ι j' → j = j' := by
    intro j j' h
    have a := hι j
    have b := hι j'
    rw [h] at a
    exact Fin.ext (by omega)
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : (Fin d → ℝ) → (Fin k → ℝ),
      ∀ z j, Ψ z j = z (ι j) * Real.exp (2 * z l) :=
    ⟨fun z j => z (ι j) * Real.exp (2 * z l), fun _ _ => rfl⟩
  have hΨ : ∀ n : WithTop ℕ∞, ContDiff ℝ n Ψ := by
    intro n
    refine contDiff_pi.2 (fun j => ?_)
    simp only [hΨdef]
    first
      | exact (contDiff_apply ℝ ℝ (ι j)).mul
          ((contDiff_const (c := (2:ℝ))).mul (contDiff_apply ℝ ℝ l)).exp
      | fun_prop
  have hder : ∀ (n : ℕ) (x h : Fin n → ℝ), HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
    intro n x h
    have h1 := ((hasDerivAt_id (0:ℝ)).smul_const h).const_add x
    first
      | simpa using h1
      | (rw [one_smul] at h1; exact h1)
  have hsurj : ∀ x : Fin d → ℝ, Function.Surjective (fderiv ℝ Ψ x) := by
    intro x w
    have hF0 : DifferentiableAt ℝ Ψ x := by
      first
        | exact (hΨ 1).differentiable one_ne_zero x
        | exact (hΨ 1).differentiable le_rfl x
    obtain ⟨h, h1, h2⟩ : ∃ h : Fin d → ℝ,
        (∀ j, h (ι j) = w j * Real.exp (-(2 * x l))) ∧ h l = 0 := by
      refine ⟨fun i => if hi : i.val < k then w ⟨i.val, hi⟩ * Real.exp (-(2 * x l)) else 0, ?_, ?_⟩
      · intro j
        have hj : (ι j).val < k := by
          rw [hι j]
          exact j.isLt
        have hj' : (⟨(ι j).val, hj⟩ : Fin k) = j := Fin.ext (hι j)
        first
          | (beta_reduce; rw [dif_pos hj, hj'])
          | simp only [dif_pos hj, hj']
      · have hn : ¬ l.val < k := by omega
        simp only [dif_neg hn]
    refine ⟨h, ?_⟩
    have e : x + (0:ℝ) • h = x := by simp
    have hF : HasFDerivAt Ψ (fderiv ℝ Ψ x) (x + (0:ℝ) • h) := by
      rw [e]
      exact hF0.hasFDerivAt
    have hp := hder d x h
    have hc : HasDerivAt (Ψ ∘ fun t : ℝ => x + t • h) (fderiv ℝ Ψ x h) 0 := by
      first
        | exact HasFDerivAt.comp_hasDerivAt (0:ℝ) hF hp
        | exact HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hF hp rfl
    have heq : (Ψ ∘ fun t : ℝ => x + t • h) = fun t : ℝ => Ψ x + t • w := by
      funext t j
      simp only [Function.comp_apply, hΨdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2,
        mul_zero, add_zero]
      have he : Real.exp (-(2 * x l)) * Real.exp (2 * x l) = 1 := by
        rw [← Real.exp_add]
        simp
      linear_combination (t * w j) * he
    rw [heq] at hc
    exact hc.unique (hder k (Ψ x) w)
  have hcdf : ∀ x : Fin d → ℝ, (μ {z | ∀ i, z i ≤ x i}).toReal
      = ∏ i, Real.exp (x i) / (1 + Real.exp (x i)) := by
    intro x
    have hs : {z : Fin d → ℝ | ∀ i, z i ≤ x i} = Set.univ.pi (fun i => Set.Iic (x i)) := by
      ext z
      constructor
      · intro h
        have h' : ∀ i, z i ≤ x i := h
        exact Set.mem_univ_pi.2 (fun i => Set.mem_Iic.2 (h' i))
      · intro h
        have h' : ∀ i, z i ≤ x i := fun i => Set.mem_Iic.1 (Set.mem_univ_pi.1 h i)
        exact h'
    rw [hs, hμ, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    show (ν (Set.Iic (x i))).toReal = _
    rw [hνI, ENNReal.toReal_ofReal (hFpos _).le]
  have hcd : ∀ n : WithTop ℕ∞,
      ContDiff ℝ n (fun x : Fin d → ℝ => (μ {z | ∀ i, z i ≤ x i}).toReal) := by
    intro n
    have hfe : (fun x : Fin d → ℝ => (μ {z | ∀ i, z i ≤ x i}).toReal)
        = fun x : Fin d → ℝ => ∏ i, Real.exp (x i) / (1 + Real.exp (x i)) := funext hcdf
    rw [hfe]
    have hterm : ∀ i : Fin d,
        ContDiff ℝ n (fun x : Fin d → ℝ => Real.exp (x i) / (1 + Real.exp (x i))) := by
      intro i
      have h1 : ContDiff ℝ n (fun x : Fin d → ℝ => Real.exp (x i)) :=
        (contDiff_apply ℝ ℝ i).exp
      have h2 : ContDiff ℝ n (fun x : Fin d → ℝ => 1 + Real.exp (x i)) :=
        contDiff_const.add h1
      exact h1.div h2 (fun x => ne_of_gt (by linarith [Real.exp_pos (x i)]))
    have hall : ∀ s : Finset (Fin d),
        ContDiff ℝ n (fun x : Fin d → ℝ => ∏ i ∈ s, Real.exp (x i) / (1 + Real.exp (x i))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact contDiff_const
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hterm a).mul ih
    exact hall Finset.univ
  have hIoc : 0 < (ν (Set.Ioc (0:ℝ) 1)).toReal := by
    refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
    have h1 : ν (Set.Iic (1:ℝ)) ≤ ν (Set.Iic (0:ℝ)) + ν (Set.Ioc (0:ℝ) 1) := by
      rw [← Set.Iic_union_Ioc_eq_Iic (zero_le_one : (0:ℝ) ≤ 1)]
      exact measure_union_le _ _
    rw [h0, add_zero, hνI 1, hνI 0, ENNReal.ofReal_le_ofReal_iff (hFpos 0).le] at h1
    have p0 := Real.exp_pos (0:ℝ)
    have p1 := Real.exp_pos (1:ℝ)
    have hlt : Real.exp (0:ℝ) < Real.exp 1 := Real.exp_lt_exp.2 one_pos
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h1
    nlinarith
  obtain ⟨T, hT1, hT2⟩ : ∃ T : Fin d → Set ℝ, T (ι j0) = Set.Ioc (0:ℝ) 1 ∧
      ∀ i, i ≠ ι j0 → T i = Set.Iic (0:ℝ) :=
    ⟨fun i => if i = ι j0 then Set.Ioc (0:ℝ) 1 else Set.Iic (0:ℝ), by simp,
      by intro i hi; simp [hi]⟩
  have hTpos : ∀ i, 0 < (ν (T i)).toReal := by
    intro i
    by_cases h : i = ι j0
    · rw [h, hT1]
      exact hIoc
    · rw [hT2 i h, hνI, ENNReal.toReal_ofReal (hFpos _).le]
      exact hFpos _
  have hTm : ∀ i, MeasurableSet (T i) := by
    intro i
    by_cases h : i = ι j0
    · rw [h, hT1]
      exact measurableSet_Ioc
    · rw [hT2 i h]
      exact measurableSet_Iic
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∏ i ∈ Finset.univ.erase l, (ν (T i)).toReal := ⟨_, rfl⟩
  have hC : 0 < C := by
    rw [hCdef]
    exact Finset.prod_pos (fun i _ => hTpos i)
  obtain ⟨line, hline1, hline2⟩ : ∃ line : ℝ → Fin k → ℝ,
      (∀ t, line t j0 = t) ∧ ∀ t j, j ≠ j0 → line t j = 0 :=
    ⟨fun t j => if j = j0 then t else 0, by intro t; simp, by intro t j hj; simp [hj]⟩
  have hl0 : line 0 = 0 := by
    funext j
    by_cases h : j = j0
    · rw [h, hline1, Pi.zero_apply]
    · rw [hline2 0 j h, Pi.zero_apply]
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin k → ℝ) → ℝ,
      G = fun y : Fin k → ℝ => (μ {z | ∀ j, Ψ z j ≤ y j}).toReal := ⟨_, rfl⟩
  have hGv : ∀ y : Fin k → ℝ, G y = (μ {z | ∀ j, Ψ z j ≤ y j}).toReal := fun y => by rw [hGdef]
  have hkey : ∀ n : ℕ, Real.exp (-(n:ℝ)) / (1 + Real.exp (-(n:ℝ))) * C
      ≤ G (line (Real.exp (-(2 * (n:ℝ))))) - G 0 := by
    intro n
    obtain ⟨s, hs1, hs2⟩ : ∃ s : Fin d → Set ℝ, s l = Set.Iic (-(n:ℝ)) ∧
        ∀ i, i ≠ l → s i = T i :=
      ⟨fun i => if i = l then Set.Iic (-(n:ℝ)) else T i, by simp, by intro i hi; simp [hi]⟩
    have hBm : MeasurableSet (Set.univ.pi s) := by
      refine MeasurableSet.univ_pi (fun i => ?_)
      by_cases h : i = l
      · rw [h, hs1]
        exact measurableSet_Iic
      · rw [hs2 i h]
        exact hTm i
    have hmem : ∀ z ∈ Set.univ.pi s, 0 < z (ι j0) ∧ z (ι j0) ≤ 1 ∧ z l ≤ -(n:ℝ) ∧
        ∀ j, j ≠ j0 → z (ι j) ≤ 0 := by
      intro z hz
      have hz' := Set.mem_univ_pi.1 hz
      have a := hz' (ι j0)
      rw [hs2 _ (hιl j0), hT1] at a
      have b := hz' l
      rw [hs1] at b
      refine ⟨(Set.mem_Ioc.1 a).1, (Set.mem_Ioc.1 a).2, Set.mem_Iic.1 b, fun j hj => ?_⟩
      have c := hz' (ι j)
      rw [hs2 _ (hιl j), hT2 _ (fun h => hj (hιinj _ _ h))] at c
      exact Set.mem_Iic.1 c
    have hB : (μ (Set.univ.pi s)).toReal
        = Real.exp (-(n:ℝ)) / (1 + Real.exp (-(n:ℝ))) * C := by
      have e1 : (ν (s l)).toReal = Real.exp (-(n:ℝ)) / (1 + Real.exp (-(n:ℝ))) := by
        rw [hs1, hνI, ENNReal.toReal_ofReal (hFpos _).le]
      have e2 : ∏ i ∈ Finset.univ.erase l, (ν (s i)).toReal = C := by
        rw [hCdef]
        refine Finset.prod_congr rfl (fun i hi => ?_)
        rw [hs2 i (Finset.ne_of_mem_erase hi)]
      have e3 : (ν (s l)).toReal * ∏ i ∈ Finset.univ.erase l, (ν (s i)).toReal
          = ∏ i, (ν (s i)).toReal :=
        Finset.mul_prod_erase Finset.univ (fun i => (ν (s i)).toReal) (Finset.mem_univ l)
      rw [hμ, ENNReal.toReal_prod, ← e3, e1, e2]
    have hdisj : Disjoint {z : Fin d → ℝ | ∀ j, Ψ z j ≤ (0 : Fin k → ℝ) j} (Set.univ.pi s) := by
      refine Set.disjoint_left.2 (fun z hz hz2 => ?_)
      have h0 : ∀ j, Ψ z j ≤ (0 : Fin k → ℝ) j := hz
      have h3 := h0 j0
      rw [hΨdef, Pi.zero_apply] at h3
      have h4 := mul_pos (hmem z hz2).1 (Real.exp_pos (2 * z l))
      linarith
    have hsub1 : {z : Fin d → ℝ | ∀ j, Ψ z j ≤ (0 : Fin k → ℝ) j}
        ⊆ {z : Fin d → ℝ | ∀ j, Ψ z j ≤ line (Real.exp (-(2 * (n:ℝ)))) j} := by
      intro z hz
      have h0 : ∀ j, Ψ z j ≤ (0 : Fin k → ℝ) j := hz
      have h3 : ∀ j, Ψ z j ≤ line (Real.exp (-(2 * (n:ℝ)))) j := by
        intro j
        have h4 := h0 j
        rw [Pi.zero_apply] at h4
        refine le_trans h4 ?_
        by_cases h : j = j0
        · rw [h, hline1]
          exact (Real.exp_pos _).le
        · rw [hline2 _ j h]
      exact h3
    have hsub2 : Set.univ.pi s
        ⊆ {z : Fin d → ℝ | ∀ j, Ψ z j ≤ line (Real.exp (-(2 * (n:ℝ)))) j} := by
      intro z hz
      obtain ⟨m1, m2, m3, m4⟩ := hmem z hz
      have h3 : ∀ j, Ψ z j ≤ line (Real.exp (-(2 * (n:ℝ)))) j := by
        intro j
        have hp := Real.exp_pos (2 * z l)
        by_cases h : j = j0
        · rw [h, hline1, hΨdef]
          have h5 : Real.exp (2 * z l) ≤ Real.exp (-(2 * (n:ℝ))) :=
            Real.exp_le_exp.2 (by linarith)
          have h6 := mul_le_mul_of_nonneg_right m2 hp.le
          linarith
        · rw [hline2 _ j h, hΨdef]
          exact mul_nonpos_of_nonpos_of_nonneg (m4 j h) hp.le
      exact h3
    have h1 : μ {z : Fin d → ℝ | ∀ j, Ψ z j ≤ (0 : Fin k → ℝ) j} + μ (Set.univ.pi s)
        ≤ μ {z : Fin d → ℝ | ∀ j, Ψ z j ≤ line (Real.exp (-(2 * (n:ℝ)))) j} := by
      rw [← measure_union hdisj hBm]
      exact measure_mono (Set.union_subset hsub1 hsub2)
    have h2 : (μ {z : Fin d → ℝ | ∀ j, Ψ z j ≤ (0 : Fin k → ℝ) j}).toReal
        + (μ (Set.univ.pi s)).toReal
        ≤ (μ {z : Fin d → ℝ | ∀ j, Ψ z j ≤ line (Real.exp (-(2 * (n:ℝ)))) j}).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [hB] at h2
    rw [hGv (line (Real.exp (-(2 * (n:ℝ))))), hGv 0]
    linarith
  have hnd : ¬ DifferentiableAt ℝ G 0 := by
    intro hG
    have hld : DifferentiableAt ℝ line 0 := by
      refine differentiableAt_pi.2 (fun j => ?_)
      by_cases h : j = j0
      · have hf : (fun t : ℝ => line t j) = fun t : ℝ => t := by
          funext t
          rw [h]
          exact hline1 t
        rw [hf]
        fun_prop
      · have hf : (fun t : ℝ => line t j) = fun _ : ℝ => (0:ℝ) := by
          funext t
          exact hline2 t j h
        rw [hf]
        exact differentiableAt_const _
    have hG' : DifferentiableAt ℝ G (line 0) := by
      rw [hl0]
      exact hG
    have hg : DifferentiableAt ℝ (G ∘ line) 0 := DifferentiableAt.comp (0:ℝ) hG' hld
    have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hg.hasDerivAt
    have hta : Filter.Tendsto (fun n : ℕ => 2 * (n:ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
    have ht0 : Filter.Tendsto (fun n : ℕ => Real.exp (-(2 * (n:ℝ)))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hta
    have ht : Filter.Tendsto (fun n : ℕ => Real.exp (-(2 * (n:ℝ)))) Filter.atTop
        (nhdsWithin (0:ℝ) {0}ᶜ) :=
      tendsto_nhdsWithin_iff.2 ⟨ht0, Filter.Eventually.of_forall
        (fun n => Set.mem_compl_singleton_iff.2 (Real.exp_pos _).ne')⟩
    have h2 : Filter.Tendsto (fun n : ℕ => (Real.exp (-(2 * (n:ℝ))))⁻¹ *
        (G (line (Real.exp (-(2 * (n:ℝ))))) - G 0)) Filter.atTop
        (nhds (deriv (G ∘ line) 0)) := by
      refine (h1.comp ht).congr (fun n => ?_)
      show (Real.exp (-(2 * (n:ℝ))))⁻¹ •
        (G (line (0 + Real.exp (-(2 * (n:ℝ))))) - G (line 0)) = _
      rw [zero_add, hl0, smul_eq_mul]
    have hbase : Filter.Tendsto (fun n : ℕ => (n:ℝ) * (C / 2)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const (half_pos hC) tendsto_natCast_atTop_atTop
    have hineq : ∀ n : ℕ, (n:ℝ) * (C / 2) ≤ (Real.exp (-(2 * (n:ℝ))))⁻¹ *
        (G (line (Real.exp (-(2 * (n:ℝ))))) - G 0) := by
      intro n
      have hti : (Real.exp (-(2 * (n:ℝ))))⁻¹ = Real.exp (2 * (n:ℝ)) := by
        rw [Real.exp_neg, inv_inv]
      rw [hti]
      have hep := Real.exp_pos (-(n:ℝ))
      have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      have hle1 : Real.exp (-(n:ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hhalf : Real.exp (-(n:ℝ)) / 2 ≤ Real.exp (-(n:ℝ)) / (1 + Real.exp (-(n:ℝ))) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith) hep.le
      have hsplit : Real.exp (n:ℝ) = Real.exp (2 * (n:ℝ)) * Real.exp (-(n:ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have s1 : (n:ℝ) * (C / 2) ≤ Real.exp (n:ℝ) * (C / 2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (n:ℝ)]) (by linarith)
      have s2 : Real.exp (n:ℝ) * (C / 2)
          = Real.exp (2 * (n:ℝ)) * (Real.exp (-(n:ℝ)) / 2 * C) := by
        rw [hsplit]
        ring
      have s3 : Real.exp (2 * (n:ℝ)) * (Real.exp (-(n:ℝ)) / 2 * C)
          ≤ Real.exp (2 * (n:ℝ)) * (G (line (Real.exp (-(2 * (n:ℝ))))) - G 0) :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_right hhalf hC.le) (hkey n)) (Real.exp_pos _).le
      exact le_trans s1 (le_trans (le_of_eq s2) s3)
    have h3 := Filter.tendsto_atTop_mono hineq hbase
    have ev1 := h2.eventually (Iio_mem_nhds (lt_add_one (deriv (G ∘ line) 0)))
    have ev2 := h3.eventually (Filter.eventually_ge_atTop (deriv (G ∘ line) 0 + 1))
    obtain ⟨n, a, b⟩ := (ev1.and ev2).exists
    exact absurd (Set.mem_Iio.1 a) (not_lt.2 b)
  rw [hGdef] at hnd
  exact ⟨μ, hμp, Ψ, hΨ _, hsurj, hcd _, hnd⟩
