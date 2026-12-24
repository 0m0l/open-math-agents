import OMAStatements.S_mo_410523
import Mathlib

open Real Complex Filter Topology OMA.S_mo_410523

private lemma bdSet_isClosed : IsClosed bdSet := by
  rw [← isOpen_compl_iff]
  rw [Metric.isOpen_iff]
  intro x hx
  have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
  have hxn : ∀ n : ℕ, x ≠ (1 : ℝ) / ((n : ℝ) + 1) := fun n h => hx (Or.inr ⟨n, h.symm⟩)
  by_cases hneg : x < 0
  · refine ⟨-x, by linarith, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hylt : y < 0 := by linarith
    rintro (rfl | ⟨n, hn⟩)
    · linarith
    · have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
  · have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hneg) hx0.symm
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / x)
    let S : Finset ℝ := (Finset.range N).image fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)
    have hx_not_mem : x ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_range]
      rintro ⟨n, _, hn⟩
      exact hxn n hn.symm
    have hS_closed : IsClosed (S : Set ℝ) := S.finite_toSet.isClosed
    have hmin : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.ball x δ, y ∉ (S : Set ℝ) :=
      Metric.isOpen_iff.mp hS_closed.isOpen_compl x hx_not_mem
    obtain ⟨δ, hδ, hδS⟩ := hmin
    refine ⟨min δ (x / 2), lt_min hδ (by linarith), fun y hy => ?_⟩
    have hyδ : y ∈ Metric.ball x δ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hyx : y ∈ Metric.ball x (x / 2) := Metric.ball_subset_ball (min_le_right _ _) hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hyx
    have hypos : x / 2 < y := by linarith
    rintro (rfl | ⟨n, hn⟩)
    · linarith
    · by_cases hlt : n < N
      · exact hδS y hyδ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hlt, hn⟩))
      · have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp hlt
        have hsmall : (1 : ℝ) / ((n : ℝ) + 1) < x / 2 := by
          have h1 : 2 / x < (n : ℝ) + 1 := by linarith
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have h2 : 2 < x * ((n : ℝ) + 1) := by
            have := (div_lt_iff₀ hxpos).mp h1; linarith
          linarith
        linarith

private lemma bdSet_not_discrete : ¬ DiscreteTopology bdSet := by
  intro hd
  have hopen : IsOpen ({⟨(0 : ℝ), Or.inl rfl⟩} : Set bdSet) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hUopen, hUeq⟩ := hopen
  have h0U : (0 : ℝ) ∈ U := by
    have : (⟨(0 : ℝ), Or.inl rfl⟩ : bdSet) ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]; rfl
    exact this
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hmem_bd : (1 : ℝ) / ((n : ℝ) + 1) ∈ bdSet := Or.inr ⟨n, rfl⟩
  have hball : (1 : ℝ) / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h2 : 1 < ε * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp h1; linarith
    linarith
  have hin : (⟨(1 : ℝ) / ((n : ℝ) + 1), hmem_bd⟩ : bdSet) ∈ Subtype.val ⁻¹' U :=
    hεU hball
  rw [hUeq] at hin
  have hzero : (1 : ℝ) / ((n : ℝ) + 1) = 0 := congrArg Subtype.val hin
  have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  linarith

private lemma bdSet_Ioo_discrete : DiscreteTopology {x : ℝ // x ∈ bdSet ∩ Set.Ioo 0 1} := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, hxbd, hxI⟩
  rcases hxbd with rfl | ⟨n, rfl⟩
  · exact (lt_irrefl 0 hxI.1).elim
  · have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := hxI.1
    let δ : ℝ := (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))
    have hδ : 0 < δ := by positivity
    rw [isOpen_induced_iff]
    refine ⟨Metric.ball ((1 : ℝ) / ((n : ℝ) + 1)) δ, Metric.isOpen_ball, ?_⟩
    ext ⟨y, hybd, hyI⟩
    constructor
    · intro hy
      change y ∈ Metric.ball _ δ at hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rcases hybd with rfl | ⟨m, rfl⟩
      · exact (lt_irrefl 0 hyI.1).elim
      · have hmeq : m = n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
            have hdiff : δ ≤ (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 1) := by
              dsimp only [δ]
              have h1 : (1 : ℝ) / ((n : ℝ)) - (1 : ℝ) / ((n : ℝ) + 1) ≤
                  (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 1) := by
                have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
                have hn_pos : (0 : ℝ) < (n : ℝ) := by
                  exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le m) hlt
                linarith [one_div_le_one_div_of_le hm_pos hm1]
              have h2 : (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
                  (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1) := by
                have hn_pos : (0 : ℝ) < (n : ℝ) := by
                  exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le m) hlt
                field_simp [hn_pos.ne', (by positivity : ((n : ℝ) + 1) ≠ 0),
                  (by positivity : ((n : ℝ) + 2) ≠ 0)]
                nlinarith
              linarith
            have hge : δ ≤ |(1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 1)| :=
              hdiff.trans (le_abs_self _)
            linarith
          · have hm1 : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
              have : n + 1 ≤ m := hgt
              exact_mod_cast Nat.succ_le_succ this
            have hdiff : δ ≤ (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((m : ℝ) + 1) := by
              dsimp only [δ]
              have h1 : (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2) ≤
                  (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((m : ℝ) + 1) := by
                linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 2) hm1]
              have h2 : (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
                  (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2) := by
                field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0),
                  (by positivity : ((n : ℝ) + 2) ≠ 0)]
                ring
              linarith
            have hge : δ ≤ |(1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 1)| := by
              rw [abs_sub_comm]; exact hdiff.trans (le_abs_self _)
            linarith
        subst hmeq; rfl
    · intro hy
      have : y = (1 : ℝ) / ((n : ℝ) + 1) := congrArg Subtype.val hy
      subst this; exact Metric.mem_ball_self hδ

private lemma isOpen_stripOpen : IsOpen stripOpen :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

private lemma isPreconnected_stripOpen : IsPreconnected stripOpen := by
  have hconv : Convex ℝ stripOpen := by
    intro x hx y hy a b ha hb hab
    constructor
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      by_cases ha0 : a = 0
      · subst ha0; simp at hab; subst hab; simpa using hy.1
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.1, hy.1]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      by_cases ha0 : a = 0
      · subst ha0; simp at hab; subst hab; simpa using hy.2
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.2, hy.2]
  exact hconv.isPreconnected

private lemma stripOpen_dense_stripClosed : stripClosed ⊆ closure stripOpen := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let y : ℝ := if z.im ≤ 1 / 2 then min (z.im + ε / 2) (3 / 4) else max (z.im - ε / 2) (1 / 4)
  refine ⟨⟨z.re, y⟩, ?_, ?_⟩
  · dsimp only [stripOpen, y]
    split_ifs with h
    · constructor
      · exact lt_min (by linarith [hz.1]) (by norm_num)
      · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · constructor
      · exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      · exact max_lt (by linarith [hz.2]) (by norm_num)
  · rw [Complex.dist_eq]
    have hsub : z - ⟨z.re, y⟩ = ((z.im - y : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    dsimp only [y]
    split_ifs with h
    · have h1 : z.im ≤ min (z.im + ε / 2) (3 / 4) := le_min (by linarith) (by linarith)
      have h2 : min (z.im + ε / 2) (3 / 4) ≤ z.im + ε / 2 := min_le_left _ _
      rw [abs_lt]; constructor <;> linarith
    · have h1 : max (z.im - ε / 2) (1 / 4) ≤ z.im := max_le (by linarith) (by linarith)
      have h2 : z.im - ε / 2 ≤ max (z.im - ε / 2) (1 / 4) := le_max_left _ _
      rw [abs_lt]; constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_410523.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, bdSet_isClosed, bdSet_not_discrete, bdSet_Ioo_discrete, ?_, ?_, ?_⟩
    · rintro x (rfl | ⟨n, rfl⟩)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
    · exact (isClosed_eq continuous_fst continuous_const).inter
        (bdSet_isClosed.preimage continuous_snd)
    · intro hd
      have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ bdSet} := ⟨rfl, Or.inl rfl⟩
      have hopen : IsOpen ({⟨((0 : ℝ), (0 : ℝ)), hmem⟩} : Set {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ bdSet}) :=
        isOpen_discrete _
      rw [isOpen_induced_iff] at hopen
      obtain ⟨U, hUopen, hUeq⟩ := hopen
      have h0U : ((0 : ℝ), (0 : ℝ)) ∈ U := by
        have : (⟨((0 : ℝ), (0 : ℝ)), hmem⟩ : {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ bdSet}) ∈
            Subtype.val ⁻¹' U := by rw [hUeq]; rfl
        exact this
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUopen ((0 : ℝ), (0 : ℝ)) h0U
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hmp : ((0 : ℝ), (1 : ℝ) / ((n : ℝ) + 1)) ∈ {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ bdSet} :=
        ⟨rfl, Or.inr ⟨n, rfl⟩⟩
      have hball : ((0 : ℝ), (1 : ℝ) / ((n : ℝ) + 1)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa using hε, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
        have h2 : 1 < ε * ((n : ℝ) + 1) := by have := (div_lt_iff₀ hε).mp h1; linarith
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
      have hin : (⟨((0 : ℝ), (1 : ℝ) / ((n : ℝ) + 1)), hmp⟩ : {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ bdSet}) ∈
          Subtype.val ⁻¹' U := hεU hball
      rw [hUeq] at hin
      have hzero : (1 : ℝ) / ((n : ℝ) + 1) = 0 := congrArg (fun p => p.val.2) hin
      linarith [show (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) by positivity]
    · haveI : DiscreteTopology {x : ℝ // x ∈ bdSet ∩ Set.Ioo 0 1} := bdSet_Ioo_discrete
      let f : {p : ℝ × ℝ // p ∈ {q : ℝ × ℝ | q.1 = 0 ∧ q.2 ∈ bdSet} ∧ p.2 ∈ Set.Ioo 0 1} →
          {x : ℝ // x ∈ bdSet ∩ Set.Ioo 0 1} :=
        fun p => ⟨p.val.2, p.prop.1.2, p.prop.2⟩
      have hcont : Continuous f :=
        (continuous_snd.comp continuous_subtype_val).subtype_mk _
      have hinj : Function.Injective f := by
        rintro ⟨⟨a₁, b₁⟩, ⟨ha₁, _⟩, _⟩ ⟨⟨a₂, b₂⟩, ⟨ha₂, _⟩, _⟩ h
        have hb : b₁ = b₂ := congrArg Subtype.val h
        apply Subtype.ext; ext <;> [exact ha₁.trans ha₂.symm; exact hb]
      exact DiscreteTopology.of_continuous_injective hcont hinj
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]) * Matrix.of ![![(0 : ℝ), -1], ![1, 0]] = -1
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · change (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]).transpose = -Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro v w; simp [Jstd, sympForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · intro us ut; simp [Jstd, sympForm, normSq2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · intro us ut h
      have h0 : us 0 - ut 1 = 0 := by
        have := congrFun h 0
        simpa [Jstd, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using this
      have h1 : us 1 + ut 0 = 0 := by
        have := congrFun h 1
        simpa [Jstd, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      refine ⟨by linarith, by linarith, ?_⟩
      have he : normSq2 (us + Jstd.mulVec ut) = normSq2 us + normSq2 ut - 2 * sympForm us ut := by
        simp [Jstd, sympForm, normSq2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [h] at he
      have h0n : normSq2 (0 : Fin 2 → ℝ) = 0 := by simp [normSq2]
      rw [h0n] at he; linarith
  · -- Unique continuation on open strip + closure extension to closed strip
    intro u v hcu hcv hdu hdv ⟨z₀, hz₀, hfreq⟩
    have hau : AnalyticOnNhd ℂ u stripOpen := hdu.analyticOnNhd isOpen_stripOpen
    have hav : AnalyticOnNhd ℂ v stripOpen := hdv.analyticOnNhd isOpen_stripOpen
    have heq_open : Set.EqOn u v stripOpen :=
      hau.eqOn_of_preconnected_of_frequently_eq hav isPreconnected_stripOpen hz₀ hfreq
    intro z hz
    have hcl : z ∈ closure stripOpen := stripOpen_dense_stripClosed hz
    have hsub : stripOpen ⊆ stripClosed := fun w hw => ⟨hw.1.le, hw.2.le⟩
    have hmem : z ∈ closure (stripClosed ∩ stripOpen) := by
      rwa [Set.inter_eq_self_of_subset_right hsub]
    have htend : Tendsto (fun w => w) (nhdsWithin z stripOpen) (nhds z) := nhdsWithin_le_nhds
    have htu : Tendsto u (nhdsWithin z stripOpen) (nhds (u z)) :=
      (hcu z hz).tendsto.mono_left (nhdsWithin_mono z hsub)
    have htv : Tendsto v (nhdsWithin z stripOpen) (nhds (v z)) :=
      (hcv z hz).tendsto.mono_left (nhdsWithin_mono z hsub)
    have hev : u =ᶠ[nhdsWithin z stripOpen] v :=
      eventually_of_mem self_mem_nhdsWithin fun w hw => heq_open hw
    haveI : (nhdsWithin z stripOpen).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique (htu.congr' hev) htv
  · -- Unique continuation from a boundary accumulation point when holomorphic on Ω ⊇ stripClosed
    intro Ω u v hΩopen hΩconn hsub hdu hdv ⟨z₀, hz₀, hfreq⟩
    have heq : Set.EqOn u v Ω :=
      (hdu.analyticOnNhd hΩopen).eqOn_of_preconnected_of_frequently_eq
        (hdv.analyticOnNhd hΩopen) hΩconn (hsub hz₀) hfreq
    exact fun z hz => heq (hsub hz)
  · -- C¹ Cauchy-Riemann / linearized Floer PDE ⇒ DifferentiableAt ℂ
    intro p q z hp hq dp_s dp_t dq_s dq_t hcr
    have hcr0 : dp_s - dq_t = 0 := by
      have := congrFun hcr 0
      simpa [Jstd, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dp_s, dp_t, dq_s, dq_t,
        sub_eq_add_neg] using this
    have hcr1 : dq_s + dp_t = 0 := by
      have := congrFun hcr 1
      simpa [Jstd, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dp_s, dp_t, dq_s, dq_t] using this
    have hpf : HasFDerivAt p (fderiv ℝ p (z.re, z.im)) (z.re, z.im) :=
      (hp.differentiableAt one_ne_zero).hasFDerivAt
    have hqf : HasFDerivAt q (fderiv ℝ q (z.re, z.im)) (z.re, z.im) :=
      (hq.differentiableAt one_ne_zero).hasFDerivAt
    have hp10 : fderiv ℝ p (z.re, z.im) (1, 0) = dp_s :=
      (hpf.comp_hasDerivAt z.re ((hasDerivAt_id' z.re).prodMk (hasDerivAt_const z.re z.im))).deriv.symm
    have hp01 : fderiv ℝ p (z.re, z.im) (0, 1) = dp_t :=
      (hpf.comp_hasDerivAt z.im ((hasDerivAt_const z.im z.re).prodMk (hasDerivAt_id' z.im))).deriv.symm
    have hq10 : fderiv ℝ q (z.re, z.im) (1, 0) = dq_s :=
      (hqf.comp_hasDerivAt z.re ((hasDerivAt_id' z.re).prodMk (hasDerivAt_const z.re z.im))).deriv.symm
    have hq01 : fderiv ℝ q (z.re, z.im) (0, 1) = dq_t :=
      (hqf.comp_hasDerivAt z.im ((hasDerivAt_const z.im z.re).prodMk (hasDerivAt_id' z.im))).deriv.symm
    have htoPair : HasFDerivAt (fun w : ℂ => (w.re, w.im))
        (Complex.reCLM.prod Complex.imCLM) z :=
      Complex.reCLM.hasFDerivAt.prodMk Complex.imCLM.hasFDerivAt
    have hpC : HasFDerivAt (fun w : ℂ => (p (w.re, w.im) : ℂ))
        (Complex.ofRealCLM.comp ((fderiv ℝ p (z.re, z.im)).comp (Complex.reCLM.prod Complex.imCLM))) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hpf.comp z htoPair)
    have hqC : HasFDerivAt (fun w : ℂ => Complex.I * (q (w.re, w.im) : ℂ))
        (Complex.I • (Complex.ofRealCLM.comp ((fderiv ℝ q (z.re, z.im)).comp (Complex.reCLM.prod Complex.imCLM)))) z :=
      (Complex.ofRealCLM.hasFDerivAt.comp z (hqf.comp z htoPair)).const_mul Complex.I
    have hsum : HasFDerivAt (fun w : ℂ => (p (w.re, w.im) : ℂ) + (q (w.re, w.im) : ℂ) * Complex.I)
        (Complex.ofRealCLM.comp ((fderiv ℝ p (z.re, z.im)).comp (Complex.reCLM.prod Complex.imCLM)) +
          Complex.I • (Complex.ofRealCLM.comp ((fderiv ℝ q (z.re, z.im)).comp (Complex.reCLM.prod Complex.imCLM)))) z := by
      rw [hasFDerivAt_iff_tendsto]
      simpa only [Pi.add_apply, mul_comm Complex.I] using hasFDerivAt_iff_tendsto.mp (hpC.add hqC)
    have hlin : (Complex.ofRealCLM.comp ((fderiv ℝ p (z.re, z.im)).comp (Complex.reCLM.prod Complex.imCLM)) +
        Complex.I • (Complex.ofRealCLM.comp ((fderiv ℝ q (z.re, z.im)).comp (Complex.reCLM.prod Complex.imCLM)))) =
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((dp_s : ℂ) + (dq_s : ℂ) * Complex.I)).restrictScalars ℝ := by
      ext h
      have hsp : (h.re, h.im) = h.re • ((1 : ℝ), (0 : ℝ)) + h.im • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      change ((fderiv ℝ p (z.re, z.im) (h.re, h.im) : ℝ) : ℂ) +
          Complex.I * ((fderiv ℝ q (z.re, z.im) (h.re, h.im) : ℝ) : ℂ) =
        h * ((dp_s : ℂ) + (dq_s : ℂ) * Complex.I)
      rw [hsp, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hp10, hp01, hq10, hq01]
      simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add, sub_zero]
      · linear_combination h.im * hcr1
      · linear_combination -h.im * hcr0
    have hfdC : HasFDerivAt (fun w : ℂ => (p (w.re, w.im) : ℂ) + (q (w.re, w.im) : ℂ) * Complex.I)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((dp_s : ℂ) + (dq_s : ℂ) * Complex.I)) z := by
      rw [hasFDerivAt_iff_tendsto] at hsum ⊢
      refine hsum.congr fun x' => ?_
      rw [hlin]; rfl
    exact hfdC.differentiableAt
