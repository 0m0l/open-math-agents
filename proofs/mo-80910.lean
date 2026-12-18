import OMAStatements.S_mo_80910
import Mathlib

open Set MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro h
  set D : Set ℂ := {z | z.re < 0} ∪ {z | 0 < z.im} with hD
  have hDom : OMA.S_mo_80910.Domain D := by
    refine ⟨?_, ?_, ⟨-1, Or.inl (by simp)⟩⟩
    · exact (isOpen_lt Complex.continuous_re continuous_const).union
        (isOpen_lt continuous_const Complex.continuous_im)
    · have h1 : IsConnected {z : ℂ | z.re < 0} := by
        refine ⟨⟨-1, by simp⟩, ?_⟩
        have : Convex ℝ {z : ℂ | z.re < 0} :=
          (convex_Iio (0:ℝ)).linear_preimage Complex.reLm
        exact this.isPreconnected
      have h2 : IsConnected {z : ℂ | 0 < z.im} := by
        refine ⟨⟨Complex.I, by simp⟩, ?_⟩
        have : Convex ℝ {z : ℂ | 0 < z.im} :=
          (convex_Ioi (0:ℝ)).linear_preimage Complex.imLm
        exact this.isPreconnected
      refine ⟨⟨-1, Or.inl (by simp)⟩, ?_⟩
      have hm : (-1 + Complex.I : ℂ) ∈ {z : ℂ | z.re < 0} := by simp
      have hm2 : (-1 + Complex.I : ℂ) ∈ {z : ℂ | 0 < z.im} := by simp
      exact IsPreconnected.union _ hm hm2 h1.2 h2.2
  have hnull : OMA.S_mo_80910.NullProjections (∅ : Set ℂ) := by
    constructor <;> simp
  have hx : (⟨-1, -10⟩ : ℂ) ∈ D \ ∅ := ⟨Or.inl (by show (-1:ℝ) < 0; norm_num), by simp⟩
  have hy : (⟨3, 1⟩ : ℂ) ∈ D \ ∅ := ⟨Or.inr (by show (0:ℝ) < 1; norm_num), by simp⟩
  obtain ⟨p, hpc, hp0, hp1, hpD, hvar⟩ :=
    h D ∅ hDom (empty_subset _) hnull _ _ hx hy (1/2) (by norm_num)
  -- IVT on the real part
  have hre : ContinuousOn (fun t => (p t).re) (Icc (0:ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn hpc
  have h0mem : (0:ℝ) ∈ Icc ((fun t => (p t).re) 0) ((fun t => (p t).re) 1) := by
    simp only [hp0, hp1]; constructor <;> norm_num
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc (zero_le_one) hre h0mem
  simp only at hzt
  have hpt := (hpD t ht).1
  have him : 0 < (p t).im := by
    rcases hpt with h' | h'
    · simp only [Set.mem_ofPred_eq] at h'; linarith
    · exact h'
  have hle1 := eVariationOn.edist_le p (s := Icc (0:ℝ) 1 ∩ Icc 0 t)
    (x := 0) (y := t) ⟨⟨le_refl _, zero_le_one⟩, le_refl _, ht.1⟩ ⟨ht, ht.1, le_refl _⟩
  have hle2 := eVariationOn.edist_le p (s := Icc (0:ℝ) 1 ∩ Icc t 1)
    (x := t) (y := 1) ⟨ht, le_refl _, ht.2⟩ ⟨⟨zero_le_one, le_refl _⟩, ht.2, le_refl _⟩
  have hadd := eVariationOn.Icc_add_Icc p (s := Icc (0:ℝ) 1) ht.1 ht.2 ht
  have hII : Icc (0:ℝ) 1 ∩ Icc 0 1 = Icc 0 1 := inter_self _
  rw [hII] at hadd
  have key : edist (p 0) (p t) + edist (p t) (p 1) ≤
      ENNReal.ofReal (dist (⟨-1, -10⟩ : ℂ) ⟨3, 1⟩ + 1/2) := by
    calc _ ≤ _ := add_le_add hle1 hle2
      _ = _ := hadd
      _ ≤ _ := hvar
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity), hp0, hp1] at key
  have d1 : 10 ≤ dist (⟨-1, -10⟩ : ℂ) (p t) := by
    rw [Complex.dist_eq]
    have := Complex.abs_im_le_norm ((⟨-1, -10⟩ : ℂ) - p t)
    simp only [Complex.sub_im] at this
    rw [abs_of_neg (by simp; linarith)] at this
    simp at this; linarith
  have d2 : 3 ≤ dist (p t) (⟨3, 1⟩ : ℂ) := by
    rw [Complex.dist_eq]
    have := Complex.abs_re_le_norm (p t - (⟨3, 1⟩ : ℂ))
    simp only [Complex.sub_re, hzt] at this
    norm_num at this; linarith
  have d3 : dist (⟨-1, -10⟩ : ℂ) (⟨3, 1⟩ : ℂ) < 12 := by
    rw [Complex.dist_eq_re_im, Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith
