import OMAStatements.S_mo_344992

/-!
# Proof of MathOverflow 344992

Proves the complete classification of pullback sets `S = {φ^*([ω]) : φ ∈ Hom(ℤ^n, G)} ⊆ U(1)`
for Borel measurable `n`-cocycles on any compact Hausdorff second-countable topological group `G`:
- For `n ≥ 2` and any `φ : ℤ^n → G`, restrict `ω` to the compact abelian closure
  `S_φ = closure(range φ)` and apply `n - 2` shuffle contractions `iota a ω` to obtain a Borel
  measurable 2-cocycle `η` on `S_φ` whose commutator `κ(y, z) = η(y, z) η(z, y)⁻¹` is
  bimultiplicative and separately Borel measurable.
- Prove via Haar probability measure and `L¹`-density of continuous functions that every Borel
  measurable homomorphism from a compact Hausdorff second-countable group into `U(1)` is
  continuous, deduce by character orthogonality that `κ` is trivial on the identity component of
  `S_φ`, and apply Shura-Bura plus no-small-subgroups of `U(1)` to conclude every pullback value
  is a root of unity.
- For `n = 1`, every Borel 1-cocycle is a continuous character `G → U(1)`, whose image on the
  identity component is either `{1}` (finite total image) or all of `U(1)`.
-/

open scoped BigOperators
open MeasureTheory Topology Filter Set

namespace OMA.P_mo_344992

open OMA.S_mo_344992

/-! ## Section 2: Circle geometry & countability lemmas -/

lemma circle_exp_zpow (t : ℝ) (k : ℤ) : (Circle.exp t) ^ k = Circle.exp ((k : ℝ) * t) := by
  apply Subtype.ext
  rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma circle_exp_npow (t : ℝ) (k : ℕ) : (Circle.exp t) ^ k = Circle.exp ((k : ℝ) * t) := by
  have := circle_exp_zpow t (k : ℤ)
  simp only [zpow_natCast, Int.cast_natCast] at this
  exact this

lemma circle_re_exp (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma circle_im_exp (t : ℝ) : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

lemma exists_exp_of_re_pos (z : Circle) (hz : 0 < (z : ℂ).re) :
    ∃ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), Circle.exp t = z := by
  refine ⟨Complex.arg (z : ℂ), ?_, ?_⟩
  · exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz)),
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz))⟩
  · apply Subtype.ext
    rw [Circle.coe_exp]
    have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)

lemma circle_no_small_subgroups (H : Subgroup Circle)
    (hH : ∀ z ∈ H, 0 < ((z : Circle) : ℂ).re) : H = ⊥ := by
  ext z
  simp only [Subgroup.mem_bot]
  constructor
  · intro hz
    by_contra hne
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := exists_exp_of_re_pos z (hH z hz)
    have ht0 : t ≠ 0 := by
      intro h0
      subst h0
      exact hne (by simp)
    have habs_pos : 0 < |t| := abs_pos.mpr ht0
    have habs_lt : |t| < Real.pi / 2 := abs_lt.mpr ⟨ht1, ht2⟩
    let k : ℕ := Nat.floor (Real.pi / (2 * |t|)) + 1
    have hk_gt : Real.pi / (2 * |t|) < (k : ℝ) := by
      simp only [k, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hk_le : (k : ℝ) ≤ Real.pi / (2 * |t|) + 1 := by
      have hfl : (Nat.floor (Real.pi / (2 * |t|)) : ℝ) ≤ Real.pi / (2 * |t|) :=
        Nat.floor_le (by positivity)
      simp only [k, Nat.cast_add, Nat.cast_one]
      linarith
    have hkt_gt : Real.pi / 2 < (k : ℝ) * |t| := by
      have h2 : 0 < 2 * |t| := by positivity
      have := (div_lt_iff₀ h2).mp hk_gt
      linarith
    have hkt_lt : (k : ℝ) * |t| < Real.pi := by
      have h2 : 0 < 2 * |t| := by positivity
      have h1 : (k : ℝ) * (2 * |t|) ≤ Real.pi + 2 * |t| := by
        have := mul_le_mul_of_nonneg_right hk_le h2.le
        rwa [add_mul, div_mul_cancel₀ _ h2.ne', one_mul] at this
      linarith
    have hmem : (Circle.exp t) ^ k ∈ H := H.pow_mem hz k
    have hpos : 0 < (((Circle.exp t) ^ k : Circle) : ℂ).re := hH _ hmem
    rw [circle_exp_npow, circle_re_exp] at hpos
    have hcos_eq : Real.cos ((k : ℝ) * t) = Real.cos ((k : ℝ) * |t|) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, mul_neg, Real.cos_neg]
    rw [hcos_eq] at hpos
    have hcos_neg : Real.cos ((k : ℝ) * |t|) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hkt_gt (by linarith)
    linarith
  · rintro rfl
    exact H.one_mem

lemma circle_closed_subgroup_eq_univ_of_connected (K : Subgroup Circle)
    (hclosed : IsClosed (K : Set Circle)) (hconn : IsPreconnected (K : Set Circle))
    (hnt : ∃ u ∈ K, u ≠ 1) : ∀ w : Circle, w ∈ K := by
  obtain ⟨u, huK, hu1⟩ := hnt
  have hu_re_lt : ((u : Circle) : ℂ).re < 1 := by
    have hle : ((u : Circle) : ℂ).re ≤ 1 := by
      have h1 : ((u : Circle) : ℂ).re ≤ ‖(u : ℂ)‖ := Complex.re_le_norm (u : ℂ)
      simpa [Circle.norm_coe] using h1
    refine lt_of_le_of_ne hle fun heq => hu1 ?_
    apply Subtype.ext
    have hnorm : ‖(u : ℂ)‖ ^ 2 = 1 := by simp [Circle.norm_coe]
    have hsq : ((u : ℂ).re) * ((u : ℂ).re) + ((u : ℂ).im) * ((u : ℂ).im) = 1 := by
      have hns := Complex.normSq_eq_norm_sq (u : ℂ)
      rw [Complex.normSq_apply] at hns
      linarith
    have him : (u : ℂ).im = 0 := by nlinarith
    exact Complex.ext heq him
  have hsmall : ∀ δ : ℝ, 0 < δ → ∃ t ∈ Ioo 0 δ, Circle.exp t ∈ K := by
    intro δ hδ
    let δ' := min δ (Real.pi / 2)
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    have hδ'_le_pi : δ' ≤ Real.pi / 2 := min_le_right _ _
    have hcos_lt : Real.cos δ' < 1 := by
      have := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hδ'.le, by linarith⟩ hδ'
      simpa using this
    let r := max (((u : Circle) : ℂ).re) ((1 + Real.cos δ') / 2)
    have hr_ge : ((u : Circle) : ℂ).re ≤ r := le_max_left _ _
    have hr_lt1 : r < 1 := max_lt hu_re_lt (by linarith)
    have hr_gt_cos : Real.cos δ' < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hre_cont : Continuous (fun z : Circle => ((z : Circle) : ℂ).re) :=
      Complex.continuous_re.comp continuous_subtype_val
    have hmem_img : r ∈ (fun z : Circle => ((z : Circle) : ℂ).re) '' (K : Set Circle) := by
      have hsub := hconn.intermediate_value huK K.one_mem hre_cont.continuousOn
      apply hsub
      exact ⟨hr_ge, by simpa using hr_lt1.le⟩
    obtain ⟨z, hzK, hzre⟩ := hmem_img
    dsimp only at hzre
    have hzre_pos : 0 < ((z : Circle) : ℂ).re := by
      have : 0 ≤ Real.cos δ' := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hδ'_le_pi⟩
      linarith
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := exists_exp_of_re_pos z hzre_pos
    rw [circle_re_exp] at hzre
    have ht0 : t ≠ 0 := by
      intro h0; subst h0; simp at hzre; linarith
    have habs_pos : 0 < |t| := abs_pos.mpr ht0
    have habs_lt_δ' : |t| < δ' := by
      by_contra hge
      push Not at hge
      have hle_cos : Real.cos |t| ≤ Real.cos δ' :=
        Real.antitoneOn_cos ⟨hδ'.le, by linarith⟩ ⟨by linarith, by
          have := abs_lt.mpr ⟨ht1, ht2⟩; linarith⟩ hge
      have hcos_eq : Real.cos |t| = Real.cos t := by
        rcases le_or_gt 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.cos_neg]
      linarith
    refine ⟨|t|, ⟨habs_pos, lt_of_lt_of_le habs_lt_δ' (min_le_left _ _)⟩, ?_⟩
    rcases le_or_gt 0 t with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]
      have hinv : (Circle.exp t)⁻¹ = Circle.exp (-t) := by
        rw [← zpow_neg_one, circle_exp_zpow]
        simp
      rw [← hinv]
      exact K.inv_mem hzK
  intro w
  change w ∈ (K : Set Circle)
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ⟨ht0, htε⟩, htK⟩ := hsmall ε hε
  have hw_exp : ∃ θ : ℝ, Circle.exp θ = w := by
    refine ⟨Complex.arg (w : ℂ), ?_⟩
    apply Subtype.ext
    rw [Circle.coe_exp]
    have hnorm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I (w : ℂ)
  obtain ⟨θ, rfl⟩ := hw_exp
  let m : ℤ := Int.floor (θ / t)
  have hm1 : (m : ℝ) ≤ θ / t := Int.floor_le (θ / t)
  have hm2 : θ / t < (m : ℝ) + 1 := Int.lt_floor_add_one (θ / t)
  have hdiff1 : 0 ≤ θ - (m : ℝ) * t := by
    have := (le_div_iff₀ ht0).mp hm1; linarith
  have hdiff2 : θ - (m : ℝ) * t < t := by
    have := (div_lt_iff₀ ht0).mp hm2; linarith
  refine ⟨(Circle.exp t) ^ m, K.zpow_mem htK m, ?_⟩
  rw [circle_exp_zpow]
  have hdist : dist (Circle.exp θ) (Circle.exp ((m : ℝ) * t)) =
      ‖((Circle.exp θ : Circle) : ℂ) - ((Circle.exp ((m : ℝ) * t) : Circle) : ℂ)‖ := by
    rw [← Complex.dist_eq]; rfl
  rw [hdist, Circle.coe_exp, Circle.coe_exp]
  have hbound : ‖Complex.exp (↑θ * Complex.I) - Complex.exp (↑((m : ℝ) * t) * Complex.I)‖ ≤
      |θ - (m : ℝ) * t| := by
    have hfac : Complex.exp (↑θ * Complex.I) - Complex.exp (↑((m : ℝ) * t) * Complex.I) =
        Complex.exp (↑((m : ℝ) * t) * Complex.I) *
          (Complex.exp (↑(θ - (m : ℝ) * t) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    set u : ℝ := θ - (m : ℝ) * t
    have hu : 0 ≤ u := hdiff1
    have hnsq : Complex.normSq (Complex.exp (↑u * Complex.I) - 1) =
        4 * Real.sin (u / 2) ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hsc2 := Real.sin_sq_add_cos_sq (u / 2)
      have hcos2 : Real.cos u = Real.cos (2 * (u / 2)) := by ring_nf
      have hsin2 : Real.sin u = Real.sin (2 * (u / 2)) := by ring_nf
      rw [hcos2, hsin2, Real.cos_two_mul, Real.sin_two_mul]
      nlinarith
    have hsin_le : |Real.sin (u / 2)| ≤ u / 2 := by
      rw [abs_le]
      refine ⟨?_, Real.sin_le (by linarith)⟩
      by_cases h1 : u / 2 ≤ 1
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := u / 2)
          (by linarith) (by linarith [Real.pi_gt_three])
        linarith
      · have := Real.neg_one_le_sin (u / 2)
        linarith
    rw [abs_of_nonneg hu, Complex.norm_def, Real.sqrt_le_iff]
    refine ⟨hu, ?_⟩
    rw [hnsq]
    have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      have := abs_le.mp hsin_le
      nlinarith
    linarith
  rw [abs_of_nonneg hdiff1] at hbound
  linarith

lemma rootsOfUnity_countable :
    {u : Circle | ∃ k : ℕ, 0 < k ∧ u ^ k = 1}.Countable := by
  have heq : {u : Circle | ∃ k : ℕ, 0 < k ∧ u ^ k = 1} =
      ⋃ k : {k : ℕ // 0 < k}, {u : Circle | u ^ k.1 = 1} := by
    ext u; simp
  rw [heq]
  refine Set.countable_iUnion fun k => ?_
  let P : Polynomial ℂ := Polynomial.X ^ k.1 - 1
  have hP : P ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have hd : P.natDegree = k.1 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow k.1
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
        exact k.2
    rw [hd, Polynomial.natDegree_zero] at hdeg
    exact k.2.ne' hdeg
  have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP
  have hsub : ((↑) : Circle → ℂ) '' {u : Circle | u ^ k.1 = 1} ⊆ {z : ℂ | P.IsRoot z} := by
    rintro _ ⟨u, hu, rfl⟩
    change P.IsRoot (u : ℂ)
    simp only [Polynomial.IsRoot.def, P, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hu' : u ^ k.1 = 1 := hu
    have hval : ((u : Circle) : ℂ) ^ k.1 = 1 := by
      have hcp : ((u ^ k.1 : Circle) : ℂ) = ((u : Circle) : ℂ) ^ k.1 := Circle.coe_pow u k.1
      rw [← hcp, hu']
      rfl
    exact sub_eq_zero.mpr hval
  exact ((hfin.subset hsub).of_finite_image Subtype.val_injective.injOn).countable

lemma continuous_nonconst_range_uncountable (γ : ℝ → Circle) (hcont : Continuous γ)
    (hnc : ¬ ∀ t₁ t₂, γ t₁ = γ t₂) : ¬ (Set.range γ).Countable := by
  push Not at hnc
  obtain ⟨t₁, t₂, hne⟩ := hnc
  have hneC : (γ t₁ : ℂ) ≠ (γ t₂ : ℂ) := fun h => hne (Subtype.ext h)
  have hre_or_im : (γ t₁ : ℂ).re ≠ (γ t₂ : ℂ).re ∨ (γ t₁ : ℂ).im ≠ (γ t₂ : ℂ).im := by
    by_contra h
    push Not at h
    exact hneC (Complex.ext h.1 h.2)
  intro hcnt
  rcases hre_or_im with hre | him
  · have himg_cnt : (Set.range (fun t => (γ t : ℂ).re)).Countable := by
      have h1 : ((fun z : Circle => (z : ℂ).re) '' Set.range γ).Countable := hcnt.image _
      rwa [← Set.range_comp] at h1
    have hconn : IsPreconnected (Set.range (fun t => (γ t : ℂ).re)) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _
        (Complex.continuous_re.comp (continuous_subtype_val.comp hcont)).continuousOn
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · have hsub : Icc (γ t₁ : ℂ).re (γ t₂ : ℂ).re ⊆ Set.range (fun t => (γ t : ℂ).re) :=
        hconn.Icc_subset ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
      have hcard := (himg_cnt.mono hsub).le_aleph0
      rw [Cardinal.mk_Icc_real hlt] at hcard
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
    · have hsub : Icc (γ t₂ : ℂ).re (γ t₁ : ℂ).re ⊆ Set.range (fun t => (γ t : ℂ).re) :=
        hconn.Icc_subset ⟨t₂, rfl⟩ ⟨t₁, rfl⟩
      have hcard := (himg_cnt.mono hsub).le_aleph0
      rw [Cardinal.mk_Icc_real hgt] at hcard
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  · have himg_cnt : (Set.range (fun t => (γ t : ℂ).im)).Countable := by
      have h1 : ((fun z : Circle => (z : ℂ).im) '' Set.range γ).Countable := hcnt.image _
      rwa [← Set.range_comp] at h1
    have hconn : IsPreconnected (Set.range (fun t => (γ t : ℂ).im)) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _
        (Complex.continuous_im.comp (continuous_subtype_val.comp hcont)).continuousOn
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have hsub : Icc (γ t₁ : ℂ).im (γ t₂ : ℂ).im ⊆ Set.range (fun t => (γ t : ℂ).im) :=
        hconn.Icc_subset ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
      have hcard := (himg_cnt.mono hsub).le_aleph0
      rw [Cardinal.mk_Icc_real hlt] at hcard
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
    · have hsub : Icc (γ t₂ : ℂ).im (γ t₁ : ℂ).im ⊆ Set.range (fun t => (γ t : ℂ).im) :=
        hconn.Icc_subset ⟨t₂, rfl⟩ ⟨t₁, rfl⟩
      have hcard := (himg_cnt.mono hsub).le_aleph0
      rw [Cardinal.mk_Icc_real hgt] at hcard
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard

lemma circle_univ_uncountable : ¬ (Set.univ : Set Circle).Countable := by
  intro h
  refine continuous_nonconst_range_uncountable Circle.exp Circle.exp.continuous ?_
    (h.mono (Set.subset_univ _))
  intro hall
  have h0pi := hall 0 Real.pi
  have hre := congrArg (fun z : Circle => (z : ℂ).re) h0pi
  rw [circle_re_exp, circle_re_exp, Real.cos_zero, Real.cos_pi] at hre
  norm_num at hre

/-! ## Section 3: Automatic continuity of Borel homomorphisms `G →* Circle` -/

lemma measurable_coe_circle :
    @Measurable Circle ℂ (borel Circle) _ (fun z : Circle => (z : ℂ)) := by
  let _mC : MeasurableSpace Circle := Subtype.instMeasurableSpace
  have _hBC : BorelSpace Circle := Subtype.borelSpace _
  rw [← _hBC.measurable_eq]
  exact continuous_subtype_val.measurable

lemma continuous_of_borel_hom {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (χ : G →* Circle)
    (hmeas : @Measurable G Circle (borel G) (borel Circle) χ) :
    Continuous χ := by
  let _mG : MeasurableSpace G := borel G
  have _hBG : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hHaar : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hProb : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let f : G → ℂ := fun x => (χ x : ℂ)
  have hf_meas : Measurable f := measurable_coe_circle.comp hmeas
  have hf_norm : ∀ x : G, ‖f x‖ = 1 := fun x => Circle.norm_coe (χ x)
  have hf_memLp : MemLp f 1 μ := by
    refine MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [hf_norm]
  have hf_eq_int : ∀ g : G, f g = ∫ y : G, f y * starRingEnd ℂ (f (g⁻¹ * y)) ∂μ := by
    intro g
    have hmul : ∫ y : G, f y * starRingEnd ℂ (f (g⁻¹ * y)) ∂μ =
        ∫ x : G, f (g * x) * starRingEnd ℂ (f x) ∂μ := by
      have := integral_mul_left_eq_self (μ := μ)
        (fun y : G => f y * starRingEnd ℂ (f (g⁻¹ * y))) g
      simpa [inv_mul_cancel_left] using this.symm
    rw [hmul]
    have hconst : ∀ x : G, f (g * x) * starRingEnd ℂ (f x) = f g := by
      intro x
      simp only [f, map_mul, Circle.coe_mul]
      have hconj : (χ x : ℂ) * starRingEnd ℂ (χ x : ℂ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        norm_num
      calc (χ g : ℂ) * (χ x : ℂ) * starRingEnd ℂ (χ x : ℂ)
          = (χ g : ℂ) * ((χ x : ℂ) * starRingEnd ℂ (χ x : ℂ)) := mul_assoc _ _ _
        _ = (χ g : ℂ) := by rw [hconj, mul_one]
    simp [hconst, Measure.real, measure_univ]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hε3_pos : (0 : ℝ) < ε / 3 := by linarith
    have hε3_ne : ENNReal.ofReal (ε / 3) ≠ 0 := by simp [hε3_pos]
    obtain ⟨h, _, hh_dist, hh_cont, _⟩ :=
      hf_memLp.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top hε3_ne
    have hh_int_dist : ∫ y : G, ‖f y - h y‖ ∂μ ≤ ε / 3 := by
      rw [eLpNorm_one_eq_lintegral_enorm] at hh_dist
      have hint_sub : Integrable (fun y => ‖f y - h y‖) μ :=
        (hf_memLp.integrable le_rfl).sub (hh_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace h)) |>.norm
      have hl : ∫⁻ y : G, ‖f y - h y‖ₑ ∂μ = ENNReal.ofReal (∫ y : G, ‖f y - h y‖ ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sub
          (Eventually.of_forall fun _ => norm_nonneg _)]
        refine lintegral_congr fun y => ?_
        simp
      change ∫⁻ x : G, ‖f x - h x‖ₑ ∂μ ≤ ENNReal.ofReal (ε / 3) at hh_dist
      rw [hl] at hh_dist
      exact (ENNReal.ofReal_le_ofReal_iff hε3_pos.le).mp hh_dist
    let F : G → ℂ := fun g => ∫ y : G, f y * starRingEnd ℂ (h (g⁻¹ * y)) ∂μ
    have hF_cont : Continuous F := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hh_cont.continuousOn
      refine continuous_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
      · intro g
        have hcont_y : Continuous (fun y : G => starRingEnd ℂ (h (g⁻¹ * y))) :=
          Complex.continuous_conj.comp (hh_cont.comp (continuous_const.mul continuous_id))
        exact (hf_meas.mul hcont_y.measurable).aestronglyMeasurable
      · intro g
        refine Eventually.of_forall fun y => ?_
        rw [norm_mul, hf_norm, one_mul, Complex.norm_conj]
        exact (hM (g⁻¹ * y) (mem_univ _)).trans (le_max_left _ _)
      · refine Eventually.of_forall fun y => ?_
        exact continuous_const.mul
          (Complex.continuous_conj.comp (hh_cont.comp (continuous_inv.mul continuous_const)))
    have happrox : ∀ g : G, ‖f g - F g‖ ≤ ε / 3 := by
      intro g
      rw [hf_eq_int g]
      have h1 : Integrable (fun y : G => f y * starRingEnd ℂ (f (g⁻¹ * y))) μ := by
        refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun y => ?_)
        · have hm : Measurable (fun y : G => f (g⁻¹ * y)) :=
            hf_meas.comp (continuous_const.mul continuous_id).measurable
          exact (hf_meas.mul (Complex.continuous_conj.measurable.comp hm)).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_conj, hf_norm, hf_norm, mul_one]
      have h2 : Integrable (fun y : G => f y * starRingEnd ℂ (h (g⁻¹ * y))) μ := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hh_cont.continuousOn
        refine Integrable.of_bound ?_ (max M 0) (Eventually.of_forall fun y => ?_)
        · have hc : Continuous (fun y : G => starRingEnd ℂ (h (g⁻¹ * y))) :=
            Complex.continuous_conj.comp (hh_cont.comp (continuous_const.mul continuous_id))
          exact (hf_meas.mul hc.measurable).aestronglyMeasurable
        · rw [norm_mul, hf_norm, one_mul, Complex.norm_conj]
          exact (hM _ (mem_univ _)).trans (le_max_left _ _)
      rw [← integral_sub h1 h2]
      calc ‖∫ y : G, (f y * starRingEnd ℂ (f (g⁻¹ * y)) -
              f y * starRingEnd ℂ (h (g⁻¹ * y))) ∂μ‖
          ≤ ∫ y : G, ‖f y * starRingEnd ℂ (f (g⁻¹ * y)) -
              f y * starRingEnd ℂ (h (g⁻¹ * y))‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ y : G, ‖f (g⁻¹ * y) - h (g⁻¹ * y)‖ ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [← mul_sub, norm_mul, hf_norm, one_mul, ← map_sub, Complex.norm_conj]
        _ = ∫ y : G, ‖f y - h y‖ ∂μ :=
            integral_mul_left_eq_self (μ := μ) (fun y => ‖f y - h y‖) g⁻¹
        _ ≤ ε / 3 := hh_int_dist
    have hF_nhds : ∀ᶠ g in 𝓝 g₀, dist (F g) (F g₀) < ε / 3 :=
      Metric.continuousAt_iff'.mp hF_cont.continuousAt (ε / 3) hε3_pos
    filter_upwards [hF_nhds] with g hg
    rw [dist_eq_norm] at hg ⊢
    calc ‖f g - f g₀‖
        = ‖(f g - F g) + (F g - F g₀) + (F g₀ - f g₀)‖ := by ring_nf
      _ ≤ ‖f g - F g‖ + ‖F g - F g₀‖ + ‖F g₀ - f g₀‖ := by
          calc ‖(f g - F g) + (F g - F g₀) + (F g₀ - f g₀)‖
              ≤ ‖(f g - F g) + (F g - F g₀)‖ + ‖F g₀ - f g₀‖ := norm_add_le _ _
            _ ≤ ‖f g - F g‖ + ‖F g - F g₀‖ + ‖F g₀ - f g₀‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ε / 3 + ‖F g - F g₀‖ + ε / 3 := by
          rw [norm_sub_rev (F g₀) (f g₀)]
          linarith [happrox g, happrox g₀]
      _ < ε := by linarith
  exact continuous_induced_rng.mpr hf_cont

/-! ## Section 4: Shura-Bura finite-image theorem for continuous homs trivial on `G^0` -/

lemma finite_range_of_trivial_on_connectedComponent {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (χ : G →* Circle) (hcont : Continuous χ)
    (htriv : ∀ g ∈ connectedComponent (1 : G), χ g = 1) :
    (Set.range χ).Finite := by
  classical
  let W : Set Circle := {z : Circle | 0 < (z : ℂ).re}
  have hW_open : IsOpen W :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  let U : Set G := χ ⁻¹' W
  have hU_open : IsOpen U := hW_open.preimage hcont
  have hcc_sub : connectedComponent (1 : G) ⊆ U := by
    intro g hg
    show 0 < (χ g : ℂ).re
    rw [htriv g hg]
    simp
  have hUc_compact : IsCompact Uᶜ := hU_open.isClosed_compl.isCompact
  let Clopens := {s : Set G // 1 ∈ s ∧ IsClopen s}
  have hcover : Uᶜ ⊆ ⋃ s : Clopens, (s.1)ᶜ := by
    intro x hx
    have hx_ncc : x ∉ connectedComponent (1 : G) := fun h => hx (hcc_sub h)
    rw [connectedComponent_eq_iInter_isClopen] at hx_ncc
    simp only [mem_iInter, not_forall] at hx_ncc
    obtain ⟨s, hxs⟩ := hx_ncc
    exact mem_iUnion.mpr ⟨⟨s.1, s.2.2, s.2.1⟩, hxs⟩
  obtain ⟨t, ht⟩ := hUc_compact.elim_finite_subcover (fun s : Clopens => (s.1)ᶜ)
    (fun s => s.2.2.isClosed.isOpen_compl) hcover
  let V : Set G := ⋂ s ∈ t, s.1
  have hV_mem : (1 : G) ∈ V := by simp [V]; intro s _; exact s.2.1
  have hV_clopen : IsClopen V := isClopen_biInter_finset fun s _ => s.2.2
  have hV_sub_U : V ⊆ U := by
    intro x hx
    by_contra hxU
    have := ht hxU
    simp only [mem_iUnion, mem_compl_iff] at this
    obtain ⟨s, hs, hxs⟩ := this
    exact hxs (mem_iInter₂.mp hx s hs)
  let H₀ : Subgroup G :=
    { carrier := {x : G | ∀ y : G, x * y ∈ V ↔ y ∈ V}
      one_mem' := fun y => by simp
      mul_mem' := fun {a b} ha hb y => by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha y => by
        have := ha (a⁻¹ * y)
        simpa [mul_inv_cancel_left] using this.symm }
  have hH₀_sub_V : (H₀ : Set G) ⊆ V := fun x hx => by
    simpa using (hx 1).mpr hV_mem
  have hH₀_open : IsOpen (H₀ : Set G) := by
    have h1 : IsOpen {p : G × G | p.1 * p.2 ∈ V} := hV_clopen.isOpen.preimage continuous_mul
    have h2 : IsOpen {p : G × G | p.1 * p.2 ∈ Vᶜ} :=
      hV_clopen.isClosed.isOpen_compl.preimage continuous_mul
    have hsub1 : ({(1 : G)} ×ˢ V) ⊆ {p : G × G | p.1 * p.2 ∈ V} := by
      rintro ⟨x, y⟩ ⟨rfl, hy⟩; simpa using hy
    have hsub2 : ({(1 : G)} ×ˢ Vᶜ) ⊆ {p : G × G | p.1 * p.2 ∈ Vᶜ} := by
      rintro ⟨x, y⟩ ⟨rfl, hy⟩; simpa using hy
    obtain ⟨W₁, V₁, hW₁_open, _, h1W₁, hV_sub_V₁, hW₁_sub⟩ :=
      generalized_tube_lemma isCompact_singleton hV_clopen.isClosed.isCompact h1 hsub1
    obtain ⟨W₂, V₂, hW₂_open, _, h1W₂, hVc_sub_V₂, hW₂_sub⟩ :=
      generalized_tube_lemma isCompact_singleton hV_clopen.isOpen.isClosed_compl.isCompact h2 hsub2
    have hW_sub : W₁ ∩ W₂ ⊆ (H₀ : Set G) := by
      intro x ⟨hx1, hx2⟩ y
      constructor
      · intro hxy
        by_contra hyV
        exact hW₂_sub (mk_mem_prod hx2 (hVc_sub_V₂ hyV)) hxy
      · intro hyV
        exact hW₁_sub (mk_mem_prod hx1 (hV_sub_V₁ hyV))
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hmem : W₁ ∩ W₂ ∈ 𝓝 (1 : G) :=
      (hW₁_open.inter hW₂_open).mem_nhds ⟨h1W₁ rfl, h1W₂ rfl⟩
    have htrans : (fun x => g⁻¹ * x) ⁻¹' (W₁ ∩ W₂) ∈ 𝓝 g := by
      have hc : ContinuousAt (fun x : G => g⁻¹ * x) g :=
        (continuous_const.mul continuous_id).continuousAt
      rw [ContinuousAt, inv_mul_cancel] at hc
      exact hc hmem
    refine Filter.mem_of_superset htrans fun x hx => ?_
    have hgx : g⁻¹ * x ∈ H₀ := hW_sub hx
    simpa [mul_inv_cancel_left] using H₀.mul_mem hg hgx
  have hχH₀ : ∀ x ∈ H₀, χ x = 1 := by
    have hbot : H₀.map χ = ⊥ := by
      refine circle_no_small_subgroups (H₀.map χ) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hV_sub_U (hH₀_sub_V hx)
    intro x hx
    have : χ x ∈ H₀.map χ := ⟨x, hx, rfl⟩
    rwa [hbot, Subgroup.mem_bot] at this
  have hcoset_cover : (Set.univ : Set G) ⊆ ⋃ g : G, (fun x => g⁻¹ * x) ⁻¹' (H₀ : Set G) := by
    intro g _
    exact mem_iUnion.mpr ⟨g, by simp [H₀.one_mem]⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G => (fun x => g⁻¹ * x) ⁻¹' (H₀ : Set G))
    (fun g => hH₀_open.preimage (continuous_const.mul continuous_id)) hcoset_cover
  have hrange_sub : Set.range χ ⊆ (S.image χ : Set Circle) := by
    rintro _ ⟨x, rfl⟩
    have := hS (mem_univ x)
    simp only [mem_iUnion, mem_preimage] at this
    obtain ⟨g, hgS, hgx⟩ := this
    have heq : χ x = χ g := by
      have h1 := hχH₀ (g⁻¹ * x) hgx
      rw [map_mul, map_inv, inv_mul_eq_one] at h1
      exact h1.symm
    rw [heq]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem χ hgS)
  exact (S.image χ).finite_toSet.subset hrange_sub

lemma exists_pow_eq_one_of_finite_range {G : Type*} [Group G] (χ : G →* Circle)
    (hfin : (Set.range χ).Finite) (g : G) : ∃ k : ℕ, 0 < k ∧ (χ g) ^ k = 1 := by
  have hsub : Set.range (fun n : ℕ => (χ g) ^ n) ⊆ Set.range χ := by
    rintro _ ⟨n, rfl⟩
    exact ⟨g ^ n, map_pow χ g n⟩
  have hfin_pow : (Set.range (fun n : ℕ => (χ g) ^ n)).Finite := hfin.subset hsub
  have hnot_inj : ¬ Function.Injective (fun n : ℕ => (χ g) ^ n) := by
    intro hinj
    exact Set.infinite_range_of_injective hinj hfin_pow
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨m, n, heq, hne⟩ := hnot_inj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    have h1 : (χ g) ^ m * (χ g) ^ (n - m) = (χ g) ^ m * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq]
    exact mul_left_cancel h1
  · refine ⟨m - n, Nat.sub_pos_of_lt hgt, ?_⟩
    have h1 : (χ g) ^ n * (χ g) ^ (m - n) = (χ g) ^ n * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, heq]
    exact mul_left_cancel h1

/-! ## Section 5: Separately measurable bimultiplicative maps on compact abelian groups -/

lemma bimult_pow_eq_one {A : Type*} [TopologicalSpace A] [CommGroup A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [SecondCountableTopology A]
    (κ : A → A → Circle)
    (hmul_left : ∀ x y z, κ (x * y) z = κ x z * κ y z)
    (hmul_right : ∀ x y z, κ x (y * z) = κ x y * κ x z)
    (hmeas_left : ∀ z, @Measurable A Circle (borel A) (borel Circle) (fun y => κ y z))
    (hmeas_right : ∀ y, @Measurable A Circle (borel A) (borel Circle) (fun z => κ y z))
    (y₀ z₀ : A) : ∃ k : ℕ, 0 < k ∧ (κ y₀ z₀) ^ k = 1 := by
  let _mA : MeasurableSpace A := borel A
  have _hBA : BorelSpace A := ⟨rfl⟩
  have hcont_left : ∀ z : A, Continuous (fun y => κ y z) := fun z =>
    continuous_of_borel_hom (MonoidHom.mk' (fun y => κ y z) (fun a b => hmul_left a b z))
      (hmeas_left z)
  have hcont_right : ∀ y : A, Continuous (fun z => κ y z) := fun y =>
    continuous_of_borel_hom (MonoidHom.mk' (fun z => κ y z) (fun a b => hmul_right y a b))
      (hmeas_right y)
  let μ : Measure A := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)
  have hHaar : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hProb : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let J : A → ℂ := fun y => ∫ z : A, (κ y z : ℂ) ∂μ
  have hJ_cont : Continuous J := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · intro y
      exact (continuous_subtype_val.comp (hcont_right y)).measurable.aestronglyMeasurable
    · intro y
      exact Eventually.of_forall fun z => by simp [Circle.norm_coe]
    · exact Eventually.of_forall fun z => continuous_subtype_val.comp (hcont_left z)
  have hJ_val : ∀ y : A, (∀ z, κ y z = 1) ∨ J y = 0 := by
    intro y
    by_cases hall : ∀ z, κ y z = 1
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨z₁, hz₁⟩ := hall
      have hshift : (κ y z₁ : ℂ) * J y = J y := by
        simp only [J]
        rw [← integral_const_mul]
        have heq : (fun z : A => (κ y z₁ : ℂ) * (κ y z : ℂ)) =
            (fun z : A => (κ y (z₁ * z) : ℂ)) := by
          ext z; rw [hmul_right, Circle.coe_mul]
        rw [heq]
        exact integral_mul_left_eq_self (μ := μ) (fun z : A => (κ y z : ℂ)) z₁
      have hne1 : (κ y z₁ : ℂ) ≠ 1 := fun h => hz₁ (Subtype.ext h)
      have hsub : ((κ y z₁ : ℂ) - 1) * J y = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)
  have hJ_one : J 1 = 1 := by
    have h1 : ∀ z : A, κ 1 z = 1 := fun z =>
      (MonoidHom.mk' (fun y => κ y z) (fun a b => hmul_left a b z)).map_one
    simp [J, h1, Measure.real, measure_univ]
  have hJ_eq_one_of_all : ∀ y : A, (∀ z, κ y z = 1) → J y = 1 := by
    intro y hy
    simp [J, hy, Measure.real, measure_univ]
  have htriv : ∀ y ∈ connectedComponent (1 : A), κ y z₀ = 1 := by
    intro y hy
    have hJ_ne0 : J y ≠ 0 := by
      intro hJy0
      have hconn : IsPreconnected (J '' connectedComponent (1 : A)) :=
        isPreconnected_connectedComponent.image J hJ_cont.continuousOn
      have hre_conn : IsPreconnected ((fun c : ℂ => c.re) '' (J '' connectedComponent (1 : A))) :=
        hconn.image _ Complex.continuous_re.continuousOn
      have h0 : (0 : ℝ) ∈ (fun c : ℂ => c.re) '' (J '' connectedComponent (1 : A)) :=
        ⟨J y, ⟨y, hy, rfl⟩, by simp [hJy0]⟩
      have h1 : (1 : ℝ) ∈ (fun c : ℂ => c.re) '' (J '' connectedComponent (1 : A)) :=
        ⟨J 1, ⟨1, mem_connectedComponent, rfl⟩, by simp [hJ_one]⟩
      have hhalf : (1 / 2 : ℝ) ∈ (fun c : ℂ => c.re) '' (J '' connectedComponent (1 : A)) :=
        hre_conn.Icc_subset h0 h1 ⟨by norm_num, by norm_num⟩
      obtain ⟨_, ⟨y', _, rfl⟩, hy're⟩ := hhalf
      rcases hJ_val y' with hall' | h0'
      · rw [hJ_eq_one_of_all y' hall'] at hy're; norm_num at hy're
      · rw [h0'] at hy're; norm_num at hy're
    exact (hJ_val y).resolve_right hJ_ne0 z₀
  let χ : A →* Circle := MonoidHom.mk' (fun y => κ y z₀) (fun a b => hmul_left a b z₀)
  have hfin : (Set.range χ).Finite :=
    finite_range_of_trivial_on_connectedComponent χ (hcont_left z₀) htriv
  exact exists_pow_eq_one_of_finite_range χ hfin y₀

/-! ## Section 6: Group cohomology algebra (`alt`, `iota`, `coboundary`, `evalFundCycle`) -/

/-- General antisymmetrization `∏_{σ ∈ S_n} ω(x ∘ σ)^{sgn(σ)}`. -/
noncomputable def alt {A : Type*} (n : ℕ) (ω : (Fin n → A) → Circle) (x : Fin n → A) : Circle :=
  ∏ σ : Equiv.Perm (Fin n), (ω (fun i => x (σ i))) ^ ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- Helper: if `F : Perm α → Circle` is invariant under right multiplication by an odd
permutation `t`, then `∏ σ, (F σ) ^ (sign σ) = 1`. -/
lemma prod_perm_zpow_sign_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (t : Equiv.Perm α) (ht : Equiv.Perm.sign t = -1)
    (F : Equiv.Perm α → Circle) (hF : ∀ σ, F (σ * t) = F σ) :
    ∏ σ : Equiv.Perm α, (F σ) ^ ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := by
  let evens : Finset (Equiv.Perm α) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = 1
  let odds : Finset (Equiv.Perm α) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = -1
  have hpart : (Finset.univ : Finset (Equiv.Perm α)) = evens ∪ odds := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      evens, odds]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  have hdisj : Disjoint evens odds := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  rw [hpart, Finset.prod_union hdisj]
  have hev : ∏ σ ∈ evens, (F σ) ^ ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = ∏ σ ∈ evens, F σ := by
    refine Finset.prod_congr rfl fun σ hσ => ?_
    have hs : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
    simp [hs]
  have hod : ∏ σ ∈ odds, (F σ) ^ ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
      ∏ σ ∈ evens, (F σ)⁻¹ := by
    have hbij : ∏ σ ∈ odds, (F σ) ^ ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
        ∏ σ ∈ evens, (F (σ * t)) ^ ((Equiv.Perm.sign (σ * t) : ℤˣ) : ℤ) := by
      refine (Finset.prod_bij (fun σ _ => σ * t) ?_ ?_ ?_ ?_).symm
      · intro σ hσ
        simp only [odds, evens, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [map_mul, hσ, ht, one_mul]
      · intro σ₁ _ σ₂ _ h
        exact mul_right_cancel h
      · intro τ hτ
        refine ⟨τ * t⁻¹, ?_, by simp⟩
        simp only [odds, evens, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rw [map_mul, map_inv, hτ, ht]
        decide
      · intro _ _; rfl
    rw [hbij]
    refine Finset.prod_congr rfl fun σ hσ => ?_
    have hs : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
    rw [hF σ, map_mul, hs, ht, one_mul]
    simp
  rw [hev, hod, ← Finset.prod_mul_distrib]
  simp

/-- Uniform face map `face i x : Fin m → G` for `i : Fin (m + 2)` and `x : Fin (m + 1) → G`. -/
def face {G : Type*} [Group G] {m : ℕ} (i : Fin (m + 2)) (x : Fin (m + 1) → G) : Fin m → G :=
  if h0 : i.val = 0 then fun j => x j.succ
  else if hlast : i.val = m + 1 then fun j => x j.castSucc
  else mergeAt ⟨i.val - 1, by omega⟩ x

lemma coboundary_eq_prod_face {G : Type*} [Group G] (m : ℕ) (f : (Fin m → G) → Circle)
    (x : Fin (m + 1) → G) :
    coboundary m f x = ∏ i : Fin (m + 2), (f (face i x)) ^ ((-1 : ℤ) ^ i.val) := by
  unfold coboundary
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [Fin.val_zero, pow_zero, zpow_one, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  have hf0 : face (0 : Fin (m + 2)) x = fun j => x j.succ := by
    simp [face]
  have hflast : face (Fin.last m).succ x = fun j => x j.castSucc := by
    simp [face]
  have hfmid : ∀ i : Fin m, face i.castSucc.succ x = mergeAt i x := by
    intro i
    simp only [face, Fin.val_succ, Fin.val_castSucc]
    rw [dif_neg (by omega), dif_neg (by omega)]
    rfl
  rw [hf0, hflast, ← mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hfmid i]

/-- Antisymmetrization vanishes on every coboundary over any commutative group `A`. -/
lemma alt_coboundary {A : Type*} [CommGroup A] (n : ℕ) (β : (Fin n → A) → Circle)
    (x : Fin (n + 1) → A) : alt (n + 1) (coboundary n β) x = 1 := by
  unfold alt coboundary
  simp only [mul_zpow, Finset.prod_mul_distrib, ← zpow_mul]
  -- Middle terms vanish by right multiplication by adjacent swap `Equiv.swap i.castSucc i.succ`.
  have hmid : ∏ σ : Equiv.Perm (Fin (n + 1)),
      (∏ i : Fin n, β (mergeAt i (fun k => x (σ k))) ^ ((-1 : ℤ) ^ (i.val + 1))) ^
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := by
    simp_rw [← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_eq_one fun i _ => ?_
    have hsw : Equiv.Perm.sign (Equiv.swap i.castSucc i.succ) = -1 :=
      Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne
    have hinv : ∀ σ : Equiv.Perm (Fin (n + 1)),
        β (mergeAt i (fun k => x ((σ * Equiv.swap i.castSucc i.succ) k))) ^
          ((-1 : ℤ) ^ (i.val + 1)) =
        β (mergeAt i (fun k => x (σ k))) ^ ((-1 : ℤ) ^ (i.val + 1)) := by
      intro σ
      congr 2
      funext j
      simp only [mergeAt, Equiv.Perm.mul_apply]
      by_cases hlt : j < i
      · rw [if_pos hlt, if_pos hlt]
        have h1 : j.castSucc ≠ i.castSucc := fun h => hlt.ne (Fin.castSucc_injective _ h)
        have h2 : j.castSucc ≠ i.succ := (Fin.castSucc_lt_succ_iff.mpr hlt.le).ne
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [if_neg hlt, if_neg hlt]
        by_cases heq : j = i
        · subst heq
          rw [if_pos rfl, if_pos rfl, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
        · rw [if_neg heq, if_neg heq]
          have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have h1 : j.succ ≠ i.castSucc := (lt_trans Fin.castSucc_lt_succ
            (Fin.succ_lt_succ_iff.mpr hgt)).ne'
          have h2 : j.succ ≠ i.succ := fun h => heq (Fin.succ_injective _ h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hres := prod_perm_zpow_sign_eq_one (Equiv.swap i.castSucc i.succ) hsw
      (fun σ => β (mergeAt i (fun k => x (σ k))) ^ ((-1 : ℤ) ^ (i.val + 1))) hinv
    simpa [← zpow_mul] using hres
  rw [hmid, mul_one]
  -- First and last terms cancel via `finRotate (n + 1)`.
  have hrot : ∏ σ : Equiv.Perm (Fin (n + 1)),
      β (fun j : Fin n => x (σ j.castSucc)) ^
        ((-1 : ℤ) ^ (n + 1) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) =
      ∏ σ : Equiv.Perm (Fin (n + 1)),
      (β (fun j : Fin n => x (σ j.succ)) ^ ((Equiv.Perm.sign σ : ℤˣ) : ℤ))⁻¹ := by
    let c : Equiv.Perm (Fin (n + 1)) := finRotate (n + 1)
    have hsign_c : ((Equiv.Perm.sign c : ℤˣ) : ℤ) = (-1 : ℤ) ^ n := by
      simp [c, sign_finRotate]
    have hbij := Equiv.prod_comp (Equiv.mulRight c)
      (fun σ : Equiv.Perm (Fin (n + 1)) =>
        β (fun j : Fin n => x (σ j.castSucc)) ^
          ((-1 : ℤ) ^ (n + 1) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ)))
    rw [← hbij]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have harg : (fun j : Fin n => x ((σ * c) j.castSucc)) = (fun j : Fin n => x (σ j.succ)) := by
      funext j
      have hrot_j : c j.castSucc = j.succ := by
        simp only [c]
        apply Fin.ext
        rw [finRotate_apply]
        simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : j.val + 1 < n + 1)]
      simp [Equiv.Perm.mul_apply, hrot_j]
    change (β (fun j : Fin n => x ((σ * c) j.castSucc))) ^
        ((-1 : ℤ) ^ (n + 1) * ((Equiv.Perm.sign (σ * c) : ℤˣ) : ℤ)) = _
    rw [harg, map_mul, Units.val_mul, hsign_c, ← zpow_neg]
    congr 1
    have hpow : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ n = -1 := by
      rw [← pow_add]
      have : n + 1 + n = 2 * n + 1 := by omega
      rw [this, pow_add, pow_mul]
      norm_num
    calc (-1 : ℤ) ^ (n + 1) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (-1 : ℤ) ^ n)
        = ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ n) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by ring
      _ = -((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by rw [hpow]; ring
  rw [hrot, ← Finset.prod_mul_distrib]
  simp

lemma evalFundCycle_congr_discrete {n : ℕ} (hn : 1 ≤ n)
    {ω₁ ω₂ : (Fin n → Multiplicative (Fin n → ℤ)) → Circle}
    (h : DiscreteCohomologous n ω₁ ω₂) :
    evalFundCycle n ω₁ = evalFundCycle n ω₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨β, hβ⟩ := h
  have h1 : evalFundCycle (m + 1) ω₁ * (evalFundCycle (m + 1) ω₂)⁻¹ =
      alt (m + 1) (coboundary m β) (fun i => Multiplicative.ofAdd (Pi.single i (1 : ℤ))) := by
    unfold evalFundCycle alt
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [← inv_zpow, ← mul_zpow, hβ]
  rw [alt_coboundary] at h1
  exact eq_of_mul_inv_eq_one h1

lemma evalFundCycle_surjective {n : ℕ} (_hn : 1 ≤ n) (u : Circle) :
    ∃ τ : (Fin n → Multiplicative (Fin n → ℤ)) → Circle,
      (∀ x, coboundary n τ x = 1) ∧ evalFundCycle n τ = u := by
  let M : (Fin n → Multiplicative (Fin n → ℤ)) → ℤ :=
    fun x => ∏ i : Fin n, Multiplicative.toAdd (x i) i
  let τ : (Fin n → Multiplicative (Fin n → ℤ)) → Circle := fun x => u ^ (M x)
  refine ⟨τ, ?_, ?_⟩
  · intro x
    let Omit : Fin (n + 1) → ℤ := fun k =>
      ∏ j : Fin n, Multiplicative.toAdd (x (k.succAbove j)) j
    have hM_succ : M (fun j => x j.succ) = Omit 0 := by
      simp [M, Omit]
    have hM_cast : M (fun j => x j.castSucc) = Omit (Fin.last n) := by
      simp [M, Omit, Fin.succAbove_last]
    have hM_merge : ∀ i : Fin n, M (mergeAt i x) = Omit i.succ + Omit i.castSucc := by
      intro i
      simp only [M, Omit]
      have hsplit : ∀ (f g : Fin n → ℤ) (a b : ℤ),
          (∀ j ≠ i, f j = g j) → f i = a + b →
          ∏ j : Fin n, f j = (∏ j : Fin n, if j = i then a else g j) +
            (∏ j : Fin n, if j = i then b else g j) := by
        intro f g a b hfg hfi
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => if j = i then a else g j)
            (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => if j = i then b else g j)
            (Finset.mem_univ i)]
        have hrest : ∀ (c : ℤ),
            ∏ j ∈ Finset.univ.erase i, (if j = i then c else g j) =
              ∏ j ∈ Finset.univ.erase i, g j := fun c =>
          Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
        have hrest_f : ∏ j ∈ Finset.univ.erase i, f j = ∏ j ∈ Finset.univ.erase i, g j :=
          Finset.prod_congr rfl fun j hj => hfg j (Finset.ne_of_mem_erase hj)
        rw [hfi, if_pos rfl, if_pos rfl, hrest a, hrest b, hrest_f, add_mul]
      have hfactor := hsplit
        (fun j => Multiplicative.toAdd (mergeAt i x j) j)
        (fun j => if j < i then Multiplicative.toAdd (x j.castSucc) j
                  else Multiplicative.toAdd (x j.succ) j)
        (Multiplicative.toAdd (x i.castSucc) i)
        (Multiplicative.toAdd (x i.succ) i)
        (fun j hj => by
          simp only [mergeAt]
          by_cases hlt : j < i
          · rw [if_pos hlt, if_pos hlt]
          · rw [if_neg hlt, if_neg hj, if_neg hlt])
        (by
          simp only [mergeAt, lt_irrefl, if_false, if_true, toAdd_mul, Pi.add_apply])
      rw [hfactor]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [Fin.succAbove_of_castSucc_lt]
        · rw [if_neg hji]
          by_cases hlt : j < i
          · rw [if_pos hlt, Fin.succAbove_of_castSucc_lt _ _
              (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) Fin.castSucc_lt_succ)]
          · rw [if_neg hlt]
            have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hji)
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
      · refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [Fin.succAbove_of_le_castSucc]
        · rw [if_neg hji]
          by_cases hlt : j < i
          · rw [if_pos hlt, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
          · rw [if_neg hlt]
            have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hji)
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le)]
    -- Now combine exponents of `u` and telescope!
    have hprod_const_zpow : ∀ (s : Finset (Fin n)) (g : Fin n → ℤ),
        ∏ i ∈ s, u ^ (g i) = u ^ (∑ i ∈ s, g i) := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
    simp only [coboundary, τ, ← zpow_mul]
    rw [hprod_const_zpow, ← zpow_add, ← zpow_add]
    have hexp : M (fun j => x j.succ) +
        (∑ i : Fin n, M (mergeAt i x) * (-1 : ℤ) ^ (i.val + 1)) +
        M (fun j => x j.castSucc) * (-1 : ℤ) ^ (n + 1) = 0 := by
      rw [hM_succ, hM_cast]
      simp_rw [hM_merge, add_mul, Finset.sum_add_distrib]
      have htel : ∀ f : Fin (n + 1) → ℤ,
          f 0 + ((∑ i : Fin n, f i.succ * (-1 : ℤ) ^ (i.val + 1)) +
            (∑ i : Fin n, f i.castSucc * (-1 : ℤ) ^ (i.val + 1))) +
            f (Fin.last n) * (-1 : ℤ) ^ (n + 1) = 0 := by
        intro f
        have h1 : f 0 + ∑ i : Fin n, f i.succ * (-1 : ℤ) ^ (i.val + 1) =
            ∑ k : Fin (n + 1), f k * (-1 : ℤ) ^ k.val := by
          rw [Fin.sum_univ_succ]
          simp
        have h2 : (∑ i : Fin n, f i.castSucc * (-1 : ℤ) ^ (i.val + 1)) +
            f (Fin.last n) * (-1 : ℤ) ^ (n + 1) =
            - ∑ k : Fin (n + 1), f k * (-1 : ℤ) ^ k.val := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
          have hsub : ∀ i : Fin n, f i.castSucc * ((-1 : ℤ) ^ i.val * -1) =
              -(f i.castSucc * (-1 : ℤ) ^ i.val) := fun i => by ring
          simp_rw [hsub]
          rw [Finset.sum_neg_distrib]
          ring
        linarith
      exact htel Omit
    rw [hexp, zpow_zero]
  · -- Evaluate `evalFundCycle n τ = u`.
    unfold evalFundCycle
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (τ (fun i => Multiplicative.ofAdd (Pi.single (σ i) (1 : ℤ)))) ^
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = if σ = 1 then u else 1 := by
      intro σ
      by_cases hσ : σ = 1
      · subst hσ
        simp only [if_true, τ, M, Equiv.Perm.coe_one, id_eq, toAdd_ofAdd, Pi.single_eq_same,
          Finset.prod_const_one, zpow_one, map_one, Units.val_one]
      · rw [if_neg hσ]
        have hex : ∃ i : Fin n, σ i ≠ i := by
          by_contra hall
          push Not at hall
          exact hσ (Equiv.ext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hM0 : M (fun i => Multiplicative.ofAdd (Pi.single (σ i) (1 : ℤ))) = 0 := by
          simp only [M, toAdd_ofAdd]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Pi.single_eq_of_ne hi₀.symm _)
        simp [τ, hM0]
    simp_rw [hterm]
    simp

/-- Contraction `ι_a ω` of an `(n+1)`-cochain on `A` along `a : A`. -/
noncomputable def iota {A : Type*} {n : ℕ} (a : A) (ω : (Fin (n + 1) → A) → Circle) :
    (Fin n → A) → Circle :=
  fun x => ∏ k : Fin (n + 1), (ω (Fin.insertNth k a x)) ^ ((-1 : ℤ) ^ k.val)

lemma measurable_iota {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    {n : ℕ} (a : A) (ω : (Fin (n + 1) → A) → Circle) (hω : IsMeasurableCochain ω) :
    IsMeasurableCochain (iota a ω) := by
  let _mC : MeasurableSpace Circle := borel Circle
  have _hBC : BorelSpace Circle := ⟨rfl⟩
  let _mA : MeasurableSpace A := borel A
  have _hBA : BorelSpace A := ⟨rfl⟩
  have hpi : ∀ m : ℕ, borel (Fin m → A) = @MeasurableSpace.pi _ _ (fun _ => borel A) := fun m =>
    (BorelSpace.measurable_eq (α := Fin m → A)).symm
  change @Measurable (Fin n → A) Circle (borel (Fin n → A)) (borel Circle) (iota a ω)
  rw [hpi n]
  unfold iota
  refine Finset.measurable_prod Finset.univ fun k _ => ?_
  have hins_cont : Continuous (fun x : Fin n → A => Fin.insertNth (α := fun _ => A) k a x) := by
    refine continuous_pi fun i => ?_
    refine k.succAboveCases ?_ ?_ i
    · simpa using continuous_const
    · intro j; simpa using continuous_apply j
  have hins_meas : @Measurable (Fin n → A) (Fin (n + 1) → A)
      (@MeasurableSpace.pi _ _ (fun _ => borel A)) (borel (Fin (n + 1) → A))
      (fun x => Fin.insertNth k a x) := by
    rw [hpi (n + 1)]
    exact hins_cont.measurable
  have hzpow_cont : Continuous (fun z : Circle => z ^ ((-1 : ℤ) ^ k.val)) :=
    continuous_zpow _
  exact hzpow_cont.measurable.comp (hω.comp hins_meas)

/-- Helper: `Fin.insertNth` evaluated strictly before the insertion point. -/
lemma insertNth_of_lt {A : Type*} {m : ℕ} (k j : Fin (m + 1)) (h : j.val < k.val)
    (a : A) (x : Fin m → A) :
    Fin.insertNth (α := fun _ => A) k a x j = x ⟨j.val, by omega⟩ := by
  let j' : Fin m := ⟨j.val, by omega⟩
  have hlt : j'.castSucc < k := h
  have hsucc : k.succAbove j' = j := by
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  calc Fin.insertNth (α := fun _ => A) k a x j
      = Fin.insertNth (α := fun _ => A) k a x (k.succAbove j') := by rw [hsucc]
    _ = x j' := Fin.insertNth_apply_succAbove (α := fun _ => A) k a x j'

/-- Helper: `Fin.insertNth` evaluated strictly after the insertion point. -/
lemma insertNth_of_gt {A : Type*} {m : ℕ} (k j : Fin (m + 1)) (h : k.val < j.val)
    (a : A) (x : Fin m → A) :
    Fin.insertNth (α := fun _ => A) k a x j = x ⟨j.val - 1, by omega⟩ := by
  let j' : Fin m := ⟨j.val - 1, by omega⟩
  have hle : k ≤ j'.castSucc := by show k.val ≤ j.val - 1; omega
  have hsucc : k.succAbove j' = j := by
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    ext; simp [j']; omega
  calc Fin.insertNth (α := fun _ => A) k a x j
      = Fin.insertNth (α := fun _ => A) k a x (k.succAbove j') := by rw [hsucc]
    _ = x j' := Fin.insertNth_apply_succAbove (α := fun _ => A) k a x j'

/-- Contraction preserves cocycles on any commutative group `A`. -/
lemma coboundary_iota {A : Type*} [CommGroup A] {n : ℕ} (a : A)
    (ω : (Fin (n + 1) → A) → Circle) (hω : ∀ y, coboundary (n + 1) ω y = 1)
    (x : Fin (n + 1) → A) : coboundary n (iota a ω) x = 1 := by
  have hprod_one : (∏ k : Fin (n + 2),
      (coboundary (n + 1) ω (Fin.insertNth k a x)) ^ ((-1 : ℤ) ^ k.val)) = 1 :=
    Finset.prod_eq_one fun k _ => by rw [hω, one_zpow]
  suffices hmain : coboundary n (iota a ω) x *
      (∏ k : Fin (n + 2),
        (coboundary (n + 1) ω (Fin.insertNth k a x)) ^ ((-1 : ℤ) ^ k.val)) = 1 by
    rwa [hprod_one, mul_one] at hmain
  rw [coboundary_eq_prod_face]
  simp_rw [coboundary_eq_prod_face, iota, ← Finset.prod_zpow, ← zpow_mul]
  rw [← Finset.prod_product', ← Finset.prod_product', Finset.univ_product_univ,
    Finset.univ_product_univ]
  -- Key simplicial commutation lemmas between `face` and `Fin.insertNth`:
  have hface_lt : ∀ (k : Fin (n + 2)) (l : Fin (n + 3)) (h : l.val < k.val),
      face l (Fin.insertNth k a x) =
        Fin.insertNth ⟨k.val - 1, by omega⟩ a (face ⟨l.val, by omega⟩ x) := by
    intro k l hlt
    funext j
    simp only [face]
    by_cases hl0 : l.val = 0
    · rw [dif_pos hl0, dif_pos hl0]
      by_cases hjk : j.val < k.val - 1
      · rw [insertNth_of_lt k j.succ (by simp; omega),
          insertNth_of_lt ⟨k.val - 1, by omega⟩ j (by simp; omega)]
        rfl
      · by_cases hjk_eq : j.val = k.val - 1
        · have hj1 : j.succ = k := by ext; simp; omega
          have hj2 : j = ⟨k.val - 1, by omega⟩ := Fin.ext hjk_eq
          rw [hj1, hj2, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        · rw [insertNth_of_gt k j.succ (by simp; omega),
            insertNth_of_gt ⟨k.val - 1, by omega⟩ j (by simp; omega)]
          congr 1; ext; simp; omega
    · rw [dif_neg hl0, dif_neg hl0]
      have hl_not_last1 : l.val ≠ n + 2 := by omega
      have hl_not_last2 : l.val ≠ n + 1 := by omega
      rw [dif_neg hl_not_last1, dif_neg hl_not_last2]
      simp only [mergeAt]
      by_cases hjl : j.val < l.val - 1
      · have hjl' : j < ⟨l.val - 1, by omega⟩ := hjl
        rw [if_pos hjl', insertNth_of_lt k j.castSucc (by simp; omega),
          insertNth_of_lt ⟨k.val - 1, by omega⟩ j (by simp; omega)]
        simp only [mergeAt]
        rw [if_pos (by show (⟨j.val, _⟩ : Fin n) < ⟨l.val - 1, by omega⟩; exact hjl)]
        rfl
      · have hjl_not : ¬ (j < ⟨l.val - 1, by omega⟩) := hjl
        rw [if_neg hjl_not]
        by_cases hje : j.val = l.val - 1
        · have hje' : j = ⟨l.val - 1, by omega⟩ := Fin.ext hje
          rw [if_pos hje', insertNth_of_lt ⟨k.val - 1, by omega⟩ j (by simp; omega),
            insertNth_of_lt k (⟨l.val - 1, by omega⟩ : Fin (n + 1)).castSucc (by simp; omega),
            insertNth_of_lt k (⟨l.val - 1, by omega⟩ : Fin (n + 1)).succ (by simp; omega)]
          simp only [mergeAt]
          have hnl : ¬ (⟨j.val, by omega⟩ : Fin n) < ⟨l.val - 1, by omega⟩ := by
            show ¬ j.val < l.val - 1; omega
          rw [if_neg hnl, if_pos (by ext; simp; omega)]
          rfl
        · have hje' : j ≠ ⟨l.val - 1, by omega⟩ := fun he => hje (congrArg Fin.val he)
          rw [if_neg hje']
          by_cases hjk : j.val < k.val - 1
          · rw [insertNth_of_lt k j.succ (by simp; omega),
              insertNth_of_lt ⟨k.val - 1, by omega⟩ j (by simp; omega)]
            simp only [mergeAt]
            have hnl : ¬ (⟨j.val, by omega⟩ : Fin n) < ⟨l.val - 1, by omega⟩ := by
              show ¬ j.val < l.val - 1; omega
            rw [if_neg hnl, if_neg (by intro he; exact hje (congrArg Fin.val he))]
            rfl
          · by_cases hjk_eq : j.val = k.val - 1
            · have hj1 : j.succ = k := by ext; simp; omega
              have hj2 : j = ⟨k.val - 1, by omega⟩ := Fin.ext hjk_eq
              rw [hj1, hj2, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
            · rw [insertNth_of_gt k j.succ (by simp; omega),
                insertNth_of_gt ⟨k.val - 1, by omega⟩ j (by simp; omega)]
              simp only [mergeAt]
              have hnl : ¬ (⟨j.val - 1, by omega⟩ : Fin n) < ⟨l.val - 1, by omega⟩ := by
                show ¬ j.val - 1 < l.val - 1; omega
              rw [if_neg hnl,
                if_neg (by intro he; have := congrArg Fin.val he; simp at this; omega)]
              congr 1; ext; simp; omega
  have hface_gt : ∀ (k : Fin (n + 2)) (l : Fin (n + 3)) (h : k.val + 1 < l.val),
      face l (Fin.insertNth k a x) =
        Fin.insertNth ⟨k.val, by omega⟩ a (face ⟨l.val - 1, by omega⟩ x) := by
    intro k l hgt
    funext j
    simp only [face]
    have hl0 : l.val ≠ 0 := by omega
    have hl1 : l.val - 1 ≠ 0 := by omega
    rw [dif_neg hl0, dif_neg hl1]
    by_cases hllast : l.val = n + 2
    · rw [dif_pos hllast, dif_pos (by omega : l.val - 1 = n + 1)]
      by_cases hjk : j.val < k.val
      · rw [insertNth_of_lt k j.castSucc (by simp; omega),
          insertNth_of_lt ⟨k.val, by omega⟩ j (by simp; omega)]
        rfl
      · by_cases hjk_eq : j.val = k.val
        · have hj1 : j.castSucc = k := by ext; simp; omega
          have hj2 : j = ⟨k.val, by omega⟩ := Fin.ext hjk_eq
          rw [hj1, hj2, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        · rw [insertNth_of_gt k j.castSucc (by simp; omega),
            insertNth_of_gt ⟨k.val, by omega⟩ j (by simp; omega)]
          rfl
    · rw [dif_neg hllast, dif_neg (by omega : l.val - 1 ≠ n + 1)]
      simp only [mergeAt]
      by_cases hjk : j.val < k.val
      · have hjl : j < ⟨l.val - 1, by omega⟩ := by show j.val < l.val - 1; omega
        rw [if_pos hjl, insertNth_of_lt k j.castSucc (by simp; omega),
          insertNth_of_lt ⟨k.val, by omega⟩ j (by simp; omega)]
        simp only [mergeAt]
        have hlt2 : (⟨j.val, by omega⟩ : Fin n) < ⟨l.val - 1 - 1, by omega⟩ := by
          show j.val < l.val - 1 - 1; omega
        rw [if_pos hlt2]
        rfl
      · by_cases hjk_eq : j.val = k.val
        · have hj1 : j.castSucc = k := by ext; simp; omega
          have hj2 : j = ⟨k.val, by omega⟩ := Fin.ext hjk_eq
          have hjl : j < ⟨l.val - 1, by omega⟩ := by show j.val < l.val - 1; omega
          rw [if_pos hjl, hj1, hj2, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        · rw [insertNth_of_gt ⟨k.val, by omega⟩ j (by simp; omega)]
          simp only [mergeAt]
          by_cases hjl : j.val < l.val - 1
          · have hjl1 : j < ⟨l.val - 1, by omega⟩ := hjl
            have hjl2 : (⟨j.val - 1, by omega⟩ : Fin n) < ⟨l.val - 1 - 1, by omega⟩ := by
              show j.val - 1 < l.val - 1 - 1; omega
            rw [if_pos hjl1, if_pos hjl2, insertNth_of_gt k j.castSucc (by simp; omega)]
            rfl
          · have hjl1 : ¬ (j < ⟨l.val - 1, by omega⟩) := hjl
            have hjl2 : ¬ ((⟨j.val - 1, by omega⟩ : Fin n) < ⟨l.val - 1 - 1, by omega⟩) := by
              show ¬ (j.val - 1 < l.val - 1 - 1); omega
            rw [if_neg hjl1, if_neg hjl2]
            by_cases hje : j.val = l.val - 1
            · have hje1 : j = ⟨l.val - 1, by omega⟩ := Fin.ext hje
              have hje2 : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨l.val - 1 - 1, by omega⟩ := by
                ext; simp; omega
              rw [if_pos hje1, if_pos hje2,
                insertNth_of_gt k (⟨l.val - 1, by omega⟩ : Fin (n + 1)).castSucc (by simp; omega),
                insertNth_of_gt k (⟨l.val - 1, by omega⟩ : Fin (n + 1)).succ (by simp; omega)]
              congr 2; ext; simp; omega
            · have hje1 : j ≠ ⟨l.val - 1, by omega⟩ := fun h => hje (congrArg Fin.val h)
              have hje2 : (⟨j.val - 1, by omega⟩ : Fin n) ≠ ⟨l.val - 1 - 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [if_neg hje1, if_neg hje2, insertNth_of_gt k j.succ (by simp; omega)]
              congr 1; ext; simp; omega
  -- Split `Fin (n+2) × Fin (n+3)` into `S_off` and `S_diag`.
  let S_off : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter fun p => p.2.val < p.1.val ∨ p.1.val + 1 < p.2.val
  let S_diag : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter fun p => p.2.val = p.1.val ∨ p.2.val = p.1.val + 1
  have hpart : (Finset.univ : Finset (Fin (n + 2) × Fin (n + 3))) = S_off ∪ S_diag := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      S_off, S_diag]
    omega
  have hdisj : Disjoint S_off S_diag := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; omega
  rw [hpart, Finset.prod_union hdisj]
  -- Part A: `S_diag` product equals `1` via telescoping pairs.
  have hdiag : ∏ p ∈ S_diag,
      (ω (face p.2 (Fin.insertNth p.1 a x))) ^ ((-1 : ℤ) ^ p.2.val * (-1 : ℤ) ^ p.1.val) = 1 := by
    let diag0 : Finset (Fin (n + 2) × Fin (n + 3)) :=
      Finset.univ.filter fun p => p.2.val = p.1.val
    let diag1 : Finset (Fin (n + 2) × Fin (n + 3)) :=
      Finset.univ.filter fun p => p.2.val = p.1.val + 1
    have hsd : S_diag = diag0 ∪ diag1 := by
      ext p; simp [S_diag, diag0, diag1]
    have hsd_disj : Disjoint diag0 diag1 := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    rw [hsd, Finset.prod_union hsd_disj]
    have h0 : ∏ p ∈ diag0,
        (ω (face p.2 (Fin.insertNth p.1 a x))) ^ ((-1 : ℤ) ^ p.2.val * (-1 : ℤ) ^ p.1.val) =
        ∏ k : Fin (n + 2), ω (face k.castSucc (Fin.insertNth k a x)) := by
      refine Finset.prod_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (Fin.ext (by simp [h1, h2, heq]))
      · intro k _
        exact ⟨(k, k.castSucc), by simp [diag0], rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        have hp2 : p.2 = p.1.castSucc := Fin.ext h1
        rw [hp2]
        have hexp : (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.1.val = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        simp [hexp]
    have h1 : ∏ p ∈ diag1,
        (ω (face p.2 (Fin.insertNth p.1 a x))) ^ ((-1 : ℤ) ^ p.2.val * (-1 : ℤ) ^ p.1.val) =
        ∏ k : Fin (n + 2), (ω (face k.succ (Fin.insertNth k a x)))⁻¹ := by
      refine Finset.prod_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (Fin.ext (by simp [h1, h2, heq]))
      · intro k _
        exact ⟨(k, k.succ), by simp [diag1], rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        have hp2 : p.2 = p.1.succ := Fin.ext h1
        rw [hp2]
        have hexp : (-1 : ℤ) ^ (p.1.val + 1) * (-1 : ℤ) ^ p.1.val = -1 := by
          rw [← pow_add]
          have : p.1.val + 1 + p.1.val = 2 * p.1.val + 1 := by omega
          rw [this, pow_add, pow_mul]; norm_num
        simp [hexp]
    rw [h0, h1]
    conv_lhs => arg 1; rw [Fin.prod_univ_succ]
    conv_lhs => arg 2; rw [Fin.prod_univ_castSucc]
    have hdrop0 : face (0 : Fin (n + 2)).castSucc (Fin.insertNth 0 a x) = x := by
      funext j; simp [face]
    have hdroplast : face (Fin.last (n + 1)).succ (Fin.insertNth (Fin.last (n + 1)) a x) = x := by
      funext j; simp [face]
    have hmerge_eq : ∀ m : Fin (n + 1),
        face m.succ.castSucc (Fin.insertNth m.succ a x) =
          face m.castSucc.succ (Fin.insertNth m.castSucc a x) := by
      intro m
      funext j
      simp only [face, Fin.val_castSucc, Fin.val_succ]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      simp only [mergeAt]
      have hm : (⟨m.val + 1 - 1, by omega⟩ : Fin (n + 1)) = m := Fin.ext (by simp)
      simp only [hm]
      by_cases hlt : j < m
      · rw [if_pos hlt, if_pos hlt,
          insertNth_of_lt m.succ j.castSucc (by simp; omega),
          insertNth_of_lt m.castSucc j.castSucc (by simp; omega)]
      · rw [if_neg hlt, if_neg hlt]
        by_cases heq : j = m
        · rw [heq, if_pos rfl, if_pos rfl,
            insertNth_of_lt m.succ m.castSucc (by simp),
            Fin.insertNth_apply_same, Fin.insertNth_apply_same,
            insertNth_of_gt m.castSucc m.succ (by simp), mul_comm]
          rfl
        · rw [if_neg heq, if_neg heq]
          have hgt : m.val < j.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => heq (Fin.ext h).symm)
          rw [insertNth_of_gt m.succ j.succ (by simp; omega),
            insertNth_of_gt m.castSucc j.succ (by simp; omega)]
    rw [hdrop0, hdroplast]
    simp_rw [hmerge_eq]
    rw [mul_assoc, ← mul_assoc (∏ x_1 : Fin (n + 1), _), ← Finset.prod_mul_distrib]
    simp
  rw [hdiag, mul_one]
  -- Part B: `S_off` bijects with `Fin (n+2) × Fin (n+1)` with opposite sign!
  have hoff : ∏ p ∈ S_off,
      (ω (face p.2 (Fin.insertNth p.1 a x))) ^ ((-1 : ℤ) ^ p.2.val * (-1 : ℤ) ^ p.1.val) =
      ∏ q : Fin (n + 2) × Fin (n + 1),
        ((ω (Fin.insertNth q.2 a (face q.1 x))) ^ ((-1 : ℤ) ^ q.2.val * (-1 : ℤ) ^ q.1.val))⁻¹ := by
    refine Finset.prod_bij
      (fun (p : Fin (n + 2) × Fin (n + 3)) (hp : p ∈ S_off) =>
        if h : p.2.val < p.1.val then
          ((⟨p.2.val, by omega⟩ : Fin (n + 2)), (⟨p.1.val - 1, by omega⟩ : Fin (n + 1)))
        else
          ((⟨p.2.val - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (n + 2)),
            (⟨p.1.val, by have := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (n + 1))))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      by_cases c1 : p₁.2.val < p₁.1.val <;> by_cases c2 : p₂.2.val < p₂.1.val
      · simp only [dif_pos c1, dif_pos c2, Prod.mk.injEq, Fin.ext_iff] at heq
        ext <;> omega
      · simp only [dif_pos c1, dif_neg c2, Prod.mk.injEq, Fin.ext_iff] at heq
        omega
      · simp only [dif_neg c1, dif_pos c2, Prod.mk.injEq, Fin.ext_iff] at heq
        omega
      · simp only [dif_neg c1, dif_neg c2, Prod.mk.injEq, Fin.ext_iff] at heq
        ext <;> omega
    · intro q _
      by_cases hq : q.1.val ≤ q.2.val
      · refine ⟨(⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩), ?_, ?_⟩
        · simp only [S_off, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · simp only [dif_pos (by omega : q.1.val < q.2.val + 1)]
          ext <;> simp
      · refine ⟨(⟨q.2.val, by omega⟩, ⟨q.1.val + 1, by omega⟩), ?_, ?_⟩
        · simp only [S_off, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · simp only [dif_neg (by omega : ¬ (q.1.val + 1 < q.2.val))]
          ext <;> simp
    · intro p hp
      have hmem := (Finset.mem_filter.mp hp).2
      by_cases c : p.2.val < p.1.val
      · simp only [dif_pos c]
        rw [hface_lt p.1 p.2 c, ← zpow_neg]
        congr 1
        have hp1 : p.1.val = (p.1.val - 1) + 1 := by omega
        conv_lhs => rw [hp1, pow_succ]
        ring
      · have hgt : p.1.val + 1 < p.2.val := hmem.resolve_left c
        simp only [dif_neg c]
        rw [hface_gt p.1 p.2 hgt, ← zpow_neg]
        congr 1
        have hp2 : p.2.val = (p.2.val - 1) + 1 := by omega
        conv_lhs => rw [hp2, pow_succ]
        ring
  rw [hoff, ← Finset.prod_mul_distrib]
  simp

/-- Lift `τ : Perm (Fin n)` to `Perm (Fin (n + 1))` fixing `0` and acting as `τ` on `succ`. -/
def liftPermSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, τ)

lemma liftPermSucc_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) : liftPermSucc τ 0 = 0 := by
  simp [liftPermSucc]

lemma liftPermSucc_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftPermSucc τ j.succ = (τ j).succ := by
  simp [liftPermSucc]

lemma sign_liftPermSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (liftPermSucc τ) = Equiv.Perm.sign τ := by
  -- `liftPermSucc` is a group homomorphism `Perm (Fin n) →* Perm (Fin (n+1))` preserving swaps!
  let φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) :=
    { toFun := liftPermSucc
      map_one' := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [liftPermSucc_zero, liftPermSucc_succ]
      map_mul' := fun α β => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [liftPermSucc_zero, liftPermSucc_succ] }
  change Equiv.Perm.sign (φ τ) = Equiv.Perm.sign τ
  refine Equiv.Perm.swap_induction_on τ (by simp) fun f x y hxy ih => ?_
  rw [map_mul, map_mul, map_mul, ih]
  congr 1
  have hsw : φ (Equiv.swap x y) = Equiv.swap x.succ y.succ := by
    refine Equiv.ext fun i => ?_
    refine Fin.cases ?_ ?_ i
    · change liftPermSucc (Equiv.swap x y) 0 = Equiv.swap x.succ y.succ 0
      rw [liftPermSucc_zero, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm
        (Fin.succ_ne_zero y).symm]
    · intro j
      change liftPermSucc (Equiv.swap x y) j.succ = Equiv.swap x.succ y.succ j.succ
      rw [liftPermSucc_succ]
      by_cases hjx : j = x
      · subst hjx; simp
      · by_cases hjy : j = y
        · subst hjy; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hjx hjy,
            Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hjx)
              ((Fin.succ_injective _).ne hjy)]
  rw [hsw, Equiv.Perm.sign_swap ((Fin.succ_injective _).ne hxy), Equiv.Perm.sign_swap hxy]

/-- Structural helper for `moveToZero` so `k = 0` reduces definitionally to `1`. -/
def moveToZeroAux (n : ℕ) : (k : ℕ) → k < n + 1 → Equiv.Perm (Fin (n + 1))
  | 0, _ => 1
  | m + 1, hk => moveToZeroAux n m (by omega) * Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hk⟩

/-- The permutation sending `k ↦ 0` and `k.succAbove j ↦ j.succ`, built as a product of `k`
adjacent swaps so its sign is manifestly `(-1)^k`. -/
def moveToZero {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  moveToZeroAux n k.val k.isLt

lemma moveToZero_apply_same {n : ℕ} (k : Fin (n + 1)) : moveToZero k k = 0 := by
  rcases k with ⟨k, hk⟩
  simp only [moveToZero]
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [moveToZeroAux, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact ih (by omega)

lemma moveToZero_apply_succAbove {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    moveToZero k (k.succAbove j) = j.succ := by
  rcases k with ⟨k, hk⟩
  simp only [moveToZero]
  induction k with
  | zero =>
    simp only [moveToZeroAux, Equiv.Perm.coe_one, id_eq]
    have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, Fin.succAbove_zero]
  | succ m ih =>
    simp only [moveToZeroAux, Equiv.Perm.mul_apply]
    by_cases hjm : j.val < m
    · have h1 : (⟨m + 1, hk⟩ : Fin (n + 1)).succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (by show j.val < m + 1; omega)
      have h2 : (⟨m, by omega⟩ : Fin (n + 1)).succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ hjm
      rw [h1, Equiv.swap_apply_of_ne_of_ne
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      conv_lhs => rw [← h2]
      exact ih (by omega)
    · by_cases hje : j.val = m
      · have h1 : (⟨m + 1, hk⟩ : Fin (n + 1)).succAbove j = ⟨m, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by show j.val < m + 1; omega)]
          ext; simp [hje]
        have h2 : (⟨m, by omega⟩ : Fin (n + 1)).succAbove j = ⟨m + 1, hk⟩ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by show m ≤ j.val; omega)]
          ext; simp [hje]
        rw [h1, Equiv.swap_apply_left]
        calc (moveToZeroAux n m (by omega)) ⟨m + 1, hk⟩
            = (moveToZeroAux n m (by omega)) ((⟨m, by omega⟩ : Fin (n + 1)).succAbove j) :=
                congrArg _ h2.symm
          _ = j.succ := ih (by omega)
      · have hgt : m + 1 ≤ j.val := by omega
        have h1 : (⟨m + 1, hk⟩ : Fin (n + 1)).succAbove j = j.succ :=
          Fin.succAbove_of_le_castSucc _ _ hgt
        have h2 : (⟨m, by omega⟩ : Fin (n + 1)).succAbove j = j.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by show m ≤ j.val; omega)
        rw [h1, Equiv.swap_apply_of_ne_of_ne
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          (by intro h; have := congrArg Fin.val h; simp at this; omega)]
        conv_lhs => rw [← h2]
        exact ih (by omega)

lemma sign_moveToZero {n : ℕ} (k : Fin (n + 1)) :
    ((Equiv.Perm.sign (moveToZero k) : ℤˣ) : ℤ) = (-1 : ℤ) ^ k.val := by
  rcases k with ⟨k, hk⟩
  simp only [moveToZero]
  induction k with
  | zero => simp [moveToZeroAux]
  | succ m ih =>
    simp only [moveToZeroAux, map_mul, Units.val_mul]
    rw [ih (by omega), Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; simp at this)]
    simp [pow_succ]

/-- Antisymmetrization recursion: `alt (n+1) ω x = alt n (iota (x 0) ω) (fun i => x i.succ)`. -/
lemma alt_iota {A : Type*} {n : ℕ} (ω : (Fin (n + 1) → A) → Circle) (x : Fin (n + 1) → A) :
    alt (n + 1) ω x = alt n (iota (x 0) ω) (fun i => x i.succ) := by
  unfold alt iota
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [← Finset.prod_product', Finset.univ_product_univ]
  refine (Finset.prod_bij (fun (p : Equiv.Perm (Fin n) × Fin (n + 1)) _ =>
      liftPermSucc p.1 * moveToZero p.2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
  · intro ⟨τ₁, k₁⟩ _ ⟨τ₂, k₂⟩ _ heq
    have hk : k₁ = k₂ := by
      have h1 : (liftPermSucc τ₁ * moveToZero k₁) k₁ = 0 := by
        simp [Equiv.Perm.mul_apply, moveToZero_apply_same, liftPermSucc_zero]
      have h2 : (liftPermSucc τ₂ * moveToZero k₂) k₂ = 0 := by
        simp [Equiv.Perm.mul_apply, moveToZero_apply_same, liftPermSucc_zero]
      rw [heq] at h1
      exact (liftPermSucc τ₂ * moveToZero k₂).injective (h1.trans h2.symm)
    subst hk
    have hτ : liftPermSucc τ₁ = liftPermSucc τ₂ := mul_right_cancel heq
    have hτ' : τ₁ = τ₂ := by
      refine Equiv.ext fun j => ?_
      have := congrArg (fun σ => σ j.succ) hτ
      simp only [liftPermSucc_succ] at this
      exact Fin.succ_injective _ this
    exact Prod.ext hτ' rfl
  · intro σ _
    let k : Fin (n + 1) := σ⁻¹ 0
    let ρ : Equiv.Perm (Fin (n + 1)) := σ * (moveToZero k)⁻¹
    have hρ0 : ρ 0 = 0 := by
      simp only [ρ, Equiv.Perm.mul_apply]
      have hmk : (moveToZero k)⁻¹ 0 = k :=
        (Equiv.Perm.inv_eq_iff_eq).mpr (moveToZero_apply_same k).symm
      rw [hmk]
      exact σ.apply_symm_apply 0
    let τ : Equiv.Perm (Fin n) := (Equiv.Perm.decomposeFin ρ).2
    have hρ_eq : liftPermSucc τ = ρ := by
      have hdec : Equiv.Perm.decomposeFin ρ = (0, τ) :=
        Prod.ext (by simpa [Equiv.Perm.decomposeFin] using hρ0) rfl
      show Equiv.Perm.decomposeFin.symm (0, τ) = ρ
      rw [← hdec, Equiv.symm_apply_apply]
    refine ⟨(τ, k), Finset.mem_univ _, ?_⟩
    rw [hρ_eq]
    simp [ρ]
  · intro ⟨τ, k⟩ _
    have harg : (fun i : Fin (n + 1) => x ((liftPermSucc τ * moveToZero k) i)) =
        Fin.insertNth k (x 0) (fun j : Fin n => x (τ j).succ) := by
      funext i
      refine k.succAboveCases ?_ ?_ i
      · rw [Fin.insertNth_apply_same, Equiv.Perm.mul_apply, moveToZero_apply_same,
          liftPermSucc_zero]
      · intro j
        rw [Fin.insertNth_apply_succAbove, Equiv.Perm.mul_apply, moveToZero_apply_succAbove,
          liftPermSucc_succ]
    have hsign : ((Equiv.Perm.sign (liftPermSucc τ * moveToZero k) : ℤˣ) : ℤ) =
        (-1 : ℤ) ^ k.val * ((Equiv.Perm.sign τ : ℤˣ) : ℤ) := by
      rw [map_mul, Units.val_mul, sign_liftPermSucc, sign_moveToZero, mul_comm]
    rw [harg, hsign]

/-- Bimultiplicativity of the commutator `κ y z = η ![y, z] * (η ![z, y])⁻¹` of a 2-cocycle `η`. -/
lemma kappa_bimult {A : Type*} [CommGroup A] (η : (Fin 2 → A) → Circle)
    (hη : ∀ x, coboundary 2 η x = 1) :
    let κ : A → A → Circle := fun y z => η ![y, z] * (η ![z, y])⁻¹
    (∀ x y z, κ (x * y) z = κ x z * κ y z) ∧
    (∀ x y z, κ x (y * z) = κ x y * κ x z) ∧
    (∀ y z, alt 2 η ![y, z] = κ y z) := by
  intro κ
  have h2 : ∀ a b c : A, η ![b, c] * (η ![a * b, c])⁻¹ * η ![a, b * c] * (η ![a, b])⁻¹ = 1 := by
    intro a b c
    have hc := hη ![a, b, c]
    simp only [coboundary, Fin.prod_univ_two, Fin.val_zero, Fin.val_one] at hc
    have h0 : (fun j : Fin 2 => (![a, b, c] : Fin 3 → A) j.succ) = ![b, c] := by
      ext i; fin_cases i <;> rfl
    have h1 : mergeAt (0 : Fin 2) ![a, b, c] = ![a * b, c] := by
      ext i; fin_cases i <;> simp [mergeAt]
    have h2' : mergeAt (1 : Fin 2) ![a, b, c] = ![a, b * c] := by
      ext i; fin_cases i <;> simp [mergeAt]
    have h3 : (fun j : Fin 2 => (![a, b, c] : Fin 3 → A) j.castSucc) = ![a, b] := by
      ext i; fin_cases i <;> rfl
    rw [h0, h1, h2', h3] at hc
    simpa [mul_assoc] using hc
  have hmul_left : ∀ x y z : A, κ (x * y) z = κ x z * κ y z := by
    intro x y z
    have c1 := h2 x y z
    have c2 := h2 x z y
    have c3 := h2 z x y
    have hrel : (κ (x * y) z) * (κ x z * κ y z)⁻¹ =
        (η ![y, z] * (η ![x * y, z])⁻¹ * η ![x, y * z] * (η ![x, y])⁻¹)⁻¹ *
        (η ![z, y] * (η ![x * z, y])⁻¹ * η ![x, z * y] * (η ![x, z])⁻¹) *
        (η ![x, y] * (η ![z * x, y])⁻¹ * η ![z, x * y] * (η ![z, x])⁻¹)⁻¹ := by
      simp only [κ, mul_comm y z, mul_comm z x, mul_inv_rev, inv_inv]
      have hcomm : ∀ a b c d e f g h i : Circle,
          a * b⁻¹ * (c * d⁻¹ * (e * f⁻¹))⁻¹ =
          (e * a⁻¹ * g * h⁻¹)⁻¹ * (f * i⁻¹ * g * c⁻¹) * (h * i⁻¹ * b * d⁻¹)⁻¹ := by
        intro a b c d e f g h i
        simp only [mul_inv_rev, inv_inv]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel
      simpa only [mul_inv_rev, inv_inv] using
        hcomm (η ![x * y, z]) (η ![z, x * y]) (η ![x, z]) (η ![z, x])
          (η ![y, z]) (η ![z, y]) (η ![x, z * y]) (η ![x, y]) (η ![x * z, y])
    rw [c1, c2, c3] at hrel
    simp only [inv_one, mul_one] at hrel
    exact eq_of_mul_inv_eq_one hrel
  have hskew : ∀ y z : A, κ y z = (κ z y)⁻¹ := fun y z => by simp [κ, mul_comm]
  have hmul_right : ∀ x y z : A, κ x (y * z) = κ x y * κ x z := by
    intro x y z
    rw [hskew x (y * z), hmul_left y z x, mul_inv, ← hskew x y, ← hskew x z]
  have halt2 : ∀ y z : A, alt 2 η ![y, z] = κ y z := by
    intro y z
    unfold alt
    have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j => by fin_cases j <;> simp
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : σ 0 = 0
      · left; ext i; fin_cases i
        · simp [h0]
        · have h1 : σ 1 ≠ 0 := by
            intro h; have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
          have hσ1 : σ 1 = 1 := (hfin2 (σ 1)).resolve_left h1
          simp [hσ1]
      · right; ext i; fin_cases i
        · have hσ0 : σ 0 = 1 := (hfin2 (σ 0)).resolve_left h0
          simp [hσ0]
        · have h1 : σ 0 = 1 := (hfin2 (σ 0)).resolve_left h0
          have h2 : σ 1 ≠ 1 := by
            intro h; have := σ.injective (h.trans h1.symm); exact absurd this (by decide)
          have hσ1 : σ 1 = 0 := (hfin2 (σ 1)).resolve_right h2
          simp [hσ1]
    rw [huniv, Finset.prod_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
    have harg1 : (fun i : Fin 2 => (![y, z] : Fin 2 → A) ((1 : Equiv.Perm (Fin 2)) i)) =
        ![y, z] := by
      ext i; fin_cases i <;> rfl
    have harg2 : (fun i : Fin 2 => (![y, z] : Fin 2 → A) (Equiv.swap (0 : Fin 2) 1 i)) =
        ![z, y] := by
      ext i; fin_cases i <;> rfl
    rw [harg1, harg2, map_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp [κ]
  exact ⟨hmul_left, hmul_right, halt2⟩

/-! ## Section 7: Iterated contraction & full classification theorem -/

lemma alt_pow_eq_one_of_comm {A : Type*} [TopologicalSpace A] [CommGroup A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [SecondCountableTopology A] :
    ∀ (m : ℕ) (ω : (Fin (m + 2) → A) → Circle),
      IsMeasurableCocycle (m + 2) ω →
      ∀ x : Fin (m + 2) → A, ∃ k : ℕ, 0 < k ∧ (alt (m + 2) ω x) ^ k = 1
  | 0, ω, ⟨hmeas, hcoc⟩, x => by
    obtain ⟨hml, hmr, halt2⟩ := kappa_bimult ω hcoc
    have hmeas_l : ∀ z : A, @Measurable A Circle (borel A) (borel Circle)
        (fun y => ω ![y, z] * (ω ![z, y])⁻¹) := by
      intro z
      let _mA : MeasurableSpace A := borel A
      have _hBA : BorelSpace A := ⟨rfl⟩
      let _mC : MeasurableSpace Circle := borel Circle
      have _hBC : BorelSpace Circle := ⟨rfl⟩
      have hpi : borel (Fin 2 → A) = @MeasurableSpace.pi _ _ (fun _ => borel A) :=
        (BorelSpace.measurable_eq (α := Fin 2 → A)).symm
      have hm1 : Continuous (fun y : A => (![y, z] : Fin 2 → A)) :=
        continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const]
      have hm2 : Continuous (fun y : A => (![z, y] : Fin 2 → A)) :=
        continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]
      have h1 : Measurable (fun y : A => ω ![y, z]) := by
        have hω' : @Measurable (Fin 2 → A) Circle (@MeasurableSpace.pi _ _ (fun _ => borel A))
            (borel Circle) ω := by rwa [← hpi]
        exact hω'.comp hm1.measurable
      have h2 : Measurable (fun y : A => ω ![z, y]) := by
        have hω' : @Measurable (Fin 2 → A) Circle (@MeasurableSpace.pi _ _ (fun _ => borel A))
            (borel Circle) ω := by rwa [← hpi]
        exact hω'.comp hm2.measurable
      exact h1.mul h2.inv
    have hmeas_r : ∀ y : A, @Measurable A Circle (borel A) (borel Circle)
        (fun z => ω ![y, z] * (ω ![z, y])⁻¹) := by
      intro y
      let _mA : MeasurableSpace A := borel A
      have _hBA : BorelSpace A := ⟨rfl⟩
      let _mC : MeasurableSpace Circle := borel Circle
      have _hBC : BorelSpace Circle := ⟨rfl⟩
      have hpi : borel (Fin 2 → A) = @MeasurableSpace.pi _ _ (fun _ => borel A) :=
        (BorelSpace.measurable_eq (α := Fin 2 → A)).symm
      have hm1 : Continuous (fun z : A => (![y, z] : Fin 2 → A)) :=
        continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]
      have hm2 : Continuous (fun z : A => (![z, y] : Fin 2 → A)) :=
        continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const]
      have h1 : Measurable (fun z : A => ω ![y, z]) := by
        have hω' : @Measurable (Fin 2 → A) Circle (@MeasurableSpace.pi _ _ (fun _ => borel A))
            (borel Circle) ω := by rwa [← hpi]
        exact hω'.comp hm1.measurable
      have h2 : Measurable (fun z : A => ω ![z, y]) := by
        have hω' : @Measurable (Fin 2 → A) Circle (@MeasurableSpace.pi _ _ (fun _ => borel A))
            (borel Circle) ω := by rwa [← hpi]
        exact hω'.comp hm2.measurable
      exact h1.mul h2.inv
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx, halt2]
    exact bimult_pow_eq_one _ hml hmr hmeas_l hmeas_r (x 0) (x 1)
  | m + 1, ω, ⟨hmeas, hcoc⟩, x => by
    rw [alt_iota]
    exact alt_pow_eq_one_of_comm m (iota (x 0) ω)
      ⟨measurable_iota (x 0) ω hmeas, coboundary_iota (x 0) ω hcoc⟩ (fun i => x i.succ)

/-- Main higher-degree theorem (`n ≥ 2`): every pullback value on any compact Hausdorff
second-countable topological group is a root of unity. -/
lemma pullback_is_root_of_unity {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {n : ℕ} (hn : 2 ≤ n) (ω : (Fin n → G) → Circle) (hω : IsMeasurableCocycle n ω)
    (u : Circle) (hu : u ∈ pullbackSet G n ω) : ∃ k : ℕ, 0 < k ∧ u ^ k = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨φ, rfl⟩ := hu
  -- Let `A = (φ.range).topologicalClosure` — a compact Hausdorff second-countable abelian group!
  let S : Subgroup G := φ.range.topologicalClosure
  have hS_closed : IsClosed (S : Set G) := φ.range.isClosed_topologicalClosure
  have hS_comm : ∀ a b : S, a * b = b * a := by
    -- First show `φ.range` is commutative, then extend by continuity to its closure.
    have hrange_comm : ∀ x ∈ φ.range, ∀ y ∈ φ.range, x * y = y * x := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm]
    have hcomm1 : ∀ x ∈ φ.range, ∀ y ∈ S, x * y = y * x := by
      intro x hx
      have hcl : IsClosed {y : G | x * y = y * x} :=
        isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
      exact fun y hy => closure_minimal (hrange_comm x hx) hcl hy
    have hcomm2 : ∀ y ∈ S, ∀ x ∈ S, x * y = y * x := by
      intro y hy
      have hcl : IsClosed {x : G | x * y = y * x} :=
        isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
      exact fun x hx => closure_minimal (fun x' hx' => hcomm1 x' hx' y hy) hcl hx
    intro a b
    exact Subtype.ext (hcomm2 b.1 b.2 a.1 a.2)
  let _instComm : CommGroup S := { (inferInstance : Group S) with mul_comm := hS_comm }
  have _instComp : CompactSpace S := isCompact_iff_compactSpace.mp hS_closed.isCompact
  have _instSC : SecondCountableTopology S :=
    (Topology.IsInducing.subtypeVal :
      Topology.IsInducing (Subtype.val : S → G)).secondCountableTopology
  -- Restrict `ω` to `S`.
  let ωS : (Fin (m + 2) → S) → Circle := fun y => ω (fun i => (y i).1)
  have hωS_meas : IsMeasurableCochain ωS := by
    let _mS : MeasurableSpace (Fin (m + 2) → S) := borel (Fin (m + 2) → S)
    have _hBS : BorelSpace (Fin (m + 2) → S) := ⟨rfl⟩
    let _mG : MeasurableSpace (Fin (m + 2) → G) := borel (Fin (m + 2) → G)
    have _hBG : BorelSpace (Fin (m + 2) → G) := ⟨rfl⟩
    have hcont : Continuous (fun y : Fin (m + 2) → S => fun i => (y i).1) :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    exact hω.1.comp hcont.measurable
  have hωS_coc : ∀ y, coboundary (m + 2) ωS y = 1 := by
    intro y
    have h1 := hω.2 (fun i => (y i).1)
    have heq : coboundary (m + 2) ωS y = coboundary (m + 2) ω (fun i => (y i).1) := by
      simp only [coboundary, ωS]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2; funext j
      simp only [mergeAt]
      split_ifs <;> rfl
    rw [heq, h1]
  -- Evaluate `evalFundCycle` as `alt` on `S`.
  let xS : Fin (m + 2) → S := fun i =>
    ⟨φ (Multiplicative.ofAdd (Pi.single i (1 : ℤ))),
      φ.range.le_topologicalClosure ⟨Multiplicative.ofAdd (Pi.single i (1 : ℤ)), rfl⟩⟩
  have heval_eq : evalFundCycle (m + 2) (pullbackCochain φ ω) = alt (m + 2) ωS xS := rfl
  rw [heval_eq]
  exact alt_pow_eq_one_of_comm m ωS ⟨hωS_meas, hωS_coc⟩ xS

/-- Helper for `n = 1`: `pullbackSet G 1 ω` equals the range of `g ↦ ω (fun _ => g)`. -/
lemma pullbackSet_one_eq_range {G : Type*} [Group G] (ω : (Fin 1 → G) → Circle) :
    pullbackSet G 1 ω = Set.range (fun g : G => ω (fun _ => g)) := by
  ext u
  simp only [pullbackSet, mem_ofPred_eq, mem_range, evalFundCycle, pullbackCochain]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ (Multiplicative.ofAdd (Pi.single (0 : Fin 1) (1 : ℤ))), ?_⟩
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [huniv, Finset.prod_singleton, map_one, Units.val_one, zpow_one]
    congr 1; funext i; rw [Fin.eq_zero i]; rfl
  · rintro ⟨g, rfl⟩
    let φ : Multiplicative (Fin 1 → ℤ) →* G :=
      { toFun := fun v => g ^ (Multiplicative.toAdd v 0)
        map_one' := by simp
        map_mul' := fun a b => by simp [zpow_add] }
    refine ⟨φ, ?_⟩
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [huniv, Finset.prod_singleton, map_one, Units.val_one, zpow_one]
    congr 1; funext i; rw [Fin.eq_zero i]
    simp [φ]

/-- Helper for `n = 1`: a 1-cocycle is a group homomorphism `G →* Circle`. -/
noncomputable def cocycleOneHom {G : Type*} [Group G] (ω : (Fin 1 → G) → Circle)
    (hω : ∀ x, coboundary 1 ω x = 1) : G →* Circle :=
  MonoidHom.mk' (fun g => ω (fun _ => g)) fun a b => by
    have hc := hω ![a, b]
    simp only [coboundary, Fin.prod_univ_one, Fin.val_zero] at hc
    have h0 : (fun j : Fin 1 => (![a, b] : Fin 2 → G) j.succ) = fun _ => b := by
      funext i; rw [Fin.eq_zero i]; rfl
    have h1 : mergeAt (0 : Fin 1) ![a, b] = fun _ => a * b := by
      funext i; rw [Fin.eq_zero i]; simp [mergeAt]
    have h2 : (fun j : Fin 1 => (![a, b] : Fin 2 → G) j.castSucc) = fun _ => a := by
      funext i; rw [Fin.eq_zero i]; rfl
    rw [h0, h1, h2] at hc
    simp only [zero_add, pow_one, zpow_neg_one, one_add_one_eq_two, neg_sq, one_pow, zpow_one] at hc
    have hmul : ω (fun _ => a) * ω (fun _ => b) * (ω (fun _ => a * b))⁻¹ = 1 := by
      calc ω (fun _ => a) * ω (fun _ => b) * (ω (fun _ => a * b))⁻¹
          = ω (fun _ => b) * (ω (fun _ => a * b))⁻¹ * ω (fun _ => a) := by
              rw [mul_comm (ω (fun _ => a)), mul_assoc, mul_comm (ω (fun _ => a)), ← mul_assoc]
        _ = 1 := hc
    exact (eq_of_mul_inv_eq_one hmul).symm

lemma pullbackSet_congr_meas {G : Type*} [TopologicalSpace G] [Group G] {n : ℕ} (hn : 1 ≤ n)
    {ω₁ ω₂ : (Fin n → G) → Circle} (h : MeasCohomologous n ω₁ ω₂) :
    pullbackSet G n ω₁ = pullbackSet G n ω₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨β, -, hβ⟩ := h
  have hdisc : ∀ φ : Multiplicative (Fin (m + 1) → ℤ) →* G,
      DiscreteCohomologous (m + 1) (pullbackCochain φ ω₁) (pullbackCochain φ ω₂) := by
    intro φ
    refine ⟨fun y => β (fun i => φ (y i)), fun x => ?_⟩
    have hmerge : ∀ i : Fin m, (fun j => φ (mergeAt i x j)) = mergeAt i (fun j => φ (x j)) := by
      intro i; funext j; simp only [mergeAt]; split_ifs <;> simp [map_mul]
    simpa only [pullbackCochain, coboundary, hmerge] using hβ (fun i => φ (x i))
  ext u
  simp only [pullbackSet, mem_ofPred_eq]
  exact exists_congr fun φ => by rw [evalFundCycle_congr_discrete hn (hdisc φ)]

/-- Complete classification theorem for MO 344992. -/
private theorem main_proof :
    -- (1) `evalFundCycle` is cohomology-invariant and surjective onto `U(1)` for all `n ≥ 1`,
    -- and `pullbackSet` depends only on the measurable cohomology class of `ω`.
    (∀ n : ℕ, 1 ≤ n →
      (∀ ω₁ ω₂ : (Fin n → Multiplicative (Fin n → ℤ)) → Circle,
        DiscreteCohomologous n ω₁ ω₂ → evalFundCycle n ω₁ = evalFundCycle n ω₂) ∧
      (∀ u : Circle, ∃ τ : (Fin n → Multiplicative (Fin n → ℤ)) → Circle,
        (∀ x, coboundary n τ x = 1) ∧ evalFundCycle n τ = u) ∧
      (∀ (G : Type) [TopologicalSpace G] [Group G] (ω₁ ω₂ : (Fin n → G) → Circle),
        MeasCohomologous n ω₁ ω₂ → pullbackSet G n ω₁ = pullbackSet G n ω₂)) ∧
    -- (2) Exact classification of `S = U(1)` and continuous pullback families across all `n ≥ 1`
    -- and compact Hausdorff second-countable groups (including all compact Lie groups).
    (∀ (n : ℕ), 1 ≤ n →
      ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        (ω : (Fin n → G) → Circle), IsMeasurableCocycle n ω →
        (pullbackSet G n ω = Set.univ ↔
          n = 1 ∧ ∃ g ∈ connectedComponent (1 : G), ω (fun _ => g) ≠ 1) ∧
        ((∃ γ : ℝ → Circle, Continuous γ ∧ (∀ t, γ t ∈ pullbackSet G n ω) ∧
            ¬ ∀ t₁ t₂, γ t₁ = γ t₂) ↔
          n = 1 ∧ ∃ g ∈ connectedComponent (1 : G), ω (fun _ => g) ≠ 1)) ∧
    -- (3) Higher-degree rigidity (`n ≥ 2`): every pullback value is a root of unity, `S` is
    -- countable, and the intrinsic pullback image in `H^n(ℤ^n, U(1))` is never all of `H^n`.
    (∀ (n : ℕ), 2 ≤ n →
      ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        (ω : (Fin n → G) → Circle), IsMeasurableCocycle n ω →
        (∀ u ∈ pullbackSet G n ω, ∃ k : ℕ, 0 < k ∧ u ^ k = 1) ∧
        (pullbackSet G n ω).Countable ∧
        ∃ τ : (Fin n → Multiplicative (Fin n → ℤ)) → Circle,
          (∀ x, coboundary n τ x = 1) ∧
          ∀ φ : Multiplicative (Fin n → ℤ) →* G,
            ¬ DiscreteCohomologous n (pullbackCochain φ ω) τ) ∧
    -- (4) Explicit compact Lie group witness at `n = 1`: `G = Circle` with `ω(g) = g`.
    (IsMeasurableCocycle 1 (fun x : Fin 1 → Circle => x 0) ∧
      pullbackSet Circle 1 (fun x : Fin 1 → Circle => x 0) = Set.univ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1)
    intro n hn
    exact ⟨fun _ _ h => evalFundCycle_congr_discrete hn h, evalFundCycle_surjective hn,
      fun _ _ _ _ _ h => pullbackSet_congr_meas hn h⟩
  · -- Part (2)
    intro n hn G _ _ _ _ _ _ ω hω
    have hiff_univ : pullbackSet G n ω = Set.univ ↔
        n = 1 ∧ ∃ g ∈ connectedComponent (1 : G), ω (fun _ => g) ≠ 1 := by
      constructor
      · intro huniv
        by_cases hn1 : n = 1
        · subst hn1
          refine ⟨rfl, ?_⟩
          by_contra htriv
          push Not at htriv
          let χ := cocycleOneHom ω hω.2
          have hχ_meas : @Measurable G Circle (borel G) (borel Circle) χ := by
            let _mG : MeasurableSpace G := borel G
            have _hBG : BorelSpace G := ⟨rfl⟩
            have hpi : borel (Fin 1 → G) = @MeasurableSpace.pi _ _ (fun _ => borel G) :=
              (BorelSpace.measurable_eq (α := Fin 1 → G)).symm
            have hconst_c : Continuous (fun g : G => (fun _ : Fin 1 => g)) :=
              continuous_pi fun _ => continuous_id
            have hω' : @Measurable (Fin 1 → G) Circle (@MeasurableSpace.pi _ _ (fun _ => borel G))
                (borel Circle) ω := by rw [← hpi]; exact hω.1
            exact hω'.comp hconst_c.measurable
          have hχ_cont : Continuous χ := continuous_of_borel_hom χ hχ_meas
          have hfin : (Set.range χ).Finite :=
            finite_range_of_trivial_on_connectedComponent χ hχ_cont htriv
          have hcnt : (Set.univ : Set Circle).Countable := by
            rw [← huniv, pullbackSet_one_eq_range]
            exact hfin.countable
          exact circle_univ_uncountable hcnt
        · have hn2 : 2 ≤ n := by omega
          have hsub : pullbackSet G n ω ⊆ {u : Circle | ∃ k : ℕ, 0 < k ∧ u ^ k = 1} :=
            fun u hu => pullback_is_root_of_unity hn2 ω hω u hu
          rw [huniv] at hsub
          exact absurd (rootsOfUnity_countable.mono hsub) circle_univ_uncountable
      · rintro ⟨rfl, g₀, hg₀, hne⟩
        let χ := cocycleOneHom ω hω.2
        have hχ_meas : @Measurable G Circle (borel G) (borel Circle) χ := by
          let _mG : MeasurableSpace G := borel G
          have _hBG : BorelSpace G := ⟨rfl⟩
          have hpi : borel (Fin 1 → G) = @MeasurableSpace.pi _ _ (fun _ => borel G) :=
            (BorelSpace.measurable_eq (α := Fin 1 → G)).symm
          have hconst_c : Continuous (fun g : G => (fun _ : Fin 1 => g)) :=
            continuous_pi fun _ => continuous_id
          have hω' : @Measurable (Fin 1 → G) Circle (@MeasurableSpace.pi _ _ (fun _ => borel G))
              (borel Circle) ω := by rw [← hpi]; exact hω.1
          exact hω'.comp hconst_c.measurable
        have hχ_cont : Continuous χ := continuous_of_borel_hom χ hχ_meas
        let K : Subgroup Circle := (Subgroup.connectedComponentOfOne G).map χ
        have hK_closed : IsClosed (K : Set Circle) := by
          have hcc_closed : IsClosed (connectedComponent (1 : G)) := isClosed_connectedComponent
          exact (hcc_closed.isCompact.image hχ_cont).isClosed
        have hK_conn : IsPreconnected (K : Set Circle) :=
          isPreconnected_connectedComponent.image χ hχ_cont.continuousOn
        have hK_nt : ∃ u ∈ K, u ≠ 1 := ⟨χ g₀, ⟨g₀, hg₀, rfl⟩, hne⟩
        have hK_all := circle_closed_subgroup_eq_univ_of_connected K hK_closed hK_conn hK_nt
        rw [pullbackSet_one_eq_range]
        ext w
        simp only [mem_range, mem_univ, iff_true]
        obtain ⟨g, _, rfl⟩ := hK_all w
        exact ⟨g, rfl⟩
    refine ⟨hiff_univ, ?_⟩
    constructor
    · rintro ⟨γ, hγ_cont, hγ_mem, hγ_nc⟩
      have hrange_unc : ¬ (Set.range γ).Countable :=
        continuous_nonconst_range_uncountable γ hγ_cont hγ_nc
      have hrange_sub : Set.range γ ⊆ pullbackSet G n ω := by
        rintro _ ⟨t, rfl⟩; exact hγ_mem t
      by_cases hn1 : n = 1
      · subst hn1
        refine ⟨rfl, ?_⟩
        by_contra htriv
        push Not at htriv
        let χ := cocycleOneHom ω hω.2
        have hχ_meas : @Measurable G Circle (borel G) (borel Circle) χ := by
          let _mG : MeasurableSpace G := borel G
          have _hBG : BorelSpace G := ⟨rfl⟩
          have hpi : borel (Fin 1 → G) = @MeasurableSpace.pi _ _ (fun _ => borel G) :=
            (BorelSpace.measurable_eq (α := Fin 1 → G)).symm
          have hconst_c : Continuous (fun g : G => (fun _ : Fin 1 => g)) :=
            continuous_pi fun _ => continuous_id
          have hω' : @Measurable (Fin 1 → G) Circle (@MeasurableSpace.pi _ _ (fun _ => borel G))
              (borel Circle) ω := by rw [← hpi]; exact hω.1
          exact hω'.comp hconst_c.measurable
        have hfin : (Set.range χ).Finite :=
          finite_range_of_trivial_on_connectedComponent χ (continuous_of_borel_hom χ hχ_meas) htriv
        rw [pullbackSet_one_eq_range] at hrange_sub
        exact hrange_unc (hfin.countable.mono hrange_sub)
      · have hn2 : 2 ≤ n := by omega
        have hsub : pullbackSet G n ω ⊆ {u : Circle | ∃ k : ℕ, 0 < k ∧ u ^ k = 1} :=
          fun u hu => pullback_is_root_of_unity hn2 ω hω u hu
        exact False.elim (hrange_unc (rootsOfUnity_countable.mono (hrange_sub.trans hsub)))
    · intro hcond
      have huniv : pullbackSet G n ω = Set.univ := hiff_univ.mpr hcond
      refine ⟨Circle.exp, Circle.exp.continuous, fun t => by simp [huniv], ?_⟩
      intro hall
      have h0pi := hall 0 Real.pi
      have hre := congrArg (fun z : Circle => (z : ℂ).re) h0pi
      rw [circle_re_exp, circle_re_exp, Real.cos_zero, Real.cos_pi] at hre
      norm_num at hre
  · -- Part (3)
    intro n hn G _ _ _ _ _ _ ω hω
    have hroots : ∀ u ∈ pullbackSet G n ω, ∃ k : ℕ, 0 < k ∧ u ^ k = 1 :=
      fun u hu => pullback_is_root_of_unity hn ω hω u hu
    have hcnt : (pullbackSet G n ω).Countable := rootsOfUnity_countable.mono hroots
    have hex_u : ∃ u : Circle, u ∉ pullbackSet G n ω := by
      by_contra hall
      push Not at hall
      have huniv : pullbackSet G n ω = Set.univ := Set.eq_univ_iff_forall.mpr hall
      rw [huniv] at hcnt
      exact circle_univ_uncountable hcnt
    obtain ⟨u, hu⟩ := hex_u
    obtain ⟨τ, hτ_coc, hτ_eval⟩ := evalFundCycle_surjective (by omega : 1 ≤ n) u
    refine ⟨hroots, hcnt, τ, hτ_coc, fun φ hcoh => hu ?_⟩
    exact ⟨φ, (evalFundCycle_congr_discrete (by omega : 1 ≤ n) hcoh).trans hτ_eval⟩
  · -- Part (4): `G = Circle, n = 1, ω = fun x => x 0`
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · let _mC : MeasurableSpace Circle := borel Circle
      have _hBC : BorelSpace Circle := ⟨rfl⟩
      have hpi : borel (Fin 1 → Circle) = @MeasurableSpace.pi _ _ (fun _ => borel Circle) :=
        (BorelSpace.measurable_eq (α := Fin 1 → Circle)).symm
      change @Measurable (Fin 1 → Circle) Circle (borel (Fin 1 → Circle)) (borel Circle)
        (fun x => x 0)
      rw [hpi]
      exact (continuous_apply (0 : Fin 1)).measurable
    · intro x
      simp only [coboundary, Fin.prod_univ_one, Fin.val_zero, mergeAt, lt_irrefl, if_false,
        if_true, Fin.succ_zero_eq_one, Fin.castSucc_zero, zero_add, pow_one, zpow_neg_one,
        one_add_one_eq_two, neg_sq, one_pow, zpow_one]
      rw [mul_comm (x 1), mul_assoc, mul_comm (x 1), inv_mul_cancel]
    · rw [pullbackSet_one_eq_range]
      ext u
      simp

end OMA.P_mo_344992

theorem OMA.solution : type_of% @OMA.S_mo_344992.main :=
  OMA.P_mo_344992.main_proof
