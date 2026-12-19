import OMAStatements.S_mo_288037

/- Crux: For all measurable spaces Ω, X and Y with Y countably generated, all
probability measures P on Ω and ν on Y, all Markov kernels κ from Ω to X,
all measurable sets A in (Ω × X) × Y, and all c : ℝ≥0∞, write A(ω,x) for
{y | ((ω,x),y) ∈ A}. Suppose that for P-almost every ω and
((κ ω).prod (κ ω))-almost every (x,x'), ν (A(ω,x) ∆ A(ω,x')) = c.
Then there exists a measurable B in Ω × Y such that for
((P.compProd κ).prod ν)-almost every ((ω,x),y), membership of ((ω,x),y)
in A is equivalent to membership of (ω,y) in B. -/

open Set Filter Function MeasureTheory ProbabilityTheory
open OMA.S_mo_288037
open scoped ENNReal Topology symmDiff

private theorem section_distance_zero
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {s : X → Set Y} (hs : ∀ x, MeasurableSet (s x)) {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂ρ, ∀ᵐ x' ∂ρ, ν (s x ∆ s x') = c) : c = 0 := by
  classical
  by_contra h
  have hcfin : c ≠ ∞ := by
    obtain ⟨x, hx⟩ := hc.exists
    obtain ⟨x', hx'⟩ := hx.exists
    rw [← hx']
    exact measure_ne_top _ _
  let ε := c.toReal / 3
  have hε : 0 < ε := div_pos (ENNReal.toReal_pos h hcfin) (by norm_num)
  obtain ⟨C, hC, hd⟩ := exists_countable_measureDense ν
  letI := hC.to_subtype
  let q (t : C) (x : X) := ν (s x ∆ (t : Set Y)) < ENNReal.ofReal ε
  have hcover (x : X) : ∃ t : C, q t x := by
    obtain ⟨t, ht, ht'⟩ := hd.approx (s x) (hs x) (measure_ne_top _ _) ε hε
    exact ⟨⟨t, ht⟩, ht'⟩
  have hball : ∃ t : C, ∃ᵐ x ∂ρ, q t x := by
    by_contra! hn
    have hnone : ∀ᵐ x ∂ρ, ∀ t : C, ¬ q t x := ae_all_iff.mpr hn
    exact hnone.exists.elim fun x hx => (hcover x).elim fun t ht => hx t ht
  obtain ⟨t, ht⟩ := hball
  obtain ⟨x, hx, hxx⟩ := (ht.and_eventually hc).exists
  obtain ⟨x', hx', hpair⟩ := (ht.and_eventually hxx).exists
  have hsum : c < ENNReal.ofReal ε + ENNReal.ofReal ε := calc
    c = ν (s x ∆ s x') := hpair.symm
    _ ≤ ν (s x ∆ (t : Set Y)) + ν ((t : Set Y) ∆ s x') := measure_symmDiff_le _ _ _
    _ < _ := ENNReal.add_lt_add hx (by rw [symmDiff_comm]; exact hx')
  rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_toReal hcfin] at hsum
  have hineq := (ENNReal.ofReal_lt_ofReal_iff (add_pos hε hε)).mp hsum
  dsimp [ε] at hineq
  have := ENNReal.toReal_pos h hcfin
  linarith

private theorem invariant_set_factors
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : Kernel Ω X) [IsMarkovKernel κ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {θ : Ω → Ω} {φ : Ω × X → X} {R : Y → Y}
    (hR : MeasurePreserving R ν ν)
    (h₂ : Ergodic (twoPointMotion θ φ) (P.compProd (κ.prod κ)))
    {A : Set ((Ω × X) × Y)} (hA : MeasurableSet A)
    (hInv : Prod.map (skewProduct θ φ) R ⁻¹' A =ᵐ[(P.compProd κ).prod ν] A) :
    ∃ B : Set (Ω × Y), MeasurableSet B ∧
      A =ᵐ[(P.compProd κ).prod ν] (fun z : (Ω × X) × Y => (z.1.1, z.2)) ⁻¹' B := by
  classical
  let s (a : Ω × X) : Set Y := Prod.mk a ⁻¹' A
  have hs (a : Ω × X) : MeasurableSet (s a) := measurable_prodMk_left hA
  let D (z : Ω × (X × X)) := ν (s (z.1, z.2.1) ∆ s (z.1, z.2.2))
  have hD : Measurable D := by
    let f (z : (Ω × (X × X)) × Y) : (Ω × X) × Y := ((z.1.1, z.1.2.1), z.2)
    let g (z : (Ω × (X × X)) × Y) : (Ω × X) × Y := ((z.1.1, z.1.2.2), z.2)
    have hf : Measurable f := by dsimp [f]; fun_prop
    have hg : Measurable g := by dsimp [g]; fun_prop
    simpa only [D, s, f, g, preimage_symmDiff, preimage_preimage, Function.comp_def] using
      (measurable_measure_prodMk_left (ν := ν) ((hf hA).symmDiff (hg hA)))
  have hmarg : ∀ᵐ ω ∂P, ∀ᵐ x ∂κ ω, R ⁻¹' s (skewProduct θ φ (ω, x)) =ᵐ[ν] s (ω, x) :=
    Measure.ae_ae_of_ae_compProd (Measure.ae_ae_of_ae_prod hInv)
  have hDinv : D ∘ twoPointMotion θ φ =ᵐ[P.compProd (κ.prod κ)] D := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hD.comp h₂.measurable) hD)
    filter_upwards [hmarg] with ω hω
    rw [Kernel.prod_apply]
    apply (Measure.ae_prod_iff_ae_ae
      (measurable_prodMk_left (measurableSet_eq_fun (hD.comp h₂.measurable) hD))).mpr
    filter_upwards [hω] with x hx
    filter_upwards [hω] with x' hx'
    change ν (s (skewProduct θ φ (ω, x)) ∆ s (skewProduct θ φ (ω, x'))) =
      ν (s (ω, x) ∆ s (ω, x'))
    rw [← hR.measure_preimage ((hs _).symmDiff (hs _)).nullMeasurableSet, preimage_symmDiff]
    exact measure_congr (ae_eq_set_symmDiff hx hx')
  obtain ⟨c, hc⟩ := h₂.ae_eq_const_of_ae_eq_comp₀ hD.nullMeasurable hDinv
  have hc' : ∀ᵐ ω ∂P, ∀ᵐ x ∂κ ω, ∀ᵐ x' ∂κ ω,
      ν (s (ω, x) ∆ s (ω, x')) = c := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hc] with ω hω
    rw [Kernel.prod_apply] at hω
    exact Measure.ae_ae_of_ae_prod hω
  have hc0 : c = 0 := by
    obtain ⟨ω, hω⟩ := hc'.exists
    exact section_distance_zero (fun x => hs (ω, x)) hω
  let k : Kernel (Ω × Y) X := κ.comap Prod.fst measurable_fst
  let A' := (fun z : (Ω × Y) × X => ((z.1.1, z.2), z.1.2)) ⁻¹' A
  have hA' : MeasurableSet A' := by
    apply hA.preimage
    fun_prop
  let B : Set (Ω × Y) := {z | κ z.1 (Prod.mk z ⁻¹' A') = 1}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun (by
      simpa only [k, Kernel.comap_apply] using
        (Kernel.measurable_kernel_prodMk_left (κ := k) hA')) measurable_const
  refine ⟨B, hB, ?_⟩
  have hq : Measurable (fun z : (Ω × X) × Y => (z.1.1, z.2)) := by fun_prop
  refine (show ∀ᵐ z ∂(P.compProd κ).prod ν, z ∈ A ↔ (z.1.1, z.2) ∈ B from ?_).mono
    (fun _ h => propext h)
  apply (Measure.ae_prod_iff_ae_ae (hA.iff (hq hB))).mpr
  apply Measure.ae_compProd_of_ae_ae
  · have hm := measurable_measure_prodMk_left (ν := ν) (hA.iff (hq hB)).compl
    have hz : Measurable (fun _ : Ω × X => (0 : ℝ≥0∞)) := measurable_const
    convert measurableSet_eq_fun hm hz using 1
    ext a
    exact ae_iff
  filter_upwards [hc'] with ω hω
  filter_upwards [hω] with x hx
  have hpair : ∀ᵐ x' ∂κ ω, ∀ᵐ y ∂ν, (y ∈ s (ω, x') ↔ y ∈ s (ω, x)) := by
    filter_upwards [hx] with x' hx'
    rw [hc0] at hx'
    exact (measure_symmDiff_eq_zero_iff.mp hx').symm.mono fun y hy => Iff.of_eq hy
  have hpair' := (Measure.ae_ae_comm (μ := κ ω) (ν := ν)
    (p := fun x' y => y ∈ s (ω, x') ↔ y ∈ s (ω, x))
    (by
      apply MeasurableSet.iff
      · exact hA.preimage (by fun_prop)
      · exact (hs (ω, x)).preimage measurable_snd)).mp hpair
  filter_upwards [hpair'] with y hy
  change y ∈ s (ω, x) ↔ κ ω (Prod.mk (ω, y) ⁻¹' A') = 1
  by_cases hxy : y ∈ s (ω, x)
  · have heq : (Prod.mk (ω, y) ⁻¹' A') =ᵐ[κ ω] (univ : Set X) := by
      filter_upwards [hy] with x' hx'
      exact propext (iff_true_intro (hx'.mpr hxy))
    simp [hxy, measure_congr heq]
  · have heq : (Prod.mk (ω, y) ⁻¹' A') =ᵐ[κ ω] (∅ : Set X) := by
      filter_upwards [hy] with x' hx'
      exact propext (iff_false_intro (fun h => hxy (hx'.mp h)))
    simp [hxy, measure_congr heq]

private theorem mixing_base_square {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : Ω → Ω}
    (h : StronglyMixing θ P) : Ergodic (Prod.map θ θ) (P.prod P) := by
  classical
  let M := P.prod P
  let T := Prod.map θ θ
  have hT : MeasurePreserving T M M := h.1.prod h.1
  refine ⟨hT, ⟨?_⟩⟩
  intro A hA hInv
  have hrect (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∀ C : Set (Ω × Ω), MeasurableSet C →
        Tendsto (fun n : ℕ => M ((T^[n]) ⁻¹' (s ×ˢ t) ∩ C)) atTop
          (𝓝 (M (s ×ˢ t) * M C)) := by
    let B := s ×ˢ t
    let E := fun n : ℕ => (T^[n]) ⁻¹' B
    have hE (n : ℕ) : MeasurableSet (E n) := (hT.iterate n).measurable (hs.prod ht)
    have hmass (n : ℕ) : M (E n) = M B :=
      (hT.iterate n).measure_preimage (hs.prod ht).nullMeasurableSet
    change ∀ C, MeasurableSet C →
      Tendsto (fun n : ℕ => M (E n ∩ C)) atTop (𝓝 (M B * M C))
    refine MeasurableSpace.induction_on_inter
      (C := fun C _ => Tendsto (fun n : ℕ => M (E n ∩ C)) atTop (𝓝 (M B * M C)))
      generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
    · simp
    · rintro - ⟨u, hu, v, hv, rfl⟩
      change Tendsto (fun n : ℕ => M ((T^[n]) ⁻¹' (s ×ˢ t) ∩ (u ×ˢ v))) atTop
        (𝓝 (M (s ×ˢ t) * M (u ×ˢ v)))
      simp only [T, M, Prod.map_iterate, preimage_prod_map_prod, prod_inter_prod,
        Measure.prod_prod]
      have hl (a b : Set Ω) : P a * P b ≠ ∞ :=
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
      have hp := ENNReal.Tendsto.mul (h.2 s u hs hu) (Or.inr (hl t v))
        (h.2 t v ht hv) (Or.inr (hl s u))
      convert hp using 2 <;> ac_rfl
    · intro C hC hlim
      have hsub (n : ℕ) : M (E n ∩ Cᶜ) = M B - M (E n ∩ C) := by
        change M (E n \ C) = M B - M (E n ∩ C)
        rw [← hmass n]
        exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) (measure_sdiff_add_inter _ hC)
      rw [measure_compl hC (measure_ne_top _ _), measure_univ,
        ENNReal.mul_sub (fun _ _ => measure_ne_top _ _), mul_one]
      have hconst : Tendsto (fun _ : ℕ => M B) atTop (𝓝 (M B)) := tendsto_const_nhds
      simpa only [hsub] using ENNReal.Tendsto.sub hconst hlim (Or.inl (measure_ne_top _ _))
    · intro C hd hC hlim
      have hdisj (n : ℕ) : Pairwise (fun i j => Disjoint (E n ∩ C i) (E n ∩ C j)) :=
        fun i j hij => (hd hij).mono inter_subset_right inter_subset_right
      simp_rw [inter_iUnion, measure_iUnion (hdisj _) (fun i => (hE _).inter (hC i)),
        measure_iUnion hd hC, ← ENNReal.tsum_mul_left]
      have hdom : ∫⁻ i, M (C i) ∂(Measure.count : Measure ℕ) ≠ ∞ := by
        rw [lintegral_count, ← measure_iUnion hd hC]
        exact measure_ne_top _ _
      simpa only [lintegral_count] using
        (tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure ℕ))
          (F := fun n i => M (E n ∩ C i)) (f := fun i => M B * M (C i))
          (fun i => M (C i)) (fun _ => measurable_of_countable _)
          (fun _ => Eventually.of_forall fun _ => measure_mono inter_subset_right)
          hdom (Eventually.of_forall hlim))
  have hscale : M.restrict A = M A • M := by
    apply Measure.ext_prod
    intro s t hs ht
    have he (n : ℕ) : M ((T^[n]) ⁻¹' (s ×ˢ t) ∩ A) = M ((s ×ˢ t) ∩ A) := by
      have hn : (T^[n]) ⁻¹' A = A := IsFixedPt.preimage_iterate hInv n
      conv_lhs => rw [← hn, ← preimage_inter]
      exact (hT.iterate n).measure_preimage ((hs.prod ht).inter hA).nullMeasurableSet
    have hh := hrect s t hs ht A hA
    simp_rw [he] at hh
    have heq := tendsto_nhds_unique tendsto_const_nhds hh
    rw [Measure.restrict_apply (hs.prod ht), Measure.smul_apply, smul_eq_mul, mul_comm]
    exact heq
  have hsq : M A = M A * M A := by
    have heq := congrArg (fun Q : Measure (Ω × Ω) => Q A) hscale
    simpa only [Measure.restrict_apply hA, inter_self, Measure.smul_apply, smul_eq_mul] using heq
  rw [eventuallyConst_set']
  by_cases h0 : M A = 0
  · exact Or.inl (ae_eq_empty.mpr h0)
  · have h1 : M A = 1 := by
      exact (ENNReal.mul_eq_left h0 (measure_ne_top _ _)).mp hsq.symm
    exact Or.inr (ae_eq_univ.mpr (by rw [measure_compl hA (measure_ne_top _ _), measure_univ, h1,
      tsub_self]))

private theorem invariant_factor {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {M : Measure U} {N : Measure V} {T : U → U} {S : V → V} {q : U → V}
    (hT : MeasurePreserving T M M) (hq : MeasurePreserving q M N) (hS : Measurable S)
    (hsem : Semiconj q T S) {A : Set U} {B : Set V} (hB : MeasurableSet B)
    (hAB : A =ᵐ[M] q ⁻¹' B) (hInv : T ⁻¹' A =ᵐ[M] A) :
    S ⁻¹' B =ᵐ[N] B := by
  have he : q ⁻¹' (S ⁻¹' B) = T ⁻¹' (q ⁻¹' B) := by
    rw [← preimage_comp, ← preimage_comp, hsem.comp_eq]
  have hinv := (hT.quasiMeasurePreserving.preimage_ae_eq hAB).symm.trans (hInv.trans hAB)
  rw [← he] at hinv
  rw [← hq.map_eq]
  exact (ae_map_iff hq.aemeasurable ((hS hB).iff hB)).mpr
    (hinv.mono fun x hx => Iff.of_eq hx) |>.mono fun x hx => propext hx

theorem OMA.solution : type_of% @OMA.S_mo_288037.main := by
  intro Ω X _ _ _ _ _ _ _ _ P _ θ φ μ _ κ _ hθ _ hT hμ h₂
  subst μ
  let μ := P.compProd κ
  let T := skewProduct θ φ
  have hTT : MeasurePreserving (Prod.map T T) (μ.prod μ) (μ.prod μ) := hT.prod hT
  refine ⟨hTT, ⟨?_⟩⟩
  intro A hA hAInv
  have hAInv' : Prod.map T T ⁻¹' A =ᵐ[μ.prod μ] A := Filter.EventuallyEq.of_eq hAInv
  have hproj : MeasurePreserving (Prod.fst : Ω × X → Ω) μ P :=
    ⟨measurable_fst, Measure.fst_compProd P κ⟩
  let q₁ := Prod.map (Prod.fst : Ω × X → Ω) (id : Ω × X → Ω × X)
  have hq₁ : MeasurePreserving q₁ (μ.prod μ) (P.prod μ) :=
    hproj.prod (MeasurePreserving.id μ)
  obtain ⟨B, hB, hAB⟩ := invariant_set_factors P κ μ hT h₂ hA hAInv'
  have hAB' : A =ᵐ[μ.prod μ] q₁ ⁻¹' B := hAB
  have hBInv := invariant_factor hTT hq₁ (hθ.1.measurable.prodMap hT.measurable)
    (by intro z; rfl) hB hAB' hAInv'
  let B' := Prod.swap ⁻¹' B
  have hB' : MeasurableSet B' := measurable_swap hB
  have hswap : MeasurePreserving (Prod.swap : (Ω × X) × Ω → Ω × (Ω × X))
      (μ.prod P) (P.prod μ) := Measure.measurePreserving_swap
  have hB'Inv : Prod.map T θ ⁻¹' B' =ᵐ[μ.prod P] B' :=
    hswap.quasiMeasurePreserving.preimage_ae_eq hBInv
  let q₂ := Prod.map (Prod.fst : Ω × X → Ω) (id : Ω → Ω)
  have hq₂ : MeasurePreserving q₂ (μ.prod P) (P.prod P) :=
    hproj.prod (MeasurePreserving.id P)
  obtain ⟨C, hC, hBC⟩ := invariant_set_factors P κ P hθ.1 h₂ hB' hB'Inv
  have hBC' : B' =ᵐ[μ.prod P] q₂ ⁻¹' C := hBC
  have hCInv := invariant_factor (hT.prod hθ.1) hq₂
    (hθ.1.measurable.prodMap hθ.1.measurable) (by intro z; rfl) hC hBC' hB'Inv
  have hCC := (mixing_base_square hθ).quasiErgodic.aeconst_set₀ hC.nullMeasurableSet hCInv
  have hBB' := ((hq₂.aeconst_preimage hC.nullMeasurableSet).mpr hCC).congr hBC'.symm
  have hBB := (hswap.aeconst_preimage hB.nullMeasurableSet).mp hBB'
  exact ((hq₁.aeconst_preimage hB.nullMeasurableSet).mpr hBB).congr hAB'.symm
