import OMAStatements.S_mo_511530

open MeasureTheory Set

namespace OMAX

def D : Type := Multiplicative ℝ
instance : CommGroup D := inferInstanceAs (CommGroup (Multiplicative ℝ))
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩
instance : Uncountable D := inferInstanceAs (Uncountable ℝ)

instance : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, fun h => by
  have := congrArg (fun z : Circle => (z : ℂ)) h
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
  norm_num at this⟩⟩

instance : Infinite Circle := PreconnectedSpace.infinite

abbrev G := D × Circle

section
variable [MeasurableSpace G] [BorelSpace G]

omit [BorelSpace G] in
lemma inf_sum (μ : Measure G) (f : ℕ → Set G) (hd : Pairwise (Function.onFun Disjoint f))
    (hm : ∀ n, MeasurableSet (f n)) (m : ENNReal) (hm0 : m ≠ 0) (hf : ∀ n, μ (f n) = m)
    (S : Set G) (hS : ∀ n, f n ⊆ S) : μ S = ⊤ := by
  have h1 : μ (⋃ n, f n) = ⊤ := by
    rw [measure_iUnion hd hm]; simp only [hf]; exact ENNReal.tsum_const_eq_top_of_ne_zero hm0
  exact top_le_iff.1 (h1 ▸ measure_mono (iUnion_subset hS))

lemma pt_null (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (hinv : ∀ g : G, ∀ s, MeasurableSet s → μ ((fun x => g * x) ⁻¹' s) = μ s) (p : G) :
    μ {p} = 0 := by
  by_contra h
  let f : ℕ ↪ Circle := Infinite.natEmbedding Circle
  have hK : IsCompact ({p.1} ×ˢ (univ : Set Circle)) := isCompact_singleton.prod isCompact_univ
  refine hK.measure_lt_top.ne (inf_sum μ (fun n => {p * (1, f n)}) ?_ ?_ (μ {p}) h ?_ _ ?_)
  · intro i j hij
    simp only [Function.onFun, disjoint_singleton]
    intro heq
    apply hij
    have := congrArg Prod.snd (mul_left_cancel heq)
    exact f.injective this
  · intro n; exact measurableSet_singleton _
  · intro n
    have := hinv ((1, f n)) {p * (1, f n)} (measurableSet_singleton _)
    rw [Set.preimage_mul_left_singleton] at this
    rw [← this]; congr 1; rw [mul_comm p, ← mul_assoc, inv_mul_cancel, one_mul]
  · intro n x hx
    rw [mem_singleton_iff] at hx
    subst hx
    simp

theorem key (μ : Measure G) [μ.Regular] [μ.InnerRegular]
    (hinv : ∀ g : G, ∀ s, MeasurableSet s → μ ((fun x => g * x) ⁻¹' s) = μ s) : μ = 0 := by
  by_contra hμ
  have hpt : ∀ p, μ {p} = 0 := pt_null μ hinv
  have : NullSingletonClass μ := ⟨hpt⟩
  set T : Set G := univ ×ˢ {1} with hTdef
  have hTc : IsClosed T := isClosed_univ.prod isClosed_singleton
  have hT0 : μ T = 0 := by
    by_contra h
    obtain ⟨K, hKT, hK, hlt⟩ :=
      Measure.InnerRegular.innerRegular hTc.measurableSet 0 (pos_iff_ne_zero.2 h)
    have hfin : K.Finite := by
      have h1 : (Prod.fst '' K).Finite := (hK.image continuous_fst).finite_of_discrete
      refine (h1.prod (finite_singleton (1 : Circle))).subset ?_
      intro x hx; exact ⟨mem_image_of_mem _ hx, (hKT hx).2⟩
    rw [hfin.measure_zero] at hlt; exact lt_irrefl _ hlt
  obtain ⟨U, hTU, hU, hUlt⟩ := Set.exists_isOpen_lt_of_lt T 1 (by rw [hT0]; norm_num)
  obtain ⟨V, hV⟩ := (nhds (1 : Circle)).exists_antitone_basis
  have hk : ∀ d : D, ∃ k, ({d} : Set D) ×ˢ interior (V k) ⊆ U := by
    intro d
    have hO : IsOpen ((fun c : Circle => ((d, c) : G)) ⁻¹' U) :=
      hU.preimage (Continuous.prodMk continuous_const continuous_id)
    have h1 : (1 : Circle) ∈ (fun c : Circle => ((d, c) : G)) ⁻¹' U := hTU (by simp [hTdef])
    obtain ⟨k, -, hk⟩ := hV.1.mem_iff.1 (hO.mem_nhds h1)
    refine ⟨k, ?_⟩
    rintro ⟨x1, x2⟩ ⟨hx1, hx2⟩
    rw [mem_singleton_iff] at hx1
    subst hx1
    exact hk (interior_subset hx2)
  choose kf hkf using hk
  obtain ⟨k, hkinf⟩ : ∃ k, (kf ⁻¹' {k}).Infinite := by
    by_contra hc
    push Not at hc
    have : (univ : Set D).Countable := by
      have : (univ : Set D) = ⋃ k, kf ⁻¹' {k} := by ext d; simp
      rw [this]; exact countable_iUnion fun k => (hc k).countable
    exact not_countable_univ this
  set W := interior (V k) with hW
  have hWo : IsOpen W := isOpen_interior
  have hW1 : (1 : Circle) ∈ W := mem_interior_iff_mem_nhds.2 (hV.1.mem_of_mem trivial)
  -- translation invariance of slices
  have hslice : ∀ d : D, ∀ Y : Set Circle, IsOpen Y →
      μ (({d} : Set D) ×ˢ Y) = μ (({1} : Set D) ×ˢ Y) := by
    intro d Y hY
    have := hinv ((d, 1) : G) (({d} : Set D) ×ˢ Y) ((isOpen_discrete _).prod hY).measurableSet
    rw [← this]; congr 1
    ext ⟨x1, x2⟩; simp
  have hm0 : μ (({1} : Set D) ×ˢ W) ≠ 0 := by
    intro hm
    apply hμ
    obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates (isCompact_univ : IsCompact (univ : Set Circle))
      (show (interior W).Nonempty from ⟨1, by rw [interior_interior]; exact hW1⟩)
    have hcol : ∀ d : D, μ (({d} : Set D) ×ˢ (univ : Set Circle)) = 0 := by
      intro d
      apply measure_mono_null (t := ⋃ g ∈ t, ({d} : Set D) ×ˢ ((g * ·) ⁻¹' W))
      · rintro ⟨x1, x2⟩ ⟨hx1, -⟩
        have := ht (mem_univ x2)
        simp only [mem_iUnion] at this ⊢
        obtain ⟨g, hg, hx⟩ := this
        exact ⟨g, hg, hx1, hx⟩
      · apply (measure_biUnion_null_iff t.countable_toSet).2
        intro g _
        rw [hslice d _ ((hWo.preimage (continuous_const_mul g)))]
        have := hinv ((1, g) : G) (({1} : Set D) ×ˢ W) ((isOpen_discrete _).prod hWo).measurableSet
        rw [hm] at this
        rw [← this]; congr 1
        ext ⟨x1, x2⟩; simp
    rw [← Measure.measure_univ_eq_zero]
    by_contra h
    obtain ⟨K, -, hK, hlt⟩ :=
      Measure.InnerRegular.innerRegular MeasurableSet.univ 0 (pos_iff_ne_zero.2 h)
    have h1 : (Prod.fst '' K).Finite := (hK.image continuous_fst).finite_of_discrete
    have : μ K = 0 := by
      apply measure_mono_null (t := ⋃ d ∈ Prod.fst '' K, ({d} : Set D) ×ˢ (univ : Set Circle))
      · intro x hx
        simp only [mem_iUnion]
        exact ⟨x.1, mem_image_of_mem _ hx, rfl, mem_univ _⟩
      · exact (measure_biUnion_null_iff h1.countable).2 fun d _ => hcol d
    rw [this] at hlt; exact lt_irrefl _ hlt
  let e : ℕ ↪ (kf ⁻¹' {k}) := hkinf.natEmbedding
  have htop := inf_sum μ (fun n => ({(e n : D)} : Set D) ×ˢ W) ?_ ?_ _ hm0 ?_ U ?_
  · rw [htop] at hUlt; exact absurd hUlt (by simp)
  · intro i j hij
    simp only [Function.onFun]
    rw [Set.disjoint_prod]; left
    rw [disjoint_singleton]
    intro h; exact hij (e.injective (Subtype.ext h))
  · intro n; exact ((isOpen_discrete _).prod hWo).measurableSet
  · intro n; exact hslice _ _ hWo
  · intro n
    have := hkf (e n)
    have h2 : kf (e n) = k := (e n).2
    rw [h2] at this; exact this

end


noncomputable def fq : G ≃ₜ (G ⧸ (⊥ : Subgroup G)) :=
  (Equiv.ofBijective (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G))
    ⟨fun a b h => by
      rw [QuotientGroup.eq, Subgroup.mem_bot] at h
      exact (inv_mul_eq_one.1 h),
     QuotientGroup.mk_surjective⟩).toHomeomorphOfContinuousOpen
    continuous_quotient_mk' QuotientGroup.isOpenMap_coe

lemma fq_apply (x : G) : fq x = (x : G ⧸ (⊥ : Subgroup G)) := rfl

lemma left_zero (x : OMA.S_mo_511530.InvariantRadon G ⊤ ⊥) : x.1 = 0 := by
  let _ : MeasurableSpace (G ⧸ (⊥ : Subgroup G)) := borel _
  have : BorelSpace (G ⧸ (⊥ : Subgroup G)) := ⟨rfl⟩
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨μ, hreg, hin, hinv⟩ := x
  show μ = 0
  let e : (G ⧸ (⊥ : Subgroup G)) ≃ₜ G := fq.symm
  have he : ∀ (g : G) (x : G ⧸ (⊥ : Subgroup G)), e (g • x) = g * e x := by
    intro g x
    obtain ⟨y, rfl⟩ := fq.surjective x
    show fq.symm (g • fq y) = g * fq.symm (fq y)
    rw [Homeomorph.symm_apply_apply, fq.symm_apply_eq]
    rfl
  have : (μ.map e).Regular := Measure.Regular.map e
  have : (μ.map e).InnerRegular := Measure.InnerRegular.map e
  have h0 := key (μ.map e) (hinv := ?_)
  · rw [← Measure.measure_univ_eq_zero]
    have := congrArg (fun ν : Measure G => ν univ) h0
    simpa [Measure.map_apply e.measurable MeasurableSet.univ] using this
  · intro g s hs
    rw [Measure.map_apply e.measurable (measurable_const_mul g hs),
      Measure.map_apply e.measurable hs]
    have : e ⁻¹' ((g * ·) ⁻¹' s) = (fun x => g • x) ⁻¹' (e ⁻¹' s) := by
      ext x; simp [he]
    rw [this]; exact hinv g trivial _ (e.measurable hs)


lemma right_two : ∃ a b : OMA.S_mo_511530.InvariantRadon G ⊥ ⊤, a ≠ b := by
  let _ : MeasurableSpace (G ⧸ (⊤ : Subgroup G)) := borel _
  have : BorelSpace (G ⧸ (⊤ : Subgroup G)) := ⟨rfl⟩
  have hinv : ∀ (ν : Measure (G ⧸ (⊤ : Subgroup G))), ∀ a ∈ (⊥ : Subgroup G),
      ∀ s : Set (G ⧸ (⊤ : Subgroup G)), MeasurableSet s →
      ν ((fun x : G ⧸ (⊤ : Subgroup G) => a • x) ⁻¹' s) = ν s := by
    intro ν a ha s _
    rw [Subgroup.mem_bot] at ha
    subst ha
    simp
  refine ⟨⟨0, inferInstance, inferInstance, hinv 0⟩,
    ⟨Measure.dirac ((1 : G) : G ⧸ (⊤ : Subgroup G)), inferInstance, inferInstance, hinv _⟩, ?_⟩
  intro h
  have := congrArg (fun x : OMA.S_mo_511530.InvariantRadon G ⊥ ⊤ => x.1 univ) h
  simp at this

end OMAX

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511530.main) := by
  intro h
  obtain ⟨e⟩ := h OMAX.G ⊤ ⊥ isClosed_univ (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
  obtain ⟨a, b, hab⟩ := OMAX.right_two
  apply hab
  apply e.symm.injective
  exact Subtype.ext ((OMAX.left_zero _).trans (OMAX.left_zero _).symm)
