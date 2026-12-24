import OMAReductions.R_mo_238034_R1

-- Problem: mo-238034.R1.H2
-- Credit: @qadmium

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59e7b76cdc7c911437eb29a9ac23798f416351a1/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R2.lean#L1660-L1698 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59e7b76cdc7c911437eb29a9ac23798f416351a1/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.lean#L143-L243 (via LTS Wiki)
-- Credit: Abdul Jaleel Kavungal, PR 6293.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.lean#L267-L352 (via LTS Wiki)

section

open Metric Set Function Topology

open scoped ContinuousMap

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3

open Metric

theorem exists_centered_chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (p : M) :
    ∃ χ : E → M, Topology.IsOpenEmbedding χ ∧ χ 0 = p := by
  let c := chartAt E p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (chart_target_mem_nhds E p)
  let u : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall (c p) r
  have hs : u.source = Set.univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : u.target = Metric.ball (c p) r := OpenPartialHomeomorph.univBall_target _ hr
  refine ⟨u.trans c.symm, (u.trans c.symm).isOpenEmbedding ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ u.source := hs.symm ▸ Set.mem_univ x
    exact ⟨hx, hball (ht ▸ u.map_source hx)⟩
  · change c.symm (u 0) = p
    rw [show u 0 = c p from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact c.left_inv (mem_chart_source E p)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3

end

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2

open Set Metric Topology MeasureTheory

open scoped ContinuousMap

lemma small_regular_value {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (hf : ContDiff ℝ 1 f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z : E, ‖z‖ < ε ∧ ∀ x, f x = z → (fderiv ℝ f x).det ≠ 0 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let S := {x | (fderiv ℝ f x).det = 0}
  have hμ : (Measure.addHaar : Measure E) (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
      (f' := fderiv ℝ f)
      (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (fun _ h => h)
  have hball : ¬ball (0 : E) ε ⊆ f '' S := by
    intro h
    exact (IsOpen.measure_pos Measure.addHaar isOpen_ball
      (nonempty_ball.mpr hε)).ne' (measure_mono_null h hμ)
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hball
  rw [mem_ball, dist_zero_right] at hz
  exact ⟨z, hz, fun x he hn => hz' ⟨x, hn, he⟩⟩

lemma finite_regular_fiber {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (hf : ContDiff ℝ 1 f)
    (z : E) (hz : ∀ x, f x = z → (fderiv ℝ f x).det ≠ 0)
    (K : Set E) (hk : IsCompact K) :
    (K ∩ f ⁻¹' {z}).Finite := by
  have hc := hk.inter_right ((isClosed_singleton (x := z)).preimage hf.continuous)
  refine hc.induction_on (p := fun s => s.Finite) finite_empty
    (fun _ _ h hfin => hfin.subset h) (fun _ _ => Set.Finite.union) ?_
  intro x hx
  let L := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero (hz x hx.2)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (L : E →L[ℝ] E) x := hf.hasStrictFDerivAt one_ne_zero
  let e := hs.toOpenPartialHomeomorph f
  refine ⟨_, inter_mem_nhdsWithin _ (e.open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source), Set.Subsingleton.finite ?_⟩
  intro a ha b hb
  exact e.injOn ha.2 hb.2 ((show f a = z from ha.1.2).trans (show f b = z from hb.1.2).symm)

lemma approximate_finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → E, Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      ∀ K : Set E, IsCompact K → (K ∩ g ⁻¹' {0}).Finite := by
  obtain ⟨v, hv, hv', _⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => ε/2)
    continuous_const (fun _ => half_pos hε)
  obtain ⟨z, hz, hr⟩ := small_regular_value v hv _ (half_pos hε)
  refine ⟨fun x => v x - z, hv.continuous.sub continuous_const, ?_, ?_⟩
  · intro x
    have hh := hv' x
    rw [dist_eq_norm] at hh
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · intro K hk
    apply (finite_regular_fiber v hv z hr K hk).subset
    exact fun _ h => ⟨h.1, sub_eq_zero.mp h.2⟩

lemma shrink_set {M : Type} [TopologicalSpace M] [NormalSpace M]
    {A B : Set M} (ha : IsClosed A) (hb : IsOpen B) (hab : A ⊆ B) :
    ∃ C, IsClosed C ∧ A ⊆ interior C ∧ C ⊆ B := by
  obtain ⟨u, hu, h₁, h₂⟩ := normal_exists_closure_subset ha hb hab
  exact ⟨closure u, isClosed_closure, h₁.trans (interior_maximal subset_closure hu), h₂⟩

lemma modify_chart {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (χ : E → M) (hχ : IsOpenEmbedding χ)
    (D : Set M) (hd : IsClosed D) (hdχ : D ⊆ range χ)
    (f : M → E) (cf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : M → E, Continuous g ∧ (∀ x ∈ D, ‖g x - f x‖ < ε) ∧
      (D ∩ g ⁻¹' {0}).Finite := by
  let e := hχ.toOpenPartialHomeomorph χ
  have ce : ContinuousOn e.symm D :=
    e.continuousOn_symm.mono (by rw [show e.target = range χ from
      hχ.toOpenPartialHomeomorph_target χ]; exact hdχ)
  let u : C(D,E) := ⟨_, continuousOn_iff_continuous_domRestrict.mp ce⟩
  obtain ⟨v, hv⟩ := u.exists_restrict_eq hd
  have ev (x : M) (hx : x ∈ D) : χ (v x) = x := by
    have ht : v x = e.symm x := DFunLike.congr_fun hv ⟨x,hx⟩
    rw [ht]
    exact hχ.toOpenPartialHomeomorph_right_inv χ (hdχ hx)
  obtain ⟨w, cw, hw, fw⟩ := approximate_finite (f ∘ χ) (cf.comp hχ.continuous) ε hε
  refine ⟨w ∘ v, cw.comp v.continuous, ?_, ?_⟩
  · intro x hx
    have h := hw (v x)
    simpa only [Function.comp_apply, ev x hx] using h
  · have fin := fw _ (hd.isCompact.image v.continuous)
    apply Set.Finite.of_finite_image (f := v)
    · exact fin.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨mem_image_of_mem _ hx.1, hx.2⟩)
    · intro x hx y hy h
      exact (ev x hx.1).symm.trans ((congrArg χ h).trans (ev y hy.1))

lemma chart_blend {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (χ : E → M) (hχ : IsOpenEmbedding χ) (D : Set M) (hd : IsClosed D) (hdχ : D ⊆ range χ)
    (P N : Set M) (hp : IsClosed P) (hn : IsClosed N) (hnD : N ⊆ interior D)
    (hpn : Disjoint P N) (f : M → E) (cf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : M → E, Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧ EqOn g f P ∧
      (N ∩ g ⁻¹' {0}).Finite := by
  have he : Disjoint (P ∪ (interior D)ᶜ) N := by
    refine Set.disjoint_left.mpr ?_
    rintro x (h | h) hx
    · exact Set.disjoint_left.mp hpn h hx
    · exact h (hnD hx)
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_continuous_zero_one_of_isClosed
    (hp.union isOpen_interior.isClosed_compl) hn he
  obtain ⟨v, cv, hv, fv⟩ := modify_chart χ hχ D hd hdχ f cf ε hε
  let g := fun x => f x + u x • (v x - f x)
  have eg (x : M) (hx : x ∈ P ∪ (interior D)ᶜ) : g x = f x := by
    have hz : u x = 0 := hu₀ hx
    simp only [g, hz, zero_smul, add_zero]
  refine ⟨g, cf.add (u.continuous.smul (cv.sub cf)), ?_, fun _ h => eg _ (.inl h), ?_⟩
  · intro x
    by_cases hx : x ∈ interior D
    · rw [show g x - f x = u x • (v x - f x) by unfold g; abel, norm_smul,
        Real.norm_of_nonneg (hu x).1]
      exact ((mul_le_mul_of_nonneg_right (hu x).2 (norm_nonneg _)).trans_eq
        (one_mul _)).trans_lt (hv x (interior_subset hx))
    · rw [eg x (.inr hx), sub_self, norm_zero]
      exact hε
  · apply fv.subset
    intro x hx
    have hu' : u x = 1 := hu₁ hx.1
    have h : g x = 0 := hx.2
    have he' : g x = v x := by unfold g; rw [hu', one_smul]; abel
    exact ⟨interior_subset (hnD hx.1), he'.symm.trans h⟩

lemma extend_good_region {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (χ : E → M) (hχ : IsOpenEmbedding χ)
    (C D : Set M) (hc : IsClosed C) (hd : IsClosed D) (hcd : C ⊆ interior D) (hdχ : D ⊆ range χ)
    (B U : Set M) (hb : IsClosed B) (hu : IsOpen U) (hbu : B ⊆ U)
    (f : M → E) (cf : Continuous f) (fin : (U ∩ f ⁻¹' {0}).Finite)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : M → E) (V : Set M), Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      IsOpen V ∧ B ∪ C ⊆ V ∧ (V ∩ g ⁻¹' {0}).Finite := by
  let Z := (U ∩ f ⁻¹' {0}) \ B
  have hZ : IsClosed Z := (fin.subset (show Z ⊆ U ∩ f ⁻¹' {0} from sdiff_subset)).isClosed
  obtain ⟨L, hl, hbl, hlu⟩ := shrink_set hb (hu.inter hZ.isOpen_compl)
    (show B ⊆ U ∩ Zᶜ from fun _ h => ⟨hbu h, fun hz => hz.2 h⟩)
  obtain ⟨P, hp, hbp, hpl⟩ := shrink_set hb isOpen_interior hbl
  obtain ⟨N, hn, hcn, hnd⟩ := shrink_set (hc.inter isOpen_interior.isClosed_compl)
    (isOpen_interior.inter hp.isOpen_compl)
    (show C ∩ (interior L)ᶜ ⊆ interior D ∩ Pᶜ from
      fun _ h => ⟨hcd h.1, fun hx => h.2 (hpl hx)⟩)
  have hpn : Disjoint P N := Set.disjoint_left.mpr fun _ hx hy => (hnd hy).2 hx
  let T := L ∩ (interior P)ᶜ
  have h0 : (0 : E) ∉ f '' T := by
    rintro ⟨x, hx, hz⟩
    have hv := hlu hx.1
    exact hv.2 ⟨⟨hv.1, hz⟩, fun h => hx.2 (hbp h)⟩
  have ht : IsCompact T := (hl.inter isOpen_interior.isClosed_compl).isCompact
  obtain ⟨δ, hδ, hsep⟩ := Metric.mem_nhds_iff.mp
    ((ht.image cf).isClosed.isOpen_compl.mem_nhds h0)
  obtain ⟨g, cg, hg, eg, fg⟩ := chart_blend χ hχ D hd hdχ P N hp hn
    (hnd.trans inter_subset_left) hpn f cf (min ε δ) (lt_min hε hδ)
  let V := interior P ∪ interior N ∪ (g ⁻¹' {0})ᶜ
  refine ⟨g, V, cg, fun x => (hg x).trans_le (min_le_left _ _),
    (isOpen_interior.union isOpen_interior).union (isClosed_singleton.preimage cg).isOpen_compl,
    ?_, ?_⟩
  · rintro x (h | h)
    · exact Or.inl (Or.inl (hbp h))
    by_cases hx : x ∈ interior P
    · exact Or.inl (Or.inl hx)
    by_cases hx' : x ∈ interior L
    · right
      intro hz
      change g x = 0 at hz
      have hd' := (hg x).trans_le (min_le_right _ _)
      rw [hz, zero_sub, norm_neg] at hd'
      exact hsep (show f x ∈ ball 0 δ by rw [mem_ball, dist_zero_right]; exact hd')
        ⟨x, ⟨interior_subset hx', hx⟩, rfl⟩
    · exact Or.inl (Or.inr (hcn ⟨h, hx'⟩))
  · apply (fin.union fg).subset
    rintro x ⟨((hx | hx) | hx), hz⟩
    · have hxp := interior_subset hx
      exact Or.inl ⟨(hlu (interior_subset (hpl hxp))).1, (eg hxp).symm.trans hz⟩
    · exact Or.inr ⟨interior_subset hx, hz⟩
    · exact (hx hz).elim

lemma finite_approximation {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    [ChartedSpace E M] (f₀ : M → E) (cf₀ : Continuous f₀) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ g : M → E, Continuous g ∧ (∀ x, ‖g x - f₀ x‖ < ε₀) ∧ (g ⁻¹' {0}).Finite := by
  let P := fun s : Set M => ∀ B U : Set M, IsClosed B → IsOpen U → B ⊆ U →
    ∀ f : M → E, Continuous f → (U ∩ f ⁻¹' {0}).Finite → ∀ ε : ℝ, 0 < ε →
    ∃ (g : M → E) (V : Set M), Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      IsOpen V ∧ B ∪ closure s ⊆ V ∧ (V ∩ g ⁻¹' {0}).Finite
  have all : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · intro B U _ hu hB f cf fin ε hε
      exact ⟨f, U, cf, by intro x; simpa using hε, hu, by simpa using hB, fin⟩
    · intro s t h ht B U hb hu hbu f cf fin ε hε
      obtain ⟨g, V, cg, hg, hv, hV, fg⟩ := ht B U hb hu hbu f cf fin ε hε
      exact ⟨g, V, cg, hg, hv, (union_subset_union_right _ (closure_mono h)).trans hV, fg⟩
    · intro s t hs ht B U hb hu hbu f cf fin ε hε
      obtain ⟨g, V, cg, hg, hv, hV, fg⟩ := hs B U hb hu hbu f cf fin _ (half_pos hε)
      obtain ⟨w, W, cw, hw, ho, hW, fw⟩ := ht _ V (hb.union isClosed_closure) hv hV
        g cg fg _ (half_pos hε)
      refine ⟨w, W, cw, ?_, ho, ?_, fw⟩
      · intro x
        exact (norm_sub_le_norm_sub_add_norm_sub (w x) (g x) (f x)).trans_lt
          (by linarith [hg x, hw x])
      · rw [closure_union, ← union_assoc]
        exact hW
    · intro x _
      obtain ⟨χ, hχ, h₀⟩ :=
        OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart E x
      obtain ⟨D, hd, hxd, hdχ⟩ := shrink_set (isClosed_singleton (x := x)) hχ.isOpen_range
        (singleton_subset_iff.mpr ⟨0, h₀⟩)
      obtain ⟨C, hc, hxc, hcd⟩ := shrink_set isClosed_singleton isOpen_interior hxd
      refine ⟨C, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp
        (hxc (mem_singleton x))), ?_⟩
      intro B U hb hu hbu f cf fin ε hε
      rw [hc.closure_eq]
      exact extend_good_region χ hχ C D hc hd hcd hdχ B U hb hu hbu f cf fin ε hε
  obtain ⟨g, V, cg, hg, _, hV, fg⟩ := all ∅ ∅ isClosed_empty isOpen_empty Subset.rfl
    f₀ cf₀ (by simp) ε₀ hε₀
  have hv : V = univ := eq_univ_of_forall fun x => hV (.inr (subset_closure (mem_univ x)))
  exact ⟨g, cg, hg, by simpa [hv] using fg⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2

namespace OMA.H3mo

open Set Metric Topology Filter

section Adm

variable {E F G E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Continuous positively homogeneous maps which vanish only at the origin. They are the same
thing as maps of punctured vector spaces up to homotopy. -/
structure Adm (f : E → F) : Prop where
  cont : Continuous f
  hom : ∀ r : ℝ, 0 ≤ r → ∀ x, f (r • x) = r • f x
  nz : ∀ x, f x = 0 → x = 0

lemma Adm.zero {f : E → F} (hf : Adm f) : f 0 = 0 := by
  have := hf.hom 0 le_rfl 0
  simpa using this

/-- Homotopy through such maps. -/
def Sim (f g : E → F) : Prop :=
  ∃ H : ℝ × E → F, Continuous H ∧ (∀ s, Adm fun x => H (s, x)) ∧ (∀ x, H (0, x) = f x) ∧
    ∀ x, H (1, x) = g x

lemma adm_id : Adm (id : E → E) := ⟨continuous_id, fun _ _ _ => rfl, fun _ h => h⟩

lemma Adm.comp {g : F → G} {f : E → F} (hg : Adm g) (hf : Adm f) : Adm (g ∘ f) :=
  ⟨hg.cont.comp hf.cont, fun r hr x => by simp [hf.hom r hr, hg.hom r hr],
    fun x h => hf.nz x (hg.nz _ h)⟩

lemma adm_equiv (L : E ≃L[ℝ] F) : Adm (L : E → F) :=
  ⟨L.continuous, fun r _ x => map_smul L r x, fun x h => by simpa using h⟩

lemma Sim.refl {f : E → F} (hf : Adm f) : Sim f f :=
  ⟨fun p => f p.2, hf.cont.comp continuous_snd, fun _ => hf, fun _ => rfl, fun _ => rfl⟩

lemma Sim.left {f g : E → F} (h : Sim f g) : Adm f := by
  obtain ⟨H, -, hA, h0, -⟩ := h
  have : (fun x => H (0, x)) = f := funext h0
  exact this ▸ hA 0

lemma Sim.symm {f g : E → F} (h : Sim f g) : Sim g f := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  refine ⟨fun p => H (1 - p.1, p.2), hH.comp (by fun_prop), fun s => hA (1 - s), fun x => ?_,
    fun x => ?_⟩
  · simpa using h1 x
  · simpa using h0 x

lemma Sim.right {f g : E → F} (h : Sim f g) : Adm g := h.symm.left

lemma Sim.trans {f g k : E → F} (h : Sim f g) (h' : Sim g k) : Sim f k := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  obtain ⟨H', hH', hA', h0', h1'⟩ := h'
  refine ⟨fun p => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2) else H' (2 * p.1 - 1, p.2), ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hH.comp (by fun_prop)) (hH'.comp (by fun_prop)) continuous_fst
      continuous_const ?_
    rintro ⟨s, x⟩ hs
    have hs' : s = 1 / 2 := hs
    subst hs'
    show H (2 * (1 / 2), x) = H' (2 * (1 / 2) - 1, x)
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, h1, sub_self, h0']
  · intro s
    by_cases hs : s ≤ 1 / 2
    · simpa only [if_pos hs] using hA (2 * s)
    · simpa only [if_neg hs] using hA' (2 * s - 1)
  · intro x
    show (if (0 : ℝ) ≤ 1 / 2 then H (2 * 0, x) else H' (2 * 0 - 1, x)) = f x
    rw [if_pos (by norm_num), mul_zero, h0]
  · intro x
    show (if (1 : ℝ) ≤ 1 / 2 then H (2 * 1, x) else H' (2 * 1 - 1, x)) = k x
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, h1']

lemma Sim.comp {g g' : F → G} {f f' : E → F} (hg : Sim g g') (hf : Sim f f') :
    Sim (g ∘ f) (g' ∘ f') := by
  obtain ⟨H, hH, hA, h0, h1⟩ := hg
  obtain ⟨H', hH', hA', h0', h1'⟩ := hf
  refine ⟨fun p => H (p.1, H' p), hH.comp (continuous_fst.prodMk hH'),
    fun s => (hA s).comp (hA' s), fun x => ?_, fun x => ?_⟩
  · show H (0, H' (0, x)) = _
    rw [h0, h0']; rfl
  · show H (1, H' (1, x)) = _
    rw [h1, h1']; rfl

/-- The suspension. -/
def Sus (f : E → F) : E × ℝ → F × ℝ := fun p => (f p.1, p.2)

lemma Adm.sus {f : E → F} (hf : Adm f) : Adm (Sus f) :=
  ⟨(hf.cont.comp continuous_fst).prodMk continuous_snd, fun r hr x => by
    simp [Sus, hf.hom r hr], fun x h => by
    have h1 : f x.1 = 0 := congrArg Prod.fst h
    have h2 : x.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (hf.nz _ h1) h2⟩

lemma Sim.sus {f g : E → F} (h : Sim f g) : Sim (Sus f) (Sus g) := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  refine ⟨fun p => (H (p.1, p.2.1), p.2.2), (hH.comp (by fun_prop)).prodMk (by fun_prop),
    fun s => (hA s).sus, fun x => ?_, fun x => ?_⟩
  · show (H (0, x.1), x.2) = (f x.1, x.2)
    rw [h0]
  · show (H (1, x.1), x.2) = (g x.1, x.2)
    rw [h1]

lemma clamp_mem (s : ℝ) : max 0 (min s 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Straight line homotopies. -/
lemma sim_line {f g : E → F} (hf : Adm f) (hg : Adm g)
    (h : ∀ x, x ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • f x + s • g x ≠ 0) : Sim f g := by
  refine ⟨fun p => (1 - max 0 (min p.1 1)) • f p.2 + (max 0 (min p.1 1)) • g p.2, ?_, fun s => ?_,
    fun x => ?_, fun x => ?_⟩
  · have := hf.cont
    have := hg.cont
    fun_prop
  · refine ⟨?_, fun r hr x => ?_, fun x hx => ?_⟩
    · have := hf.cont
      have := hg.cont
      fun_prop
    · show _ • f (r • x) + _ • g (r • x) = r • _
      rw [hf.hom r hr, hg.hom r hr, smul_add, smul_comm r, smul_comm r]
    · by_contra hx0
      exact h x hx0 _ (clamp_mem s) hx
  · simp
  · simp

/-- Homogeneous extension from the unit sphere, with parameters. -/
lemma exists_hom_ext {Z : Type} [TopologicalSpace Z] (φ : Z × E → F)
    (hφ : ContinuousOn φ (univ ×ˢ sphere 0 1)) {C : ℝ}
    (hC : ∀ z, ∀ x ∈ sphere (0 : E) 1, ‖φ (z, x)‖ ≤ C) :
    ∃ Φ : Z × E → F, Continuous Φ ∧ (∀ z, ∀ r : ℝ, 0 ≤ r → ∀ x, Φ (z, r • x) = r • Φ (z, x)) ∧
      (∀ z, ∀ x ∈ sphere (0 : E) 1, Φ (z, x) = φ (z, x)) ∧
      ∀ z x, Φ (z, x) = ‖x‖ • φ (z, ‖x‖⁻¹ • x) := by
  have hsph : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨fun p => ‖p.2‖ • φ (p.1, ‖p.2‖⁻¹ • p.2), ?_, ?_, ?_, fun _ _ => rfl⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨z, x⟩
    by_cases hx : x = 0
    · subst hx
      have h0 : ‖((z, (0 : E)) : Z × E).2‖ • φ (z, ‖((z, (0 : E)) : Z × E).2‖⁻¹ • (0 : E)) = 0 := by
        simp
      rw [ContinuousAt]
      show Tendsto _ _ (𝓝 (‖(0 : E)‖ • φ (z, ‖(0 : E)‖⁻¹ • (0 : E))))
      rw [norm_zero, zero_smul]
      have hb : ∀ p : Z × E, ‖‖p.2‖ • φ (p.1, ‖p.2‖⁻¹ • p.2)‖ ≤ ‖p.2‖ * |C| := by
        intro p
        by_cases hp : p.2 = 0
        · rw [hp]; simp
        · rw [norm_smul, norm_norm]
          exact mul_le_mul_of_nonneg_left ((hC p.1 _ (hsph _ hp)).trans (le_abs_self C))
            (norm_nonneg _)
      refine squeeze_zero_norm hb ?_
      have : Continuous fun p : Z × E => ‖p.2‖ * |C| := by fun_prop
      have h1 := this.tendsto (z, (0 : E))
      simpa using h1
    · have hopen : IsOpen {p : Z × E | p.2 ≠ 0} :=
        isOpen_ne_fun continuous_snd continuous_const
      have h1 : ContinuousOn (fun p : Z × E => ‖p.2‖ • φ (p.1, ‖p.2‖⁻¹ • p.2))
          {p : Z × E | p.2 ≠ 0} := by
        refine continuous_snd.norm.continuousOn.smul (hφ.comp ?_ fun p hp =>
          ⟨mem_univ _, hsph _ hp⟩)
        exact continuous_fst.continuousOn.prodMk ((continuous_snd.norm.continuousOn.inv₀
          fun p hp => norm_ne_zero_iff.mpr hp).smul continuous_snd.continuousOn)
      exact h1.continuousAt (hopen.mem_nhds hx)
  · intro z r hr x
    show ‖r • x‖ • φ (z, ‖r • x‖⁻¹ • r • x) = r • ‖x‖ • φ (z, ‖x‖⁻¹ • x)
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [norm_smul, Real.norm_of_nonneg hr, smul_smul r ‖x‖]
      congr 3
      rw [smul_smul, mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
  · intro z x hx
    rw [mem_sphere_zero_iff_norm] at hx
    show ‖x‖ • φ (z, ‖x‖⁻¹ • x) = _
    rw [hx]; simp

lemma adm_of_ext {Φ : E → F} (hc : Continuous Φ)
    (hh : ∀ r : ℝ, 0 ≤ r → ∀ x, Φ (r • x) = r • Φ x)
    (hn : ∀ x ∈ sphere (0 : E) 1, Φ x ≠ 0) : Adm Φ := by
  refine ⟨hc, hh, fun x hx => ?_⟩
  by_contra h0
  have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  refine hn (‖x‖⁻¹ • x) ?_ ?_
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
  · rw [hh _ (by positivity), hx, smul_zero]

lemma adm_ext_eq {f g : E → F} (hf : ∀ r : ℝ, 0 ≤ r → ∀ x, f (r • x) = r • f x)
    (hg : ∀ r : ℝ, 0 ≤ r → ∀ x, g (r • x) = r • g x)
    (h : ∀ x ∈ sphere (0 : E) 1, f x = g x) : f = g := by
  funext x
  by_cases h0 : x = 0
  · have h1 := hf 0 le_rfl 0
    have h2 := hg 0 le_rfl 0
    rw [zero_smul, zero_smul] at h1 h2
    rw [h0, h1, h2]
  · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have h2 : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ h1, one_smul]
    rw [h2, hf _ (norm_nonneg _), hg _ (norm_nonneg _), h]
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]

/-- A homotopy on the unit sphere gives a homotopy of admissible maps. -/
lemma sim_of_sphere [ProperSpace E] {f g : E → F} (hf : Adm f) (hg : Adm g) (H : ℝ × E → F)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ sphere 0 1))
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E) 1, H (s, x) ≠ 0)
    (h0 : ∀ x ∈ sphere (0 : E) 1, H (0, x) = f x) (h1 : ∀ x ∈ sphere (0 : E) 1, H (1, x) = g x) :
    Sim f g := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hH
  have hc : ContinuousOn (fun p : ℝ × E => H (max 0 (min p.1 1), p.2)) (univ ×ˢ sphere 0 1) :=
    hH.comp (by fun_prop) fun p hp => ⟨clamp_mem _, hp.2⟩
  obtain ⟨Φ, hΦ, hΦh, hΦs, -⟩ := exists_hom_ext (fun p : ℝ × E => H (max 0 (min p.1 1), p.2)) hc
    (C := C) fun z x hx => hC _ ⟨clamp_mem _, hx⟩
  have hA : ∀ s, Adm fun x => Φ (s, x) := fun s =>
    adm_of_ext (hΦ.comp (by fun_prop)) (hΦh s) fun x hx => by
      rw [hΦs s x hx]
      exact hn _ (clamp_mem s) x hx
  refine ⟨Φ, hΦ, hA, fun x => ?_, fun x => ?_⟩
  · refine congrFun (adm_ext_eq (f := fun x => Φ (0, x)) (hΦh 0) hf.hom fun x hx => ?_) x
    show Φ (0, x) = f x
    rw [hΦs 0 x hx, ← h0 x hx]; simp
  · refine congrFun (adm_ext_eq (f := fun x => Φ (1, x)) (hΦh 1) hg.hom fun x hx => ?_) x
    show Φ (1, x) = g x
    rw [hΦs 1 x hx, ← h1 x hx]; simp

/-- Lower bound for an admissible map. -/
lemma Adm.exists_lower [ProperSpace E] {f : E → F} (hf : Adm f) :
    ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖f x‖ := by
  obtain ⟨c, hc, hcf⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le' (f := fun x => ‖f x‖)
    (a := 0) hf.cont.norm.continuousOn (by
      intro x hx
      refine norm_pos_iff.mpr fun h => ?_
      rw [hf.nz x h, mem_sphere_zero_iff_norm, norm_zero] at hx
      exact zero_ne_one hx)
  refine ⟨c, hc, fun x => ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hf.zero]; simp
  · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have h2 := hcf (‖x‖⁻¹ • x) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1])
    rw [hf.hom _ (by positivity), norm_smul, norm_inv, norm_norm] at h2
    have h3 : 0 < ‖x‖ := norm_pos_iff.mpr h0
    calc c * ‖x‖ ≤ ‖x‖⁻¹ * ‖f x‖ * ‖x‖ := mul_le_mul_of_nonneg_right h2 h3.le
      _ = ‖f x‖ := by field_simp

end Adm

end OMA.H3mo

namespace OMA.H3mo

open Set Metric Topology Filter

section Suspension

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Homogeneous extension of a map defined on the unit sphere. -/
lemma exists_hom_ext_sphere (g : sphere (0 : E) 1 → F) (hg : Continuous g) :
    ∃ Φ : E → F, Continuous Φ ∧ (∀ r : ℝ, 0 ≤ r → ∀ x, Φ (r • x) = r • Φ x) ∧
      ∀ s : sphere (0 : E) 1, Φ s = g s := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let φ : Unit × E → F := fun p => Function.extend Subtype.val g 0 p.2
  have hφs : ∀ z, ∀ s : sphere (0 : E) 1, φ (z, s) = g s := fun z s =>
    Subtype.val_injective.extend_apply g 0 s
  have hc1 : ContinuousOn (Function.extend Subtype.val g 0) (sphere (0 : E) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hg.congr fun s => ?_
    exact (hφs () s).symm
  have hc : ContinuousOn φ (univ ×ˢ sphere 0 1) := hc1.comp continuousOn_snd fun p hp => hp.2
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc1
  obtain ⟨Φ, h1, h2, h3, -⟩ := exists_hom_ext φ hc (C := C) fun z x hx => hC x hx
  exact ⟨fun x => Φ ((), x), h1.comp (by fun_prop), h2 (), fun s =>
    (h3 () s s.2).trans (hφs () s)⟩

/-- A homogeneous map which lowers the dimension by one can be perturbed so that it vanishes on
finitely many rays only. -/
lemma exists_finite_rays {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = Module.finrank ℝ F + 1) {u : V → F}
    (hu : Continuous u) (hh : ∀ r : ℝ, 0 ≤ r → ∀ x, u (r • x) = r • u x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u' : V → F) (A : Set V), Continuous u' ∧
      (∀ r : ℝ, 0 ≤ r → ∀ x, u' (r • x) = r • u' x) ∧ (∀ x, ‖u' x - u x‖ ≤ ε * ‖x‖) ∧
      A.Finite ∧ (∀ a ∈ A, a ≠ 0) ∧
      ∀ x, x ≠ 0 → u' x = 0 → ∃ a ∈ A, ∃ r : ℝ, 0 < r ∧ x = r • a := by
  set n := Module.finrank ℝ F with hn
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hd])
  let L' : F ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let f₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n) :=
    fun s => L' (u (L s))
  have hf₀ : Continuous f₀ :=
    L'.continuous.comp (hu.comp (L.continuous.comp continuous_subtype_val))
  set a₁ := ‖(L.symm : V →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))‖ with ha₁
  set a₂ := ‖(L'.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] F)‖ with ha₂
  have ha₁0 : 0 ≤ a₁ := norm_nonneg _
  have ha₂0 : 0 ≤ a₂ := norm_nonneg _
  have hden : 0 < a₁ * a₂ + 1 := by positivity
  obtain ⟨g, hg, hgf, hfin⟩ := OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.finite_approximation
    f₀ hf₀ (ε / (a₁ * a₂ + 1)) (by positivity)
  obtain ⟨Φ, hΦ, hΦh, hΦs⟩ := exists_hom_ext_sphere g hg
  have hunit : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ≠ 0 →
      ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    intro y hy
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hback : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ≠ 0 → y = ‖y‖ • (‖y‖⁻¹ • y) := by
    intro y hy
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  refine ⟨fun x => L'.symm (Φ (L.symm x)),
    (fun s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => L s) '' (g ⁻¹' {0}),
    L'.symm.continuous.comp (hΦ.comp L.symm.continuous), fun r hr x => ?_, fun x => ?_,
    hfin.image _, ?_, ?_⟩
  · simp [hΦh r hr]
  · show ‖L'.symm (Φ (L.symm x)) - u x‖ ≤ ε * ‖x‖
    by_cases hx : x = 0
    · have h1 := hh 0 le_rfl 0
      have h2 := hΦh 0 le_rfl 0
      rw [zero_smul, zero_smul] at h1 h2
      rw [hx]; simp [h1, h2]
    · have hy : L.symm x ≠ 0 := by simpa using hx
      set y := L.symm x with hydef
      set s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨‖y‖⁻¹ • y, hunit y hy⟩ with hs
      have h1 : Φ y = ‖y‖ • g s := by
        conv_lhs => rw [hback y hy]
        rw [hΦh _ (norm_nonneg _)]
        congr 1
        exact hΦs s
      have h2 : u x = ‖y‖ • L'.symm (f₀ s) := by
        have h3 : x = ‖y‖ • L (s : EuclideanSpace ℝ (Fin (n + 1))) := by
          have h4 : x = L y := by simp [hydef]
          conv_lhs => rw [h4, hback y hy]
          rw [map_smul]
        conv_lhs => rw [h3]
        rw [hh _ (norm_nonneg _)]
        simp [f₀]
      have h5 : L'.symm (Φ y) - u x = ‖y‖ • L'.symm (g s - f₀ s) := by
        rw [h1, h2, map_smul, ← smul_sub, map_sub]
      rw [h5, norm_smul, norm_norm]
      have h6 : ‖y‖ ≤ a₁ * ‖x‖ :=
        (L.symm : V →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).le_opNorm x
      have h7 : ‖L'.symm (g s - f₀ s)‖ ≤ a₂ * (ε / (a₁ * a₂ + 1)) :=
        ((L'.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] F).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hgf s).le ha₂0)
      calc ‖y‖ * ‖L'.symm (g s - f₀ s)‖ ≤ (a₁ * ‖x‖) * (a₂ * (ε / (a₁ * a₂ + 1))) :=
            mul_le_mul h6 h7 (norm_nonneg _) (by positivity)
        _ = ((a₁ * a₂) / (a₁ * a₂ + 1)) * (ε * ‖x‖) := by ring
        _ ≤ 1 * (ε * ‖x‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one hden]; linarith
        _ = ε * ‖x‖ := one_mul _
  · rintro _ ⟨s, -, rfl⟩ h
    have h1 : (s : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by simpa using h
    have h2 := s.2
    rw [h1, mem_sphere_zero_iff_norm, norm_zero] at h2
    exact zero_ne_one h2
  · intro x hx h
    have hy : L.symm x ≠ 0 := by simpa using hx
    have h1 : Φ (L.symm x) = 0 := by simpa using h
    refine ⟨L (‖L.symm x‖⁻¹ • L.symm x), ⟨⟨_, hunit _ hy⟩, ?_, rfl⟩, ‖L.symm x‖,
      norm_pos_iff.mpr hy, ?_⟩
    · show g _ = 0
      rw [← hΦs]
      show Φ (‖L.symm x‖⁻¹ • L.symm x) = 0
      rw [hΦh _ (by positivity), h1, smul_zero]
    · rw [← map_smul, ← hback _ hy]; simp

/-- Interpolation by homogeneous functions. -/
lemma exists_interp {V : Type} {A : Set V} (hA : A.Finite) (b : V → E) (c : V → ℝ)
    (hb : ∀ a ∈ A, b a ≠ 0)
    (hc : ∀ a ∈ A, ∀ a' ∈ A, ∀ r : ℝ, 0 < r → b a = r • b a' → c a = r * c a') :
    ∃ τ : E → ℝ, Continuous τ ∧ (∀ r : ℝ, 0 ≤ r → ∀ x, τ (r • x) = r * τ x) ∧
      ∀ a ∈ A, τ (b a) = c a := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ => 0, continuous_const, fun r _ x => (mul_zero r).symm,
      fun a => (hV.false a).elim⟩
  let D : Set E := (fun a => ‖b a‖⁻¹ • b a) '' A
  have hD : D.Finite := hA.image _
  have : Finite D := hD
  choose! pick hpick1 hpick2 using fun d (hd : d ∈ D) => hd
  let g : C(D, ℝ) := ⟨fun d => ‖b (pick d)‖⁻¹ * c (pick d), continuous_of_discreteTopology⟩
  obtain ⟨G, hG⟩ := g.exists_restrict_eq hD.isClosed
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    G.continuous.continuousOn
  obtain ⟨Φ, h1, h2, h3, -⟩ := exists_hom_ext (fun p : Unit × E => G p.2)
    (G.continuous.comp continuous_snd).continuousOn (C := C) fun z x hx => hC x hx
  refine ⟨fun x => Φ ((), x), h1.comp (by fun_prop), h2 (), fun a ha => ?_⟩
  have hn : 0 < ‖b a‖ := norm_pos_iff.mpr (hb a ha)
  have hd : ‖b a‖⁻¹ • b a ∈ D := ⟨a, ha, rfl⟩
  have h4 : Φ ((), ‖b a‖⁻¹ • b a) = ‖b (pick (‖b a‖⁻¹ • b a))‖⁻¹ * c (pick (‖b a‖⁻¹ • b a)) := by
    rw [h3 () _ (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne'])]
    exact DFunLike.congr_fun hG ⟨_, hd⟩
  set a' := pick (‖b a‖⁻¹ • b a) with ha'
  have ha'A : a' ∈ A := hpick1 _ hd
  have h5 : ‖b a'‖⁻¹ • b a' = ‖b a‖⁻¹ • b a := hpick2 _ hd
  have hn' : 0 < ‖b a'‖ := norm_pos_iff.mpr (hb a' ha'A)
  have h6 : b a = (‖b a‖ * ‖b a'‖⁻¹) • b a' := by
    rw [mul_smul, h5, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have h7 := hc a ha a' ha'A _ (by positivity) h6
  have h8 : b a = ‖b a‖ • (‖b a‖⁻¹ • b a) := by
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  show Φ ((), b a) = c a
  conv_lhs => rw [h8]
  rw [h2 () _ hn.le, h4, h7, smul_eq_mul]
  ring

/-- A generic direction. -/
lemma exists_generic {A : Set (E × ℝ)} (hA : A.Finite) (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ e : E, ∀ a ∈ A, ∀ a' ∈ A, ((e, (1 : ℝ)) : E × ℝ) ∉ Submodule.span ℝ {a, a'} := by
  classical
  have : Finite A := hA
  let p : Option (A × A) → Subspace ℝ (E × ℝ) := fun i =>
    i.elim (LinearMap.ker (LinearMap.snd ℝ E ℝ)) fun q => Submodule.span ℝ {q.1.1, q.2.1}
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | ⟨a, a'⟩) h
    · have h1 : ((0 : E), (1 : ℝ)) ∈ p none := by rw [h]; trivial
      have h2 : (1 : ℝ) = 0 := h1
      exact one_ne_zero h2
    · have h1 : Module.finrank ℝ (p (some (a, a'))) ≤ 2 := by
        have h2 := finrank_span_finset_le_card (R := ℝ) ({a.1, a'.1} : Finset (E × ℝ))
        have h3 : ({a.1, a'.1} : Finset (E × ℝ)).card ≤ 2 := Finset.card_le_two
        have h4 : p (some (a, a')) = Submodule.span ℝ (({a.1, a'.1} : Finset (E × ℝ)) : Set (E × ℝ)) := by
          simp [p]
        rw [h4]
        exact h2.trans h3
      rw [h, finrank_top, Module.finrank_prod, Module.finrank_self] at h1
      omega
  have hne : ⋃ i, (p i : Set (E × ℝ)) ≠ univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    exact hp i hi
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).mp hne
  rw [mem_iUnion, not_exists] at hx
  have hx2 : x.2 ≠ 0 := fun h => hx none h
  refine ⟨x.2⁻¹ • x.1, fun a ha a' ha' h => hx (some (⟨a, ha⟩, ⟨a', ha'⟩)) ?_⟩
  have h1 : x = x.2 • ((x.2⁻¹ • x.1, (1 : ℝ)) : E × ℝ) := by
    refine Prod.ext ?_ ?_
    · show x.1 = x.2 • x.2⁻¹ • x.1
      rw [smul_smul, mul_inv_cancel₀ hx2, one_smul]
    · show x.2 = x.2 * 1
      rw [mul_one]
  show x ∈ Submodule.span ℝ {a, a'}
  rw [h1]
  exact Submodule.smul_mem _ _ h

/-- Every self map of a sphere of dimension at least two is homotopic to a suspension. -/
lemma exists_sus (hd : Module.finrank ℝ E = Module.finrank ℝ F) (hd2 : 2 ≤ Module.finrank ℝ E)
    {f : E × ℝ → F × ℝ} (hf : Adm f) : ∃ w : E → F, Adm w ∧ Sim f (Sus w) := by
  have : ProperSpace (E × ℝ) := FiniteDimensional.proper ℝ (E × ℝ)
  obtain ⟨c, hc, hcf⟩ := hf.exists_lower
  obtain ⟨u, A, hu, huh, huε, hA, hA0, hAu⟩ := exists_finite_rays (V := E × ℝ) (F := F)
    (by rw [Module.finrank_prod, Module.finrank_self, hd]) (u := fun x => (f x).1)
    (continuous_fst.comp hf.cont) (fun r hr x => by simp [hf.hom r hr]) (half_pos hc)
  let v : E × ℝ → ℝ := fun x => (f x).2
  have hv : Continuous v := continuous_snd.comp hf.cont
  have hvh : ∀ r : ℝ, 0 ≤ r → ∀ x, v (r • x) = r * v x := fun r hr x => by
    show (f (r • x)).2 = r * (f x).2
    rw [hf.hom r hr]; rfl
  have hest : ∀ x, x ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • f x + s • ((u x, v x) : F × ℝ) ≠ 0 := by
    intro x hx s hs h
    have h1 : (1 - s) • f x + s • ((u x, v x) : F × ℝ) = f x + s • ((u x - (f x).1, 0) : F × ℝ) := by
      refine Prod.ext ?_ ?_
      · show (1 - s) • (f x).1 + s • u x = (f x).1 + s • (u x - (f x).1)
        rw [smul_sub, sub_smul, one_smul]; abel
      · show (1 - s) * (f x).2 + s * (f x).2 = (f x).2 + s * 0
        ring
    rw [h1] at h
    have h2 : f x = -(s • ((u x - (f x).1, 0) : F × ℝ)) := eq_neg_of_add_eq_zero_left h
    have h3 : ‖f x‖ ≤ c / 2 * ‖x‖ := by
      rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
      have h4 : ‖((u x - (f x).1, 0) : F × ℝ)‖ = ‖u x - (f x).1‖ := by
        rw [Prod.norm_def]; simp
      rw [h4]
      calc s * ‖u x - (f x).1‖ ≤ 1 * ‖u x - (f x).1‖ :=
            mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ ≤ c / 2 * ‖x‖ := by rw [one_mul]; exact huε x
    have h5 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    nlinarith [hcf x]
  have hf' : Adm (fun x => ((u x, v x) : F × ℝ)) := by
    refine ⟨hu.prodMk hv, fun r hr x => ?_, fun x hx => ?_⟩
    · show (u (r • x), v (r • x)) = r • ((u x, v x) : F × ℝ)
      rw [huh r hr, hvh r hr]; rfl
    · by_contra h0
      refine hest x h0 1 ⟨zero_le_one, le_rfl⟩ ?_
      show (1 - (1 : ℝ)) • f x + (1 : ℝ) • ((u x, v x) : F × ℝ) = 0
      rw [show ((u x, v x) : F × ℝ) = 0 from hx]; simp
  have hsim1 : Sim f (fun x => ((u x, v x) : F × ℝ)) := sim_line hf hf' hest
  -- the shear
  obtain ⟨e, he⟩ := exists_generic hA hd2
  have hdec : ∀ a : E × ℝ, a = ((a.1 - a.2 • e, 0) : E × ℝ) + a.2 • ((e, (1 : ℝ)) : E × ℝ) := by
    intro a
    refine Prod.ext ?_ ?_
    · show a.1 = a.1 - a.2 • e + a.2 • e
      abel
    · show a.2 = 0 + a.2 * 1
      ring
  obtain ⟨τ, hτ, hτh, hτA⟩ := exists_interp hA (fun a => a.1 - a.2 • e) (fun a => a.2 - v a)
    (by
      intro a ha h
      have h1 := hdec a
      have h1' : a = a.2 • ((e, (1 : ℝ)) : E × ℝ) := by
        conv_lhs => rw [h1, show a.1 - a.2 • e = 0 from h]
        simp
      have h2 : a.2 ≠ 0 := fun h2 => hA0 a ha (by rw [h1', h2, zero_smul])
      refine he a ha a ha ?_
      have h3 : ((e, (1 : ℝ)) : E × ℝ) = a.2⁻¹ • a := by
        conv_rhs => rw [h1']
        rw [smul_smul]
        simp [inv_mul_cancel₀ h2]
      rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (by
      intro a ha a' ha' r hr h
      have h1 : a - r • a' = (a.2 - r * a'.2) • ((e, (1 : ℝ)) : E × ℝ) := by
        refine Prod.ext ?_ ?_
        · show a.1 - r • a'.1 = (a.2 - r * a'.2) • e
          have h2 : a.1 - a.2 • e = r • (a'.1 - a'.2 • e) := h
          rw [smul_sub, smul_smul] at h2
          rw [sub_smul]
          have h3 : a.1 = r • a'.1 - (r * a'.2) • e + a.2 • e := by rw [← h2]; abel
          rw [h3]; abel
        · show a.2 - r * a'.2 = (a.2 - r * a'.2) * 1
          ring
      have h2 : a.2 - r * a'.2 = 0 := by
        by_contra h3
        refine he a ha a' ha' ?_
        have h4 : ((e, (1 : ℝ)) : E × ℝ) = (a.2 - r * a'.2)⁻¹ • (a - r • a') := by
          rw [h1, smul_smul, inv_mul_cancel₀ h3, one_smul]
        rw [h4]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      rw [h2, zero_smul, sub_eq_zero] at h1
      show a.2 - v a = r * (a'.2 - v a')
      rw [h1, hvh r hr.le]
      show r * a'.2 - r * v a' = _
      ring)
  let Φ : ℝ × (E × ℝ) → E × ℝ := fun p =>
    (p.2.1 + (p.2.2 + p.1 * τ p.2.1) • (p.1 • e), p.2.2 + p.1 * τ p.2.1)
  have hΦA : ∀ s, Adm fun x => Φ (s, x) := by
    intro s
    refine ⟨by fun_prop, fun r hr x => ?_, fun x hx => ?_⟩
    · refine Prod.ext ?_ ?_
      · show r • x.1 + (r * x.2 + s * τ (r • x.1)) • (s • e) =
          r • (x.1 + (x.2 + s * τ x.1) • (s • e))
        rw [hτh r hr, smul_add, smul_smul r]
        congr 2
        ring
      · show r * x.2 + s * τ (r • x.1) = r * (x.2 + s * τ x.1)
        rw [hτh r hr]; ring
    · have h1 : x.2 + s * τ x.1 = 0 := congrArg Prod.snd hx
      have h2 : x.1 + (x.2 + s * τ x.1) • (s • e) = 0 := congrArg Prod.fst hx
      rw [h1, zero_smul, add_zero] at h2
      have h3 : τ (0 : E) = 0 := by simpa using hτh 0 le_rfl 0
      rw [h2, h3, mul_zero, add_zero] at h1
      exact Prod.ext h2 h1
  have hsim2 : Sim (id : E × ℝ → E × ℝ) (fun x => Φ (1, x)) :=
    ⟨Φ, by fun_prop, hΦA, fun x => by simp [Φ], fun _ => rfl⟩
  have hsim3 := (Sim.refl hf').comp hsim2
  have hA3 := hsim3.right
  -- zeros of the first component after the shear
  have hkey : ∀ x : E × ℝ, u (Φ (1, x)) = 0 → v (Φ (1, x)) = x.2 := by
    intro x hx
    by_cases h0 : Φ (1, x) = 0
    · have h1 : x = 0 := (hΦA 1).nz x h0
      rw [h0, h1]
      simpa using hvh 0 le_rfl 0
    · obtain ⟨a, ha, r, hr, hra⟩ := hAu _ h0 hx
      have h1 : x.2 + 1 * τ x.1 = r * a.2 := congrArg Prod.snd hra
      have h2 : x.1 + (x.2 + 1 * τ x.1) • ((1 : ℝ) • e) = r • a.1 := congrArg Prod.fst hra
      have h3 : x.1 = r • (a.1 - a.2 • e) := by
        rw [h1, one_smul] at h2
        rw [smul_sub, ← h2, smul_smul]; abel
      have h4 : τ x.1 = r * (a.2 - v a) := by rw [h3, hτh r hr.le, hτA a ha]
      rw [hra, hvh r hr.le]
      rw [h4] at h1
      linarith
  let w₁ : E × ℝ → F := fun x => u (Φ (1, x))
  have hw₁ : Continuous w₁ := hu.comp (by fun_prop)
  have hw₁h : ∀ r : ℝ, 0 ≤ r → ∀ x, w₁ (r • x) = r • w₁ x := fun r hr x => by
    show u (Φ (1, r • x)) = r • u (Φ (1, x))
    rw [(hΦA 1).hom r hr, huh r hr]
  have hw₁0 : ∀ x : E, w₁ (x, 0) = 0 → x = 0 := by
    intro x hx
    have h1 := hkey (x, 0) hx
    have h2 : ((x, (0 : ℝ)) : E × ℝ) = 0 := hA3.nz (x, 0) (Prod.ext hx h1)
    exact congrArg Prod.fst h2
  have hsim4 : Sim ((fun x => ((u x, v x) : F × ℝ)) ∘ fun x => Φ (1, x))
      (fun x => ((w₁ x, x.2) : F × ℝ)) := by
    refine sim_line hA3 ⟨hw₁.prodMk continuous_snd, fun r hr x => ?_, fun x hx => ?_⟩ ?_
    · show (w₁ (r • x), r * x.2) = r • ((w₁ x, x.2) : F × ℝ)
      rw [hw₁h r hr]; rfl
    · have h1 : w₁ x = 0 := congrArg Prod.fst hx
      have h2 : x.2 = 0 := congrArg Prod.snd hx
      have h3 : x = (x.1, 0) := Prod.ext rfl h2
      rw [h3] at h1
      exact Prod.ext (hw₁0 _ h1) h2
    · intro x hx s hs h
      have h1 : (1 - s) • u (Φ (1, x)) + s • u (Φ (1, x)) = 0 := congrArg Prod.fst h
      have h2 : (1 - s) * v (Φ (1, x)) + s * x.2 = 0 := congrArg Prod.snd h
      rw [← add_smul, sub_add_cancel, one_smul] at h1
      have h3 := hkey x h1
      rw [h3] at h2
      have h4 : x.2 = 0 := by linarith
      exact hx (hA3.nz x (Prod.ext h1 (h3.trans h4)))
  refine ⟨fun x => w₁ (x, 0), ⟨hw₁.comp (by fun_prop), fun r hr x => ?_, hw₁0⟩,
    hsim1.trans (hsim3.trans (hsim4.trans ?_))⟩
  · have h1 := hw₁h r hr (x, 0)
    have h2 : r • ((x, (0 : ℝ)) : E × ℝ) = (r • x, 0) := by
      refine Prod.ext rfl ?_
      show r * 0 = 0
      ring
    rwa [h2] at h1
  · refine ⟨fun p => (w₁ (p.2.1, (1 - p.1) * p.2.2), p.2.2),
      (hw₁.comp (by fun_prop)).prodMk (by fun_prop), fun s => ⟨(hw₁.comp (by fun_prop)).prodMk
        (by fun_prop), fun r hr x => ?_, fun x hx => ?_⟩, fun x => ?_, fun x => ?_⟩
    · have h1 := hw₁h r hr (x.1, (1 - s) * x.2)
      have h2 : r • ((x.1, (1 - s) * x.2) : E × ℝ) = (r • x.1, (1 - s) * (r * x.2)) := by
        refine Prod.ext rfl ?_
        show r * ((1 - s) * x.2) = (1 - s) * (r * x.2)
        ring
      rw [h2] at h1
      exact Prod.ext h1 rfl
    · have h1 : w₁ (x.1, (1 - s) * x.2) = 0 := congrArg Prod.fst hx
      have h2 : x.2 = 0 := congrArg Prod.snd hx
      rw [h2, mul_zero] at h1
      exact Prod.ext (hw₁0 _ h1) h2
    · show (w₁ (x.1, (1 - 0) * x.2), x.2) = (w₁ x, x.2)
      rw [sub_zero, one_mul]
    · show (w₁ (x.1, (1 - 1) * x.2), x.2) = (w₁ (x.1, 0), x.2)
      rw [sub_self, zero_mul]

end Suspension

end OMA.H3mo

namespace OMA.H3mo

open Set Metric Topology Filter

section Commutative

lemma exists_circle_pow (k : ℤ) :
    ∃ p : ℂ → ℂ, Adm p ∧ ∀ z ∈ sphere (0 : ℂ) 1, p z = z ^ k := by
  have h0 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := by
    intro z hz h
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact zero_ne_one hz
  have hc : ContinuousOn (fun q : Unit × ℂ => q.2 ^ k) (univ ×ˢ sphere 0 1) :=
    continuousOn_snd.zpow₀ k fun q hq => Or.inl (h0 _ hq.2)
  obtain ⟨Φ, h1, h2, h3, -⟩ := exists_hom_ext (fun q : Unit × ℂ => q.2 ^ k) hc (C := 1) (by
    intro z x hx
    rw [mem_sphere_zero_iff_norm] at hx
    simp [norm_zpow, hx])
  refine ⟨fun x => Φ ((), x), adm_of_ext (h1.comp (by fun_prop)) (h2 ()) fun x hx => ?_, h3 ()⟩
  rw [h3 () x hx]
  exact zpow_ne_zero _ (h0 x hx)

lemma sim_circle_pow {f : ℂ → ℂ} (hf : Adm f) :
    ∃ k : ℤ, ∀ p : ℂ → ℂ, Adm p → (∀ z ∈ sphere (0 : ℂ) 1, p z = z ^ k) → Sim f p := by
  have hexp0 : ∀ θ : ℝ, (Circle.exp θ : ℂ) ≠ 0 := fun θ => Circle.coe_ne_zero _
  have hfe : ∀ θ : ℝ, f (Circle.exp θ) ≠ 0 := fun θ h => hexp0 θ (hf.nz _ h)
  let f' : C(ℝ, ℂ) := ⟨fun θ => f (Circle.exp θ), hf.cont.comp (by fun_prop)⟩
  obtain ⟨ℓ, ⟨hℓ0, hℓ⟩, huniq⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f'
    (a₀ := 0) (e₀ := Complex.log (f' 0)) (Complex.exp_log (hfe 0)) (fun θ => hfe θ)
  have hℓe : ∀ θ : ℝ, Complex.exp (ℓ θ) = f (Circle.exp θ) := fun θ => congrFun hℓ θ
  have hper : ∀ θ : ℝ, (Circle.exp (θ + 2 * Real.pi) : ℂ) = Circle.exp θ := fun θ => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ℓ (2 * Real.pi) = ℓ 0 + k * (2 * Real.pi * Complex.I) := by
    rw [← Complex.exp_eq_exp_iff_exists_int, hℓe, hℓe]
    have := hper 0
    rw [zero_add] at this
    rw [this]
  have hshift : ∀ θ : ℝ, ℓ (θ + 2 * Real.pi) = ℓ θ + k * (2 * Real.pi * Complex.I) := by
    let ℓ₂ : C(ℝ, ℂ) := ⟨fun θ => ℓ (θ + 2 * Real.pi) - k * (2 * Real.pi * Complex.I), by fun_prop⟩
    have h1 : ℓ₂ = ℓ := by
      refine huniq ℓ₂ ⟨?_, ?_⟩
      · show ℓ (0 + 2 * Real.pi) - k * (2 * Real.pi * Complex.I) = _
        rw [zero_add, hk, add_sub_cancel_right, hℓ0]
      · funext θ
        show Complex.exp (ℓ (θ + 2 * Real.pi) - k * (2 * Real.pi * Complex.I)) = f (Circle.exp θ)
        rw [Complex.exp_sub, hℓe, hper, Complex.exp_int_mul_two_pi_mul_I, div_one]
    intro θ
    have h2 : ℓ (θ + 2 * Real.pi) - k * (2 * Real.pi * Complex.I) = ℓ θ := DFunLike.congr_fun h1 θ
    rw [← h2]; ring
  let g : ℝ → ℂ := fun θ => ℓ θ - k * (θ * Complex.I)
  have hg : Continuous g := by fun_prop
  have hgper : Function.Periodic g (2 * Real.pi) := by
    intro θ
    show ℓ (θ + 2 * Real.pi) - k * (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = _
    rw [hshift]
    push_cast
    show _ = ℓ θ - k * (θ * Complex.I)
    ring
  let G : Circle → ℂ := fun z => g (Complex.arg z)
  have hGg : ∀ θ, G (Circle.exp θ) = g θ := by
    intro θ
    have h1 : Circle.exp (Complex.arg (Circle.exp θ)) = Circle.exp θ := Circle.exp_arg _
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    show g (Complex.arg (Circle.exp θ)) = g θ
    rw [hm]
    exact hgper.int_mul m θ
  have hsurj : Function.Surjective Circle.exp := fun z => ⟨_, Circle.exp_arg z⟩
  have hG : Continuous G := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap hsurj).continuous_iff]
    exact hg.congr fun θ => (hGg θ).symm
  have hGf : ∀ z : Circle, Complex.exp (G z) * (z : ℂ) ^ k = f z := by
    intro z
    obtain ⟨θ, rfl⟩ := hsurj z
    rw [hGg, ← hℓe, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    show ℓ θ - k * (θ * Complex.I) + k * (θ * Complex.I) = ℓ θ
    ring
  refine ⟨k, fun p hp hpk => ?_⟩
  classical
  let G' : ℂ → ℂ := Function.extend Subtype.val (fun s : sphere (0 : ℂ) 1 => G ⟨s, s.2⟩) 0
  have hG's : ∀ s : sphere (0 : ℂ) 1, G' s = G ⟨s, s.2⟩ := fun s =>
    Subtype.val_injective.extend_apply _ _ s
  have hG'c : ContinuousOn G' (sphere (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun s : sphere (0 : ℂ) 1 => G ⟨s, s.2⟩ := hG.comp (by
      exact continuous_induced_rng.mpr continuous_subtype_val)
    exact h1.congr fun s => (hG's s).symm
  have hz0 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := by
    intro z hz h
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact zero_ne_one hz
  refine sim_of_sphere hf hp (fun q => Complex.exp ((1 - q.1 : ℝ) * G' q.2) * q.2 ^ k) ?_ ?_ ?_ ?_
  · refine ContinuousOn.mul ?_ (continuousOn_snd.zpow₀ k fun q hq => Or.inl (hz0 _ hq.2))
    refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.mul ?_ ?_)
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    · exact hG'c.comp continuousOn_snd fun q hq => hq.2
  · intro s _ z hz
    exact mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (hz0 z hz))
  · intro z hz
    show Complex.exp ((1 - 0 : ℝ) * G' z) * z ^ k = f z
    rw [sub_zero, Complex.ofReal_one, one_mul, hG's ⟨z, hz⟩]
    exact hGf ⟨z, hz⟩
  · intro z hz
    show Complex.exp ((1 - 1 : ℝ) * G' z) * z ^ k = p z
    rw [sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, hpk z hz]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end Commutative

end OMA.H3mo

namespace OMA.H2mo
open Set Function
open Classical

/-- Elementary expansion of finite simplicial complexes. -/
def El (K K' : Finset (Finset ℕ)) : Prop :=
  (∀ s ∈ K, s.Nonempty) ∧ (∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K) ∧
  ∃ σ a, a ∈ σ ∧ (σ.erase a).Nonempty ∧ σ ∉ K ∧ σ.erase a ∉ K ∧
    (∀ t ⊆ σ, t.Nonempty → t ≠ σ → t ≠ σ.erase a → t ∈ K) ∧
    K' = insert σ (insert (σ.erase a) K)

/-- Simplicial complexes on a vertex type. -/
structure IsCx {V : Type} (K : Set (Finset V)) : Prop where
  ne : ∀ s ∈ K, s.Nonempty
  down : ∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K

/-- The code of a complex. -/
noncomputable def cod {V : Type} [Finite V] (f : V → ℕ) (K : Set (Finset V)) : Finset (Finset ℕ) :=
  (Set.toFinite ((fun s : Finset V => s.image f) '' K)).toFinset

lemma mem_cod {V : Type} [Finite V] {f : V → ℕ} {K : Set (Finset V)} {t : Finset ℕ} :
    t ∈ cod f K ↔ ∃ s ∈ K, s.image f = t := by
  simp [cod]

lemma mem_cod_image {V : Type} [Finite V] {f : V → ℕ} (hf : Injective f) {K : Set (Finset V)}
    {s : Finset V} : s.image f ∈ cod f K ↔ s ∈ K := by
  rw [mem_cod]
  constructor
  · rintro ⟨t, ht, h⟩
    rwa [← Finset.image_injective hf h]
  · exact fun h => ⟨s, h, rfl⟩

lemma tog_aux {V : Type} [Finite V] [DecidableEq V] {f : V → ℕ} (hf : Injective f) (a : V) {K' : Set (Finset V)}
    (hK' : IsCx K') : ∀ (n : ℕ) (K : Set (Finset V)), (K \ K').ncard = n → IsCx K → K' ⊆ K →
      (∀ s ∈ K, s ∉ K' → insert a s ∈ K) →
      (∀ s ∈ K, s ∉ K' → (s.erase a).Nonempty ∧ s.erase a ∉ K') →
      Relation.EqvGen El (cod f K') (cod f K) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hn hK hsub h1 h2
    by_cases hne : (K \ K').Nonempty
    swap
    · have h3 : K = K' := by
        apply Subset.antisymm _ hsub
        intro s hs
        by_contra h
        exact hne ⟨s, hs, h⟩
      rw [h3]
      exact Relation.EqvGen.refl _
    obtain ⟨s, ⟨hs, hs'⟩, hmax⟩ := Set.exists_max_image (K \ K') Finset.card (Set.toFinite _) hne
    have hup : ∀ u ∈ K, ∀ t ⊆ u, t.Nonempty → t ∉ K' → u ∉ K' := fun u _ t htu ht ht' hu =>
      ht' (hK'.down u hu t htu ht)
    have hin : ∀ u ∈ K, u ∉ K' → u.card = s.card → a ∈ u := by
      intro u hu hu' hc
      by_contra hau
      have h3 := hmax (insert a u) ⟨h1 u hu hu',
        hup _ (h1 u hu hu') u (Finset.subset_insert _ _) (hK.ne u hu) hu'⟩
      rw [Finset.card_insert_of_notMem hau] at h3
      omega
    have has : a ∈ s := hin s hs hs' rfl
    obtain ⟨hτn, hτ'⟩ := h2 s hs hs'
    have hτ : s.erase a ∈ K := hK.down s hs _ (Finset.erase_subset _ _) hτn
    have hcard : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one has
    have hsτ : s ≠ s.erase a := fun h => by
      have := Finset.notMem_erase a s
      rw [← h] at this
      exact this has
    -- cofaces
    have hco1 : ∀ u ∈ K, s ⊆ u → u = s := by
      intro u hu hsu
      have h3 := hmax u ⟨hu, hup u hu s hsu (hK.ne s hs) hs'⟩
      exact (Finset.eq_of_subset_of_card_le hsu h3).symm
    have hco2 : ∀ u ∈ K, s.erase a ⊆ u → u = s ∨ u = s.erase a := by
      intro u hu hsu
      have hu' := hup u hu _ hsu hτn hτ'
      have h3 : u.card ≤ s.card := hmax u ⟨hu, hu'⟩
      by_cases h4 : u.card = s.card
      · left
        apply hco1 u hu
        rw [← Finset.insert_erase has]
        exact Finset.insert_subset (hin u hu hu' h4) hsu
      · right
        exact (Finset.eq_of_subset_of_card_le hsu (by omega)).symm
    let K'' : Set (Finset V) := {u ∈ K | u ≠ s ∧ u ≠ s.erase a}
    have hK'' : IsCx K'' := by
      refine ⟨fun u hu => hK.ne u hu.1, fun u hu t htu ht => ⟨hK.down u hu.1 t htu ht, ?_, ?_⟩⟩
      · rintro rfl
        exact hu.2.1 (hco1 u hu.1 htu)
      · rintro rfl
        rcases hco2 u hu.1 htu with h | h
        · exact hu.2.1 h
        · exact hu.2.2 h
    have hsub' : K' ⊆ K'' := fun u hu => ⟨hsub hu, fun h => hs' (h ▸ hu), fun h => hτ' (h ▸ hu)⟩
    have hlt : (K'' \ K').ncard < n := by
      rw [← hn]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      refine ⟨fun u hu => ⟨hu.1.1, hu.2⟩, fun h => ?_⟩
      exact (h ⟨hs, hs'⟩).1.2.1 rfl
    have hstep : El (cod f K'') (cod f K) := by
      refine ⟨?_, ?_, s.image f, f a, Finset.mem_image_of_mem f has, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := mem_cod.mp ht
        exact (hK''.ne u hu).image f
      · intro t ht t' htt' ht'
        obtain ⟨u, hu, rfl⟩ := mem_cod.mp ht
        obtain ⟨u', hu', rfl⟩ := Finset.subset_image_iff.mp htt'
        exact mem_cod.mpr ⟨u', hK''.down u hu u' hu' (Finset.image_nonempty.mp ht'), rfl⟩
      · rw [← Finset.image_erase hf]
        exact hτn.image f
      · rw [mem_cod_image hf]
        exact fun h => h.2.1 rfl
      · rw [← Finset.image_erase hf, mem_cod_image hf]
        exact fun h => h.2.2 rfl
      · intro t ht ht' hts htτ
        obtain ⟨u, hu, rfl⟩ := Finset.subset_image_iff.mp ht
        rw [mem_cod_image hf]
        refine ⟨hK.down s hs u hu (Finset.image_nonempty.mp ht'), fun h => hts (by rw [h]),
          fun h => htτ (by rw [h, Finset.image_erase hf])⟩
      · ext t
        rw [Finset.mem_insert, Finset.mem_insert, ← Finset.image_erase hf]
        constructor
        · intro ht
          obtain ⟨u, hu, rfl⟩ := mem_cod.mp ht
          by_cases h3 : u = s
          · exact Or.inl (by rw [h3])
          by_cases h4 : u = s.erase a
          · exact Or.inr (Or.inl (by rw [h4]))
          · exact Or.inr (Or.inr (mem_cod.mpr ⟨u, ⟨hu, h3, h4⟩, rfl⟩))
        · rintro (rfl | rfl | ht)
          · exact mem_cod.mpr ⟨s, hs, rfl⟩
          · exact mem_cod.mpr ⟨_, hτ, rfl⟩
          · obtain ⟨u, hu, rfl⟩ := mem_cod.mp ht
            exact mem_cod.mpr ⟨u, hu.1, rfl⟩
    refine (ih _ hlt K'' rfl hK'' hsub' ?_ ?_).trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
    · intro u hu hu'
      refine ⟨h1 u hu.1 hu', fun h => ?_, fun h => ?_⟩
      · by_cases hau : a ∈ u
        · rw [Finset.insert_eq_of_mem hau] at h
          exact hu.2.1 h
        · exact hu.2.2 (by rw [← h, Finset.erase_insert hau])
      · have := Finset.mem_insert_self a u
        rw [h] at this
        exact Finset.notMem_erase a s this
    · exact fun u hu hu' => h2 u hu.1 hu'

/-- Simple equivalence of complexes on the same vertex type. -/
def SE0 {V : Type} [Finite V] (K L : Set (Finset V)) : Prop :=
  ∀ f : V → ℕ, Injective f → Relation.EqvGen El (cod f K) (cod f L)

/-- Collapse by switching one vertex. -/
lemma tog {V : Type} [Finite V] [DecidableEq V] (a : V) {K K' : Set (Finset V)} (hK : IsCx K) (hK' : IsCx K')
    (hsub : K' ⊆ K) (h1 : ∀ s ∈ K, s ∉ K' → insert a s ∈ K)
    (h2 : ∀ s ∈ K, s ∉ K' → (s.erase a).Nonempty ∧ s.erase a ∉ K') : SE0 K' K :=
  fun _ hf => tog_aux hf a hK' _ K rfl hK hsub h1 h2

lemma SE0.trans {V : Type} [Finite V] {K L M : Set (Finset V)} (h : SE0 K L) (h' : SE0 L M) :
    SE0 K M := fun f hf => (h f hf).trans _ _ _ (h' f hf)

lemma SE0.refl {V : Type} [Finite V] (K : Set (Finset V)) : SE0 K K :=
  fun _ _ => Relation.EqvGen.refl _

/-- Removal of dominated vertices. -/
lemma vr {V : Type} [Finite V] [DecidableEq V] {D : Set (Finset V)} (hD : IsCx D) (P : Finset V → Prop) (a : V → V)
    (hP : ∀ s t, s ⊆ t → P s → P t) (S : Finset V) :
    (∀ b ∈ S, ∀ s, P s → P (s.erase (a b))) → (∀ b ∈ S, a b ∉ S) →
    (∀ b ∈ S, ∀ s ∈ D, b ∈ s → P s → insert (a b) s ∈ D) →
    IsCx {s ∈ D | P s → ∀ b ∈ S, b ∉ s} ∧ SE0 {s ∈ D | P s → ∀ b ∈ S, b ∉ s} D := by
  have hcx : ∀ S : Finset V, IsCx {s ∈ D | P s → ∀ b ∈ S, b ∉ s} := fun S =>
    ⟨fun s hs => hD.ne s hs.1, fun s hs t hts ht =>
      ⟨hD.down s hs.1 t hts ht, fun hPt b hb hbt => hs.2 (hP t s hts hPt) b hb (hts hbt)⟩⟩
  intro hPa haS ha
  refine ⟨hcx S, ?_⟩
  have key : ∀ T ⊆ S, SE0 {s ∈ D | P s → ∀ b ∈ T, b ∉ s} D := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have h1 : {s ∈ D | P s → ∀ b ∈ (∅ : Finset V), b ∉ s} = D := by
        ext s; simp
      rw [h1]
      exact SE0.refl _
    | insert b T hbT ih =>
      intro hTS
      have hTS' : T ⊆ S := (Finset.subset_insert b T).trans hTS
      have hbS : b ∈ S := hTS (Finset.mem_insert_self _ _)
      refine SE0.trans (tog (a b) (hcx T) (hcx (insert b T)) ?_ ?_ ?_) (ih hTS')
      · exact fun s hs => ⟨hs.1, fun hPs c hc => hs.2 hPs c (Finset.mem_insert_of_mem hc)⟩
      · intro s hs hs'
        have h1 : P s ∧ b ∈ s := by
          by_contra h
          refine hs' ⟨hs.1, fun hPs c hc => ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact fun hcs => h ⟨hPs, hcs⟩
          · exact hs.2 hPs c hc
        refine ⟨ha b hbS s hs.1 h1.2 h1.1, fun _ c hc hcs => ?_⟩
        rcases Finset.mem_insert.mp hcs with rfl | hcs
        · exact haS b hbS (hTS' hc)
        · exact hs.2 h1.1 c hc hcs
      · intro s hs hs'
        have h1 : P s ∧ b ∈ s := by
          by_contra h
          refine hs' ⟨hs.1, fun hPs c hc => ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact fun hcs => h ⟨hPs, hcs⟩
          · exact hs.2 hPs c hc
        have h2 : b ≠ a b := fun h => haS b hbS (h ▸ hbS)
        have h3 : b ∈ s.erase (a b) := Finset.mem_erase.mpr ⟨h2, h1.2⟩
        exact ⟨⟨b, h3⟩, fun h => h.2 (hPa b hbS s h1.1) b (Finset.mem_insert_self _ _) h3⟩
  exact key S subset_rfl

lemma rename_disj {V : Type} [Finite V] {K : Set (Finset V)} (hK : IsCx K) {f g : V → ℕ}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ x y, f x ≠ g y) :
    Relation.EqvGen El (cod f K) (cod g K) := by
  have hh : Injective (Sum.elim f g) := hf.sumElim hg hfg
  let D : Set (Finset (V ⊕ V)) := {s | s.image (Sum.elim id id) ∈ K}
  have hD : IsCx D := ⟨fun s hs => Finset.image_nonempty.mp (hK.ne _ hs), fun s hs t hts ht =>
    hK.down _ hs _ (Finset.image_subset_image hts) (ht.image _)⟩
  have hfin : Fintype V := Fintype.ofFinite V
  have hins : ∀ (x y : V ⊕ V) (s : Finset (V ⊕ V)), y ∈ s →
      Sum.elim id id x = (Sum.elim id id y : V) → s ∈ D → insert x s ∈ D := by
    intro x y s hy hxy hs
    show (insert x s).image (Sum.elim id id) ∈ K
    rw [Finset.image_insert, hxy, Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ hy)]
    exact hs
  have h1 := (vr hD (fun _ => True) (Sum.elim Sum.inr Sum.inl) (fun _ _ _ _ => trivial)
    (Finset.univ.image Sum.inr) (fun _ _ _ _ => trivial) (by
      intro b hb
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hb
      simp) (by
      intro b hb s hs hbs _
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hb
      exact hins (Sum.inl x) (Sum.inr x) s hbs rfl hs)).2 _ hh
  have h2 := (vr hD (fun _ => True) (Sum.elim Sum.inr Sum.inl) (fun _ _ _ _ => trivial)
    (Finset.univ.image Sum.inl) (fun _ _ _ _ => trivial) (by
      intro b hb
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hb
      simp) (by
      intro b hb s hs hbs _
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hb
      exact hins (Sum.inr x) (Sum.inl x) s hbs rfl hs)).2 _ hh
  have h3 : cod (Sum.elim f g) {s ∈ D | True → ∀ b ∈ Finset.univ.image (Sum.inr : V → V ⊕ V), b ∉ s}
      = cod f K := by
    ext t
    rw [mem_cod, mem_cod]
    constructor
    · rintro ⟨s, ⟨hs, hs'⟩, rfl⟩
      refine ⟨_, hs, ?_⟩
      rw [Finset.image_image]
      apply Finset.image_congr
      rintro (x | x) hx
      · rfl
      · exact absurd hx (hs' trivial _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.image Sum.inl, ⟨?_, ?_⟩, ?_⟩
      · show (s.image Sum.inl).image (Sum.elim id id) ∈ K
        rw [Finset.image_image]
        have : (Sum.elim id id ∘ Sum.inl : V → V) = id := rfl
        rwa [this, Finset.image_id]
      · intro _ b hb hbs
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hb
        simp at hbs
      · rw [Finset.image_image]; rfl
  have h4 : cod (Sum.elim f g) {s ∈ D | True → ∀ b ∈ Finset.univ.image (Sum.inl : V → V ⊕ V), b ∉ s}
      = cod g K := by
    ext t
    rw [mem_cod, mem_cod]
    constructor
    · rintro ⟨s, ⟨hs, hs'⟩, rfl⟩
      refine ⟨_, hs, ?_⟩
      rw [Finset.image_image]
      apply Finset.image_congr
      rintro (x | x) hx
      · exact absurd hx (hs' trivial _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      · rfl
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.image Sum.inr, ⟨?_, ?_⟩, ?_⟩
      · show (s.image Sum.inr).image (Sum.elim id id) ∈ K
        rw [Finset.image_image]
        have : (Sum.elim id id ∘ Sum.inr : V → V) = id := rfl
        rwa [this, Finset.image_id]
      · intro _ b hb hbs
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hb
        simp at hbs
      · rw [Finset.image_image]; rfl
  rw [h3] at h1
  rw [h4] at h2
  exact h1.trans _ _ _ (h2.symm _ _)

lemma rename {V : Type} [Finite V] {K : Set (Finset V)} (hK : IsCx K) {f g : V → ℕ}
    (hf : Injective f) (hg : Injective g) : Relation.EqvGen El (cod f K) (cod g K) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ x, f x < N ∧ g x < N := by
    have hfin : Fintype V := Fintype.ofFinite V
    refine ⟨(Finset.univ.sup f) + (Finset.univ.sup g) + 1, fun x => ⟨?_, ?_⟩⟩
    · have := Finset.le_sup (f := f) (Finset.mem_univ x); omega
    · have := Finset.le_sup (f := g) (Finset.mem_univ x); omega
  have hh : Injective fun x => f x + N := fun x y h => hf (Nat.add_right_cancel h)
  exact (rename_disj hK hf hh fun x y h => by have := (hN x).1; omega).trans _ _ _
    (rename_disj hK hh hg fun x y h => by have := (hN y).2; omega)

/-- Simple equivalence of finite complexes. -/
def SE {V W : Type} [Finite V] [Finite W] (K : Set (Finset V)) (L : Set (Finset W)) : Prop :=
  ∀ (f : V → ℕ) (g : W → ℕ), Injective f → Injective g → Relation.EqvGen El (cod f K) (cod g L)

lemma exists_inj (V : Type) [Finite V] : ∃ f : V → ℕ, Injective f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  exact ⟨fun x => (e x).1, fun x y h => e.injective (Fin.ext h)⟩

variable {V W U : Type} [Finite V] [Finite W] [Finite U]

lemma SE0.se {K L : Set (Finset V)} (h : SE0 K L) (hL : IsCx L) : SE K L :=
  fun f _ hf hg => (h f hf).trans _ _ _ (rename hL hf hg)

lemma SE.refl {K : Set (Finset V)} (hK : IsCx K) : SE K K := (SE0.refl K).se hK

lemma SE.symm {K : Set (Finset V)} {L : Set (Finset W)} (h : SE K L) : SE L K :=
  fun f g hf hg => (h g f hg hf).symm _ _

lemma SE.trans {K : Set (Finset V)} {L : Set (Finset W)} {M : Set (Finset U)} (h : SE K L)
    (h' : SE L M) : SE K M := by
  obtain ⟨e, he⟩ := exists_inj W
  exact fun f g hf hg => (h f e hf he).trans _ _ _ (h' e g he hg)

/-- Injective images. -/
lemma se_image {K : Set (Finset V)} (hK : IsCx K) {j : V → W} (hj : Injective j)
    {L : Set (Finset W)} (hL : ∀ t, t ∈ L ↔ ∃ s ∈ K, s.image j = t) : SE K L := by
  intro f g hf hg
  have h1 : cod g L = cod (g ∘ j) K := by
    ext t
    rw [mem_cod, mem_cod]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (hL s).mp hs
      exact ⟨u, hu, by rw [Finset.image_image]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.image j, (hL _).mpr ⟨u, hu, rfl⟩, by rw [Finset.image_image]⟩
  rw [h1]
  exact rename hK hf (hg.comp hj)

/-- The one point complex. -/
def Pt : Set (Finset Unit) := {{()}}

lemma isCx_singleton (x : V) : IsCx ({{x}} : Set (Finset V)) := by
  refine ⟨?_, ?_⟩
  · rintro s rfl
    exact Finset.singleton_nonempty x
  · rintro s rfl t ht hne
    rcases Finset.subset_singleton_iff.mp ht with h | h
    · exact absurd hne (by rw [h]; exact Finset.not_nonempty_empty)
    · exact h

lemma se_singleton (x : V) (y : W) : SE ({{x}} : Set (Finset V)) ({{y}} : Set (Finset W)) := by
  have h : ∀ (z : V), SE Pt ({{z}} : Set (Finset V)) := fun z =>
    se_image (isCx_singleton ()) (j := fun _ => z) (fun _ _ _ => rfl) fun t => by
      simp [Pt, eq_comm]
  have h' : SE Pt ({{y}} : Set (Finset W)) :=
    se_image (isCx_singleton ()) (j := fun _ => y) (fun _ _ _ => rfl) fun t => by
      simp [Pt, eq_comm]
  exact (h x).symm.trans h'

/-- Complexes which are equivalent to a point. -/
def Tr (K : Set (Finset V)) : Prop := SE K Pt

/-- A cone is trivial. -/
lemma tr_cone [DecidableEq V] {K : Set (Finset V)} (hK : IsCx K) (a : V) (ha : {a} ∈ K)
    (h : ∀ s ∈ K, insert a s ∈ K) : Tr K := by
  have h1 : SE0 ({{a}} : Set (Finset V)) K := by
    refine tog a hK (isCx_singleton a) (fun s hs => by rw [mem_singleton_iff.mp hs]; exact ha)
      (fun s hs _ => h s hs) fun s hs hs' => ?_
    refine ⟨?_, fun h2 => ?_⟩
    · rw [Finset.nonempty_iff_ne_empty]
      intro h2
      apply hs'
      rcases (Finset.erase_eq_empty_iff s a).mp h2 with h3 | h3
      · exact absurd (hK.ne s hs) (by rw [h3]; exact Finset.not_nonempty_empty)
      · exact h3
    · have h3 : a ∈ s.erase a := by rw [mem_singleton_iff.mp h2]; exact Finset.mem_singleton_self a
      exact Finset.notMem_erase a s h3
  exact (h1.se hK).symm.trans (se_singleton a ())

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical

/-- Vertices of a mapping cone: old vertices, vertices of the cylinder, apexes. -/
inductive Vx (V W I : Type) : Type
  | old (a : V) : Vx V W I
  | cyl (w : W) : Vx V W I
  | apx (i : I) : Vx V W I

namespace Vx
variable {V W I : Type}

def toSum : Vx V W I → V ⊕ W ⊕ I
  | old a => Sum.inl a
  | cyl w => Sum.inr (Sum.inl w)
  | apx i => Sum.inr (Sum.inr i)

lemma toSum_inj : Injective (toSum : Vx V W I → V ⊕ W ⊕ I) := by
  rintro (a | a | a) (b | b | b) h <;> simp_all [toSum]

instance [Finite V] [Finite W] [Finite I] : Finite (Vx V W I) := Finite.of_injective _ toSum_inj

def map {V' W' I' : Type} (j₁ : V → V') (j₂ : W → W') (j₃ : I → I') : Vx V W I → Vx V' W' I'
  | old a => old (j₁ a)
  | cyl w => cyl (j₂ w)
  | apx i => apx (j₃ i)

lemma map_inj {V' W' I' : Type} {j₁ : V → V'} {j₂ : W → W'} {j₃ : I → I'} (h₁ : Injective j₁)
    (h₂ : Injective j₂) (h₃ : Injective j₃) : Injective (map j₁ j₂ j₃) := by
  rintro (a | a | a) (b | b | b) h <;> simp only [map, reduceCtorEq, old.injEq, cyl.injEq, apx.injEq] at h ⊢
  · exact h₁ h
  · exact h₂ h
  · exact h₃ h

/-- Old vertices of a simplex. -/
noncomputable def po (s : Finset (Vx V W I)) : Finset V :=
  s.biUnion fun x => match x with
    | old a => {a}
    | cyl _ => ∅
    | apx _ => ∅

/-- Cylinder vertices of a simplex. -/
noncomputable def pc (s : Finset (Vx V W I)) : Finset W :=
  s.biUnion fun x => match x with
    | old _ => ∅
    | cyl w => {w}
    | apx _ => ∅

lemma mem_po {s : Finset (Vx V W I)} {a : V} : a ∈ po s ↔ old a ∈ s := by
  constructor
  · intro h
    obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp h
    rcases x with b | b | b
    · rw [Finset.mem_singleton.mp hax]; exact hx
    · simp at hax
    · simp at hax
  · intro h
    exact Finset.mem_biUnion.mpr ⟨old a, h, Finset.mem_singleton_self a⟩

lemma mem_pc {s : Finset (Vx V W I)} {w : W} : w ∈ pc s ↔ cyl w ∈ s := by
  constructor
  · intro h
    obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp h
    rcases x with b | b | b
    · simp at hax
    · rw [Finset.mem_singleton.mp hax]; exact hx
    · simp at hax
  · intro h
    exact Finset.mem_biUnion.mpr ⟨cyl w, h, Finset.mem_singleton_self w⟩

lemma po_mono {s t : Finset (Vx V W I)} (h : s ⊆ t) : po s ⊆ po t :=
  fun _ ha => mem_po.mpr (h (mem_po.mp ha))

lemma pc_mono {s t : Finset (Vx V W I)} (h : s ⊆ t) : pc s ⊆ pc t :=
  fun _ ha => mem_pc.mpr (h (mem_pc.mp ha))

lemma po_insert_old (a : V) (s : Finset (Vx V W I)) : po (insert (old a) s) = insert a (po s) := by
  ext x; simp [mem_po]

lemma po_insert_cyl (w : W) (s : Finset (Vx V W I)) : po (insert (cyl w) s) = po s := by
  ext x; simp [mem_po]

lemma po_insert_apx (i : I) (s : Finset (Vx V W I)) : po (insert (apx i) s) = po s := by
  ext x; simp [mem_po]

lemma pc_insert_old (a : V) (s : Finset (Vx V W I)) : pc (insert (old a) s) = pc s := by
  ext x; simp [mem_pc]

lemma pc_insert_cyl (w : W) (s : Finset (Vx V W I)) : pc (insert (cyl w) s) = insert w (pc s) := by
  ext x; simp [mem_pc]

lemma pc_insert_apx (i : I) (s : Finset (Vx V W I)) : pc (insert (apx i) s) = pc s := by
  ext x; simp [mem_pc]

lemma po_erase_old (a : V) (s : Finset (Vx V W I)) : po (s.erase (old a)) = (po s).erase a := by
  ext x; simp [mem_po]

lemma pc_erase_old (a : V) (s : Finset (Vx V W I)) : pc (s.erase (old a)) = pc s := by
  ext x; simp [mem_pc]

lemma pc_erase_cyl (w : W) (s : Finset (Vx V W I)) : pc (s.erase (cyl w)) = (pc s).erase w := by
  ext x; simp [mem_pc]

lemma nonempty_iff {s : Finset (Vx V W I)} :
    s.Nonempty ↔ (po s).Nonempty ∨ (pc s).Nonempty ∨ ∃ i, apx i ∈ s := by
  constructor
  · rintro ⟨a | a | a, h⟩
    · exact Or.inl ⟨a, mem_po.mpr h⟩
    · exact Or.inr (Or.inl ⟨a, mem_pc.mpr h⟩)
    · exact Or.inr (Or.inr ⟨a, h⟩)
  · rintro (⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩)
    · exact ⟨_, mem_po.mp h⟩
    · exact ⟨_, mem_pc.mp h⟩
    · exact ⟨_, h⟩

end Vx

open Vx

variable {V W I : Type}

/-- The complex `K` with cones attached along `φ : L → K`; there is one apex for each value
of `g`. -/
def Cn (K : Set (Finset V)) (L : Set (Finset W)) (φ : W → V) (g : W → I) :
    Set (Finset (Vx V W I)) :=
  {s | s.Nonempty ∧ (pc s = ∅ ∨ pc s ∈ L) ∧
    (∀ i, apx i ∈ s → po s = ∅ ∧ (∀ w ∈ pc s, g w = i) ∧ ∀ j, apx j ∈ s → j = i) ∧
    ((∀ i, apx i ∉ s) → po s ∪ (pc s).image φ ∈ K)}

/-- Simplicial maps. -/
def Smp (L : Set (Finset W)) (K : Set (Finset V)) (φ : W → V) : Prop := ∀ β ∈ L, β.image φ ∈ K

variable {K : Set (Finset V)} {L : Set (Finset W)} {φ : W → V} {g : W → I}

lemma isCx_cn (hK : IsCx K) (hL : IsCx L) (hφ : Smp L K φ) : IsCx (Cn K L φ g) := by
  refine ⟨fun s hs => hs.1, ?_⟩
  rintro s ⟨-, h1, h2, h3⟩ t hts ht
  have hpc : pc t = ∅ ∨ pc t ∈ L := by
    rcases (pc t).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · right
      rcases h1 with h1 | h1
      · obtain ⟨x, hx⟩ := h
        have := pc_mono hts hx
        rw [h1] at this
        simp at this
      · exact hL.down _ h1 _ (pc_mono hts) h
  refine ⟨ht, hpc, fun i hi => ?_, fun hn => ?_⟩
  · obtain ⟨h4, h5, h6⟩ := h2 i (hts hi)
    refine ⟨?_, fun w hw => h5 w (pc_mono hts hw), fun j hj => h6 j (hts hj)⟩
    exact Finset.subset_empty.mp (h4 ▸ po_mono hts)
  · by_cases h4 : ∃ i, apx i ∈ s
    · obtain ⟨i, hi⟩ := h4
      have h5 : po t = ∅ := Finset.subset_empty.mp ((h2 i hi).1 ▸ po_mono hts)
      rw [h5, Finset.empty_union]
      rcases hpc with h6 | h6
      · exfalso
        rcases nonempty_iff.mp ht with h7 | h7 | ⟨j, hj⟩
        · rw [h5] at h7; simp at h7
        · rw [h6] at h7; simp at h7
        · exact hn j hj
      · exact hφ _ h6
    · push Not at h4
      refine hK.down _ (h3 h4) _ (Finset.union_subset_union (po_mono hts)
        (Finset.image_subset_image (pc_mono hts))) ?_
      rcases nonempty_iff.mp ht with h7 | h7 | ⟨j, hj⟩
      · exact h7.mono Finset.subset_union_left
      · exact (h7.image φ).mono Finset.subset_union_right
      · exact absurd hj (hn j)

variable [Finite V] [Finite W] [Finite I]

/-- Change of the source by an elementary expansion. -/
lemma cn_step (hK : IsCx K) (hL : IsCx L) {L' : Set (Finset W)} (hL' : IsCx L') (hφ : Smp L' K φ)
    {s₀ : Finset W} {a₀ : W} (ha : a₀ ∈ s₀) (hτ : (s₀.erase a₀).Nonempty) (hs₀ : s₀ ∉ L)
    (hτ₀ : s₀.erase a₀ ∉ L) (hLL' : L' = insert s₀ (insert (s₀.erase a₀) L))
    (hg : ∀ x ∈ s₀, ∀ y ∈ s₀, g x = g y) : SE0 (Cn K L φ g) (Cn K L' φ g) := by
  have hmem : ∀ t, t ∈ L' ↔ t = s₀ ∨ t = s₀.erase a₀ ∨ t ∈ L := by
    intro t; rw [hLL']; simp only [Set.mem_insert_iff]
  have hsub : ∀ t ∈ L, t ∈ L' := fun t ht => (hmem t).mpr (Or.inr (Or.inr ht))
  have hsτ : ¬ s₀ ⊆ s₀.erase a₀ := fun h => Finset.notMem_erase a₀ s₀ (h ha)
  have hup1 : ∀ s t : Finset (Vx V W I), t ⊆ s → pc s ∈ L' → pc t = s₀ → pc s = s₀ := by
    intro s t hts hs ht
    have h1 := pc_mono hts
    rw [ht] at h1
    rcases (hmem _).mp hs with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 hsτ
    · exact absurd (hL.down _ h _ h1 ⟨a₀, ha⟩) hs₀
  have hup2 : ∀ s t : Finset (Vx V W I), t ⊆ s → pc s ∈ L' → pc t = s₀.erase a₀ →
      pc s = s₀ ∨ pc s = s₀.erase a₀ := by
    intro s t hts hs ht
    have h1 := pc_mono hts
    rw [ht] at h1
    rcases (hmem _).mp hs with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hL.down _ h _ h1 hτ) hτ₀
  have hD1 : IsCx (Cn K L' φ g) := isCx_cn hK hL' hφ
  have hpcL : ∀ s ∈ Cn K L' φ g, ∀ t ⊆ s, (pc t).Nonempty → pc s ∈ L' := by
    intro s hs t hts ⟨x, hx⟩
    rcases hs.2.1 with h | h
    · have := pc_mono hts hx
      rw [h] at this; simp at this
    · exact h
  let Q : Finset (Vx V W I) → Prop := fun s => (∃ i, apx i ∈ s) ∧ (pc s = s₀ ∨ pc s = s₀.erase a₀)
  let D2 : Set (Finset (Vx V W I)) := {s ∈ Cn K L' φ g | ¬ Q s}
  have hD2 : IsCx D2 := by
    refine ⟨fun s hs => hD1.ne s hs.1, fun s hs t hts ht => ⟨hD1.down s hs.1 t hts ht, ?_⟩⟩
    rintro ⟨⟨i, hi⟩, h⟩
    refine hs.2 ⟨⟨i, hts hi⟩, ?_⟩
    rcases h with h | h
    · exact Or.inl (hup1 s t hts (hpcL s hs.1 t hts (by rw [h]; exact ⟨a₀, ha⟩)) h)
    · exact hup2 s t hts (hpcL s hs.1 t hts (by rw [h]; exact hτ)) h
  let D3 : Set (Finset (Vx V W I)) := {s ∈ D2 | pc s ≠ s₀}
  have hD3 : IsCx D3 := by
    refine ⟨fun s hs => hD2.ne s hs.1, fun s hs t hts ht => ⟨hD2.down s hs.1 t hts ht, fun h => ?_⟩⟩
    exact hs.2 (hup1 s t hts (hpcL s hs.1.1 t hts (by rw [h]; exact ⟨a₀, ha⟩)) h)
  have hφL : Smp L K φ := fun β hβ => hφ β (hsub β hβ)
  have hD4 : IsCx (Cn K L φ g) := isCx_cn hK hL hφL
  have hD43 : ∀ s, s ∈ Cn K L φ g ↔ s ∈ D3 ∧ pc s ≠ s₀.erase a₀ := by
    intro s
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h5 : pc s ≠ s₀ := by
        rcases h2 with h2 | h2
        · rw [h2]; rintro rfl; simp at ha
        · exact fun h => hs₀ (h ▸ h2)
      have h6 : pc s ≠ s₀.erase a₀ := by
        rcases h2 with h2 | h2
        · rw [h2]; intro h; rw [← h] at hτ; simp at hτ
        · exact fun h => hτ₀ (h ▸ h2)
      exact ⟨⟨⟨⟨h1, h2.imp_right (hsub _), h3, h4⟩, fun h => h.2.elim h5 h6⟩, h5⟩, h6⟩
    · rintro ⟨⟨⟨⟨h1, h2, h3, h4⟩, -⟩, h5⟩, h6⟩
      refine ⟨h1, h2.imp_right fun h => ?_, h3, h4⟩
      rcases (hmem _).mp h with h | h | h
      · exact absurd h h5
      · exact absurd h h6
      · exact h
  -- the three collapses
  have c1 : SE0 D2 (Cn K L' φ g) := by
    refine tog (cyl a₀) hD1 hD2 (fun s hs => hs.1) ?_ ?_
    · intro s hs hs'
      have hQ : Q s := by by_contra h; exact hs' ⟨hs, h⟩
      obtain ⟨⟨i, hi⟩, h⟩ := hQ
      have h1 : insert a₀ (pc s) = s₀ := by
        rcases h with h | h
        · rw [h, Finset.insert_eq_of_mem ha]
        · rw [h, Finset.insert_erase ha]
      obtain ⟨h2, h3, h4⟩ := hs.2.2.1 i hi
      refine ⟨Finset.insert_nonempty _ _, Or.inr ?_, ?_, fun hn => absurd (Finset.mem_insert_of_mem hi) (hn i)⟩
      · rw [pc_insert_cyl, h1]
        exact (hmem _).mpr (Or.inl rfl)
      · intro j hj
        have hj' : apx j ∈ s := by simpa using hj
        obtain rfl := h4 j hj'
        rw [po_insert_cyl, pc_insert_cyl]
        refine ⟨h2, fun w hw => ?_, fun k hk => h4 k (by simpa using hk)⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · obtain ⟨x, hx⟩ := hτ
          have hx' : x ∈ pc s := by
            rcases h with h | h
            · rw [h]; exact Finset.mem_of_mem_erase hx
            · rw [h]; exact hx
          rw [hg w ha x (Finset.mem_of_mem_erase hx)]
          exact h3 x hx'
        · exact h3 w hw
    · intro s hs hs'
      have hQ : Q s := by by_contra h; exact hs' ⟨hs, h⟩
      obtain ⟨⟨i, hi⟩, h⟩ := hQ
      have h1 : apx i ∈ s.erase (cyl a₀) := Finset.mem_erase.mpr ⟨by simp, hi⟩
      refine ⟨⟨_, h1⟩, fun h2 => h2.2 ⟨⟨i, h1⟩, Or.inr ?_⟩⟩
      rw [pc_erase_cyl]
      rcases h with h | h
      · rw [h]
      · rw [h, Finset.erase_idem]
  have c2 : SE0 D3 D2 := by
    refine tog (old (φ a₀)) hD2 hD3 (fun s hs => hs.1) ?_ ?_
    · intro s hs hs'
      have h : pc s = s₀ := by by_contra h; exact hs' ⟨hs, h⟩
      have hn : ∀ i, apx i ∉ s := fun i hi => hs.2 ⟨⟨i, hi⟩, Or.inl h⟩
      have hn' : ∀ i, apx i ∉ insert (old (φ a₀)) s := fun i hi => hn i (by simpa using hi)
      refine ⟨⟨Finset.insert_nonempty _ _, ?_, fun i hi => absurd hi (hn' i), fun _ => ?_⟩,
        fun hQ => ?_⟩
      · rw [pc_insert_old]; exact hs.1.2.1
      · rw [pc_insert_old, po_insert_old, Finset.insert_union, Finset.insert_eq_of_mem]
        · exact hs.1.2.2.2 hn
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (by rw [h]; exact ha))
      · obtain ⟨i, hi⟩ := hQ.1
        exact hn' i hi
    · intro s hs hs'
      have h : pc s = s₀ := by by_contra h; exact hs' ⟨hs, h⟩
      refine ⟨⟨cyl a₀, Finset.mem_erase.mpr ⟨by simp, mem_pc.mp (by rw [h]; exact ha)⟩⟩, fun h2 => ?_⟩
      exact h2.2 (by rw [pc_erase_old]; exact h)
  have c3 : SE0 (Cn K L φ g) D3 := by
    obtain ⟨t₀, ht₀⟩ := hτ
    refine tog (old (φ t₀)) hD3 hD4 (fun s hs => ((hD43 s).mp hs).1) ?_ ?_
    · intro s hs hs'
      have h : pc s = s₀.erase a₀ := by by_contra h; exact hs' ((hD43 s).mpr ⟨hs, h⟩)
      have hn : ∀ i, apx i ∉ s := fun i hi => hs.1.2 ⟨⟨i, hi⟩, Or.inr h⟩
      have hn' : ∀ i, apx i ∉ insert (old (φ t₀)) s := fun i hi => hn i (by simpa using hi)
      refine ⟨⟨⟨Finset.insert_nonempty _ _, ?_, fun i hi => absurd hi (hn' i), fun _ => ?_⟩,
        fun hQ => ?_⟩, ?_⟩
      · rw [pc_insert_old]; exact hs.1.1.2.1
      · rw [pc_insert_old, po_insert_old, Finset.insert_union, Finset.insert_eq_of_mem]
        · exact hs.1.1.2.2.2 hn
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (by rw [h]; exact ht₀))
      · obtain ⟨i, hi⟩ := hQ.1
        exact hn' i hi
      · rw [pc_insert_old]; exact hs.2
    · intro s hs hs'
      have h : pc s = s₀.erase a₀ := by by_contra h; exact hs' ((hD43 s).mpr ⟨hs, h⟩)
      refine ⟨⟨cyl t₀, Finset.mem_erase.mpr ⟨by simp, mem_pc.mp (by rw [h]; exact ht₀)⟩⟩, fun h2 => ?_⟩
      exact ((hD43 _).mp h2).2 (by rw [pc_erase_old]; exact h)
  exact (c3.trans c2).trans c1

/-- Change of the target by a collapse. -/
lemma cn_target {K₁ : Set (Finset V)} (hK : IsCx K) (hK₁ : IsCx K₁) (hL : IsCx L)
    (hφ : Smp L K φ) (a : V) (hsub : K ⊆ K₁) (h1 : ∀ s ∈ K₁, s ∉ K → insert a s ∈ K₁)
    (h2 : ∀ s ∈ K₁, s ∉ K → (s.erase a).Nonempty ∧ s.erase a ∉ K) :
    SE0 (Cn K L φ g) (Cn K₁ L φ g) := by
  have hφ₁ : Smp L K₁ φ := fun β hβ => hsub (hφ β hβ)
  have key : ∀ s ∈ Cn K₁ L φ g, s ∉ Cn K L φ g → (∀ i, apx i ∉ s) ∧ po s ∪ (pc s).image φ ∉ K := by
    rintro s ⟨h3, h4, h5, h6⟩ hs'
    have h7 : ∀ i, apx i ∉ s := by
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact hs' ⟨h3, h4, h5, fun hn => absurd hi (hn i)⟩
    exact ⟨h7, fun h => hs' ⟨h3, h4, h5, fun _ => h⟩⟩
  refine tog (old a) (isCx_cn hK₁ hL hφ₁) (isCx_cn hK hL hφ)
    (fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, fun h => hsub (hs.2.2.2 h)⟩) ?_ ?_
  · intro s hs hs'
    obtain ⟨hn, h3⟩ := key s hs hs'
    have hn' : ∀ i, apx i ∉ insert (old a) s := fun i hi => hn i (by simpa using hi)
    refine ⟨Finset.insert_nonempty _ _, ?_, fun i hi => absurd hi (hn' i), fun _ => ?_⟩
    · rw [pc_insert_old]; exact hs.2.1
    · rw [pc_insert_old, po_insert_old, Finset.insert_union]
      exact h1 _ (hs.2.2.2 hn) h3
  · intro s hs hs'
    obtain ⟨hn, h3⟩ := key s hs hs'
    obtain ⟨h4, h5⟩ := h2 _ (hs.2.2.2 hn) h3
    have h6 : (po s).erase a ∪ (pc s).image φ ∉ K ∧ ((po s).erase a ∪ (pc s).image φ).Nonempty := by
      by_cases h7 : a ∈ (pc s).image φ
      · have h8 : (po s).erase a ∪ (pc s).image φ = po s ∪ (pc s).image φ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (h | h)
            · exact Or.inl h.2
            · exact Or.inr h
          · rintro (h | h)
            · by_cases hx : x = a
              · exact Or.inr (hx ▸ h7)
              · exact Or.inl ⟨hx, h⟩
            · exact Or.inr h
        rw [h8]
        exact ⟨h3, h4.mono (Finset.erase_subset _ _)⟩
      · have h8 : (po s).erase a ∪ (pc s).image φ = (po s ∪ (pc s).image φ).erase a := by
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem h7]
        rw [h8]
        exact ⟨h5, h4⟩
    refine ⟨?_, fun h => ?_⟩
    · rw [nonempty_iff, po_erase_old, pc_erase_old]
      obtain ⟨x, hx⟩ := h6.2
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl ⟨x, h⟩
      · obtain ⟨w, hw, -⟩ := Finset.mem_image.mp h
        exact Or.inr (Or.inl ⟨w, hw⟩)
    · have h7 := h.2.2.2 fun i hi => hn i (Finset.mem_of_mem_erase hi)
      rw [po_erase_old, pc_erase_old] at h7
      exact h6.1 h7

/-- The cylinder. -/
def Cy (K : Set (Finset V)) (L : Set (Finset W)) (φ : W → V) (g : W → I) :
    Set (Finset (Vx V W I)) := {s ∈ Cn K L φ g | ∀ i, apx i ∉ s}

lemma isCx_cy (hK : IsCx K) (hL : IsCx L) (hφ : Smp L K φ) : IsCx (Cy K L φ g) :=
  ⟨fun s hs => hs.1.1, fun s hs t hts ht => ⟨(isCx_cn hK hL hφ).down s hs.1 t hts ht,
    fun i hi => hs.2 i (hts hi)⟩⟩

lemma mem_cy {s : Finset (Vx V W I)} : s ∈ Cy K L φ g ↔ s.Nonempty ∧ (pc s = ∅ ∨ pc s ∈ L) ∧
    (∀ i, apx i ∉ s) ∧ po s ∪ (pc s).image φ ∈ K := by
  constructor
  · rintro ⟨⟨h1, h2, -, h4⟩, h5⟩
    exact ⟨h1, h2, h5, h4 h5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, fun i hi => absurd hi (h3 i), fun _ => h4⟩, h3⟩

lemma se_cy (hK : IsCx K) (hL : IsCx L) (hφ : Smp L K φ) : SE K (Cy K L φ g) := by
  have hfin : Fintype W := Fintype.ofFinite W
  have hD := isCx_cy (g := g) hK hL hφ
  have h1 := vr hD (fun _ => True) (fun x => match x with
      | old a => old a
      | cyl w => old (φ w)
      | apx i => apx i) (fun _ _ _ _ => trivial) (Finset.univ.image cyl)
    (fun _ _ _ _ => trivial) (by
      intro b hb
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      simp) (by
      intro b hb s hs hbs _
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨-, h2, h3, h4⟩ := mem_cy.mp hs
      refine mem_cy.mpr ⟨Finset.insert_nonempty _ _, ?_, fun i hi => h3 i (by simpa using hi), ?_⟩
      · show pc (insert (old (φ w)) s) = ∅ ∨ pc (insert (old (φ w)) s) ∈ L
        rw [pc_insert_old]; exact h2
      · show po (insert (old (φ w)) s) ∪ (pc (insert (old (φ w)) s)).image φ ∈ K
        rw [pc_insert_old, po_insert_old, Finset.insert_union, Finset.insert_eq_of_mem]
        · exact h4
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (mem_pc.mpr hbs)))
  refine (se_image hK (j := old) (fun x y h => by simpa using h) fun t => ?_).trans (h1.2.se hD)
  constructor
  · rintro ⟨ht, ht'⟩
    obtain ⟨-, -, h3, h4⟩ := mem_cy.mp ht
    have h5 : pc t = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      exact fun w hw => ht' trivial _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)) (mem_pc.mp hw)
    rw [h5, Finset.image_empty, Finset.union_empty] at h4
    refine ⟨po t, h4, ?_⟩
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact mem_po.mp ha
    · intro hx
      rcases x with a | a | a
      · exact ⟨a, mem_po.mpr hx, rfl⟩
      · have := mem_pc.mpr hx
        rw [h5] at this; simp at this
      · exact absurd hx (h3 a)
  · rintro ⟨s, hs, rfl⟩
    have h5 : pc (s.image (old : V → Vx V W I)) = ∅ := by
      ext x; simp [mem_pc]
    have h6 : po (s.image (old : V → Vx V W I)) = s := by
      ext x; simp [mem_po]
    refine ⟨mem_cy.mpr ⟨(hK.ne s hs).image _, Or.inl h5, fun i hi => by simp at hi, ?_⟩, ?_⟩
    · rw [h5, h6, Finset.image_empty, Finset.union_empty]; exact hs
    · intro _ b hb hbs
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      simp at hbs

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

variable {V W I : Type} {K : Set (Finset V)} {L : Set (Finset W)} {φ : W → V} {g : W → I}

lemma po_map {V' W' : Type} {j₁ : V → V'} {j₂ : W → W'} (s : Finset (Vx V W I)) :
    po (s.image (Vx.map j₁ j₂ (id : I → I))) = (po s).image j₁ := by
  ext x
  rw [mem_po, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨a | a | a, ha, h⟩ <;> simp only [Vx.map, reduceCtorEq, old.injEq] at h
    exact ⟨a, mem_po.mpr ha, h⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨old a, mem_po.mp ha, rfl⟩

lemma pc_map {V' W' : Type} {j₁ : V → V'} {j₂ : W → W'} (s : Finset (Vx V W I)) :
    pc (s.image (Vx.map j₁ j₂ (id : I → I))) = (pc s).image j₂ := by
  ext x
  rw [mem_pc, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨a | a | a, ha, h⟩ <;> simp only [Vx.map, reduceCtorEq, cyl.injEq] at h
    exact ⟨a, mem_pc.mpr ha, h⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨cyl a, mem_pc.mp ha, rfl⟩

lemma apx_map {V' W' : Type} {j₁ : V → V'} {j₂ : W → W'} (s : Finset (Vx V W I)) (i : I) :
    apx i ∈ s.image (Vx.map j₁ j₂ (id : I → I)) ↔ apx i ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a | a | a, ha, h⟩ <;> simp only [Vx.map, reduceCtorEq, apx.injEq, id] at h
    exact h ▸ ha
  · exact fun h => ⟨apx i, h, rfl⟩

/-- The cone construction and injective maps of the vertex sets. -/
lemma cn_map_iff {V' W' : Type} {j₁ : V → V'} {j₂ : W → W'} (h₁ : Injective j₁) (h₂ : Injective j₂)
    {K' : Set (Finset V')} {L' : Set (Finset W')} (hK' : ∀ t, t ∈ K' ↔ ∃ s ∈ K, s.image j₁ = t)
    (hL' : ∀ t, t ∈ L' ↔ ∃ s ∈ L, s.image j₂ = t) {φ' : W' → V'} {g' : W' → I}
    (hφ : ∀ w, φ' (j₂ w) = j₁ (φ w)) (hg : ∀ w, g' (j₂ w) = g w) (t : Finset (Vx V' W' I)) :
    t ∈ Cn K' L' φ' g' ↔ ∃ s ∈ Cn K L φ g, s.image (Vx.map j₁ j₂ id) = t := by
  have hj := map_inj h₁ h₂ (injective_id : Injective (id : I → I))
  have hKi : ∀ s : Finset V, s.image j₁ ∈ K' ↔ s ∈ K := fun s => by
    rw [hK']
    constructor
    · rintro ⟨u, hu, h⟩
      rwa [← Finset.image_injective h₁ h]
    · exact fun h => ⟨s, h, rfl⟩
  have hLi : ∀ s : Finset W, s.image j₂ ∈ L' ↔ s ∈ L := fun s => by
    rw [hL']
    constructor
    · rintro ⟨u, hu, h⟩
      rwa [← Finset.image_injective h₂ h]
    · exact fun h => ⟨s, h, rfl⟩
  have key : ∀ s : Finset (Vx V W I), s.image (Vx.map j₁ j₂ id) ∈ Cn K' L' φ' g' ↔ s ∈ Cn K L φ g := by
    intro s
    have e1 : (po s).image j₁ ∪ ((pc s).image j₂).image φ' = (po s ∪ (pc s).image φ).image j₁ := by
      rw [Finset.image_union, Finset.image_image, Finset.image_image]
      congr 1
      exact Finset.image_congr fun w _ => hφ w
    have e2 : ∀ i, (∀ w ∈ (pc s).image j₂, g' w = i) ↔ ∀ w ∈ pc s, g w = i := by
      intro i
      constructor
      · intro h w hw
        rw [← hg]; exact h _ (Finset.mem_image_of_mem _ hw)
      · intro h w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        rw [hg]; exact h x hx
    show (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    simp only [po_map, pc_map, apx_map, Finset.image_nonempty, Finset.image_eq_empty, e1, hKi, hLi, e2]
  constructor
  · intro ht
    have hr : (t : Set (Vx V' W' I)) ⊆ (Vx.map j₁ j₂ id) '' (univ : Set (Vx V W I)) := by
      intro x hx
      have hx' : x ∈ t := hx
      rcases x with a | a | a
      · have h1 : ∀ i, apx i ∉ t := fun i hi => by
          have := mem_po.mpr hx'
          rw [(ht.2.2.1 i hi).1] at this; simp at this
        obtain ⟨u, -, hu⟩ := (hK' _).mp (ht.2.2.2 h1)
        have h2 : a ∈ u.image j₁ := by rw [hu]; exact Finset.mem_union_left _ (mem_po.mpr hx')
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨old b, trivial, rfl⟩
      · have h1 : a ∈ pc t := mem_pc.mpr hx'
        rcases ht.2.1 with h | h
        · rw [h] at h1; simp at h1
        · obtain ⟨u, -, hu⟩ := (hL' _).mp h
          rw [← hu] at h1
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp h1
          exact ⟨cyl b, trivial, rfl⟩
      · exact ⟨apx a, trivial, rfl⟩
    obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.mp hr
    exact ⟨s, (key s).mp ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact (key s).mpr hs

variable [Finite V] [Finite W] [Finite I]

lemma cn_map {V' W' : Type} [Finite V'] [Finite W'] (hK : IsCx K) (hL : IsCx L) (hs : Smp L K φ)
    {j₁ : V → V'} {j₂ : W → W'} (h₁ : Injective j₁) (h₂ : Injective j₂)
    {K' : Set (Finset V')} {L' : Set (Finset W')} (hK' : ∀ t, t ∈ K' ↔ ∃ s ∈ K, s.image j₁ = t)
    (hL' : ∀ t, t ∈ L' ↔ ∃ s ∈ L, s.image j₂ = t) {φ' : W' → V'} {g' : W' → I}
    (hφ : ∀ w, φ' (j₂ w) = j₁ (φ w)) (hg : ∀ w, g' (j₂ w) = g w) :
    SE (Cn K L φ g) (Cn K' L' φ' g') :=
  se_image (isCx_cn hK hL hs) (map_inj h₁ h₂ injective_id)
    (cn_map_iff h₁ h₂ hK' hL' hφ hg)

omit [Finite I] in
lemma smp_cyl {I₀ : Type} [Finite I₀] {g₀ : W → I₀} (hL : IsCx L) (hs : Smp L K φ) :
    Smp L (Cy K L φ g₀) (cyl : W → Vx V W I₀) := by
  intro β hβ
  have h1 : pc (β.image (cyl : W → Vx V W I₀)) = β := by ext x; simp [mem_pc]
  have h2 : po (β.image (cyl : W → Vx V W I₀)) = ∅ := by ext x; simp [mem_po]
  refine mem_cy.mpr ⟨(hL.ne β hβ).image _, Or.inr (by rw [h1]; exact hβ), fun i hi => by simp at hi, ?_⟩
  rw [h1, h2, Finset.empty_union]
  exact hs β hβ

/-- A collar does not change the result of coning. -/
lemma se_collar {I₀ : Type} [Finite I₀] {g₀ : W → I₀} (hK : IsCx K) (hL : IsCx L)
    (hs : Smp L K φ) : SE (Cn K L φ g) (Cn (Cy K L φ g₀) L cyl g) := by
  have hfin : Fintype W := Fintype.ofFinite W
  have hC : IsCx (Cy K L φ g₀) := isCx_cy hK hL hs
  have hD := isCx_cn (g := g) hC hL (smp_cyl (g₀ := g₀) hL hs)
  have h1 := vr hD (fun _ => True) (fun x => match x with
      | old (cyl w) => cyl w
      | old (old a) => old (old a)
      | old (apx i) => old (apx i)
      | cyl w => cyl w
      | apx i => apx i) (fun _ _ _ _ => trivial) (Finset.univ.image fun w => old (cyl w))
    (fun _ _ _ _ => trivial) (by
      intro b hb
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      simp) (by
      intro b hb s hs' hbs _
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      have h2 : ∀ i, apx i ∉ s := fun i hi => by
        have := mem_po.mpr hbs
        rw [(hs'.2.2.1 i hi).1] at this; simp at this
      have h3 := hs'.2.2.2 h2
      obtain ⟨-, h4, -, -⟩ := mem_cy.mp h3
      have h5 : w ∈ pc (po s ∪ (pc s).image (cyl : W → Vx V W I₀)) :=
        mem_pc.mpr (Finset.mem_union_left _ (mem_po.mpr hbs))
      have h6 : pc (po s ∪ (pc s).image (cyl : W → Vx V W I₀)) ∈ L := by
        rcases h4 with h4 | h4
        · rw [h4] at h5; simp at h5
        · exact h4
      show insert (cyl w) s ∈ Cn (Cy K L φ g₀) L cyl g
      refine ⟨Finset.insert_nonempty _ _, Or.inr ?_, fun i hi => absurd (by simpa using hi) (h2 i),
        fun _ => ?_⟩
      · rw [pc_insert_cyl]
        refine hL.down _ h6 _ ?_ (Finset.insert_nonempty _ _)
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h5
        · exact mem_pc.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      · rw [po_insert_cyl, pc_insert_cyl, Finset.image_insert, Finset.union_insert,
          Finset.insert_eq_of_mem (Finset.mem_union_left _ (mem_po.mpr hbs))]
        exact h3)
  refine (se_image (isCx_cn hK hL hs) (j := Vx.map old id id) (map_inj (fun x y h => by simpa using h)
    injective_id injective_id) fun t => ?_).trans (h1.2.se hD)
  have key : ∀ s : Finset (Vx V W I), s.image (Vx.map (old : V → Vx V W I₀) id id) ∈
      Cn (Cy K L φ g₀) L cyl g ↔ s ∈ Cn K L φ g := by
    intro s
    have e1 : (po s).image (old : V → Vx V W I₀) ∪ (pc s).image cyl ∈ Cy K L φ g₀ ↔
        ((po s).Nonempty ∨ (pc s).Nonempty) ∧ (pc s = ∅ ∨ pc s ∈ L) ∧ po s ∪ (pc s).image φ ∈ K := by
      have e2 : pc ((po s).image (old : V → Vx V W I₀) ∪ (pc s).image cyl) = pc s := by
        ext x; simp [mem_pc]
      have e3 : po ((po s).image (old : V → Vx V W I₀) ∪ (pc s).image cyl) = po s := by
        ext x; simp [mem_po]
      rw [mem_cy, e2, e3]
      constructor
      · rintro ⟨h1, h2, -, h4⟩
        rw [Finset.union_nonempty, Finset.image_nonempty, Finset.image_nonempty] at h1
        exact ⟨h1, h2, h4⟩
      · rintro ⟨h1, h2, h4⟩
        refine ⟨?_, h2, fun i hi => by simp at hi, h4⟩
        rw [Finset.union_nonempty, Finset.image_nonempty, Finset.image_nonempty]
        exact h1
    show (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    simp only [po_map, pc_map, apx_map, Finset.image_nonempty, Finset.image_eq_empty, e1,
      Finset.image_id]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun h => (h4 h).2.2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun h => ⟨?_, h2, h4 h⟩⟩
      rcases nonempty_iff.mp h1 with h5 | h5 | ⟨i, hi⟩
      · exact Or.inl h5
      · exact Or.inr h5
      · exact absurd hi (h i)
  constructor
  · rintro ⟨ht, ht'⟩
    have hr : (t : Set (Vx (Vx V W I₀) W I)) ⊆
        (Vx.map (old : V → Vx V W I₀) id id) '' (univ : Set (Vx V W I)) := by
      intro x hx
      have hx' : x ∈ t := hx
      rcases x with (a | a | a) | a | a
      · exact ⟨old a, trivial, rfl⟩
      · exact absurd hx' (ht' trivial _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      · exfalso
        have h2 : ∀ i, apx i ∉ t := fun i hi => by
          have := mem_po.mpr hx'
          rw [(ht.2.2.1 i hi).1] at this; simp at this
        exact (mem_cy.mp (ht.2.2.2 h2)).2.2.1 a (Finset.mem_union_left _ (mem_po.mpr hx'))
      · exact ⟨cyl a, trivial, rfl⟩
      · exact ⟨apx a, trivial, rfl⟩
    obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.mp hr
    exact ⟨s, (key s).mp ht, rfl⟩
  · rintro ⟨s, hs', rfl⟩
    refine ⟨(key s).mpr hs', ?_⟩
    intro _ b hb hbs
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hbs
    rcases x with a | a | a <;> simp [Vx.map] at hx

/-- Complexes along which coning does not change the simple homotopy type. -/
def Good (M : Finset (Finset ℕ)) : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (f : W → ℕ) (K : Set (Finset V)) (L : Set (Finset W))
    (φ : W → V), Injective f → IsCx K → IsCx L → Smp L K φ → cod f L = M →
    SE (Cn K L φ fun _ => ()) K

lemma good_point : Good {{0}} := by
  intro V W _ _ f K L φ hf hK hL hs hM
  obtain ⟨s, hs1, hs2⟩ := mem_cod.mp (by rw [hM]; exact Finset.mem_singleton_self _ : {0} ∈ cod f L)
  have hall : ∀ t ∈ L, t = s := by
    intro t ht
    have h1 := (mem_cod_image hf).mpr ht
    rw [hM, Finset.mem_singleton, ← hs2] at h1
    exact Finset.image_injective hf h1
  obtain ⟨w, hw⟩ := hL.ne s hs1
  have hsw : s = {w} := by
    have := hall {w} (hL.down s hs1 _ (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w))
    exact this.symm
  have hD := isCx_cn (g := fun _ : W => ()) hK hL hs
  have h1 := vr hD (fun _ => True) (fun _ => cyl w) (fun _ _ _ _ => trivial) {apx ()}
    (fun _ _ _ _ => trivial) (by intro b hb; simp) (by
      intro b hb t ht hbt _
      rw [Finset.mem_singleton] at hb
      subst hb
      obtain ⟨h2, h3, h4⟩ := ht.2.2.1 () hbt
      refine ⟨Finset.insert_nonempty _ _, Or.inr ?_, fun i _ => ?_, fun h =>
        absurd (Finset.mem_insert_of_mem hbt) (h ())⟩
      · rw [pc_insert_cyl]
        have : insert w (pc t) = s := by
          rcases ht.2.1 with h | h
          · rw [h, hsw]; rfl
          · rw [hall _ h, hsw]; simp
        rw [this]; exact hs1
      · rw [po_insert_cyl]
        exact ⟨h2, fun _ _ => rfl, fun _ _ => rfl⟩)
  have h2 : {s ∈ Cn K L φ fun _ => () | True → ∀ b ∈ ({apx ()} : Finset (Vx V W Unit)), b ∉ s} =
      Cy K L φ fun _ => () := by
    ext t
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨h3, fun i => h4 trivial _ (Finset.mem_singleton_self _)⟩
    · rintro ⟨h3, h4⟩
      refine ⟨h3, fun _ b hb => ?_⟩
      rw [Finset.mem_singleton] at hb
      subst hb
      exact h4 ()
  have h3 := h1.2.se hD
  rw [h2] at h3
  exact (((se_cy hK hL hs).trans h3)).symm

lemma good_up {M M' : Finset (Finset ℕ)} (h : El M M') (hM : Good M) : Good M' := by
  obtain ⟨hne, hdown, σ, a, ha, hτ, hσM, hτM, hfaces, rfl⟩ := h
  intro V W _ _ f K L' φ hf hK hL' hs hcod
  obtain ⟨s₀, hs₀, hs₀σ⟩ := mem_cod.mp (by rw [hcod]; exact Finset.mem_insert_self _ _ : σ ∈ cod f L')
  subst hs₀σ
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
  rw [← Finset.image_erase hf] at hτ hτM hcod
  let L : Set (Finset W) := {s ∈ L' | s.image f ∈ M}
  have hL : IsCx L := ⟨fun s hs => hL'.ne s hs.1, fun s hs t hts ht =>
    ⟨hL'.down s hs.1 t hts ht, hdown _ hs.2 _ (Finset.image_subset_image hts) (ht.image f)⟩⟩
  have hmem : ∀ s, s ∈ L' ↔ s.image f = s₀.image f ∨ s.image f = (s₀.erase a₀).image f ∨ s.image f ∈ M := by
    intro s
    rw [← mem_cod_image hf (K := L'), hcod, Finset.mem_insert, Finset.mem_insert]
  have hLL : L' = insert s₀ (insert (s₀.erase a₀) L) := by
    ext s
    constructor
    · intro hs'
      rcases (hmem s).mp hs' with h | h | h
      · exact Or.inl (Finset.image_injective hf h)
      · exact Or.inr (Or.inl (Finset.image_injective hf h))
      · exact Or.inr (Or.inr ⟨hs', h⟩)
    · rintro (rfl | rfl | h)
      · exact hs₀
      · exact (hmem _).mpr (Or.inr (Or.inl rfl))
      · exact h.1
  have hcodL : cod f L = M := by
    ext t
    rw [mem_cod]
    constructor
    · rintro ⟨s, hs', rfl⟩
      exact hs'.2
    · intro ht
      have h1 : t ∈ cod f L' := by
        rw [hcod]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      obtain ⟨s, hs', rfl⟩ := mem_cod.mp h1
      exact ⟨s, ⟨hs', ht⟩, rfl⟩
  have h1 := cn_step (g := fun _ : W => ()) hK hL hL' hs ha₀ (Finset.image_nonempty.mp hτ)
    (fun h => hσM h.2) (fun h => hτM h.2) hLL fun _ _ _ _ => rfl
  exact (h1.se (isCx_cn hK hL' hs)).symm.trans
    (hM V W f K L φ hf hK hL (fun β hβ => hs β hβ.1) hcodL)

lemma good_down {M M' : Finset (Finset ℕ)} (h : El M M') (hM : Good M') : Good M := by
  obtain ⟨hne, hdown, σ, a, ha, hτ, hσM, hτM, hfaces, rfl⟩ := h
  intro V W _ _ f K L φ hf hK hL hs hcod
  have hfinW : Fintype W := Fintype.ofFinite W
  obtain ⟨N, hN1, hN2⟩ : ∃ N, (∀ w, f w < N) ∧ ∀ n ∈ σ, n < N := by
    refine ⟨(Finset.univ.sup f) + (σ.sup id) + 1, fun w => ?_, fun n hn => ?_⟩
    · have := Finset.le_sup (f := f) (Finset.mem_univ w); omega
    · have := Finset.le_sup (f := id) hn
      simp only [id] at this; omega
  -- a vertex of the source
  have haM : {a} ∈ M := by
    refine hfaces _ (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a) ?_ ?_
    · rintro rfl
      simp at hτ
    · intro h
      have := Finset.mem_singleton_self a
      rw [h] at this
      exact Finset.notMem_erase a σ this
  obtain ⟨u, hu, -⟩ := mem_cod.mp (hcod.symm ▸ haM)
  obtain ⟨w₀, -⟩ := hL.ne u hu
  let j : W → Fin N := fun w => ⟨f w, hN1 w⟩
  have hj : Injective j := fun x y h => hf (congrArg Fin.val h)
  have hv : Injective (Fin.val : Fin N → ℕ) := Fin.val_injective
  have hjv : ∀ s : Finset W, (s.image j).image Fin.val = s.image f := fun s => by
    rw [Finset.image_image]; rfl
  let φ' : Fin N → V := extend j φ fun _ => φ w₀
  have hφ' : ∀ w, φ' (j w) = φ w := fun w => hj.extend_apply _ _ _
  let L₁ : Set (Finset (Fin N)) := {t | t.image Fin.val ∈ M}
  let L₂ : Set (Finset (Fin N)) := {t | t.image Fin.val ∈ insert σ (insert (σ.erase a) M)}
  have hL₁ : ∀ t, t ∈ L₁ ↔ ∃ s ∈ L, s.image j = t := by
    intro t
    constructor
    · intro ht
      have ht' : t.image Fin.val ∈ M := ht
      rw [← hcod] at ht'
      obtain ⟨s, hs', h⟩ := mem_cod.mp ht'
      rw [← hjv] at h
      exact ⟨s, hs', Finset.image_injective hv h⟩
    · rintro ⟨s, hs', rfl⟩
      show (s.image j).image Fin.val ∈ M
      rw [hjv, ← hcod]
      exact (mem_cod_image hf).mpr hs'
  have hL₁c : IsCx L₁ := ⟨fun s hs' => Finset.image_nonempty.mp (hne _ hs'), fun s hs' t hts ht =>
    hdown _ hs' _ (Finset.image_subset_image hts) (ht.image _)⟩
  have hs₁ : Smp L₁ K φ' := by
    intro β hβ
    obtain ⟨s, hs', rfl⟩ := (hL₁ β).mp hβ
    rw [Finset.image_image, show φ' ∘ j = φ from funext hφ']
    exact hs s hs'
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Finset (Fin N), s₀.image Fin.val = σ := by
    refine ⟨Finset.univ.filter fun n => n.1 ∈ σ, ?_⟩
    ext n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · exact fun hn => ⟨⟨n, hN2 n hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  subst hs₀
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
  rw [← Finset.image_erase hv] at hτ hτM hfaces
  have hτ₀ : (s₀.erase a₀).Nonempty := Finset.image_nonempty.mp hτ
  have hL₂ : L₂ = insert s₀ (insert (s₀.erase a₀) L₁) := by
    ext t
    show t.image Fin.val ∈ insert (s₀.image Fin.val) (insert ((s₀.image Fin.val).erase a₀.1) M) ↔ _
    rw [← Finset.image_erase hv, Finset.mem_insert, Finset.mem_insert,
      (Finset.image_injective hv).eq_iff, (Finset.image_injective hv).eq_iff]
    rfl
  have hfaces' : ∀ t ⊆ s₀, t.Nonempty → t ≠ s₀ → t ≠ s₀.erase a₀ → t ∈ L₁ := fun t ht hne' h1 h2 =>
    hfaces _ (Finset.image_subset_image ht) (hne'.image _)
      (fun h => h1 (Finset.image_injective hv h)) (fun h => h2 (Finset.image_injective hv h))
  have hL₂c : IsCx L₂ := by
    rw [hL₂]
    refine ⟨?_, ?_⟩
    · rintro s (rfl | rfl | h)
      · exact ⟨a₀, ha₀⟩
      · exact hτ₀
      · exact hL₁c.ne s h
    · intro s hs' t hts ht
      by_cases h1 : t = s₀
      · exact Or.inl h1
      by_cases h2 : t = s₀.erase a₀
      · exact Or.inr (Or.inl h2)
      right; right
      rcases hs' with rfl | rfl | h
      · exact hfaces' t hts ht h1 h2
      · exact hfaces' t (hts.trans (Finset.erase_subset _ _)) ht h1 h2
      · exact hL₁c.down s h t hts ht
  -- the enlarged target
  let c : Fin N → Vx V (Fin N) Unit := cyl
  have hc : Injective c := fun x y h => by simpa [c] using h
  let K₁ : Set (Finset (Vx V (Fin N) Unit)) := Cy K L₁ φ' fun _ => ()
  have hK₁ : IsCx K₁ := isCx_cy hK hL₁c hs₁
  let K₂ : Set (Finset (Vx V (Fin N) Unit)) :=
    insert (s₀.image c) (insert ((s₀.erase a₀).image c) K₁)
  have hin : ∀ t : Finset (Fin N), t.image c ∈ K₁ → t ∈ L₁ := by
    intro t ht
    have h1 : pc (t.image c) = t := by ext x; simp [mem_pc, c]
    obtain ⟨h2, h3, -⟩ := mem_cy.mp ht
    rw [h1] at h3
    rcases h3 with h3 | h3
    · rw [h3] at h2; simp at h2
    · exact h3
  have hs₂ : Smp L₁ K₁ c := smp_cyl hL₁c hs₁
  have hK₂ : IsCx K₂ := by
    refine ⟨?_, ?_⟩
    · rintro s (rfl | rfl | h)
      · exact ⟨_, Finset.mem_image_of_mem c ha₀⟩
      · exact hτ₀.image c
      · exact hK₁.ne s h
    · intro s hs' t hts ht
      have h3 : ∀ t ⊆ s₀.image c, t.Nonempty → t ∈ K₂ := by
        intro t hts ht
        obtain ⟨u, hu, rfl⟩ := Finset.subset_image_iff.mp hts
        by_cases h1 : u = s₀
        · exact Or.inl (by rw [h1])
        by_cases h2 : u = s₀.erase a₀
        · exact Or.inr (Or.inl (by rw [h2]))
        exact Or.inr (Or.inr (hs₂ u (hfaces' u hu (Finset.image_nonempty.mp ht) h1 h2)))
      rcases hs' with rfl | rfl | h
      · exact h3 t hts ht
      · exact h3 t (hts.trans (Finset.image_subset_image (Finset.erase_subset _ _))) ht
      · exact Or.inr (Or.inr (hK₁.down s h t hts ht))
  have hs₀K : s₀.image c ∉ K₁ := fun h => hσM (hin _ h)
  have hτK : (s₀.erase a₀).image c ∉ K₁ := fun h => hτM (hin _ h)
  have hq1 : ∀ s ∈ K₂, s ∉ K₁ → insert (c a₀) s ∈ K₂ := by
    rintro s (rfl | rfl | h) h'
    · rw [Finset.insert_eq_of_mem (Finset.mem_image_of_mem c ha₀)]
      exact Or.inl rfl
    · rw [← Finset.image_insert, Finset.insert_erase ha₀]
      exact Or.inl rfl
    · exact absurd h h'
  have hq2 : ∀ s ∈ K₂, s ∉ K₁ → (s.erase (c a₀)).Nonempty ∧ s.erase (c a₀) ∉ K₁ := by
    rintro s (rfl | rfl | h) h'
    · rw [← Finset.image_erase hc]
      exact ⟨hτ₀.image c, hτK⟩
    · rw [← Finset.image_erase hc, Finset.erase_idem]
      exact ⟨hτ₀.image c, hτK⟩
    · exact absurd h h'
  have hsub : K₁ ⊆ K₂ := fun s hs' => Or.inr (Or.inr hs')
  have hs₃ : Smp L₂ K₂ c := by
    intro β hβ
    rw [hL₂] at hβ
    rcases hβ with rfl | rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact hsub (hs₂ β h)
  have hs₄ : Smp L₁ K₂ c := fun β hβ => hsub (hs₂ β hβ)
  have st1 : SE (Cn K L φ fun _ => ()) (Cn K L₁ φ' fun _ => ()) :=
    cn_map hK hL hs (j₁ := id) (j₂ := j) injective_id hj (fun t => by simp) (fun t => by convert hL₁ t) hφ' fun _ => rfl
  have st2 : SE (Cn K L₁ φ' fun _ => ()) (Cn K₁ L₁ c fun _ => ()) := se_collar hK hL₁c hs₁
  have st3 : SE (Cn K₁ L₁ c fun _ => ()) (Cn K₂ L₁ c fun _ => ()) :=
    (cn_target hK₁ hK₂ hL₁c hs₂ (c a₀) hsub hq1 hq2).se (isCx_cn hK₂ hL₁c hs₄)
  have st4 : SE (Cn K₂ L₁ c fun _ => ()) (Cn K₂ L₂ c fun _ => ()) :=
    (cn_step hK₂ hL₁c hL₂c hs₃ ha₀ (by convert hτ₀) hσM (by
      have h7 : s₀.erase a₀ ∉ L₁ := hτM
      convert h7) (by convert hL₂) fun _ _ _ _ => rfl).se (isCx_cn hK₂ hL₂c hs₃)
  have hcod₂ : cod Fin.val L₂ = insert (s₀.image Fin.val) (insert ((s₀.image Fin.val).erase a₀.1) M) := by
    ext t
    rw [mem_cod]
    constructor
    · rintro ⟨s, hs', rfl⟩
      exact hs'
    · intro ht
      have h1 : ∃ s : Finset (Fin N), s.image Fin.val = t := by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ⟨s₀, rfl⟩
        rcases Finset.mem_insert.mp ht' with rfl | ht'
        · exact ⟨s₀.erase a₀, Finset.image_erase hv _ _⟩
        · rw [← hcod] at ht'
          obtain ⟨s, -, rfl⟩ := mem_cod.mp ht'
          exact ⟨s.image j, hjv s⟩
      obtain ⟨s, rfl⟩ := h1
      exact ⟨s, ht, rfl⟩
  have st5 : SE (Cn K₂ L₂ c fun _ => ()) K₂ := hM _ _ Fin.val K₂ L₂ c hv hK₂ hL₂c hs₃ hcod₂
  have st6 : SE K₁ K₂ := (tog (c a₀) hK₂ hK₁ hsub hq1 hq2).se hK₂
  have st7 : SE K K₁ := se_cy hK hL₁c hs₁
  exact ((((st1.trans st2).trans st3).trans st4).trans st5).trans (st7.trans st6).symm

lemma good_iff {M M' : Finset (Finset ℕ)} (h : Relation.EqvGen El M M') : Good M ↔ Good M' := by
  induction h with
  | rel M M' h => exact ⟨good_up h, good_down h⟩
  | refl M => exact Iff.rfl
  | symm M M' _ ih => exact ih.symm
  | trans M M' M'' _ _ ih ih' => exact ih.trans ih'

/-- Coning along a trivial complex. -/
lemma cn_trivial (hK : IsCx K) (hL : IsCx L) (hs : Smp L K φ) (h : Tr L) :
    SE (Cn K L φ fun _ => ()) K := by
  obtain ⟨f, hf⟩ := exists_inj W
  have h1 := h f (fun _ => 0) hf (fun _ _ _ => rfl)
  have h2 : cod (fun _ : Unit => 0) Pt = {{0}} := by
    ext t
    rw [mem_cod, Finset.mem_singleton]
    constructor
    · rintro ⟨s, hs', rfl⟩
      rw [mem_singleton_iff.mp hs']; rfl
    · rintro rfl
      exact ⟨{()}, rfl, rfl⟩
  rw [h2] at h1
  exact (good_iff h1).mpr good_point V W f K L φ hf hK hL hs rfl

/-- The link of a vertex. -/
def lk (K : Set (Finset V)) (v : V) : Set (Finset V) :=
  {s | s.Nonempty ∧ v ∉ s ∧ insert v s ∈ K}

omit [Finite V] in
lemma isCx_lk (hK : IsCx K) (v : V) : IsCx (lk K v) :=
  ⟨fun _ hs => hs.1, fun s hs t hts ht => ⟨ht, fun h => hs.2.1 (hts h),
    hK.down _ hs.2.2 _ (Finset.insert_subset_insert _ hts) (Finset.insert_nonempty _ _)⟩⟩

omit [Finite V] in
lemma isCx_del (hK : IsCx K) (v : V) : IsCx {s ∈ K | v ∉ s} :=
  ⟨fun s hs => hK.ne s hs.1, fun s hs t hts ht => ⟨hK.down s hs.1 t hts ht, fun h => hs.2 (hts h)⟩⟩

/-- The link rule: a vertex with a trivial link can be removed. -/
lemma link_rule (hK : IsCx K) (v : V) (hT : Tr (lk K v)) : SE {s ∈ K | v ∉ s} K := by
  have hfin : Fintype V := Fintype.ofFinite V
  have hK₀ := isCx_del hK v
  have hL := isCx_lk hK v
  have hs : Smp (lk K v) {s ∈ K | v ∉ s} id := by
    intro β hβ
    rw [Finset.image_id]
    exact ⟨hK.down _ hβ.2.2 _ (Finset.subset_insert _ _) hβ.1, hβ.2.1⟩
  let m : Vx V V Unit → V := fun x => match x with
    | old a => a
    | cyl a => a
    | apx _ => v
  let D : Set (Finset (Vx V V Unit)) :=
    {t | t.image m ∈ K ∧ (pc t = ∅ ∨ pc t ∈ lk K v) ∧ v ∉ po t ∧ v ∉ pc t}
  have hD : IsCx D := by
    refine ⟨fun s hs' => Finset.image_nonempty.mp (hK.ne _ hs'.1), fun s hs' t hts ht =>
      ⟨hK.down _ hs'.1 _ (Finset.image_subset_image hts) (ht.image _), ?_,
        fun h => hs'.2.2.1 (po_mono hts h), fun h => hs'.2.2.2 (pc_mono hts h)⟩⟩
    rcases (pc t).eq_empty_or_nonempty with h1 | h1
    · exact Or.inl h1
    · right
      rcases hs'.2.1 with h2 | h2
      · obtain ⟨x, hx⟩ := h1
        have := pc_mono hts hx
        rw [h2] at this; simp at this
      · exact hL.down _ h2 _ (pc_mono hts) h1
  have hlkpc : ∀ t ∈ D, apx () ∈ t → ∀ x, (old x ∈ t ∨ cyl x ∈ t) → insert x (pc t) ∈ lk K v := by
    intro t ht hat x hx
    have hxv : v ≠ x := by
      rintro rfl
      rcases hx with hx | hx
      · exact ht.2.2.1 (mem_po.mpr hx)
      · exact ht.2.2.2 (mem_pc.mpr hx)
    refine ⟨Finset.insert_nonempty _ _, fun h => ?_, hK.down _ ht.1 _ ?_ (Finset.insert_nonempty _ _)⟩
    · rcases Finset.mem_insert.mp h with h | h
      · exact hxv h
      · exact ht.2.2.2 h
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_image.mpr ⟨apx (), hat, rfl⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rcases hx with hx | hx
        · exact Finset.mem_image.mpr ⟨old y, hx, rfl⟩
        · exact Finset.mem_image.mpr ⟨cyl y, hx, rfl⟩
      · exact Finset.mem_image.mpr ⟨cyl y, mem_pc.mp hy, rfl⟩
  have h1 := vr hD (fun _ => True) (fun x => match x with
      | old a => old a
      | cyl a => old a
      | apx i => apx i) (fun _ _ _ _ => trivial) (Finset.univ.image cyl)
    (fun _ _ _ _ => trivial) (by
      intro b hb
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      simp) (by
      intro b hb t ht hbt _
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      show insert (old w) t ∈ D
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.insert_eq_of_mem]
        · exact ht.1
        · exact Finset.mem_image.mpr ⟨cyl w, hbt, rfl⟩
      · rw [pc_insert_old]; exact ht.2.1
      · rw [po_insert_old]
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact ht.2.2.2 (h ▸ mem_pc.mpr hbt)
        · exact ht.2.2.1 h
      · rw [pc_insert_old]; exact ht.2.2.2)
  have h2 := vr hD (fun t => apx () ∈ t) (fun x => match x with
      | old a => cyl a
      | cyl a => cyl a
      | apx i => apx i) (fun _ _ hst h => hst h) (Finset.univ.image old) (by
      intro b hb t ht
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_erase.mpr ⟨by simp, ht⟩) (by
      intro b hb
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      simp) (by
      intro b hb t ht hbt hat
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      show insert (cyl w) t ∈ D
      have h3 := hlkpc t ht hat w (Or.inl hbt)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.insert_eq_of_mem]
        · exact ht.1
        · exact Finset.mem_image.mpr ⟨old w, hbt, rfl⟩
      · rw [pc_insert_cyl]; exact Or.inr h3
      · rw [po_insert_cyl]; exact ht.2.2.1
      · rw [pc_insert_cyl]; exact h3.2.1)
  -- the first description
  have e1 : SE K D := by
    let j : V → Vx V V Unit := fun a => if a = v then apx () else old a
    have hmj : ∀ a, m (j a) = a := by
      intro a
      by_cases h : a = v
      · simp [j, m, h]
      · simp [j, m, h]
    have hj : Injective j := fun x y h => by rw [← hmj x, h, hmj]
    refine (se_image hK hj fun t => ?_).trans (h1.2.se hD)
    constructor
    · rintro ⟨ht, ht'⟩
      refine ⟨t.image m, ht.1, ?_⟩
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := t)]
      apply Finset.image_congr
      rintro (a | a | a) ha
      · have h3 : a ≠ v := fun h => ht.2.2.1 (h ▸ mem_po.mpr ha)
        simp [j, m, h3]
      · exact absurd ha (ht' trivial _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      · simp [j, m]
    · rintro ⟨s, hs', rfl⟩
      have h3 : pc (s.image j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (mem_pc.mp hx)
        by_cases h : a = v <;> simp [j, h] at ha
      refine ⟨⟨?_, Or.inl h3, ?_, by rw [h3]; simp⟩, ?_⟩
      · rw [Finset.image_image, show m ∘ j = id from funext hmj, Finset.image_id]
        exact hs'
      · intro hx
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (mem_po.mp hx)
        by_cases h : a = v
        · simp [j, h] at ha
        · simp only [j, h, if_false, old.injEq] at ha
      · intro _ b hb hbs
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
        have := mem_pc.mpr hbs
        rw [h3] at this; simp at this
  have e2 : {t ∈ D | apx () ∈ t → ∀ b ∈ Finset.univ.image (old : V → Vx V V Unit), b ∉ t} =
      Cn {s ∈ K | v ∉ s} (lk K v) id fun _ => () := by
    ext t
    have h5 : t.image m = (if apx () ∈ t then insert v (po t ∪ pc t) else po t ∪ pc t) := by
      ext x
      split_ifs with h
      · rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨a | a | a, ha, rfl⟩
          · exact Or.inr (Or.inl (mem_po.mpr ha))
          · exact Or.inr (Or.inr (mem_pc.mpr ha))
          · exact Or.inl rfl
        · rintro (rfl | hx | hx)
          · exact ⟨apx (), h, rfl⟩
          · exact ⟨old x, mem_po.mp hx, rfl⟩
          · exact ⟨cyl x, mem_pc.mp hx, rfl⟩
      · rw [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨a | a | a, ha, rfl⟩
          · exact Or.inl (mem_po.mpr ha)
          · exact Or.inr (mem_pc.mpr ha)
          · exact absurd ha h
        · rintro (hx | hx)
          · exact ⟨old x, mem_po.mp hx, rfl⟩
          · exact ⟨cyl x, mem_pc.mp hx, rfl⟩
    constructor
    · rintro ⟨ht, ht'⟩
      refine ⟨hD.ne t ht, ht.2.1, fun i hi => ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩, fun hn => ?_⟩
      · rw [Finset.eq_empty_iff_forall_notMem]
        exact fun x hx => ht' hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) (mem_po.mp hx)
      · have h6 := ht.1
        rw [h5, if_neg (hn ())] at h6
        rw [Finset.image_id]
        refine ⟨h6, fun h => ?_⟩
        rcases Finset.mem_union.mp h with h | h
        · exact ht.2.2.1 h
        · exact ht.2.2.2 h
    · rintro ⟨h6, h7, h8, h9⟩
      have h10 : v ∉ pc t := by
        rcases h7 with h7 | h7
        · rw [h7]; simp
        · exact h7.2.1
      by_cases h : apx () ∈ t
      · have h11 := (h8 () h).1
        refine ⟨⟨?_, h7, by rw [h11]; simp, h10⟩, fun _ b hb hbt => ?_⟩
        · rw [h5, if_pos h, h11, Finset.empty_union]
          rcases h7 with h7 | h7
          · rw [h7]
            obtain ⟨f, hf⟩ := exists_inj V
            -- the link is not empty
            by_contra h12
            have h13 : lk K v = ∅ := by
              ext s
              constructor
              · intro hs'
                exact h12 (hK.down _ hs'.2.2 _ (by
                  intro x hx
                  rw [Finset.mem_insert] at hx
                  rcases hx with rfl | hx
                  · exact Finset.mem_insert_self _ _
                  · simp at hx) (Finset.insert_nonempty _ _))
              · exact fun h => absurd h (Set.notMem_empty _)
            have h14 : ∀ M M', Relation.EqvGen El M M' → (M.Nonempty ↔ M'.Nonempty) := by
              intro M M' hMM
              induction hMM with
              | rel M M' h =>
                obtain ⟨-, -, σ, a, ha, hτ, -, -, hfaces, rfl⟩ := h
                refine ⟨fun _ => Finset.insert_nonempty _ _, fun _ => ⟨{a}, ?_⟩⟩
                refine hfaces _ (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a) ?_ ?_
                · rintro rfl
                  simp at hτ
                · intro h
                  have := Finset.mem_singleton_self a
                  rw [h] at this
                  exact Finset.notMem_erase a σ this
              | refl M => exact Iff.rfl
              | symm M M' _ ih => exact ih.symm
              | trans M M' M'' _ _ ih ih' => exact ih.trans ih'
            have h15 := (h14 _ _ (hT f (fun _ => 0) hf fun _ _ _ => rfl)).mpr
              ⟨{0}, mem_cod.mpr ⟨{()}, rfl, rfl⟩⟩
            obtain ⟨t', ht'⟩ := h15
            obtain ⟨s, hs', -⟩ := mem_cod.mp ht'
            rw [h13] at hs'
            exact hs'
          · exact h7.2.2
        · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
          have := mem_po.mpr hbt
          rw [h11] at this; simp at this
      · have h11 := h9 fun i => h
        rw [Finset.image_id] at h11
        refine ⟨⟨?_, h7, fun h12 => h11.2 (Finset.mem_union_left _ h12), h10⟩, fun h12 => absurd h12 h⟩
        rw [h5, if_neg h]; exact h11.1
  have e3 := h2.2.se hD
  rw [e2] at e3
  exact ((cn_trivial hK₀ hL hs hT).symm.trans e3).trans e1.symm

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Blk
variable {V W I W₂ I₂ : Type} {K : Set (Finset V)} {L : Set (Finset W)} {φ : W → V} {g : W → I}

/-- Dominated vertices of the source can be removed. -/
lemma src_vr [Finite V] [Finite W] [Finite I] (hK : IsCx K) (hL : IsCx L) (hφ : Smp L K φ)
    (a : W → W) (S : Finset W)
    (haS : ∀ b ∈ S, a b ∉ S) (ha : ∀ b ∈ S, ∀ β ∈ L, b ∈ β → insert (a b) β ∈ L)
    (hg : ∀ b ∈ S, ∀ β ∈ L, b ∈ β → g (a b) = g b) :
    SE (Cn K {β ∈ L | ∀ b ∈ S, b ∉ β} φ g) (Cn K L φ g) := by
  have hD := isCx_cn (g := g) hK hL hφ
  let h1 : Vx V W I → Vx V W I := fun x => match x with
    | old v => old v
    | cyl b => cyl (a b)
    | apx i => apx i
  have s1 := vr hD (fun s => ∃ i, apx i ∈ s) h1 (fun s t hst ⟨i, hi⟩ => ⟨i, hst hi⟩) (S.image cyl)
    (by
      intro b hb s ⟨i, hi⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨i, Finset.mem_erase.mpr ⟨by simp [h1], hi⟩⟩)
    (by
      intro b hb hb'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨w', hw', h⟩ := Finset.mem_image.mp hb'
      have : w' = a w := by simpa [h1] using h
      exact haS w hw (this ▸ hw'))
    (by
      intro b hb s hs hbs ⟨i, hi⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
      show insert (cyl (a w)) s ∈ Cn K L φ g
      have hws : w ∈ pc s := mem_pc.mpr hbs
      have hpcL : pc s ∈ L := hs.2.1.resolve_left (fun h => by rw [h] at hws; simp at hws)
      refine ⟨Finset.insert_nonempty _ _,
        Or.inr (by rw [pc_insert_cyl]; exact ha w hw _ hpcL hws), ?_, ?_⟩
      · intro j hj
        rw [po_insert_cyl, pc_insert_cyl]
        have hj' : apx j ∈ s := by simpa using hj
        obtain ⟨h2, h3, h4⟩ := hs.2.2.1 j hj'
        refine ⟨h2, fun x hx => ?_, fun j' hj' => h4 j' (by simpa using hj')⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [hg w hw _ hpcL hws]; exact h3 w hws
        · exact h3 x hx
      · intro h; exact absurd (Finset.mem_insert_of_mem hi) (h i))
  let h2 : Vx V W I → Vx V W I := fun x => match x with
    | old v => old v
    | cyl b => old (φ b)
    | apx i => apx i
  have s2 := vr s1.1 (fun _ => True) h2 (fun _ _ _ _ => trivial) (S.image cyl)
    (fun _ _ _ _ => trivial)
    (by
      intro b hb hb'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
      simp [h2] at hb')
    (by
      intro b hb s hs hbs _
      have hn : ∀ i, apx i ∉ s := fun i hi => hs.2 ⟨i, hi⟩ _ hb hbs
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
      have hws : w ∈ pc s := mem_pc.mpr hbs
      show insert (old (φ w)) s ∈ _
      have hn' : ∀ i, apx i ∉ insert (old (φ w)) s := fun i hi => hn i (by simpa using hi)
      refine ⟨⟨Finset.insert_nonempty _ _, by rw [pc_insert_old]; exact hs.1.2.1,
        fun i hi => absurd hi (hn' i), fun _ => ?_⟩, fun ⟨i, hi⟩ => absurd hi (hn' i)⟩
      rw [po_insert_old, pc_insert_old, Finset.insert_union, Finset.insert_eq_of_mem]
      · exact hs.1.2.2.2 hn
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ hws))
  have s3 := (s2.2.trans s1.2).se hD
  convert s3 using 1
  ext s
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 : ∀ b ∈ S.image cyl, b ∉ s := by
      intro b hb hbs
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
      have hws : w ∈ pc s := mem_pc.mpr hbs
      rcases h2 with h2 | h2
      · rw [h2] at hws; simp at hws
      · exact h2.2 w hw hws
    exact ⟨⟨⟨h1, h2.imp_right fun h => h.1, h3, h4⟩, fun _ => h5⟩, fun _ => h5⟩
  · rintro ⟨⟨hs, -⟩, h⟩
    exact ⟨hs.1, hs.2.1.imp_right fun h' => ⟨h', fun b hb hbs =>
      h trivial _ (Finset.mem_image_of_mem _ hb) (mem_pc.mp hbs)⟩, hs.2.2.1, hs.2.2.2⟩

/-- Contiguous maps have the same cones. -/
lemma contig [Finite V] [Finite W] [Finite I] (hK : IsCx K) (hL : IsCx L) {φ' : W → V}
    (h : ∀ β ∈ L, β.image φ ∪ β.image φ' ∈ K) : SE (Cn K L φ g) (Cn K L φ' g) := by
  have hfin : Fintype W := Fintype.ofFinite W
  let p : Vx W W Empty → W := fun x => match x with
    | old w => w
    | cyl w => w
    | apx i => i.elim
  let L2 : Set (Finset (Vx W W Empty)) := {γ | γ.image p ∈ L}
  let Φ : Vx W W Empty → V := fun x => match x with
    | old w => φ w
    | cyl w => φ' w
    | apx i => i.elim
  have hL2 : IsCx L2 := ⟨fun s hs => Finset.image_nonempty.mp (hL.ne _ hs), fun s hs t hts ht =>
    hL.down _ hs _ (Finset.image_subset_image hts) (ht.image _)⟩
  have hs : Smp L2 K Φ := by
    intro γ hγ
    refine hK.down _ (h _ hγ) _ ?_ ((hL2.ne γ hγ).image _)
    intro x hx
    obtain ⟨y, hw, rfl⟩ := Finset.mem_image.mp hx
    have hw' : p y ∈ γ.image p := Finset.mem_image_of_mem p hw
    rcases y with w | w | i
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ hw')
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ' hw')
    · exact i.elim
  have key : ∀ (j j' : W → Vx W W Empty), (∀ w, p (j w) = w) → (∀ w, p (j' w) = w) →
      (∀ w w', j w ≠ j' w') → (∀ x, x = j (p x) ∨ x = j' (p x)) →
      SE (Cn K L (fun w => Φ (j w)) g) (Cn K L2 Φ fun x => g (p x)) := by
    intro j j' hj hj' hne hall
    have hji : Injective j := fun x y hxy => by rw [← hj x, hxy, hj]
    have h1 := src_vr (g := fun x => g (p x)) hK hL2 hs (fun x => j (p x)) (Finset.univ.image j')
      (by
        intro x _ hx'
        obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hx'
        exact hne _ _ hw.symm)
      (by
        intro x _ γ hγ hxγ
        show (insert (j (p x)) γ).image p ∈ L
        rw [Finset.image_insert, hj, Finset.insert_eq_of_mem (Finset.mem_image_of_mem p hxγ)]
        exact hγ)
      (fun x _ _ _ _ => by show g (p (j (p x))) = g (p x); rw [hj])
    have him : ∀ s : Finset W, (s.image j).image p = s := by
      intro s
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        rw [hj]; exact hw
      · intro hx
        exact Finset.mem_image.mpr ⟨j x, Finset.mem_image_of_mem j hx, hj x⟩
    refine (cn_map (j₁ := id) (j₂ := j) hK hL (fun β hβ => ?_) injective_id hji
      (fun t => ?_) (fun t => ?_) (fun _ => rfl) (fun w => ?_)).trans h1
    · have h2 : β.image j ∈ L2 := by
        show (β.image j).image p ∈ L
        rw [him]; exact hβ
      have h3 := hs _ h2
      rw [Finset.image_image] at h3
      exact h3
    · simp
    · constructor
      · rintro ⟨ht, ht'⟩
        refine ⟨t.image p, ht, ?_⟩
        have hx2 : ∀ y ∈ t, y = j (p y) := fun y hy => (hall y).resolve_right fun h2 =>
          ht' (j' (p y)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (by rw [← h2]; exact hy)
        ext x
        rw [Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
          rw [← hx2 y hy]; exact hy
        · intro hx
          exact ⟨p x, Finset.mem_image_of_mem p hx, (hx2 x hx).symm⟩
      · rintro ⟨s, hs', rfl⟩
        refine ⟨?_, ?_⟩
        · show (s.image j).image p ∈ L
          rw [him]; exact hs'
        · intro x hx hx'
          obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨w', -, h⟩ := Finset.mem_image.mp hx'
          exact hne _ _ h
    · exact congrArg g (hj w)
  have k1 := key old cyl (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by simp at h) (by
    rintro (w | w | i)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact i.elim)
  have k2 := key cyl old (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by simp at h) (by
    rintro (w | w | i)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact i.elim)
  exact k1.trans k2.symm
/-- Simplices of a double cone. -/
lemma mem_cn2 {ψ : W₂ → V} {g₂ : W₂ → I₂} {L₂ : Set (Finset W₂)}
    {s : Finset (Vx (Vx V W I) W₂ I₂)} :
    s ∈ Cn (Cn K L φ g) L₂ (fun w => old (ψ w)) g₂ ↔ s.Nonempty ∧
      (pc (po s) = ∅ ∨ pc (po s) ∈ L) ∧ (pc s = ∅ ∨ pc s ∈ L₂) ∧
      (∀ i, old (apx i) ∈ s → po (po s) = ∅ ∧ pc s = ∅ ∧ (∀ w ∈ pc (po s), g w = i) ∧
        (∀ j, old (apx j) ∈ s → j = i) ∧ ∀ j, apx j ∉ s) ∧
      (∀ i, apx i ∈ s → po (po s) = ∅ ∧ pc (po s) = ∅ ∧ (∀ w ∈ pc s, g₂ w = i) ∧
        (∀ j, apx j ∈ s → j = i) ∧ ∀ j, old (apx j) ∉ s) ∧
      ((∀ i, old (apx i) ∉ s) → (∀ i, apx i ∉ s) →
        po (po s) ∪ (pc (po s)).image φ ∪ (pc s).image ψ ∈ K) := by
  have e1 : po (po s ∪ (pc s).image fun w => (old (ψ w) : Vx V W I)) =
      po (po s) ∪ (pc s).image ψ := by
    ext x; simp [mem_po, mem_pc]
  have e2 : pc (po s ∪ (pc s).image fun w => (old (ψ w) : Vx V W I)) = pc (po s) := by
    ext x; simp [mem_po, mem_pc]
  have e3 : ∀ i, apx i ∈ (po s ∪ (pc s).image fun w => (old (ψ w) : Vx V W I)) ↔
      old (apx i) ∈ s := by
    intro i; simp [mem_po]
  have hem : ∀ {β : Type} (A : Finset β), A = ∅ ↔ ∀ x, x ∉ A := fun A =>
    Finset.eq_empty_iff_forall_notMem
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hap : ∃ i, apx i ∈ s
    · obtain ⟨i, hi⟩ := hap
      have h5 : po s = ∅ := (h3 i hi).1
      have h6 : po (po s) = ∅ := by rw [h5]; rfl
      have h7 : pc (po s) = ∅ := by rw [h5]; rfl
      have h8 : ∀ j, old (apx j) ∉ s := fun j hj => by
        have := mem_po.mpr hj
        rw [h5] at this; simp at this
      exact ⟨h1, Or.inl h7, h2, fun j hj => absurd hj (h8 j), fun j hj =>
        ⟨h6, h7, (h3 j hj).2.1, (h3 j hj).2.2, h8⟩, fun _ h => absurd hi (h i)⟩
    · push Not at hap
      obtain ⟨-, h5, h6, h7⟩ := h4 hap
      rw [e2] at h5
      refine ⟨h1, h5, h2, fun i hi => ?_, fun j hj => absurd hj (hap j), fun h _ => ?_⟩
      · obtain ⟨h8, h9, h10⟩ := h6 i ((e3 i).mpr hi)
        rw [e1, Finset.union_eq_empty, Finset.image_eq_empty] at h8
        rw [e2] at h9
        exact ⟨h8.1, h8.2, h9, fun j hj => h10 j ((e3 j).mpr hj), hap⟩
      · have h8 := h7 fun i hi => h i ((e3 i).mp hi)
        rw [e1, e2] at h8
        rwa [Finset.union_right_comm]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h3, fun i hi => ⟨?_, (h5 i hi).2.2.1, (h5 i hi).2.2.2.1⟩, fun hap => ?_⟩
    · obtain ⟨h7, h8, -, -, h9⟩ := h5 i hi
      rw [hem]
      rintro (x | x | x) hx
      · have := mem_po.mpr hx; rw [h7] at this; simp at this
      · have := mem_pc.mpr hx; rw [h8] at this; simp at this
      · exact h9 x (mem_po.mp hx)
    · refine ⟨?_, by rw [e2]; exact h2, fun i hi => ?_, fun h => ?_⟩
      · rcases nonempty_iff.mp h1 with h | h | ⟨i, hi⟩
        · exact h.mono Finset.subset_union_left
        · exact (h.image _).mono Finset.subset_union_right
        · exact absurd hi (hap i)
      · obtain ⟨h7, h8, h9, h10, -⟩ := h4 i ((e3 i).mp hi)
        rw [e1, e2, h7, h8]
        exact ⟨rfl, h9, fun j hj => h10 j ((e3 j).mp (by rw [h8]; exact hj))⟩
      · rw [e1, e2, Finset.union_right_comm]
        exact h6 (fun i hi => h i ((e3 i).mpr hi)) hap

/-- Exchange of two layers. -/
def sw : Vx (Vx V W I) W₂ I₂ → Vx (Vx V W₂ I₂) W I
  | old (old a) => old (old a)
  | old (cyl w) => cyl w
  | old (apx i) => apx i
  | cyl w => old (cyl w)
  | apx i => old (apx i)

lemma sw_sw (x : Vx (Vx V W I) W₂ I₂) : sw (sw x) = x := by
  rcases x with (x | x | x) | x | x <;> rfl

lemma sw_inj : Injective (sw : Vx (Vx V W I) W₂ I₂ → Vx (Vx V W₂ I₂) W I) := fun x y h => by
  rw [← sw_sw x, h, sw_sw]

lemma mem_sw {s : Finset (Vx (Vx V W I) W₂ I₂)} {x : Vx (Vx V W₂ I₂) W I} :
    x ∈ s.image sw ↔ sw x ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [sw_sw]
  · exact fun h => ⟨_, h, sw_sw x⟩

lemma sw_mem {ψ : W₂ → V} {g₂ : W₂ → I₂} {L₂ : Set (Finset W₂)}
    {s : Finset (Vx (Vx V W I) W₂ I₂)}
    (hs : s ∈ Cn (Cn K L φ g) L₂ (fun w => old (ψ w)) g₂) :
    s.image sw ∈ Cn (Cn K L₂ ψ g₂) L (fun w => old (φ w)) g := by
  have e1 : po (po (s.image sw)) = po (po s) := by
    ext x; rw [mem_po, mem_po, mem_sw, mem_po, mem_po]; rfl
  have e2 : pc (po (s.image sw)) = pc s := by
    ext x; rw [mem_pc, mem_po, mem_sw, mem_pc]; rfl
  have e3 : pc (s.image sw) = pc (po s) := by
    ext x; rw [mem_pc, mem_sw, mem_pc, mem_po]; rfl
  have e4 : ∀ i, old (apx i) ∈ s.image (sw : Vx (Vx V W I) W₂ I₂ → _) ↔ apx i ∈ s := fun i => mem_sw
  have e5 : ∀ i, apx i ∈ s.image (sw : Vx (Vx V W I) W₂ I₂ → _) ↔ old (apx i) ∈ s := fun i => mem_sw
  rw [mem_cn2] at hs ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  simp only [e1, e2, e3, e4, e5]
  exact ⟨h1.image _, h3, h2, h5, h4, fun a b => by rw [Finset.union_right_comm]; exact h6 b a⟩

/-- Two attachments commute. -/
lemma co_swap [Finite V] [Finite W] [Finite I] [Finite W₂] [Finite I₂] {ψ : W₂ → V} {g₂ : W₂ → I₂}
    {L₂ : Set (Finset W₂)} (hK : IsCx K) (hL : IsCx L) (hL₂ : IsCx L₂) (hφ : Smp L K φ)
    (hψ : Smp L₂ K ψ) :
    SE (Cn (Cn K L φ g) L₂ (fun w => old (ψ w)) g₂) (Cn (Cn K L₂ ψ g₂) L (fun w => old (φ w)) g) := by
  have hψ' : Smp L₂ (Cn K L φ g) fun w => old (ψ w) := by
    intro β hβ
    have h1 : pc (β.image fun w => (old (ψ w) : Vx V W I)) = ∅ := by
      ext x; simp [mem_pc]
    have h2 : po (β.image fun w => (old (ψ w) : Vx V W I)) = β.image ψ := by
      ext x; simp [mem_po]
    refine ⟨(hL₂.ne β hβ).image _, Or.inl h1, fun i hi => by simp at hi, fun _ => ?_⟩
    rw [h1, h2, Finset.image_empty, Finset.union_empty]
    exact hψ β hβ
  refine se_image (isCx_cn (isCx_cn hK hL hφ) hL₂ hψ') sw_inj fun t => ⟨fun ht => ?_, ?_⟩
  · refine ⟨t.image sw, sw_mem ht, ?_⟩
    ext x
    rw [mem_sw, mem_sw, sw_sw]
  · rintro ⟨s, hs, rfl⟩
    exact sw_mem hs

end Blk

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

/-- Restriction of a coded complex to `Fin N`. -/
def LN (N : ℕ) (M : Finset (Finset ℕ)) : Set (Finset (Fin N)) := {t | t.image Fin.val ∈ M}

/-- Coded complexes. -/
def CxN (M : Finset (Finset ℕ)) : Prop :=
  (∀ s ∈ M, s.Nonempty) ∧ ∀ s ∈ M, ∀ t ⊆ s, t.Nonempty → t ∈ M

lemma isCx_LN {N : ℕ} {M : Finset (Finset ℕ)} (h : CxN M) : IsCx (LN N M) :=
  ⟨fun _ hs => Finset.image_nonempty.mp (h.1 _ hs), fun _ hs _ hts ht =>
    h.2 _ hs _ (Finset.image_subset_image hts) (ht.image _)⟩

lemma LN_step {N : ℕ} {M M' : Finset (Finset ℕ)} (h : El M M')
    (hN : ∀ s ∈ M', ∀ n ∈ s, n < N) :
    CxN M ∧ CxN M' ∧ ∃ (σ : Finset (Fin N)) (a : Fin N), a ∈ σ ∧ (σ.erase a).Nonempty ∧
      σ ∉ LN N M ∧ σ.erase a ∉ LN N M ∧
      LN N M' = insert σ (insert (σ.erase a) (LN N M)) := by
  obtain ⟨hne, hdown, σ, a, ha, hτ, hσM, hτM, hfaces, rfl⟩ := h
  have hv : Injective (Fin.val : Fin N → ℕ) := Fin.val_injective
  have hσN : ∀ n ∈ σ, n < N := hN σ (Finset.mem_insert_self _ _)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Finset (Fin N), s₀.image Fin.val = σ := by
    refine ⟨Finset.univ.filter fun n => n.1 ∈ σ, ?_⟩
    ext n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · exact fun hn => ⟨⟨n, hσN n hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  subst hs₀
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
  rw [← Finset.image_erase hv] at hτ hτM hfaces ⊢
  refine ⟨⟨hne, hdown⟩, ⟨?_, ?_⟩, s₀, a₀, ha₀, Finset.image_nonempty.mp hτ, hσM, hτM, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨_, ha⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hτ
    · exact hne s hs
  · intro s hs t hts ht
    by_cases h1 : t = s₀.image Fin.val
    · rw [h1]; exact Finset.mem_insert_self _ _
    by_cases h2 : t = (s₀.erase a₀).image Fin.val
    · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hfaces t hts ht h1 h2
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hfaces t (hts.trans (Finset.image_subset_image (Finset.erase_subset _ _))) ht h1 h2
    · exact hdown s hs t hts ht
  · ext t
    show t.image Fin.val ∈ insert _ (insert _ M) ↔ _
    rw [Finset.mem_insert, Finset.mem_insert, (Finset.image_injective hv).eq_iff,
      (Finset.image_injective hv).eq_iff]
    rfl

/-- Induction along simple equivalences. -/
lemma se_induct (Φ : ∀ (V : Type) [Finite V], Set (Finset V) → Prop)
    (iso : ∀ (V V' : Type) [Finite V] [Finite V'] (K : Set (Finset V)) (K' : Set (Finset V'))
      (j : V → V'), Injective j → IsCx K → (∀ t, t ∈ K' ↔ ∃ s ∈ K, s.image j = t) →
      (Φ V K ↔ Φ V' K'))
    (step : ∀ (V : Type) [Finite V] (K K' : Set (Finset V)) (σ : Finset V) (a : V), IsCx K →
      IsCx K' → a ∈ σ → (σ.erase a).Nonempty → σ ∉ K → σ.erase a ∉ K →
      K' = insert σ (insert (σ.erase a) K) → (Φ V K ↔ Φ V K'))
    {V V' : Type} [Finite V] [Finite V'] {K : Set (Finset V)} {K' : Set (Finset V')}
    (hK : IsCx K) (hK' : IsCx K') (h : SE K K') : Φ V K ↔ Φ V' K' := by
  have key : ∀ M M', Relation.EqvGen El M M' → (CxN M ↔ CxN M') ∧
      (CxN M → ∃ N₀, ∀ N ≥ N₀, (Φ (Fin N) (LN N M) ↔ Φ (Fin N) (LN N M'))) := by
    intro M M' h
    induction h with
    | rel M M' h =>
      have hb : ∃ N₀, ∀ s ∈ M', ∀ n ∈ s, n < N₀ := by
        refine ⟨(M'.biUnion id).sup id + 1, fun s hs n hn => Nat.lt_succ_of_le ?_⟩
        exact Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨s, hs, hn⟩)
      obtain ⟨N₀, hN₀⟩ := hb
      have h0 := LN_step h hN₀
      refine ⟨⟨fun _ => h0.2.1, fun _ => h0.1⟩, fun hM => ⟨N₀, fun N hN => ?_⟩⟩
      obtain ⟨h1, h2, σ, a, ha, hτ, hσ, hτ', hL⟩ :=
        LN_step h fun s hs n hn => (hN₀ s hs n hn).trans_le hN
      exact step _ _ _ σ a (isCx_LN h1) (isCx_LN h2) ha (by convert hτ) hσ (by convert hτ')
        (by convert hL)
    | refl M => exact ⟨Iff.rfl, fun _ => ⟨0, fun _ _ => Iff.rfl⟩⟩
    | symm M M' _ ih =>
      refine ⟨ih.1.symm, fun hM => ?_⟩
      obtain ⟨N₀, h⟩ := ih.2 (ih.1.mpr hM)
      exact ⟨N₀, fun N hN => (h N hN).symm⟩
    | trans M M' M'' _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hM => ?_⟩
      obtain ⟨N₁, h₁⟩ := ih.2 hM
      obtain ⟨N₂, h₂⟩ := ih'.2 (ih.1.mp hM)
      exact ⟨max N₁ N₂, fun N hN =>
        (h₁ N (le_of_max_le_left hN)).trans (h₂ N (le_of_max_le_right hN))⟩
  have loc : ∀ {V : Type} [Finite V] {K : Set (Finset V)} {f : V → ℕ}, Injective f → IsCx K →
      CxN (cod f K) ∧ ∃ N₀, ∀ N ≥ N₀, (Φ V K ↔ Φ (Fin N) (LN N (cod f K))) := by
    intro V _ K f hf hK
    have hfin : Fintype V := Fintype.ofFinite V
    refine ⟨⟨?_, ?_⟩, Finset.univ.sup f + 1, fun N hN => ?_⟩
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_cod.mp hs
      exact (hK.ne t ht).image f
    · intro s hs t hts ht
      obtain ⟨u, hu, rfl⟩ := mem_cod.mp hs
      obtain ⟨u', hu', rfl⟩ := Finset.subset_image_iff.mp hts
      exact mem_cod.mpr ⟨u', hK.down u hu u' hu' (Finset.image_nonempty.mp ht), rfl⟩
    · have hlt : ∀ v, f v < N := fun v =>
        (Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ v))).trans_le hN
      have hjv : ∀ s : Finset V,
          (s.image fun v => (⟨f v, hlt v⟩ : Fin N)).image Fin.val = s.image f :=
        fun s => by rw [Finset.image_image]; rfl
      have hjm : ∀ t : Finset (Fin N), t ∈ LN N (cod f K) ↔
          ∃ s ∈ K, s.image (fun v => (⟨f v, hlt v⟩ : Fin N)) = t := by
        intro t
        show t.image Fin.val ∈ cod f K ↔ _
        rw [mem_cod]
        constructor
        · rintro ⟨s, hs, h⟩
          rw [← hjv] at h
          exact ⟨s, hs, Finset.image_injective Fin.val_injective h⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s, hs, (hjv s).symm⟩
      refine iso V (Fin N) K _ (fun v => ⟨f v, hlt v⟩) (fun x y h => hf (congrArg Fin.val h)) hK
        fun t => ?_
      convert hjm t
  obtain ⟨f, hf⟩ := exists_inj V
  obtain ⟨f', hf'⟩ := exists_inj V'
  obtain ⟨hc, N₁, h₁⟩ := loc hf hK
  obtain ⟨hc', N₂, h₂⟩ := loc hf' hK'
  obtain ⟨N₃, h₃⟩ := (key _ _ (h f f' hf hf')).2 hc
  have a1 : N₁ ≤ max N₁ (max N₂ N₃) := le_max_left _ _
  have a2 : N₂ ≤ max N₁ (max N₂ N₃) := (le_max_left _ _).trans (le_max_right _ _)
  have a3 : N₃ ≤ max N₁ (max N₂ N₃) := (le_max_right _ _).trans (le_max_right _ _)
  exact ((h₁ _ a1).trans (h₃ _ a3)).trans (h₂ _ a2).symm

lemma smp_const {V W : Type} {K : Set (Finset V)} {L : Set (Finset W)} (hL : IsCx L) {v : V}
    (hv : {v} ∈ K) : Smp L K fun _ => v := by
  intro β hβ
  rwa [Finset.image_const (hL.ne β hβ)]

/-- Cones over constant maps depend only on the simple type of the source. -/
lemma cn_const_src {V W W' : Type} [Finite V] [Finite W] [Finite W'] {K : Set (Finset V)}
    {L : Set (Finset W)} {L' : Set (Finset W')} (hK : IsCx K) {v : V} (hv : {v} ∈ K)
    (hL : IsCx L) (hL' : IsCx L') (h : SE L L') :
    SE (Cn K L (fun _ => v) fun _ => ()) (Cn K L' (fun _ => v) fun _ => ()) := by
  refine (se_induct (fun W₁ [Finite W₁] L₁ =>
    SE (Cn K L (fun _ => v) fun _ => ()) (Cn K L₁ (fun _ => v) fun _ => ())) ?_ ?_ hL hL' h).mp
    (SE.refl (isCx_cn hK hL (smp_const hL hv)))
  · intro W₁ W₂ _ _ L₁ L₂ j hj hL₁ hL₂
    have h1 : SE (Cn K L₁ (fun _ => v) fun _ => ()) (Cn K L₂ (fun _ => v) fun _ => ()) :=
      cn_map (j₁ := id) (j₂ := j) hK hL₁ (smp_const hL₁ hv) injective_id hj (fun t => by simp) hL₂
        (fun _ => rfl) (fun _ => rfl)
    exact ⟨fun h => h.trans h1, fun h => h.trans h1.symm⟩
  · intro W₁ _ L₁ L₂ σ a hL₁ hL₂ ha hτ hσ hτ' hLL
    have h1 := (cn_step (g := fun _ : W₁ => ()) hK hL₁ hL₂ (smp_const hL₂ hv) ha hτ hσ hτ' hLL
      fun _ _ _ _ => rfl).se (isCx_cn hK hL₂ (smp_const hL₂ hv))
    exact ⟨fun h => h.trans h1, fun h => h.trans h1.symm⟩

variable {V W I : Type} {K : Set (Finset V)} {L : Set (Finset W)} {φ : W → V} {g : W → I}
variable [Finite V] [Finite W] [Finite I]
/-- A complex is the cone of the inclusion of the link of a vertex. -/
lemma cut (hK : IsCx K) (v : V) (hv : {v} ∈ K) :
    SE (Cn {s ∈ K | v ∉ s} (lk K v) id fun _ => ()) K := by
  have hfin : Fintype V := Fintype.ofFinite V
  have hK₀ := isCx_del hK v
  have hL := isCx_lk hK v
  have hs : Smp (lk K v) {s ∈ K | v ∉ s} id := by
    intro β hβ
    rw [Finset.image_id]
    exact ⟨hK.down _ hβ.2.2 _ (Finset.subset_insert _ _) hβ.1, hβ.2.1⟩
  let m : Vx V V Unit → V := fun x => match x with
    | old a => a
    | cyl a => a
    | apx _ => v
  let D : Set (Finset (Vx V V Unit)) :=
    {t | t.image m ∈ K ∧ (pc t = ∅ ∨ pc t ∈ lk K v) ∧ v ∉ po t ∧ v ∉ pc t}
  have hD : IsCx D := by
    refine ⟨fun s hs' => Finset.image_nonempty.mp (hK.ne _ hs'.1), fun s hs' t hts ht =>
      ⟨hK.down _ hs'.1 _ (Finset.image_subset_image hts) (ht.image _), ?_,
        fun h => hs'.2.2.1 (po_mono hts h), fun h => hs'.2.2.2 (pc_mono hts h)⟩⟩
    rcases (pc t).eq_empty_or_nonempty with h1 | h1
    · exact Or.inl h1
    · right
      rcases hs'.2.1 with h2 | h2
      · obtain ⟨x, hx⟩ := h1
        have := pc_mono hts hx
        rw [h2] at this; simp at this
      · exact hL.down _ h2 _ (pc_mono hts) h1
  have hlkpc : ∀ t ∈ D, apx () ∈ t → ∀ x, (old x ∈ t ∨ cyl x ∈ t) → insert x (pc t) ∈ lk K v := by
    intro t ht hat x hx
    have hxv : v ≠ x := by
      rintro rfl
      rcases hx with hx | hx
      · exact ht.2.2.1 (mem_po.mpr hx)
      · exact ht.2.2.2 (mem_pc.mpr hx)
    refine ⟨Finset.insert_nonempty _ _, fun h => ?_, hK.down _ ht.1 _ ?_ (Finset.insert_nonempty _ _)⟩
    · rcases Finset.mem_insert.mp h with h | h
      · exact hxv h
      · exact ht.2.2.2 h
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_image.mpr ⟨apx (), hat, rfl⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rcases hx with hx | hx
        · exact Finset.mem_image.mpr ⟨old y, hx, rfl⟩
        · exact Finset.mem_image.mpr ⟨cyl y, hx, rfl⟩
      · exact Finset.mem_image.mpr ⟨cyl y, mem_pc.mp hy, rfl⟩
  have h1 := vr hD (fun _ => True) (fun x => match x with
      | old a => old a
      | cyl a => old a
      | apx i => apx i) (fun _ _ _ _ => trivial) (Finset.univ.image cyl)
    (fun _ _ _ _ => trivial) (by
      intro b hb
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      simp) (by
      intro b hb t ht hbt _
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      show insert (old w) t ∈ D
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.insert_eq_of_mem]
        · exact ht.1
        · exact Finset.mem_image.mpr ⟨cyl w, hbt, rfl⟩
      · rw [pc_insert_old]; exact ht.2.1
      · rw [po_insert_old]
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact ht.2.2.2 (h ▸ mem_pc.mpr hbt)
        · exact ht.2.2.1 h
      · rw [pc_insert_old]; exact ht.2.2.2)
  have h2 := vr hD (fun t => apx () ∈ t) (fun x => match x with
      | old a => cyl a
      | cyl a => cyl a
      | apx i => apx i) (fun _ _ hst h => hst h) (Finset.univ.image old) (by
      intro b hb t ht
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_erase.mpr ⟨by simp, ht⟩) (by
      intro b hb
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      simp) (by
      intro b hb t ht hbt hat
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
      show insert (cyl w) t ∈ D
      have h3 := hlkpc t ht hat w (Or.inl hbt)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.insert_eq_of_mem]
        · exact ht.1
        · exact Finset.mem_image.mpr ⟨old w, hbt, rfl⟩
      · rw [pc_insert_cyl]; exact Or.inr h3
      · rw [po_insert_cyl]; exact ht.2.2.1
      · rw [pc_insert_cyl]; exact h3.2.1)
  -- the first description
  have e1 : SE K D := by
    let j : V → Vx V V Unit := fun a => if a = v then apx () else old a
    have hmj : ∀ a, m (j a) = a := by
      intro a
      by_cases h : a = v
      · simp [j, m, h]
      · simp [j, m, h]
    have hj : Injective j := fun x y h => by rw [← hmj x, h, hmj]
    refine (se_image hK hj fun t => ?_).trans (h1.2.se hD)
    constructor
    · rintro ⟨ht, ht'⟩
      refine ⟨t.image m, ht.1, ?_⟩
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := t)]
      apply Finset.image_congr
      rintro (a | a | a) ha
      · have h3 : a ≠ v := fun h => ht.2.2.1 (h ▸ mem_po.mpr ha)
        simp [j, m, h3]
      · exact absurd ha (ht' trivial _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      · simp [j, m]
    · rintro ⟨s, hs', rfl⟩
      have h3 : pc (s.image j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (mem_pc.mp hx)
        by_cases h : a = v <;> simp [j, h] at ha
      refine ⟨⟨?_, Or.inl h3, ?_, by rw [h3]; simp⟩, ?_⟩
      · rw [Finset.image_image, show m ∘ j = id from funext hmj, Finset.image_id]
        exact hs'
      · intro hx
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (mem_po.mp hx)
        by_cases h : a = v
        · simp [j, h] at ha
        · simp only [j, h, if_false, old.injEq] at ha
      · intro _ b hb hbs
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
        have := mem_pc.mpr hbs
        rw [h3] at this; simp at this
  have e2 : {t ∈ D | apx () ∈ t → ∀ b ∈ Finset.univ.image (old : V → Vx V V Unit), b ∉ t} =
      Cn {s ∈ K | v ∉ s} (lk K v) id fun _ => () := by
    ext t
    have h5 : t.image m = (if apx () ∈ t then insert v (po t ∪ pc t) else po t ∪ pc t) := by
      ext x
      split_ifs with h
      · rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨a | a | a, ha, rfl⟩
          · exact Or.inr (Or.inl (mem_po.mpr ha))
          · exact Or.inr (Or.inr (mem_pc.mpr ha))
          · exact Or.inl rfl
        · rintro (rfl | hx | hx)
          · exact ⟨apx (), h, rfl⟩
          · exact ⟨old x, mem_po.mp hx, rfl⟩
          · exact ⟨cyl x, mem_pc.mp hx, rfl⟩
      · rw [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨a | a | a, ha, rfl⟩
          · exact Or.inl (mem_po.mpr ha)
          · exact Or.inr (mem_pc.mpr ha)
          · exact absurd ha h
        · rintro (hx | hx)
          · exact ⟨old x, mem_po.mp hx, rfl⟩
          · exact ⟨cyl x, mem_pc.mp hx, rfl⟩
    constructor
    · rintro ⟨ht, ht'⟩
      refine ⟨hD.ne t ht, ht.2.1, fun i hi => ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩, fun hn => ?_⟩
      · rw [Finset.eq_empty_iff_forall_notMem]
        exact fun x hx => ht' hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) (mem_po.mp hx)
      · have h6 := ht.1
        rw [h5, if_neg (hn ())] at h6
        rw [Finset.image_id]
        refine ⟨h6, fun h => ?_⟩
        rcases Finset.mem_union.mp h with h | h
        · exact ht.2.2.1 h
        · exact ht.2.2.2 h
    · rintro ⟨h6, h7, h8, h9⟩
      have h10 : v ∉ pc t := by
        rcases h7 with h7 | h7
        · rw [h7]; simp
        · exact h7.2.1
      by_cases h : apx () ∈ t
      · have h11 := (h8 () h).1
        refine ⟨⟨?_, h7, by rw [h11]; simp, h10⟩, fun _ b hb hbt => ?_⟩
        · rw [h5, if_pos h, h11, Finset.empty_union]
          rcases h7 with h7 | h7
          · rw [h7, insert_empty_eq]; exact hv
          · exact h7.2.2
        · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
          have := mem_po.mpr hbt
          rw [h11] at this; simp at this
      · have h11 := h9 fun i => h
        rw [Finset.image_id] at h11
        refine ⟨⟨?_, h7, fun h12 => h11.2 (Finset.mem_union_left _ h12), h10⟩, fun h12 => absurd h12 h⟩
        rw [h5, if_neg h]; exact h11.1
  have e3 := h2.2.se hD
  rw [e2] at e3
  exact e3.trans e1.symm

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Half
variable {V W I : Type} {K : Set (Finset V)} {L : Set (Finset W)} {φ : W → V} {g : W → I}

/-- The vertex map of an edge halving: the new vertex goes to `a`. -/
def hm (a : W) : Vx W Unit Empty → W := fun x => match x with
  | old w => w
  | cyl _ => a
  | apx i => i.elim

/-- The complex with a cone over the star of an edge. -/
def Hs (L : Set (Finset W)) (a b : W) : Set (Finset (Vx W Unit Empty)) :=
  {s | s.Nonempty ∧ (cyl () ∈ s → insert a (insert b (po s)) ∈ L) ∧ (cyl () ∉ s → po s ∈ L)}

/-- The complex with a halved edge. -/
def Hf (L : Set (Finset W)) (a b : W) : Set (Finset (Vx W Unit Empty)) :=
  {s | s ∈ Hs L a b ∧ ¬ (old a ∈ s ∧ old b ∈ s)}

lemma isCx_hs (hL : IsCx L) (a b : W) : IsCx (Hs L a b) := by
  refine ⟨fun s hs => hs.1, fun s hs t hts ht => ⟨ht, fun hc => ?_, fun hc => ?_⟩⟩
  · exact hL.down _ (hs.2.1 (hts hc)) _
      (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (po_mono hts)))
      (Finset.insert_nonempty _ _)
  · have hne : (po t).Nonempty := by
      rcases nonempty_iff.mp ht with h | ⟨w, hw⟩ | ⟨i, -⟩
      · exact h
      · exact absurd (mem_pc.mp hw) hc
      · exact i.elim
    by_cases hcs : cyl () ∈ s
    · exact hL.down _ (hs.2.1 hcs) _ (fun x hx => Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (po_mono hts hx))) hne
    · exact hL.down _ (hs.2.2 hcs) _ (po_mono hts) hne

lemma isCx_hf (hL : IsCx L) (a b : W) : IsCx (Hf L a b) :=
  ⟨fun s hs => hs.1.1, fun s hs t hts ht =>
    ⟨(isCx_hs hL a b).down s hs.1 t hts ht, fun h => hs.2 ⟨hts h.1, hts h.2⟩⟩⟩

lemma smp_hs (hK : IsCx K) (hφ : Smp L K φ) (a b : W) :
    Smp (Hs L a b) K fun x => φ (hm a x) := by
  intro β hβ
  have h0 : (β.image fun x => φ (hm a x)).Nonempty := hβ.1.image _
  by_cases hc : cyl () ∈ β
  · refine hK.down _ (hφ _ (hβ.2.1 hc)) _ ?_ h0
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image_of_mem φ ?_
    rcases x with w | w | i
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_po.mpr hx))
    · exact Finset.mem_insert_self _ _
    · exact i.elim
  · refine hK.down _ (hφ _ (hβ.2.2 hc)) _ ?_ h0
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image_of_mem φ ?_
    rcases x with w | w | i
    · exact mem_po.mpr hx
    · exact absurd hx hc
    · exact i.elim

lemma cn_hs [Finite V] [Finite W] [Finite I] (hK : IsCx K) (hL : IsCx L) (hφ : Smp L K φ)
    (a b : W) :
    SE (Cn K L φ g) (Cn K (Hs L a b) (fun x => φ (hm a x)) fun x => g (hm a x)) := by
  have h1 := src_vr (g := fun x => g (hm a x)) hK (isCx_hs hL a b) (smp_hs hK hφ a b)
    (fun _ => old a) {cyl ()}
    (by intro x _ h; simp at h)
    (by
      intro x hx β hβ hxβ
      rw [Finset.mem_singleton] at hx
      subst hx
      refine ⟨Finset.insert_nonempty _ _, fun _ => ?_,
        fun h => absurd (Finset.mem_insert_of_mem hxβ) h⟩
      rw [po_insert_old, Finset.insert_comm b a, Finset.insert_idem]
      exact hβ.2.1 hxβ)
    (by
      intro x hx β _ _
      rw [Finset.mem_singleton] at hx
      subst hx
      rfl)
  refine (cn_map (j₁ := (id : V → V)) (j₂ := (old : W → Vx W Unit Empty)) hK hL hφ injective_id
    (fun x y h => by simpa using h) (fun t => by simp) ?_ (fun w => rfl) (fun w => rfl)).trans h1
  intro t
  constructor
  · rintro ⟨ht, hc⟩
    have hc' : cyl () ∉ t := hc _ (Finset.mem_singleton_self _)
    refine ⟨po t, ht.2.2 hc', ?_⟩
    ext x
    rw [Finset.mem_image]
    rcases x with w | w | i
    · constructor
      · rintro ⟨w', hw', h⟩
        rw [← h]; exact mem_po.mp hw'
      · intro h; exact ⟨w, mem_po.mpr h, rfl⟩
    · constructor
      · rintro ⟨w', _, h⟩
        simp at h
      · intro h; exact absurd h hc'
    · exact i.elim
  · rintro ⟨s, hs, rfl⟩
    have hc : cyl () ∉ s.image (old : W → Vx W Unit Empty) := by simp
    have hp : po (s.image (old : W → Vx W Unit Empty)) = s := by
      ext x
      rw [mem_po]
      simp
    exact ⟨⟨(hL.ne s hs).image _, fun h => absurd h hc, fun _ => by rw [hp]; exact hs⟩,
      fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hc⟩

/-- Halving an edge of the source does not change the cone. -/
lemma cn_half [Finite V] [Finite W] [Finite I] (hK : IsCx K) (hL : IsCx L) (hφ : Smp L K φ)
    (a b : W) :
    SE (Cn K L φ g) (Cn K (Hf L a b) (fun x => φ (hm a x)) fun x => g (hm a x)) := by
  have hs := isCx_hs hL a b
  have hf := isCx_hf hL a b
  have hsm := smp_hs hK hφ a b
  have hsm' : Smp (Hf L a b) K fun x => φ (hm a x) := fun β hβ => hsm β hβ.1
  have hC := isCx_cn (g := fun x => g (hm a x)) hK hs hsm
  have key : SE0 (Cn K (Hf L a b) (fun x => φ (hm a x)) fun x => g (hm a x))
      (Cn K (Hs L a b) (fun x => φ (hm a x)) fun x => g (hm a x)) := by
    have hbad : ∀ s ∈ Cn K (Hs L a b) (fun x => φ (hm a x)) (fun x => g (hm a x)),
        s ∉ Cn K (Hf L a b) (fun x => φ (hm a x)) (fun x => g (hm a x)) →
        pc s ∈ Hs L a b ∧ old a ∈ pc s ∧ old b ∈ pc s := by
      intro s hs1 hs2
      have h1 : pc s ∈ Hs L a b :=
        hs1.2.1.resolve_left fun h => hs2 ⟨hs1.1, Or.inl h, hs1.2.2⟩
      refine ⟨h1, ?_⟩
      by_contra h
      exact hs2 ⟨hs1.1, Or.inr ⟨h1, h⟩, hs1.2.2⟩
    refine tog (cyl (cyl ())) hC (isCx_cn hK hf hsm')
      (fun s h => ⟨h.1, h.2.1.imp_right fun h' => h'.1, h.2.2⟩) ?_ ?_
    · intro s hs1 hs2
      obtain ⟨h1, h2, h3⟩ := hbad s hs1 hs2
      have h4 : insert (cyl ()) (pc s) ∈ Hs L a b := by
        refine ⟨Finset.insert_nonempty _ _, fun _ => ?_,
          fun h => absurd (Finset.mem_insert_self _ _) h⟩
        rw [po_insert_cyl, Finset.insert_eq_of_mem (a := b) (mem_po.mpr h3),
          Finset.insert_eq_of_mem (mem_po.mpr h2)]
        by_cases hc : cyl () ∈ pc s
        · have := h1.2.1 hc
          rwa [Finset.insert_eq_of_mem (a := b) (mem_po.mpr h3),
            Finset.insert_eq_of_mem (mem_po.mpr h2)] at this
        · exact h1.2.2 hc
      refine ⟨Finset.insert_nonempty _ _, Or.inr (by rw [pc_insert_cyl]; exact h4),
        fun i hi => ?_, fun hn => ?_⟩
      · have hi' : apx i ∈ s := by simpa using hi
        obtain ⟨h5, h6, h7⟩ := hs1.2.2.1 i hi'
        rw [po_insert_cyl, pc_insert_cyl]
        refine ⟨h5, fun w hw => ?_, fun j hj => h7 j (by simpa using hj)⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact h6 (old a) h2
        · exact h6 w hw
      · have hn' : ∀ i, apx i ∉ s := fun i hi => hn i (Finset.mem_insert_of_mem hi)
        rw [po_insert_cyl, pc_insert_cyl, Finset.image_insert, Finset.insert_eq_of_mem]
        · exact hs1.2.2.2 hn'
        · exact Finset.mem_image.mpr ⟨old a, h2, rfl⟩
    · intro s hs1 hs2
      obtain ⟨h1, h2, h3⟩ := hbad s hs1 hs2
      have h4 : old a ∈ pc (s.erase (cyl (cyl ()))) := by
        rw [pc_erase_cyl]; exact Finset.mem_erase.mpr ⟨by simp, h2⟩
      have h5 : old b ∈ pc (s.erase (cyl (cyl ()))) := by
        rw [pc_erase_cyl]; exact Finset.mem_erase.mpr ⟨by simp, h3⟩
      refine ⟨⟨cyl (old a), mem_pc.mp h4⟩, fun h => ?_⟩
      rcases h.2.1 with h6 | h6
      · rw [h6] at h4; simp at h4
      · exact h6.2 ⟨h4, h5⟩
  exact (cn_hs hK hL hφ a b).trans (key.se hC).symm

end Half

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Stage

/-- A subdivision of a complex with positions of the vertices. -/
structure Stg (W P : Type) where
  T : Type
  fin : Finite T
  B : Set (Finset T)
  cx : IsCx B
  pos : T → P
  mu : T → W

instance {W P : Type} (S : Stg W P) : Finite S.T := S.fin

variable {W P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- A longest edge. -/
def Lng (S : Stg W P) (ab : S.T × S.T) : Prop :=
  ab.1 ≠ ab.2 ∧ ({ab.1, ab.2} : Finset S.T) ∈ S.B ∧
    ∀ x y : S.T, x ≠ y → ({x, y} : Finset S.T) ∈ S.B →
      dist (S.pos x) (S.pos y) ≤ dist (S.pos ab.1) (S.pos ab.2)

/-- Positions after the halving of an edge. -/
noncomputable def hpos {T : Type} (pos : T → P) (a b : T) : Vx T Unit Empty → P := fun x =>
  match x with
  | old w => pos w
  | cyl _ => (2⁻¹ : ℝ) • (pos a + pos b)
  | apx i => i.elim

/-- The halving of an edge. -/
noncomputable def Stg.half (S : Stg W P) (a b : S.T) : Stg W P :=
  ⟨Vx S.T Unit Empty, inferInstance, Hf S.B a b, isCx_hf S.cx a b, hpos S.pos a b,
    fun x => S.mu (hm a x)⟩

/-- The halving of a longest edge. -/
noncomputable def Stg.next (S : Stg W P) : Stg W P :=
  if h : ∃ ab, Lng S ab then S.half h.choose.1 h.choose.2 else S

/-- All edges have length at most `r`. -/
def Sh (S : Stg W P) (r : ℝ) : Prop :=
  ∀ x y : S.T, x ≠ y → ({x, y} : Finset S.T) ∈ S.B → dist (S.pos x) (S.pos y) ≤ r

/-- The long edges. -/
def Lg (S : Stg W P) (r : ℝ) : Set (S.T × S.T) :=
  {xy | xy.1 ≠ xy.2 ∧ ({xy.1, xy.2} : Finset S.T) ∈ S.B ∧ r < dist (S.pos xy.1) (S.pos xy.2)}

lemma mid_dist (a b x : P) (h1 : dist a x ≤ dist a b) (h2 : dist b x ≤ dist a b) :
    dist ((2⁻¹ : ℝ) • (a + b)) x ≤ 9 / 10 * dist a b := by
  have e1 : (2⁻¹ : ℝ) • (a + b) - x = (2⁻¹ : ℝ) • ((a - x) + (b - x)) := by module
  have e2 : (a - x) - (b - x) = a - b := by abel
  have h := parallelogram_law_with_norm ℝ (a - x) (b - x)
  rw [e2] at h
  simp only [dist_eq_norm] at h1 h2 ⊢
  rw [e1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have h3 := mul_self_le_mul_self (norm_nonneg (a - x)) h1
  have h4 := mul_self_le_mul_self (norm_nonneg (b - x)) h2
  by_contra hlt
  have h5 : 9 / 5 * ‖a - b‖ < ‖a - x + (b - x)‖ := by linarith [not_le.mp hlt]
  have h6 := mul_self_lt_mul_self (by positivity) h5
  nlinarith [mul_self_nonneg ‖a - b‖]

lemma half_edges (S : Stg W P) {ab : S.T × S.T} (hab : Lng S ab) {x' y' : Vx S.T Unit Empty}
    (hne : x' ≠ y') (h : ({x', y'} : Finset (Vx S.T Unit Empty)) ∈ Hf S.B ab.1 ab.2) :
    (∃ x y, x' = old x ∧ y' = old y ∧ x ≠ y ∧ ({x, y} : Finset S.T) ∈ S.B ∧ (x, y) ≠ ab) ∨
      dist (hpos S.pos ab.1 ab.2 x') (hpos S.pos ab.1 ab.2 y') ≤
        9 / 10 * dist (S.pos ab.1) (S.pos ab.2) := by
  obtain ⟨a, b⟩ := ab
  have hnew : ∀ x : S.T, ∀ s : Finset (Vx S.T Unit Empty), s ∈ Hf S.B a b → cyl () ∈ s →
      old x ∈ s → dist ((2⁻¹ : ℝ) • (S.pos a + S.pos b)) (S.pos x) ≤
        9 / 10 * dist (S.pos a) (S.pos b) := by
    intro x s hs hc hx
    have h1 := hs.1.2.1 hc
    have hx' : x ∈ po s := mem_po.mpr hx
    have h2 : ∀ c ∈ insert a (insert b (po s)), dist (S.pos c) (S.pos x) ≤
        dist (S.pos a) (S.pos b) := by
      intro c hc'
      by_cases hcx : c = x
      · rw [hcx, dist_self]; exact dist_nonneg
      · refine hab.2.2 c x hcx (S.cx.down _ h1 _ ?_ (Finset.insert_nonempty _ _))
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hc'
        · rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx')
    exact mid_dist _ _ _ (h2 a (Finset.mem_insert_self _ _))
      (h2 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  rcases x' with x | x | i
  · rcases y' with y | y | j
    · left
      have hc : cyl () ∉ ({old x, old y} : Finset (Vx S.T Unit Empty)) := by simp
      have h1 := h.1.2.2 hc
      have h2 : po ({old x, old y} : Finset (Vx S.T Unit Empty)) = {x, y} := by
        ext z
        rw [mem_po]
        simp
      rw [h2] at h1
      refine ⟨x, y, rfl, rfl, fun h3 => hne (by rw [h3]), h1, fun h3 => h.2 ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · right
      rw [dist_comm]
      exact hnew x _ h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_insert_self _ _)
    · exact j.elim
  · rcases y' with y | y | j
    · right
      exact hnew y _ h (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact absurd rfl hne
    · exact j.elim
  · exact i.elim

lemma sh_half (S : Stg W P) {ab : S.T × S.T} (hab : Lng S ab) {r : ℝ} (hr : Sh S r) :
    Sh (S.half ab.1 ab.2) r := by
  intro x' y' hne h
  have h0 : dist (S.pos ab.1) (S.pos ab.2) ≤ r := hr _ _ hab.1 hab.2.1
  rcases half_edges S hab hne h with ⟨x, y, rfl, rfl, hxy, hB, -⟩ | h1
  · exact hr x y hxy hB
  · refine le_trans h1 ?_
    linarith [dist_nonneg (x := S.pos ab.1) (y := S.pos ab.2)]

lemma lg_half (S : Stg W P) {ab : S.T × S.T} (hab : Lng S ab) {R : ℝ} (hR : Sh S R)
    (hlt : 9 / 10 * R < dist (S.pos ab.1) (S.pos ab.2)) :
    (Lg (S.half ab.1 ab.2) (9 / 10 * R)).ncard < (Lg S (9 / 10 * R)).ncard := by
  have h1 : Lg (S.half ab.1 ab.2) (9 / 10 * R) ⊆
      (fun xy : S.T × S.T => ((old xy.1, old xy.2) : Vx S.T Unit Empty × Vx S.T Unit Empty)) ''
        (Lg S (9 / 10 * R) \ {ab}) := by
    rintro ⟨x', y'⟩ ⟨hne, hB, hd⟩
    rcases half_edges S hab hne hB with ⟨x, y, rfl, rfl, hxy, hB', hn⟩ | h2
    · exact ⟨(x, y), ⟨⟨hxy, hB', hd⟩, hn⟩, rfl⟩
    · exfalso
      have h3 : dist (S.pos ab.1) (S.pos ab.2) ≤ R := hR _ _ hab.1 hab.2.1
      have h4 : 9 / 10 * R < dist (hpos S.pos ab.1 ab.2 x') (hpos S.pos ab.1 ab.2 y') := hd
      linarith
  have h2 : ab ∈ Lg S (9 / 10 * R) := ⟨hab.1, hab.2.1, hlt⟩
  calc (Lg (S.half ab.1 ab.2) (9 / 10 * R)).ncard ≤ _ := ncard_le_ncard h1 (toFinite _)
    _ ≤ (Lg S (9 / 10 * R) \ {ab}).ncard := ncard_image_le (toFinite _)
    _ < _ := ncard_diff_singleton_lt_of_mem h2 (toFinite _)

lemma next_spec (S : Stg W P) : (∃ ab, Lng S ab ∧ S.next = S.half ab.1 ab.2) ∨
    (S.next = S ∧ ¬ ∃ ab, Lng S ab) := by
  by_cases h : ∃ ab, Lng S ab
  · exact Or.inl ⟨h.choose, h.choose_spec, dif_pos h⟩
  · exact Or.inr ⟨dif_neg h, h⟩

lemma exists_lng (S : Stg W P) {x y : S.T} (hne : x ≠ y) (h : ({x, y} : Finset S.T) ∈ S.B) :
    ∃ ab, Lng S ab := by
  obtain ⟨ab, h1, h2⟩ := exists_max_image
    {xy : S.T × S.T | xy.1 ≠ xy.2 ∧ ({xy.1, xy.2} : Finset S.T) ∈ S.B}
    (fun xy => dist (S.pos xy.1) (S.pos xy.2)) (toFinite _) ⟨(x, y), hne, h⟩
  exact ⟨ab, h1.1, h1.2, fun x y hxy hB => h2 (x, y) ⟨hxy, hB⟩⟩

lemma sh_next {S : Stg W P} {r : ℝ} (hr : Sh S r) : Sh S.next r := by
  rcases next_spec S with ⟨ab, hab, e⟩ | ⟨e, -⟩
  · rw [e]; exact sh_half S hab hr
  · rw [e]; exact hr

lemma sh_step (R : ℝ) : ∀ (m : ℕ) (S : Stg W P), Sh S R → (Lg S (9 / 10 * R)).ncard = m →
    ∃ n, Sh (Stg.next^[n] S) (9 / 10 * R) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hS hm
    by_cases h : Sh S (9 / 10 * R)
    · exact ⟨0, h⟩
    · unfold Sh at h
      push Not at h
      obtain ⟨x, y, hxy, hB, hlt⟩ := h
      rcases next_spec S with ⟨ab, hab, e⟩ | ⟨-, hno⟩
      · have h1 : 9 / 10 * R < dist (S.pos ab.1) (S.pos ab.2) :=
          hlt.trans_le (hab.2.2 x y hxy hB)
        have h2 := lg_half S hab hS h1
        rw [← e, hm] at h2
        obtain ⟨n, hn⟩ := ih _ h2 S.next (sh_next hS) rfl
        exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩
      · exact absurd (exists_lng S hxy hB) hno

/-- The mesh of the subdivisions tends to zero. -/
lemma mesh (S : Stg W P) {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, Sh (Stg.next^[n] S) ε := by
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ Sh S R := by
    obtain ⟨C, hC⟩ := (toFinite (range fun xy : S.T × S.T =>
      dist (S.pos xy.1) (S.pos xy.2))).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun x y _ _ => (hC ⟨(x, y), rfl⟩).trans (le_max_left _ _)⟩
  have h1 : ∀ j : ℕ, ∃ n, Sh (Stg.next^[n] S) ((9 / 10) ^ j * R) := by
    intro j
    induction j with
    | zero => exact ⟨0, by simpa using hR⟩
    | succ j ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn'⟩ := sh_step _ _ _ hn rfl
      refine ⟨n' + n, ?_⟩
      rw [Function.iterate_add_apply]
      have h2 : (9 / 10 : ℝ) ^ (j + 1) * R = 9 / 10 * ((9 / 10) ^ j * R) := by ring
      rw [h2]
      exact hn'
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (R + 1) by positivity)
    (by norm_num : (9 / 10 : ℝ) < 1)
  have h2 : (9 / 10 : ℝ) ^ j * R ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at hj
    have h3 : (0 : ℝ) < (9 / 10) ^ j := by positivity
    nlinarith
  obtain ⟨n, hn⟩ := h1 j
  refine ⟨n, fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact fun x y hxy hB => (hn x y hxy hB).trans h2
  | succ m hm ih =>
    rw [Function.iterate_succ_apply']
    exact sh_next ih

lemma hull_dist (S : Stg W P) {r : ℝ} (h : Sh S r) (hr : 0 ≤ r) {β : Finset S.T} (hβ : β ∈ S.B)
    {p p' : P} (hp : p ∈ convexHull ℝ (S.pos '' (β : Set S.T)))
    (hp' : p' ∈ convexHull ℝ (S.pos '' (β : Set S.T))) : dist p p' ≤ r := by
  obtain ⟨x, ⟨w, hw, rfl⟩, y, ⟨w', hw', rfl⟩, hd⟩ := convexHull_exists_dist_ge2 hp hp'
  refine hd.trans ?_
  by_cases hww : w = w'
  · rw [hww, dist_self]; exact hr
  · refine h w w' hww (S.cx.down β hβ _ ?_ (Finset.insert_nonempty _ _))
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hw
    · rw [Finset.mem_singleton.mp hz]; exact hw'

lemma hull_half (S : Stg W P) (a b : S.T) {β : Finset (Vx S.T Unit Empty)}
    (hβ : β ∈ Hf S.B a b) : ∃ β' ∈ S.B,
      convexHull ℝ (hpos S.pos a b '' (β : Set (Vx S.T Unit Empty))) ⊆
        convexHull ℝ (S.pos '' (β' : Set S.T)) ∧ ∀ x ∈ β, hm a x ∈ β' := by
  by_cases hc : cyl () ∈ β
  · have ha : a ∈ insert a (insert b (po β)) := Finset.mem_insert_self _ _
    have hb : b ∈ insert a (insert b (po β)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    refine ⟨insert a (insert b (po β)), hβ.1.2.1 hc,
      convexHull_min ?_ (convex_convexHull ℝ _), ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases x with w | w | i
      · refine subset_convexHull ℝ _ ⟨w, ?_, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_po.mpr hx))
      · show (2⁻¹ : ℝ) • (S.pos a + S.pos b) ∈ _
        rw [smul_add]
        have ha' : S.pos a ∈ convexHull ℝ
            (S.pos '' ((insert a (insert b (po β)) : Finset S.T) : Set S.T)) :=
          subset_convexHull ℝ _ ⟨a, ha, rfl⟩
        have hb' : S.pos b ∈ convexHull ℝ
            (S.pos '' ((insert a (insert b (po β)) : Finset S.T) : Set S.T)) :=
          subset_convexHull ℝ _ ⟨b, hb, rfl⟩
        exact (convex_convexHull ℝ _) ha' hb' (by norm_num) (by norm_num) (by norm_num)
      · exact i.elim
    · intro x hx
      rcases x with w | w | i
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_po.mpr hx))
      · exact ha
      · exact i.elim
  · refine ⟨po β, hβ.1.2.2 hc, convexHull_mono ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases x with w | w | i
      · exact ⟨w, mem_po.mpr hx, rfl⟩
      · exact absurd hx hc
      · exact i.elim
    · intro x hx
      rcases x with w | w | i
      · exact mem_po.mpr hx
      · exact absurd hx hc
      · exact i.elim

end Stage

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Approx
variable {V W P I U : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {K : Set (Finset V)} {X : Set P} {F F' : P → V → ℝ}

/-- A simplicial approximation of a map given by barycentric coordinates. -/
def App {T : Type} (K : Set (Finset V)) (B : Set (Finset T)) (pos : T → P) (φ : T → V)
    (F : P → V → ℝ) : Prop :=
  ∀ β ∈ B, ∀ p ∈ convexHull ℝ (pos '' (β : Set T)),
    ∃ s ∈ K, β.image φ ⊆ s ∧ ∀ v, F p v ≠ 0 → v ∈ s

/-- A continuous map from `X` to the realization of `K`. -/
structure Into (K : Set (Finset V)) (X : Set P) (F : P → V → ℝ) : Prop where
  cont : ContinuousOn F X
  nn : ∀ p ∈ X, ∀ v, 0 ≤ F p v
  car : ∀ p ∈ X, ∃ s ∈ K, (∀ v, v ∉ s → F p v = 0) ∧ ∑ v ∈ s, F p v = 1

lemma App.smp {T : Type} {B : Set (Finset T)} {pos : T → P} {φ : T → V} (hK : IsCx K)
    (hB : IsCx B) (h : App K B pos φ F) : Smp B K φ := by
  intro β hβ
  obtain ⟨w, hw⟩ := hB.ne β hβ
  obtain ⟨s, hs, h1, -⟩ := h β hβ (pos w) (subset_convexHull ℝ _ (mem_image_of_mem pos hw))
  exact hK.down s hs _ h1 ⟨φ w, Finset.mem_image_of_mem φ hw⟩

lemma app_half (S : Stg W P) (a b : S.T) {φ : S.T → V} (h : App K S.B S.pos φ F) :
    App K (S.half a b).B (S.half a b).pos (fun x => φ (hm a x)) F := by
  intro β hβ p hp
  obtain ⟨β', hβ', h1, h2⟩ := hull_half S a b hβ
  obtain ⟨s, hs, h3, h4⟩ := h β' hβ' p (h1 hp)
  refine ⟨s, hs, fun v hv => ?_, h4⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  exact h3 (Finset.mem_image_of_mem φ (h2 x hx))

/-- All simplices of the subdivision lie in `X`. -/
def Inn (S : Stg W P) (X : Set P) : Prop :=
  ∀ β ∈ S.B, convexHull ℝ (S.pos '' (β : Set S.T)) ⊆ X

lemma inn_next {S : Stg W P} (h : Inn S X) : Inn S.next X := by
  rcases next_spec S with ⟨ab, hab, e⟩ | ⟨e, -⟩
  · rw [e]
    intro β hβ
    obtain ⟨β', hβ', h1, -⟩ := hull_half S ab.1 ab.2 hβ
    exact h1.trans (h β' hβ')
  · rw [e]; exact h

lemma inn_iter {S : Stg W P} (h : Inn S X) (n : ℕ) : Inn (Stg.next^[n] S) X := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact inn_next ih

variable [Finite V] [Finite W] [Finite I]

lemma app_next (hK : IsCx K) (S : Stg W P) (g : W → I) {φ : S.T → V}
    (h : App K S.B S.pos φ F) : ∃ φ' : S.next.T → V, App K S.next.B S.next.pos φ' F ∧
      SE (Cn K S.B φ fun x => g (S.mu x)) (Cn K S.next.B φ' fun x => g (S.next.mu x)) := by
  rcases next_spec S with ⟨ab, hab, e⟩ | ⟨e, -⟩
  · rw [e]
    exact ⟨fun x => φ (hm ab.1 x), app_half S ab.1 ab.2 h,
      cn_half (g := fun x => g (S.mu x)) hK S.cx (h.smp hK S.cx) ab.1 ab.2⟩
  · rw [e]
    exact ⟨φ, h, SE.refl (isCx_cn hK S.cx (h.smp hK S.cx))⟩

lemma app_ge (hK : IsCx K) (S : Stg W P) (g : W → I) (n : ℕ) {φ : (Stg.next^[n] S).T → V}
    (h : App K (Stg.next^[n] S).B (Stg.next^[n] S).pos φ F) (m : ℕ) (hm : n ≤ m) :
    ∃ φ' : (Stg.next^[m] S).T → V, App K (Stg.next^[m] S).B (Stg.next^[m] S).pos φ' F ∧
      SE (Cn K (Stg.next^[n] S).B φ fun x => g ((Stg.next^[n] S).mu x))
        (Cn K (Stg.next^[m] S).B φ' fun x => g ((Stg.next^[m] S).mu x)) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨φ, h, SE.refl (isCx_cn hK (Stg.next^[n] S).cx (h.smp hK (Stg.next^[n] S).cx))⟩
  | succ m hm ih =>
    obtain ⟨φ', h1, h2⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨φ'', h3, h4⟩ := app_next hK (Stg.next^[m] S) g h1
    exact ⟨φ'', h3, h2.trans h4⟩

omit [Finite V] in
lemma exists_big [Fintype V] (hF : Into K X F) {p : P} (hp : p ∈ X) :
    ∃ v, ((Fintype.card V : ℝ))⁻¹ ≤ F p v := by
  obtain ⟨s, hs, h1, h2⟩ := hF.car p hp
  by_contra h
  push Not at h
  have hne : s.Nonempty := by
    by_contra h3
    rw [Finset.not_nonempty_iff_eq_empty] at h3
    rw [h3, Finset.sum_empty] at h2
    norm_num at h2
  have h3 : ∑ v ∈ s, F p v < ∑ _v ∈ s, ((Fintype.card V : ℝ))⁻¹ :=
    Finset.sum_lt_sum_of_nonempty hne fun v _ => h v
  rw [h2, Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : (s.card : ℝ) ≤ Fintype.card V := by exact_mod_cast s.card_le_univ
  have h5 : 0 < (Fintype.card V : ℝ) := lt_of_lt_of_le (by exact_mod_cast hne.card_pos) h4
  have h6 : (s.card : ℝ) * ((Fintype.card V : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one h5).mpr h4
  linarith

/-- The vertices with large coordinates. -/
def Fine [Fintype V] (S : Stg W P) (F : P → V → ℝ) (φ : S.T → V) : Prop :=
  ∀ β ∈ S.B, ∀ p ∈ convexHull ℝ (S.pos '' (β : Set S.T)), ∀ w ∈ β,
    ((Fintype.card V : ℝ))⁻¹ / 2 < F p (φ w)

omit [Finite V] [Finite W] in
lemma exists_fine [Fintype V] [Nonempty V] (hX : IsCompact X) {S : Stg W P} (hS : Inn S X)
    (hF : Into K X F) : ∃ N, ∀ n ≥ N, ∃ φ, Fine (Stg.next^[n] S) F φ := by
  have hc : 0 < ((Fintype.card V : ℝ))⁻¹ := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have h1 := hX.uniformContinuousOn_of_continuous hF.cont
  rw [Metric.uniformContinuousOn_iff] at h1
  obtain ⟨δ, hδ, h2⟩ := h1 _ (half_pos hc)
  obtain ⟨N, hN⟩ := mesh S (half_pos hδ)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := inn_iter hS n
  let φ₀ : (Stg.next^[n] S).T → V := fun w =>
    if h : (Stg.next^[n] S).pos w ∈ X then (exists_big hF h).choose else Classical.arbitrary V
  refine ⟨φ₀, fun β hβ p hp w hw => ?_⟩
  have h4 : (Stg.next^[n] S).pos w ∈ convexHull ℝ ((Stg.next^[n] S).pos '' (β : Set _)) :=
    subset_convexHull ℝ _ (mem_image_of_mem _ hw)
  have h5 : (Stg.next^[n] S).pos w ∈ X := h3 β hβ h4
  have h6 : ((Fintype.card V : ℝ))⁻¹ ≤ F ((Stg.next^[n] S).pos w) (φ₀ w) := by
    show _ ≤ F _ (if h : (Stg.next^[n] S).pos w ∈ X then (exists_big hF h).choose
      else Classical.arbitrary V)
    rw [dif_pos h5]
    exact (exists_big hF h5).choose_spec
  have h7 : dist p ((Stg.next^[n] S).pos w) < δ :=
    (hull_dist _ (hN n hn) (half_pos hδ).le hβ hp h4).trans_lt (half_lt_self hδ)
  have h8 := (dist_le_pi_dist (F p) (F ((Stg.next^[n] S).pos w)) (φ₀ w)).trans_lt
    (h2 p (h3 β hβ hp) _ h5 h7)
  rw [Real.dist_eq] at h8
  have := (abs_lt.mp h8).1
  linarith

lemma contig_fine [Fintype V] (hK : IsCx K) (S : Stg W P) (g : W → I) {φ φ₀ : S.T → V}
    (h : App K S.B S.pos φ F) (h₀ : Fine S F φ₀) :
    SE (Cn K S.B φ fun x => g (S.mu x)) (Cn K S.B φ₀ fun x => g (S.mu x)) := by
  refine contig hK S.cx fun β hβ => ?_
  obtain ⟨w, hw⟩ := S.cx.ne β hβ
  have hp := subset_convexHull ℝ _ (mem_image_of_mem S.pos (Finset.mem_coe.mpr hw))
  obtain ⟨s, hs, h1, h2⟩ := h β hβ (S.pos w) hp
  refine hK.down s hs _ (Finset.union_subset h1 fun v hv => ?_)
    ⟨φ w, Finset.mem_union_left _ (Finset.mem_image_of_mem φ hw)⟩
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
  refine h2 _ (ne_of_gt (lt_of_le_of_lt ?_ (h₀ β hβ _ hp w' hw')))
  positivity

omit [Finite V] [Finite W] in
lemma app_of_fine [Fintype V] {S : Stg W P} (hS : Inn S X) (hF' : Into K X F') {φ₀ : S.T → V}
    (h₀ : Fine S F φ₀) (hc : ∀ p ∈ X, ∀ v, |F p v - F' p v| ≤ ((Fintype.card V : ℝ))⁻¹ / 2) :
    App K S.B S.pos φ₀ F' := by
  intro β hβ p hp
  obtain ⟨s, hs, h5, -⟩ := hF'.car p (hS β hβ hp)
  refine ⟨s, hs, fun v hv => ?_, fun v hv => by_contra fun h => hv (h5 v h)⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  by_contra h
  have h6 := h₀ β hβ p hp w hw
  have h7 := (abs_le.mp (hc p (hS β hβ hp) (φ₀ w))).2
  rw [h5 _ h] at h7
  linarith

/-- The cone of a continuous map is equivalent to `Z`. -/
def CT [Finite U] (K : Set (Finset V)) (S : Stg W P) (g : W → I) (F : P → V → ℝ)
    (Z : Set (Finset U)) : Prop :=
  ∃ n, ∃ φ : (Stg.next^[n] S).T → V, App K (Stg.next^[n] S).B (Stg.next^[n] S).pos φ F ∧
    SE (Cn K (Stg.next^[n] S).B φ fun x => g ((Stg.next^[n] S).mu x)) Z

lemma ct_close [Fintype V] [Nonempty V] [Finite U] (hK : IsCx K) (hX : IsCompact X) {S : Stg W P}
    (hS : Inn S X) {g : W → I} {Z : Set (Finset U)} (hF : Into K X F) (hF' : Into K X F')
    (hc : ∀ p ∈ X, ∀ v, |F p v - F' p v| ≤ ((Fintype.card V : ℝ))⁻¹ / 2) (h : CT K S g F Z) :
    CT K S g F' Z := by
  obtain ⟨n, φ, h1, h2⟩ := h
  obtain ⟨N, hN⟩ := exists_fine hX hS hF
  obtain ⟨φ₀, h0⟩ := hN (max n N) (le_max_right _ _)
  obtain ⟨φ', h3, h4⟩ := app_ge hK S g n h1 (max n N) (le_max_left _ _)
  exact ⟨max n N, φ₀, app_of_fine (inn_iter hS _) hF' h0 hc,
    (contig_fine hK _ g h3 h0).symm.trans (h4.symm.trans h2)⟩

/-- The cone of a continuous map is well defined. -/
lemma ct_unique [Fintype V] [Nonempty V] {U' : Type} [Finite U] [Finite U'] (hK : IsCx K)
    (hX : IsCompact X) {S : Stg W P} (hS : Inn S X) {g : W → I} {Z : Set (Finset U)}
    {Z' : Set (Finset U')} (hF : Into K X F) (h : CT K S g F Z) (h' : CT K S g F Z') :
    SE Z Z' := by
  obtain ⟨n, φ, h1, h2⟩ := h
  obtain ⟨n', φ', h1', h2'⟩ := h'
  obtain ⟨N, hN⟩ := exists_fine hX hS hF
  obtain ⟨φ₀, h0⟩ := hN (max (max n n') N) (le_max_right _ _)
  obtain ⟨ψ, h3, h4⟩ := app_ge hK S g n h1 (max (max n n') N)
    ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨ψ', h3', h4'⟩ := app_ge hK S g n' h1' (max (max n n') N)
    ((le_max_right _ _).trans (le_max_left _ _))
  exact (h2.symm.trans (h4.trans (contig_fine hK _ g h3 h0))).trans
    ((contig_fine hK _ g h3' h0).symm.trans (h4'.symm.trans h2'))

lemma ct_exists [Fintype V] [Nonempty V] (hK : IsCx K) (hX : IsCompact X) {S : Stg W P}
    (hS : Inn S X) (g : W → I) (hF : Into K X F) :
    ∃ n, ∃ φ : (Stg.next^[n] S).T → V,
      CT K S g F (Cn K (Stg.next^[n] S).B φ fun x => g ((Stg.next^[n] S).mu x)) := by
  obtain ⟨N, hN⟩ := exists_fine hX hS hF
  obtain ⟨φ₀, h0⟩ := hN N le_rfl
  have h1 : App K (Stg.next^[N] S).B (Stg.next^[N] S).pos φ₀ F :=
    app_of_fine (inn_iter hS _) hF h0 fun p _ v => by
      rw [sub_self, abs_zero]; positivity
  exact ⟨N, φ₀, N, φ₀, h1, SE.refl (isCx_cn hK (Stg.next^[N] S).cx
    (h1.smp hK (Stg.next^[N] S).cx))⟩

/-- The cone depends only on the homotopy class of the map. -/
lemma ct_homotopy [Fintype V] [Nonempty V] [Finite U] (hK : IsCx K) (hX : IsCompact X)
    {S : Stg W P} (hS : Inn S X) {g : W → I} {Z : Set (Finset U)} (H : ℝ → P → V → ℝ)
    (hH : ContinuousOn (fun q : ℝ × P => H q.1 q.2) (Icc 0 1 ×ˢ X))
    (hH' : ∀ t ∈ Icc (0 : ℝ) 1, Into K X (H t)) (h : CT K S g (H 0) Z) : CT K S g (H 1) Z := by
  have hc : 0 < ((Fintype.card V : ℝ))⁻¹ := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have h1 := (isCompact_Icc.prod hX).uniformContinuousOn_of_continuous hH
  rw [Metric.uniformContinuousOn_iff] at h1
  obtain ⟨δ, hδ, h2⟩ := h1 _ (half_pos hc)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  have hMp : (0 : ℝ) < M + 1 := by positivity
  have key : ∀ i : ℕ, i ≤ M + 1 → CT K S g (H (i / (M + 1))) Z := by
    intro i
    induction i with
    | zero => intro _; simpa using h
    | succ i ih =>
      intro hi
      have hi1 : (i : ℝ) + 1 ≤ M + 1 := by exact_mod_cast hi
      have ht : ((i : ℝ) / (M + 1)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hMp]; linarith⟩
      have ht' : (((i + 1 : ℕ) : ℝ) / (M + 1)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hMp]; push_cast; linarith⟩
      refine ct_close hK hX hS (hH' _ ht) (hH' _ ht') (fun p hp v => ?_) (ih (by omega))
      have h3 : dist (((i : ℝ) / (M + 1)), p) ((((i + 1 : ℕ) : ℝ) / (M + 1)), p) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have h4 : (i : ℝ) / (M + 1) - ((i + 1 : ℕ) : ℝ) / (M + 1) = -(1 / (M + 1)) := by
          push_cast; ring
        rw [h4, abs_neg, abs_of_pos (by positivity)]
        exact hM
      have h5 := (dist_le_pi_dist (H ((i : ℝ) / (M + 1)) p)
        (H (((i + 1 : ℕ) : ℝ) / (M + 1)) p) v).trans_lt
        (h2 _ (mk_mem_prod ht hp) _ (mk_mem_prod ht' hp) h3)
      rw [Real.dist_eq] at h5
      exact h5.le
  have h3 := key (M + 1) le_rfl
  have h4 : (((M + 1 : ℕ) : ℝ) / (M + 1)) = 1 := by push_cast; exact div_self hMp.ne'
  rwa [h4] at h3

end Approx

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx
section Transport
variable {W P I U : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [Finite W] [Finite I] [Finite U]

omit [InnerProductSpace ℝ P] [NormedAddCommGroup P] [Finite W] [Finite I] [Finite U] in
lemma isCx_of_image {V V' : Type} {K : Set (Finset V)} {K' : Set (Finset V')} {j : V → V'}
    (hK : IsCx K) (hKK : ∀ t, t ∈ K' ↔ ∃ s ∈ K, s.image j = t) : IsCx K' := by
  refine ⟨fun t ht => ?_, fun t ht u hut hu => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := (hKK t).mp ht
    exact (hK.ne s hs).image j
  · obtain ⟨s, hs, rfl⟩ := (hKK t).mp ht
    have h1 : (s.filter fun x => j x ∈ u).image j = u := by
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hut hy)
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩, rfl⟩
    refine (hKK u).mpr ⟨_, hK.down s hs _ (Finset.filter_subset _ _) ?_, h1⟩
    rw [← Finset.image_nonempty (f := j), h1]
    exact hu

omit [InnerProductSpace ℝ P] [NormedAddCommGroup P] [Finite W] [Finite I] [Finite U] in
/-- The retraction of an elementary expansion. -/
lemma exists_retract {V : Type} [Fintype V] {K K' : Set (Finset V)} {σ : Finset V} {a : V}
    (hK : IsCx K) (hK' : IsCx K') (ha : a ∈ σ) (hτ : (σ.erase a).Nonempty) (hτK : σ.erase a ∉ K)
    (hKK : K' = insert σ (insert (σ.erase a) K)) :
    ∃ r : (V → ℝ) → (V → ℝ), Continuous r ∧ ∀ y : V → ℝ, (∀ v, 0 ≤ y v) →
      (∃ s ∈ K', (∀ v, v ∉ s → y v = 0) ∧ ∑ v ∈ s, y v = 1) →
      (∀ v, 0 ≤ r y v) ∧ (∃ s ∈ K, (∀ v, v ∉ s → r y v = 0) ∧ ∑ v ∈ s, r y v = 1) ∧
      ∃ s ∈ K', (∀ v, v ∉ s → y v = 0) ∧ (∀ v, v ∉ s → r y v = 0) ∧ ∑ v ∈ s, y v = 1 ∧
        ∑ v ∈ s, r y v = 1 := by
  set τ := σ.erase a with hτd
  let m : (V → ℝ) → ℝ := fun y => τ.inf' hτ fun v => y v
  let co : V → ℝ := fun v => if v = a then (τ.card : ℝ) else if v ∈ τ then -1 else 0
  have haτ : a ∉ τ := Finset.notMem_erase a σ
  have hcoa : co a = τ.card := if_pos rfl
  have hcoτ : ∀ v ∈ τ, co v = -1 := by
    intro v hv
    have h1 : v ≠ a := fun h => haτ (h ▸ hv)
    show (if v = a then (τ.card : ℝ) else if v ∈ τ then -1 else 0) = -1
    rw [if_neg h1, if_pos hv]
  have hco0 : ∀ v, v ∉ σ → co v = 0 := by
    intro v hv
    have h1 : v ≠ a := fun h => hv (h ▸ ha)
    have h2 : v ∉ τ := fun h => hv (Finset.mem_of_mem_erase h)
    show (if v = a then (τ.card : ℝ) else if v ∈ τ then -1 else 0) = 0
    rw [if_neg h1, if_neg h2]
  have hm : Continuous m := Continuous.finset_inf'_apply hτ fun v _ => continuous_apply v
  refine ⟨fun y v => y v + m y * co v,
    continuous_pi fun v => (continuous_apply v).add (hm.mul continuous_const), ?_⟩
  intro y hy0 hys
  have hmle : ∀ v ∈ τ, m y ≤ y v := fun v hv => Finset.inf'_le (fun v => y v) hv
  have hm0 : 0 ≤ m y := Finset.le_inf' _ _ fun v _ => hy0 v
  obtain ⟨v₀, hv₀, hmv⟩ := Finset.exists_mem_eq_inf' hτ fun v => y v
  have hmv' : m y = y v₀ := hmv
  have hnn : ∀ v, 0 ≤ y v + m y * co v := by
    intro v
    by_cases h1 : v = a
    · rw [h1, hcoa]
      exact add_nonneg (hy0 a) (mul_nonneg hm0 (Nat.cast_nonneg _))
    · by_cases h2 : v ∈ τ
      · rw [hcoτ v h2]
        linarith [hmle v h2]
      · have h3 : v ∉ σ := fun h => h2 (Finset.mem_erase.mpr ⟨h1, h⟩)
        rw [hco0 v h3, mul_zero, add_zero]
        exact hy0 v
  refine ⟨hnn, ?_⟩
  obtain ⟨s, hs, hs0, hs1⟩ := hys
  have hcase : s ∈ K ∨ ((∀ v, v ∉ σ → y v = 0) ∧ ∑ v ∈ σ, y v = 1) := by
    have hs' := hs
    rw [hKK] at hs'
    rcases hs' with h | h | h
    · right; rw [← h]; exact ⟨hs0, hs1⟩
    · right
      rw [h] at hs0 hs1
      refine ⟨fun v hv => hs0 v fun h1 => hv (Finset.mem_of_mem_erase h1), ?_⟩
      rw [← Finset.add_sum_erase σ (fun v => y v) ha, hs0 a haτ, zero_add]
      exact hs1
    · exact Or.inl h
  rcases hcase with hsK | ⟨hσ0, hσ1⟩
  · have h1 : ∃ v ∈ τ, v ∉ s := by
      by_contra hne
      push Not at hne
      exact hτK (hK.down s hsK τ hne hτ)
    obtain ⟨v, hv, hvs⟩ := h1
    have h2 : m y = 0 := le_antisymm ((hmle v hv).trans (hs0 v hvs).le) hm0
    have h3 : ∀ v, y v + m y * co v = y v := fun v => by rw [h2, zero_mul, add_zero]
    refine ⟨⟨s, hsK, fun v hv => (h3 v).trans (hs0 v hv), ?_⟩,
      s, hs, hs0, fun v hv => (h3 v).trans (hs0 v hv), hs1, ?_⟩
    · exact (Finset.sum_congr rfl fun v _ => h3 v).trans hs1
    · exact (Finset.sum_congr rfl fun v _ => h3 v).trans hs1
  · have hσK : σ ∈ K' := by rw [hKK]; exact Or.inl rfl
    have h1 : ∀ v, v ∉ σ → y v + m y * co v = 0 := fun v hv => by
      rw [hσ0 v hv, hco0 v hv, mul_zero, add_zero]
    have h2 : ∑ v ∈ σ, (y v + m y * co v) = 1 := by
      rw [Finset.sum_add_distrib, hσ1, ← Finset.mul_sum]
      have h3 : ∑ v ∈ σ, co v = 0 := by
        rw [← Finset.add_sum_erase σ co ha, hcoa, Finset.sum_congr rfl hcoτ, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h3, mul_zero, add_zero]
    have hv₀σ : v₀ ∈ σ := Finset.mem_of_mem_erase hv₀
    have h4 : y v₀ + m y * co v₀ = 0 := by
      rw [hcoτ v₀ hv₀, hmv']; ring
    refine ⟨⟨σ.erase v₀, ?_, fun v hv => ?_, ?_⟩, σ, hσK, hσ0, h1, hσ1, h2⟩
    · have hav : a ∈ σ.erase v₀ :=
        Finset.mem_erase.mpr ⟨fun h => haτ (h ▸ hv₀), ha⟩
      have h5 := hK'.down σ hσK (σ.erase v₀) (Finset.erase_subset _ _) ⟨a, hav⟩
      rw [hKK] at h5
      rcases h5 with h5 | h5 | h5
      · exact absurd (by rw [h5]; exact hv₀σ) (Finset.notMem_erase v₀ σ)
      · rw [h5] at hav
        exact absurd hav haτ
      · exact h5
    · by_cases h5 : v = v₀
      · rw [h5]; exact h4
      · exact h1 v fun h6 => hv (Finset.mem_erase.mpr ⟨h5, h6⟩)
    · rw [← Finset.add_sum_erase σ (fun v => y v + m y * co v) hv₀σ, h4, zero_add] at h2
      exact h2

end Transport
end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx
section ConeOff
variable {V W I : Type} [Finite V] [Finite W] [Finite I]

/-- A complex with a cone on a subcomplex. -/
def Co (Y A : Set (Finset V)) : Set (Finset (Vx V Empty Unit)) :=
  {s | (po s = ∅ ∧ apx () ∈ s) ∨ (po s ∈ Y ∧ (apx () ∈ s → po s ∈ A))}

omit [Finite V] in
lemma isCx_co {Y A : Set (Finset V)} (hY : IsCx Y) (hA : IsCx A) : IsCx (Co Y A) := by
  constructor
  · rintro s (⟨-, h⟩ | ⟨h, -⟩)
    · exact ⟨_, h⟩
    · obtain ⟨x, hx⟩ := hY.ne _ h
      exact ⟨old x, mem_po.mp hx⟩
  · rintro s hs t hts ht
    by_cases h0 : po t = ∅
    · left
      refine ⟨h0, ?_⟩
      obtain ⟨x, hx⟩ := ht
      rcases x with x | x | x
      · have h1 : x ∈ po t := mem_po.mpr hx
        rw [h0] at h1; simp at h1
      · exact x.elim
      · exact hx
    · have h1 : (po t).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      right
      rcases hs with ⟨h2, -⟩ | ⟨h2, h3⟩
      · obtain ⟨x, hx⟩ := h1
        have := po_mono hts hx
        rw [h2] at this; simp at this
      · exact ⟨hY.down _ h2 _ (po_mono hts) h1,
          fun h4 => hA.down _ (h3 (hts h4)) _ (po_mono hts) h1⟩

/-- The mapping cone of an injective map is the complex with a cone on the image. -/
lemma coneoff {Y A : Set (Finset V)} (hY : IsCx Y) (hA : IsCx A) (hAY : A ⊆ Y)
    {A' : Set (Finset W)} (hA' : IsCx A') {J : W → V} (hJ : Injective J)
    (hJA : ∀ t, t ∈ A ↔ ∃ s ∈ A', s.image J = t) :
    SE (Cn Y A' J fun _ => ()) (Co Y A) := by
  have hK := isCx_co hY hA
  have hsm : Smp A' Y J := fun β hβ => hAY ((hJA _).mpr ⟨β, hβ, rfl⟩)
  have hpo : ∀ s : Finset V, po (s.image (old : V → Vx V Empty Unit)) = s := by
    intro s; ext x; simp [mem_po]
  have hback : ∀ t : Finset (Vx V Empty Unit), apx () ∉ t → (po t).image old = t := by
    intro t ht
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_po.mp hy
    · intro hx
      rcases x with x | x | x
      · exact ⟨x, mem_po.mpr hx, rfl⟩
      · exact x.elim
      · exact absurd hx ht
  have hnapx : ∀ s : Finset V, (apx () : Vx V Empty Unit) ∉ s.image old := by
    intro s; simp
  have hpi : ∀ t : Finset (Vx V Empty Unit), po (insert (apx ()) t) = po t := fun t =>
    po_insert_apx _ _
  have hv : ({apx ()} : Finset (Vx V Empty Unit)) ∈ Co Y A :=
    Or.inl ⟨by ext x; simp [mem_po], Finset.mem_singleton_self _⟩
  refine SE.trans ?_ (cut hK (apx ()) hv)
  refine cn_map (j₁ := (old : V → Vx V Empty Unit)) (j₂ := fun w => old (J w)) hY hA' hsm
    (fun a b h => by injection h) (fun a b h => hJ (by injection h)) ?_ ?_ (fun _ => rfl)
    (fun _ => rfl)
  · intro t
    constructor
    · rintro ⟨h1 | ⟨h1, -⟩, h2⟩
      · exact absurd h1.2 h2
      · exact ⟨po t, h1, hback t h2⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Or.inr ⟨by rw [hpo]; exact hs, fun h => absurd h (hnapx s)⟩, hnapx s⟩
  · intro t
    have himg : ∀ s : Finset W, (s.image fun w => (old (J w) : Vx V Empty Unit)) =
        (s.image J).image old := by
      intro s; rw [Finset.image_image]; rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : po t ∈ A := by
        rcases h3 with ⟨h5, -⟩ | ⟨-, h5⟩
        · rw [hpi] at h5
          rw [← hback t h2, h5] at h1
          simp at h1
        · have := h5 (Finset.mem_insert_self _ _)
          rwa [hpi] at this
      obtain ⟨s, hs, hst⟩ := (hJA _).mp h4
      exact ⟨s, hs, by rw [himg, hst, hback t h2]⟩
    · rintro ⟨s, hs, rfl⟩
      rw [himg]
      have h1 : s.image J ∈ A := (hJA _).mpr ⟨s, hs, rfl⟩
      refine ⟨(hA.ne _ h1).image _, hnapx _, Or.inr ⟨?_, fun _ => ?_⟩⟩
      · rw [hpi, hpo]; exact hAY h1
      · rw [hpi, hpo]; exact h1

/-- Coning off the wedge summands which come from constant maps gives back the complex. -/
lemma cone_wedge {X : Set (Finset V)} {L : Set (Finset W)} (hX : IsCx X) (hL : IsCx L) {v₀ : V}
    (hv : {v₀} ∈ X) (g : W → I) :
    SE (Cn (Cn X L (fun _ => v₀) g) (Cn Pt L (fun _ => ()) g)
      (Vx.map (fun _ => v₀) id id) fun _ => ()) X := by
  have hsm : Smp L X fun _ => v₀ := smp_const hL hv
  have hsm' : Smp L Pt fun _ => () := smp_const hL rfl
  have hY := isCx_cn (g := g) hX hL hsm
  have hA' := isCx_cn (g := g) (isCx_singleton ()) hL hsm'
  have hsing : ∀ S : Finset V, S.Nonempty → (∀ v ∈ S, v = v₀) → S ∈ X := by
    intro S h1 h2
    rw [Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨h1, h2⟩]
    exact hv
  let A : Set (Finset (Vx V W I)) := {t | t ∈ Cn X L (fun _ => v₀) g ∧ ∀ v ∈ po t, v = v₀}
  have hA : IsCx A := ⟨fun s hs => hY.ne s hs.1, fun s hs t hts ht =>
    ⟨hY.down s hs.1 t hts ht, fun v hv => hs.2 v (po_mono hts hv)⟩⟩
  have hJ : Injective (Vx.map (fun _ : Unit => v₀) (id : W → W) (id : I → I)) :=
    Vx.map_inj (fun _ _ _ => rfl) injective_id injective_id
  have hJA : ∀ t, t ∈ A ↔ ∃ s ∈ Cn Pt L (fun _ => ()) g,
      s.image (Vx.map (fun _ : Unit => v₀) (id : W → W) (id : I → I)) = t := by
    intro t
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      let J' : Vx V W I → Vx Unit W I := Vx.map (fun _ => ()) id id
      have e1 : po (t.image J') = (po t).image fun _ => () := by
        ext x
        rw [mem_po, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, hyx⟩
          rcases y with y | y | y
          · exact ⟨y, mem_po.mpr hy, rfl⟩
          · cases hyx
          · cases hyx
        · rintro ⟨y, hy, -⟩
          exact ⟨old y, mem_po.mp hy, rfl⟩
      have e2 : pc (t.image J') = pc t := by
        ext x
        rw [mem_pc, mem_pc, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, hyx⟩
          rcases y with y | y | y
          · cases hyx
          · cases hyx; exact hy
          · cases hyx
        · intro hx
          exact ⟨cyl x, hx, rfl⟩
      have e3 : ∀ i, apx i ∈ t.image J' ↔ apx i ∈ t := by
        intro i
        rw [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, hyx⟩
          rcases y with y | y | y
          · cases hyx
          · cases hyx
          · cases hyx; exact hy
        · intro hx
          exact ⟨apx i, hx, rfl⟩
      refine ⟨t.image J', ⟨h1.image _, by rw [e2]; exact h2, fun i hi => ?_, fun hno => ?_⟩, ?_⟩
      · obtain ⟨h6, h7, h8⟩ := h3 i ((e3 i).mp hi)
        exact ⟨by rw [e1, h6]; rfl, by rw [e2]; exact h7, fun j hj => h8 j ((e3 j).mp hj)⟩
      · have h6 := h4 fun i hi => hno i ((e3 i).mpr hi)
        have h7 : (po (t.image J') ∪ (pc (t.image J')).image fun _ => ()).Nonempty := by
          obtain ⟨x, hx⟩ := hX.ne _ h6
          rcases Finset.mem_union.mp hx with hx | hx
          · exact ⟨(), Finset.mem_union_left _ (by
              rw [e1]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
          · obtain ⟨w, hw, -⟩ := Finset.mem_image.mp hx
            exact ⟨(), Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨w, by rw [e2]; exact hw, rfl⟩)⟩
        have h8 : (po (t.image J') ∪ (pc (t.image J')).image fun _ => ()) ∈
            (Pt : Set (Finset Unit)) :=
          Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨h7, fun _ _ => rfl⟩
        convert h8
      · rw [Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := t)]
        refine Finset.image_congr fun x hx => ?_
        rcases x with x | x | x
        · show old v₀ = old x
          rw [h5 x (mem_po.mpr hx)]
        · rfl
        · rfl
    · rintro ⟨s, ⟨h1, h2, h3, h4⟩, rfl⟩
      set J := Vx.map (fun _ : Unit => v₀) (id : W → W) (id : I → I) with hJd
      have e1 : ∀ v ∈ po (s.image J), v = v₀ ∧ (po s).Nonempty := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (mem_po.mp hx)
        rcases y with y | y | y
        · cases hyx; exact ⟨rfl, y, mem_po.mpr hy⟩
        · cases hyx
        · cases hyx
      have e2 : pc (s.image J) = pc s := by
        ext x
        rw [mem_pc, mem_pc, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, hyx⟩
          rcases y with y | y | y
          · cases hyx
          · cases hyx; exact hy
          · cases hyx
        · intro hx
          exact ⟨cyl x, hx, rfl⟩
      have e3 : ∀ i, apx i ∈ s.image J ↔ apx i ∈ s := by
        intro i
        rw [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, hyx⟩
          rcases y with y | y | y
          · cases hyx
          · cases hyx
          · cases hyx; exact hy
        · intro hx
          exact ⟨apx i, hx, rfl⟩
      refine ⟨⟨h1.image _, by rw [e2]; exact h2, fun i hi => ?_, fun hno => ?_⟩,
        fun v hv => (e1 v hv).1⟩
      · obtain ⟨h6, h7, h8⟩ := h3 i ((e3 i).mp hi)
        refine ⟨?_, by rw [e2]; exact h7, fun j hj => h8 j ((e3 j).mp hj)⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨y, hy⟩ := (e1 x hx).2
        rw [h6] at hy; simp at hy
      · refine hsing _ ?_ ?_
        · obtain ⟨x, hx⟩ := h1
          rcases x with x | x | x
          · exact ⟨v₀, Finset.mem_union_left _ (mem_po.mpr
              (Finset.mem_image.mpr ⟨old x, hx, rfl⟩))⟩
          · exact ⟨v₀, Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨x, by rw [e2]; exact mem_pc.mpr hx, rfl⟩)⟩
          · exact absurd ((e3 x).mpr hx) (hno x)
        · intro v hv
          rcases Finset.mem_union.mp hv with h | h
          · exact (e1 v h).1
          · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h
            exact hw.symm
  refine (coneoff hY hA (fun t ht => ht.1) hA' hJ hJA).trans ?_
  have hfin : Fintype (Vx (Vx V W I) Empty Unit) := Fintype.ofFinite _
  -- first step: the inner apexes
  let S₁ : Finset (Vx (Vx V W I) Empty Unit) := Finset.univ.filter fun x => ∃ i, x = old (apx i)
  have hS₁ : ∀ x, x ∈ S₁ ↔ ∃ i, x = old (apx i) := fun x => by simp [S₁]
  have s1 := vr (isCx_co hY hA) (fun _ => True) (fun _ => apx ()) (fun _ _ _ _ => trivial) S₁
    (fun _ _ _ _ => trivial) (fun b _ h => by
      obtain ⟨i, hi⟩ := (hS₁ _).mp h
      cases hi) (by
      intro b hb s hs hbs _
      obtain ⟨i, rfl⟩ := (hS₁ _).mp hb
      have h1 : apx i ∈ po s := mem_po.mpr hbs
      right
      rw [po_insert_apx]
      rcases hs with ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [h2] at h1; simp at h1
      · refine ⟨h2, fun _ => ⟨h2, fun v hv => ?_⟩⟩
        rw [(h2.2.2.1 i h1).1] at hv; simp at hv)
  refine (s1.2.se (isCx_co hY hA)).symm.trans ?_
  -- second step: the inner cylinder and the outer apex
  let S₂ : Finset (Vx (Vx V W I) Empty Unit) :=
    Finset.univ.filter fun x => (∃ w, x = old (cyl w)) ∨ x = apx ()
  have hS₂ : ∀ x, x ∈ S₂ ↔ (∃ w, x = old (cyl w)) ∨ x = apx () := fun x => by simp [S₂]
  have key : ∀ u : Finset (Vx V W I), (u = ∅ ∨ u ∈ Cn X L (fun _ => v₀) g) → (∀ i, apx i ∉ u) →
      ((∀ v ∈ po u, v = v₀) ∨ (pc u).Nonempty) → insert (old v₀) u ∈ Cn X L (fun _ => v₀) g := by
    intro u h1 h2 h3
    refine ⟨Finset.insert_nonempty _ _, ?_, fun i hi => ?_, fun _ => ?_⟩
    · rw [pc_insert_old]
      rcases h1 with rfl | h1
      · exact Or.inl rfl
      · exact h1.2.1
    · rcases Finset.mem_insert.mp hi with h | h
      · cases h
      · exact absurd h (h2 i)
    · rw [po_insert_old, pc_insert_old]
      rcases h3 with h3 | h3
      · refine hsing _ ⟨v₀, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩ fun v hv => ?_
        rcases Finset.mem_union.mp hv with h | h
        · rcases Finset.mem_insert.mp h with h | h
          · exact h
          · exact h3 v h
        · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h
          exact hw.symm
      · obtain ⟨w, hw⟩ := h3
        rcases h1 with rfl | h1
        · have h4 : cyl w ∈ (∅ : Finset (Vx V W I)) := mem_pc.mp hw
          simp at h4
        · have h4 := h1.2.2.2 h2
          have h5 : v₀ ∈ po u ∪ (pc u).image fun _ => v₀ :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
          rw [Finset.insert_union, Finset.insert_eq_self.mpr h5]
          exact h4
  have s2 := vr s1.1 (fun _ => True) (fun _ => old (old v₀)) (fun _ _ _ _ => trivial) S₂
    (fun _ _ _ _ => trivial) (fun b _ h => by
      rcases (hS₂ _).mp h with ⟨w, hw⟩ | hw
      · cases hw
      · cases hw) (by
      intro b hb s hs hbs _
      obtain ⟨hs, hsn⟩ := hs
      have hno : ∀ i, apx i ∉ po s := fun i hi =>
        hsn trivial (old (apx i)) ((hS₁ _).mpr ⟨i, rfl⟩) (mem_po.mp hi)
      refine ⟨Or.inr ?_, fun _ b' hb' hbs' => ?_⟩
      · rw [po_insert_old]
        have h1 : po s = ∅ ∨ po s ∈ Cn X L (fun _ => v₀) g := by
          rcases hs with h | h
          · exact Or.inl h.1
          · exact Or.inr h.1
        have h2 : apx () ∈ s → ∀ v ∈ po (po s), v = v₀ := by
          intro h3 v hv
          rcases hs with h | h
          · rw [h.1] at hv
            have h4 : old v ∈ (∅ : Finset (Vx V W I)) := mem_po.mp hv
            simp at h4
          · exact (h.2 h3).2 v hv
        have h3 : (∀ v ∈ po (po s), v = v₀) ∨ (pc (po s)).Nonempty := by
          rcases (hS₂ _).mp hb with ⟨w, rfl⟩ | rfl
          · exact Or.inr ⟨w, mem_pc.mpr (mem_po.mpr hbs)⟩
          · exact Or.inl (h2 hbs)
        have h4 := key (po s) h1 hno h3
        refine ⟨h4, fun h5 => ⟨h4, fun v hv => ?_⟩⟩
        rcases Finset.mem_insert.mp h5 with h6 | h6
        · cases h6
        · rw [po_insert_old] at hv
          rcases Finset.mem_insert.mp hv with h7 | h7
          · exact h7
          · exact h2 h6 v h7
      · obtain ⟨i, rfl⟩ := (hS₁ _).mp hb'
        rcases Finset.mem_insert.mp hbs' with h | h
        · cases h
        · exact hsn trivial _ hb' h)
  refine (s2.2.se s1.1).symm.trans (SE.symm ?_)
  refine se_image hX (j := fun v => (old (old v) : Vx (Vx V W I) Empty Unit))
    (fun a b h => by injection h with h; injection h) ?_
  intro t
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : apx () ∉ t := h3 trivial _ ((hS₂ _).mpr (Or.inr rfl))
    have h5 : ∀ w, old (cyl w) ∉ t := fun w => h3 trivial _ ((hS₂ _).mpr (Or.inl ⟨w, rfl⟩))
    have h6 : ∀ i, old (apx i) ∉ t := fun i => h2 trivial _ ((hS₁ _).mpr ⟨i, rfl⟩)
    rcases h1 with h1 | ⟨h1, -⟩
    · exact absurd h1.2 h4
    · have h7 := h1.2.2.2 fun i hi => h6 i (mem_po.mp hi)
      have h8 : pc (po t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        exact fun w hw => h5 w (mem_po.mp (mem_pc.mp hw))
      rw [h8, Finset.image_empty, Finset.union_empty] at h7
      refine ⟨_, h7, ?_⟩
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact mem_po.mp (mem_po.mp hv)
      · intro hx
        rcases x with (x | x | x) | x | x
        · exact ⟨x, mem_po.mpr (mem_po.mpr hx), rfl⟩
        · exact absurd hx (h5 x)
        · exact absurd hx (h6 x)
        · exact x.elim
        · exact absurd hx h4
  · rintro ⟨s, hs, rfl⟩
    have h1 : po (s.image fun v => (old (old v) : Vx (Vx V W I) Empty Unit)) = s.image old := by
      ext x; simp [mem_po, eq_comm]
    have h2 : po (s.image (old : V → Vx V W I)) = s := by
      ext x; simp [mem_po]
    have h3 : pc (s.image (old : V → Vx V W I)) = ∅ := by
      ext x; simp [mem_pc]
    have h4 : s.image (old : V → Vx V W I) ∈ Cn X L (fun _ => v₀) g := by
      refine ⟨(hX.ne s hs).image _, Or.inl h3, fun i hi => ?_, fun _ => ?_⟩
      · simp at hi
      · rw [h2, h3, Finset.image_empty, Finset.union_empty]; exact hs
    refine ⟨⟨Or.inr ⟨by rw [h1]; exact h4, fun h => ?_⟩, fun _ b hb h => ?_⟩, fun _ b hb h => ?_⟩
    · simp at h
    · obtain ⟨i, rfl⟩ := (hS₁ _).mp hb
      simp at h
    · rcases (hS₂ _).mp hb with ⟨w, rfl⟩ | rfl
      · simp at h
      · simp at h

end ConeOff
end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx
section Split
variable {V W₁ W₂ I₁ I₂ : Type}

variable {K : Set (Finset V)} {L₁ : Set (Finset W₁)} {L₂ : Set (Finset W₂)}

variable [Finite V] [Finite W₁] [Finite W₂] [Finite I₁] [Finite I₂]

end Split
end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Ops

/-- Attaching data: a source complex with a vertex map. -/
structure Dt (V : Type) where
  W : Type
  fin : Finite W
  L : Set (Finset W)
  ph : W → V

instance {V : Type} (d : Dt V) : Finite d.W := d.fin

/-- Renaming the target of attaching data. -/
def Dt.map {V V' : Type} (j : V → V') (d : Dt V) : Dt V' := ⟨d.W, d.fin, d.L, fun w => j (d.ph w)⟩

/-- Iterated attachments to a complex on `V`. -/
structure Op (V : Type) where
  U : Type
  fin : Finite U
  e : V → U
  C : Set (Finset V) → Set (Finset U)

instance {V : Type} (O : Op V) : Finite O.U := O.fin

/-- No attachments. -/
def Op.one (V : Type) [h : Finite V] : Op V := ⟨V, h, fun v => v, fun K => K⟩

/-- One more attachment. -/
def Op.ext {V : Type} (O : Op V) (d : Dt V) : Op V :=
  ⟨Vx O.U d.W Unit, inferInstance, fun v => old (O.e v),
    fun K => Cn (O.C K) d.L (fun w => O.e (d.ph w)) fun _ => ()⟩

/-- A list of attachments. -/
def Op.fam {V : Type} (O : Op V) (l : List (Dt V)) : Op V := l.foldl Op.ext O

variable {V V' V'' : Type}

lemma fam_append (O : Op V) (l l' : List (Dt V)) : O.fam (l ++ l') = (O.fam l).fam l' :=
  List.foldl_append

/-- Valid data. -/
structure Vd (K : Set (Finset V)) (d : Dt V) : Prop where
  cx : IsCx d.L
  smp : Smp d.L K d.ph

/-- Good operators. -/
structure Gd (K : Set (Finset V)) (O : Op V) : Prop where
  cx : IsCx (O.C K)
  inj : Injective O.e
  smp : ∀ s ∈ K, s.image O.e ∈ O.C K

lemma gd_one [Finite V] {K : Set (Finset V)} (hK : IsCx K) : Gd K (Op.one V) :=
  ⟨hK, fun _ _ h => h, fun s hs => by
    have : s.image (Op.one V).e = s := Finset.image_id
    rw [this]; exact hs⟩

lemma smp_push {W U : Type} {K : Set (Finset V)} {M : Set (Finset U)} {e : V → U}
    (he : ∀ s ∈ K, s.image e ∈ M) {L : Set (Finset W)} {φ : W → V} (h : Smp L K φ) :
    Smp L M fun w => e (φ w) := by
  intro β hβ
  have h1 := he _ (h β hβ)
  rwa [Finset.image_image] at h1

lemma old_mem {W I : Type} {K : Set (Finset V)} (hK : IsCx K) {L : Set (Finset W)} {φ : W → V}
    {g : W → I} {s : Finset V} (hs : s ∈ K) : s.image (old : V → Vx V W I) ∈ Cn K L φ g := by
  have h1 : pc (s.image (old : V → Vx V W I)) = ∅ := by
    ext x; simp [mem_pc]
  have h2 : po (s.image (old : V → Vx V W I)) = s := by
    ext x; simp [mem_po]
  refine ⟨(hK.ne s hs).image _, Or.inl h1, fun i hi => by simp at hi, fun _ => ?_⟩
  rw [h1, h2, Finset.image_empty, Finset.union_empty]
  exact hs

lemma gd_ext {K : Set (Finset V)} {O : Op V} (h : Gd K O) {d : Dt V} (hd : Vd K d) :
    Gd K (O.ext d) := by
  refine ⟨isCx_cn h.cx hd.cx (smp_push h.smp hd.smp), fun x y hxy => h.inj ?_, fun s hs => ?_⟩
  · have : (old (O.e x) : Vx O.U d.W Unit) = old (O.e y) := hxy
    injection this
  · have h1 := old_mem (L := d.L) (φ := fun w => O.e (d.ph w)) (g := fun _ => ()) h.cx (h.smp s hs)
    rwa [Finset.image_image] at h1

lemma gd_fam {K : Set (Finset V)} : ∀ (l : List (Dt V)) {O : Op V}, Gd K O → (∀ d ∈ l, Vd K d) →
    Gd K (O.fam l)
  | [], _, h, _ => h
  | d :: l, _, h, hl => gd_fam l (gd_ext h (hl d (by simp))) fun d' hd' => hl d' (by simp [hd'])

/-- Isomorphism of operators relative to a renaming of the base. -/
def Rl (K : Set (Finset V)) (O : Op V) (K' : Set (Finset V')) (O' : Op V') (j : V → V') : Prop :=
  ∃ θ : O.U → O'.U, Injective θ ∧ (∀ t, t ∈ O'.C K' ↔ ∃ s ∈ O.C K, s.image θ = t) ∧
    ∀ v, θ (O.e v) = O'.e (j v)

lemma Rl.se {K : Set (Finset V)} {O : Op V} {K' : Set (Finset V')} {O' : Op V'} {j : V → V'}
    (h : Rl K O K' O' j) (hO : Gd K O) : SE (O.C K) (O'.C K') := by
  obtain ⟨θ, h1, h2, -⟩ := h
  exact se_image hO.cx h1 h2

lemma rl_refl (K : Set (Finset V)) (O : Op V) : Rl K O K O fun v => v :=
  ⟨fun x => x, fun _ _ h => h, fun t => ⟨fun h => ⟨t, h, Finset.image_id⟩, by
    rintro ⟨s, hs, rfl⟩
    have : s.image (fun x : O.U => x) = s := Finset.image_id
    rw [this]; exact hs⟩, fun _ => rfl⟩

lemma rl_trans {K : Set (Finset V)} {O : Op V} {K' : Set (Finset V')} {O' : Op V'}
    {K'' : Set (Finset V'')} {O'' : Op V''} {j : V → V'} {j' : V' → V''}
    (h : Rl K O K' O' j) (h' : Rl K' O' K'' O'' j') : Rl K O K'' O'' fun v => j' (j v) := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  obtain ⟨θ', h1', h2', h3'⟩ := h'
  refine ⟨fun x => θ' (θ x), fun x y hxy => h1 (h1' hxy), fun t => ?_, fun v => ?_⟩
  · rw [h2']
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (h2 s).mp hs
      exact ⟨u, hu, by rw [Finset.image_image]; rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.image θ, (h2 _).mpr ⟨u, hu, rfl⟩, by rw [Finset.image_image]; rfl⟩
  · show θ' (θ (O.e v)) = _
    rw [h3, h3']

lemma rl_ext {K : Set (Finset V)} {O : Op V} {K' : Set (Finset V')} {O' : Op V'} {j : V → V'}
    (h : Rl K O K' O' j) (d : Dt V) : Rl K (O.ext d) K' (O'.ext (d.map j)) j := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  refine ⟨Vx.map θ (fun w => w) (fun i => i), map_inj h1 (fun _ _ h => h) (fun _ _ h => h),
    fun t => ?_, fun v => ?_⟩
  · refine cn_map_iff (K := O.C K) (L := d.L) (φ := fun w => O.e (d.ph w)) (g := fun _ => ())
      (K' := O'.C K') (L' := d.L) (φ' := fun w => O'.e (j (d.ph w))) (g' := fun _ => ())
      h1 (j₂ := fun w => w) (fun _ _ h => h) h2 (fun t => ?_) (fun w => (h3 _).symm) (fun _ => rfl) t
    constructor
    · exact fun h => ⟨t, h, Finset.image_id⟩
    · rintro ⟨s, hs, rfl⟩
      have : s.image (fun x : d.W => x) = s := Finset.image_id
      rw [this]; exact hs
  · show (old (θ (O.e v)) : Vx O'.U d.W Unit) = old (O'.e (j v))
    rw [h3]

lemma rl_fam {K : Set (Finset V)} {K' : Set (Finset V')} {j : V → V'} :
    ∀ (l : List (Dt V)) {O : Op V} {O' : Op V'}, Rl K O K' O' j →
      Rl K (O.fam l) K' (O'.fam (l.map (Dt.map j))) j
  | [], _, _, h => h
  | d :: l, _, _, h => rl_fam l (rl_ext h d)

lemma map_id_list (l : List (Dt V)) : l.map (Dt.map fun v => v) = l := by
  have : (Dt.map fun v : V => v) = id := by
    funext d; rfl
  rw [this, List.map_id]

lemma sw_iff {U W I W₂ I₂ : Type} {K : Set (Finset U)} {L : Set (Finset W)} {φ : W → U} {g : W → I}
    {ψ : W₂ → U} {g₂ : W₂ → I₂} {L₂ : Set (Finset W₂)} (t : Finset (Vx (Vx U W₂ I₂) W I)) :
    t ∈ Cn (Cn K L₂ ψ g₂) L (fun w => old (φ w)) g ↔
      ∃ s ∈ Cn (Cn K L φ g) L₂ (fun w => old (ψ w)) g₂, s.image sw = t := by
  constructor
  · intro ht
    refine ⟨t.image sw, sw_mem ht, ?_⟩
    ext x
    rw [mem_sw, mem_sw, sw_sw]
  · rintro ⟨s, hs, rfl⟩
    exact sw_mem hs

lemma rl_swap (K : Set (Finset V)) (O : Op V) (d d' : Dt V) :
    Rl K ((O.ext d).ext d') K ((O.ext d').ext d) fun v => v := by
  exact ⟨sw, sw_inj, sw_iff, fun v => rfl⟩

/-- The order of attachments does not matter. -/
lemma rl_perm (K : Set (Finset V)) {l l' : List (Dt V)} (h : l.Perm l') :
    ∀ O : Op V, Rl K (O.fam l) K (O.fam l') fun v => v := by
  induction h with
  | nil => exact fun O => rl_refl K O
  | cons d _ ih => exact fun O => ih (O.ext d)
  | swap d d' l =>
    intro O
    have := rl_fam l (rl_swap K O d' d)
    rwa [map_id_list] at this
  | trans _ _ ih ih' => exact fun O => rl_trans (ih O) (ih' O)

/-- Data which give equivalent results for all extensions of the complex. -/
def Ev (K : Set (Finset V)) (d d' : Dt V) : Prop :=
  ∀ (U : Type) [Finite U] (M : Set (Finset U)) (e : V → U), IsCx M → Injective e →
    (∀ s ∈ K, s.image e ∈ M) →
    SE (Cn M d.L (fun w => e (d.ph w)) fun _ => ()) (Cn M d'.L (fun w => e (d'.ph w)) fun _ => ())

lemma Ev.refl {K : Set (Finset V)} {d : Dt V} (h : Vd K d) : Ev K d d := fun _ _ _ _ hM _ he =>
  SE.refl (isCx_cn hM h.cx (smp_push he h.smp))

lemma Ev.symm {K : Set (Finset V)} {d d' : Dt V} (h : Ev K d d') : Ev K d' d :=
  fun U _ M e h1 h2 h3 => (h U M e h1 h2 h3).symm

lemma Ev.trans {K : Set (Finset V)} {d d' d'' : Dt V} (h : Ev K d d') (h' : Ev K d' d'') :
    Ev K d d'' := fun U _ M e h1 h2 h3 => (h U M e h1 h2 h3).trans (h' U M e h1 h2 h3)

/-- Families with equivalent members give equivalent complexes. -/
lemma fam_ev {K : Set (Finset V)} {l l' : List (Dt V)} (h : List.Forall₂ (Ev K) l l') :
    (∀ d ∈ l, Vd K d) → (∀ d ∈ l', Vd K d) → ∀ O : Op V, Gd K O →
      SE ((O.fam l).C K) ((O.fam l').C K) := by
  induction h with
  | nil => exact fun _ _ O hO => SE.refl hO.cx
  | @cons d d' l l' hd _ ih =>
    intro h1 h2 O hO
    have hv := h1 d (by simp)
    have hv' := h2 d' (by simp)
    have hl' : ∀ d ∈ l', Vd K d := fun d hd => h2 d (by simp [hd])
    have h3 := ih (fun d hd => h1 d (by simp [hd])) hl' (O.ext d) (gd_ext hO hv)
    have hg := gd_fam l' hO hl'
    have h4 : ∀ d₀ : Dt V, Vd K d₀ → SE ((O.fam (d₀ :: l')).C K) (((O.fam l').ext d₀).C K) := by
      intro d₀ hd₀
      have h5 := (rl_perm K (List.perm_append_comm (l₁ := [d₀]) (l₂ := l')) O).se
        (gd_ext (gd_fam [] hO (by simp)) hd₀ |> fun h => gd_fam l' h hl')
      rw [fam_append O l' [d₀]] at h5
      exact h5
    exact h3.trans ((h4 d hv).trans ((hd _ _ _ hg.cx hg.inj hg.smp).trans (h4 d' hv').symm))

end Ops

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Wedge
variable {V W W' : Type} [Finite V] [Finite W] [Finite W']

/-- Attaching a cone through a constant map. -/
def cst {V W : Type} [h : Finite W] (T : Set (Finset W)) (v : V) : Dt V := ⟨W, h, T, fun _ => v⟩

/-- The operator of attaching several cones through a constant map. -/
def wo {V W : Type} [Finite V] [Finite W] (T : Set (Finset W)) (v : V) (a : ℕ) : Op V :=
  (Op.one V).fam (List.replicate a (cst T v))

/-- The wedge with several suspensions. -/
def wg (K : Set (Finset V)) (v : V) (T : Set (Finset W)) (a : ℕ) : Set (Finset (wo T v a).U) :=
  (wo T v a).C K

variable {K : Set (Finset V)} {T : Set (Finset W)} {T' : Set (Finset W')}

omit [Finite V] in
lemma vd_cst (hT : IsCx T) {v : V} (hv : {v} ∈ K) : Vd K (cst T v) := ⟨hT, smp_const hT hv⟩

lemma forall_rep {α : Type 1} {P : α → Prop} {x : α} (h : P x) (a : ℕ) :
    ∀ y ∈ List.replicate a x, P y := fun y hy => by
  rw [List.eq_of_mem_replicate hy]; exact h

lemma gd_wo (hK : IsCx K) (hT : IsCx T) {v : V} (hv : {v} ∈ K) (a : ℕ) : Gd K (wo T v a) :=
  gd_fam _ (gd_one hK) (forall_rep (vd_cst hT hv) a)

lemma isCx_wg (hK : IsCx K) (hT : IsCx T) {v : V} (hv : {v} ∈ K) (a : ℕ) : IsCx (wg K v T a) :=
  (gd_wo hK hT hv a).cx

omit [Finite V] in
lemma ev_contig {d : Dt V} {φ' : d.W → V} (hd : IsCx d.L)
    (h : ∀ β ∈ d.L, β.image d.ph ∪ β.image φ' ∈ K) : Ev K d ⟨d.W, d.fin, d.L, φ'⟩ := by
  intro U _ M e hM he hs
  refine contig hM hd fun β hβ => ?_
  have h1 := hs _ (h β hβ)
  rw [Finset.image_union, Finset.image_image, Finset.image_image] at h1
  exact h1

omit [Finite V] in
lemma ev_cst_src (hT : IsCx T) (hT' : IsCx T') (h : SE T T') {v : V} (hv : {v} ∈ K) :
    Ev K (cst T v) (cst T' v) := by
  intro U _ M e hM he hs
  have h1 : {e v} ∈ M := by simpa using hs _ hv
  have h2 := cn_const_src hM h1 hT hT' h
  exact h2

omit [Finite V] [Finite W] in
lemma image_const {β : Finset W} (h : β.Nonempty) (v : V) : β.image (fun _ => v) = {v} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun hx => ⟨h.choose, h.choose_spec, hx.symm⟩⟩

omit [Finite V] in
lemma ev_cst_adj (hT : IsCx T) {v v' : V} (hv : {v, v'} ∈ K) : Ev K (cst T v) (cst T v') := by
  have h0 : ∀ β ∈ T, β.image (fun _ => v) ∪ β.image (fun _ => v') ∈ K := by
    intro β hβ
    rw [image_const (hT.ne β hβ), image_const (hT.ne β hβ)]
    exact hv
  exact ev_contig (d := cst T v) (φ' := fun _ => v') hT h0

/-- Edge connectedness of a complex. -/
def Conn (K : Set (Finset V)) : Prop :=
  ∀ v v', {v} ∈ K → {v'} ∈ K → Relation.EqvGen (fun a b => {a, b} ∈ K) v v'

omit [Finite V] in
lemma ev_cst_eqv (hK : IsCx K) (hT : IsCx T) {v v' : V}
    (h : Relation.EqvGen (fun a b => {a, b} ∈ K) v v') :
    ({v} ∈ K ↔ {v'} ∈ K) ∧ ({v} ∈ K → Ev K (cst T v) (cst T v')) := by
  induction h with
  | rel x y h =>
    have h1 : {x} ∈ K := hK.down _ h _ (by simp) (Finset.singleton_nonempty _)
    have h2 : {y} ∈ K := hK.down _ h _ (by simp) (Finset.singleton_nonempty _)
    exact ⟨iff_of_true h1 h2, fun _ => ev_cst_adj hT h⟩
  | refl x => exact ⟨Iff.rfl, fun h => Ev.refl (vd_cst hT h)⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.mpr h)).symm⟩
  | trans x y z _ _ ih ih' => exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.mp h))⟩

omit [Finite V] in
lemma forall₂_rep {d d' : Dt V} (h : Ev K d d') (a : ℕ) :
    List.Forall₂ (Ev K) (List.replicate a d) (List.replicate a d') := by
  induction a with
  | zero => exact List.Forall₂.nil
  | succ a ih => exact List.Forall₂.cons h ih

lemma wg_src (hK : IsCx K) (hT : IsCx T) (hT' : IsCx T') (h : SE T T') {v : V} (hv : {v} ∈ K)
    (a : ℕ) : SE (wg K v T a) (wg K v T' a) :=
  fam_ev (forall₂_rep (ev_cst_src hT hT' h hv) a) (forall_rep (vd_cst hT hv) a)
    (forall_rep (vd_cst hT' hv) a) _ (gd_one hK)

lemma wg_adj (hK : IsCx K) (hT : IsCx T) {v v' : V}
    (h : Relation.EqvGen (fun a b => {a, b} ∈ K) v v') (hv : {v} ∈ K)
    (a : ℕ) : SE (wg K v T a) (wg K v' T a) := by
  obtain ⟨h1, h2⟩ := ev_cst_eqv hK hT h
  exact fam_ev (forall₂_rep (h2 hv) a) (forall_rep (vd_cst hT hv) a)
    (forall_rep (vd_cst hT (h1.mp hv)) a) _ (gd_one hK)

/-- A combinatorial collapse in the direction of a vertex. -/
structure Cl {V : Type} (a : V) (K K₁ : Set (Finset V)) : Prop where
  cx : IsCx K
  cx₁ : IsCx K₁
  sub : K ⊆ K₁
  ins : ∀ s ∈ K₁, s ∉ K → insert a s ∈ K₁
  era : ∀ s ∈ K₁, s ∉ K → (s.erase a).Nonempty ∧ s.erase a ∉ K

lemma Cl.se {a : V} {K₁ : Set (Finset V)} (h : Cl a K K₁) : SE K K₁ :=
  (tog a h.cx₁ h.cx h.sub h.ins h.era).se h.cx₁

omit [Finite V] in
lemma cl_step {K₁ : Set (Finset V)} {σ : Finset V} {a : V} (hK : IsCx K) (hK₁ : IsCx K₁)
    (ha : a ∈ σ) (hne : (σ.erase a).Nonempty) (h1 : σ ∉ K) (h2 : σ.erase a ∉ K)
    (h : K₁ = insert σ (insert (σ.erase a) K)) : Cl a K K₁ := by
  have h3 : ∀ s ∈ K₁, s ∉ K → s = σ ∨ s = σ.erase a := by
    intro s hs hs'
    rw [h] at hs
    rcases hs with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hs'
  refine ⟨hK, hK₁, fun s hs => by rw [h]; exact Or.inr (Or.inr hs), fun s hs hs' => ?_,
    fun s hs hs' => ?_⟩
  · have h4 : insert a s = σ := by
      rcases h3 s hs hs' with rfl | rfl
      · exact Finset.insert_eq_of_mem ha
      · exact Finset.insert_erase ha
    rw [h4, h]
    exact Or.inl rfl
  · have h4 : s.erase a = σ.erase a := by
      rcases h3 s hs hs' with rfl | rfl
      · rfl
      · exact Finset.erase_idem
    rw [h4]
    exact ⟨hne, h2⟩

omit [Finite V] [Finite W] in
lemma cl_cn {I : Type} {K₁ : Set (Finset V)} {a : V} (hc : Cl a K K₁) {L : Set (Finset W)}
    {φ : W → V} {g : W → I} (hL : IsCx L) (hφ : Smp L K φ) :
    Cl (old a) (Cn K L φ g) (Cn K₁ L φ g) := by
  obtain ⟨hK, hK₁, hsub, h1, h2⟩ := hc
  have hφ₁ : Smp L K₁ φ := fun β hβ => hsub (hφ β hβ)
  have key : ∀ s ∈ Cn K₁ L φ g, s ∉ Cn K L φ g → (∀ i, apx i ∉ s) ∧ po s ∪ (pc s).image φ ∉ K := by
    rintro s ⟨h3, h4, h5, h6⟩ hs'
    have h7 : ∀ i, apx i ∉ s := by
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact hs' ⟨h3, h4, h5, fun hn => absurd hi (hn i)⟩
    exact ⟨h7, fun h => hs' ⟨h3, h4, h5, fun _ => h⟩⟩
  refine ⟨isCx_cn hK hL hφ, isCx_cn hK₁ hL hφ₁,
    fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, fun h => hsub (hs.2.2.2 h)⟩, ?_, ?_⟩
  · intro s hs hs'
    obtain ⟨hn, h3⟩ := key s hs hs'
    have hn' : ∀ i, apx i ∉ insert (old a) s := fun i hi => hn i (by simpa using hi)
    refine ⟨Finset.insert_nonempty _ _, ?_, fun i hi => absurd hi (hn' i), fun _ => ?_⟩
    · rw [pc_insert_old]; exact hs.2.1
    · rw [pc_insert_old, po_insert_old, Finset.insert_union]
      exact h1 _ (hs.2.2.2 hn) h3
  · intro s hs hs'
    obtain ⟨hn, h3⟩ := key s hs hs'
    obtain ⟨h4, h5⟩ := h2 _ (hs.2.2.2 hn) h3
    have h6 : (po s).erase a ∪ (pc s).image φ ∉ K ∧ ((po s).erase a ∪ (pc s).image φ).Nonempty := by
      by_cases h7 : a ∈ (pc s).image φ
      · have h8 : (po s).erase a ∪ (pc s).image φ = po s ∪ (pc s).image φ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (h | h)
            · exact Or.inl h.2
            · exact Or.inr h
          · rintro (h | h)
            · by_cases hx : x = a
              · exact Or.inr (hx ▸ h7)
              · exact Or.inl ⟨hx, h⟩
            · exact Or.inr h
        rw [h8]
        exact ⟨h3, h4.mono (Finset.erase_subset _ _)⟩
      · have h8 : (po s).erase a ∪ (pc s).image φ = (po s ∪ (pc s).image φ).erase a := by
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem h7]
        rw [h8]
        exact ⟨h5, h4⟩
    refine ⟨?_, fun h => ?_⟩
    · rw [nonempty_iff, po_erase_old, pc_erase_old]
      obtain ⟨x, hx⟩ := h6.2
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl ⟨x, h⟩
      · obtain ⟨w, hw, -⟩ := Finset.mem_image.mp h
        exact Or.inr (Or.inl ⟨w, hw⟩)
    · have h7 := h.2.2.2 fun i hi => hn i (Finset.mem_of_mem_erase hi)
      rw [po_erase_old, pc_erase_old] at h7
      exact h6.1 h7

/-- Families of attachments commute with collapses of the base. -/
lemma cl_fam {K₁ : Set (Finset V)} : ∀ (l : List (Dt V)) (O : Op V) (_ : Gd K O) {a : V},
    Cl (O.e a) (O.C K) (O.C K₁) → (∀ d ∈ l, Vd K d) →
      Cl ((O.fam l).e a) ((O.fam l).C K) ((O.fam l).C K₁)
  | [], _, _, _, h, _ => h
  | d :: l, O, hO, a, h, hl => cl_fam l (O.ext d) (gd_ext hO (hl d (by simp)))
      (cl_cn h (hl d (by simp)).cx (smp_push hO.smp (hl d (by simp)).smp))
      fun d' hd' => hl d' (by simp [hd'])

lemma se_fam_cl {K₁ : Set (Finset V)} {a : V} (h : Cl a K K₁) {l : List (Dt V)}
    (hl : ∀ d ∈ l, Vd K d) : SE (((Op.one V).fam l).C K) (((Op.one V).fam l).C K₁) :=
  (cl_fam l (Op.one V) (gd_one h.cx) h hl).se

lemma se_fam_iso {V' : Type} [Finite V'] {K' : Set (Finset V')} {j : V → V'} (hj : Injective j)
    (hK : IsCx K) (h : ∀ t, t ∈ K' ↔ ∃ s ∈ K, s.image j = t) {l : List (Dt V)}
    (hl : ∀ d ∈ l, Vd K d) :
    SE (((Op.one V).fam l).C K) (((Op.one V').fam (l.map (Dt.map j))).C K') :=
  (rl_fam l (O := Op.one V) (O' := Op.one V') ⟨j, hj, h, fun _ => rfl⟩).se
    (gd_fam l (gd_one hK) hl)

lemma map_rep {V' : Type} (j : V → V') (v : V) (a : ℕ) :
    (List.replicate a (cst T v)).map (Dt.map j) = List.replicate a (cst T (j v)) := by
  rw [List.map_replicate]; rfl

/-- The wedge depends only on the class of the complex. -/
lemma wg_transport {V' : Type} [Finite V'] {K' : Set (Finset V')} (hK : IsCx K) (hK' : IsCx K')
    (hT : IsCx T) (h : SE K K') {v : V} (hv : {v} ∈ K) (a : ℕ) :
    ∃ v', {v'} ∈ K' ∧ SE (wg K v T a) (wg K' v' T a) := by
  have key := se_induct (fun (X : Type) [Finite X] (M : Set (Finset X)) =>
    ∃ x, {x} ∈ M ∧ SE (wg K v T a) (wg M x T a)) ?_ ?_ hK hK' h
  · exact key.mp ⟨v, hv, SE.refl (isCx_wg hK hT hv a)⟩
  · intro X X' _ _ M M' j hj hM hM'
    have h1 : ∀ x, {x} ∈ M → SE (wg M x T a) (wg M' (j x) T a) := by
      intro x hx
      have := se_fam_iso hj hM hM' (forall_rep (vd_cst hT hx) a)
      rwa [map_rep] at this
    constructor
    · rintro ⟨x, hx, h2⟩
      exact ⟨j x, (hM' _).mpr ⟨_, hx, by simp⟩, h2.trans (h1 x hx)⟩
    · rintro ⟨y, hy, h2⟩
      obtain ⟨s, hs, h3⟩ := (hM' _).mp hy
      obtain ⟨x, hx⟩ := hM.ne s hs
      have h4 : j x = y := by
        have := Finset.mem_image_of_mem j hx
        rwa [h3, Finset.mem_singleton] at this
      subst h4
      have h5 : {x} ∈ M := hM.down s hs _ (by simpa using hx) (Finset.singleton_nonempty _)
      exact ⟨x, h5, h2.trans (h1 x h5).symm⟩
  · intro X _ M M' σ b hM hM' hb hne hσ hσ' e
    have hc := cl_step hM hM' hb hne hσ hσ' e
    have h1 : ∀ x, {x} ∈ M → SE (wg M x T a) (wg M' x T a) := fun x hx =>
      se_fam_cl hc (forall_rep (vd_cst hT hx) a)
    constructor
    · rintro ⟨x, hx, h2⟩
      exact ⟨x, hc.sub hx, h2.trans (h1 x hx)⟩
    · rintro ⟨x, hx, h2⟩
      by_cases hxM : {x} ∈ M
      · exact ⟨x, hxM, h2.trans (h1 x hxM).symm⟩
      · have h3 := hc.ins _ hx hxM
        have h4 : {b} ∈ M := by
          by_contra h
          have h5 : {b} ∈ M' := hM'.down _ h3 _ (by simp) (Finset.singleton_nonempty _)
          have := (hc.era _ h5 h).1
          simp at this
        have h5 := wg_adj (T := T) hM' hT (Relation.EqvGen.rel b x h3) (hc.sub h4) a
        exact ⟨b, h4, h2.trans (h5.symm.trans (h1 b h4).symm)⟩

end Wedge

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section WedgeSrc
variable {V W I : Type} {K : Set (Finset V)} {T L : Set (Finset W)}

lemma mem_cnu {φ : W → V} {s : Finset (Vx V W Unit)} : s ∈ Cn K L φ (fun _ => ()) ↔
    s.Nonempty ∧ (pc s = ∅ ∨ pc s ∈ L) ∧ (apx () ∈ s → po s = ∅) ∧
      (apx () ∉ s → po s ∪ (pc s).image φ ∈ K) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun h => (h3 () h).1, fun h => h4 fun _ => h⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun i hi => ⟨h3 hi, fun _ _ => rfl, fun _ _ => rfl⟩, fun h => h4 (h ())⟩

/-- The suspension of a complex. -/
def Sg (T : Set (Finset W)) : Set (Finset (Vx Unit W Unit)) := Cn Pt T (fun _ => ()) fun _ => ()

lemma isCx_sg (hT : IsCx T) : IsCx (Sg T) := isCx_cn (isCx_singleton ()) hT (smp_const hT rfl)

lemma mem_pt {s : Finset Unit} : s ∈ Pt ↔ s.Nonempty :=
  ⟨fun h => by rw [show s = {()} from h]; exact Finset.singleton_nonempty _, fun h =>
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨h, fun _ _ => rfl⟩⟩

lemma union_const_mem {v₀ : V} (hv : {v₀} ∈ K) {S : Finset V} (h1 : S.Nonempty)
    (h2 : ∀ v ∈ S, v = v₀) : S ∈ K := by
  rw [Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨h1, h2⟩]
  exact hv

lemma union_image_nonempty {φ : W → V} {s : Finset (Vx V W Unit)} (h : s.Nonempty)
    (h' : apx () ∉ s) : (po s ∪ (pc s).image φ).Nonempty := by
  rcases nonempty_iff.mp h with h1 | h1 | ⟨i, h1⟩
  · exact h1.mono Finset.subset_union_left
  · exact (h1.image _).mono Finset.subset_union_right
  · exact absurd h1 h'

lemma mem_sg {s : Finset (Vx Unit W Unit)} :
    s ∈ Sg T ↔ s.Nonempty ∧ (pc s = ∅ ∨ pc s ∈ T) ∧ (apx () ∈ s → po s = ∅) := by
  rw [Sg, mem_cnu]
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, fun h' => ?_⟩⟩
  exact mem_pt.mpr (union_image_nonempty h.1 h')

lemma exists_image {j : V → W} {t : Finset W} (h : ∀ x ∈ t, ∃ y, j y = x) :
    ∃ s : Finset V, s.image j = t := by
  obtain ⟨s, -, hs⟩ := Finset.subset_set_image_iff.mp
    (show (t : Set W) ⊆ j '' univ from fun x hx => by
      obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, trivial, hy⟩)
  exact ⟨s, hs⟩

lemma pc_image_cyl (β : Finset W) : pc (β.image (cyl : W → Vx V W I)) = β := by
  ext x; simp [mem_pc]

lemma po_image_cyl (β : Finset W) : po (β.image (cyl : W → Vx V W I)) = ∅ := by
  ext x; simp [mem_po]

lemma apx_image_cyl (β : Finset W) (i : I) : apx i ∉ β.image (cyl : W → Vx V W I) := by
  simp

lemma pc_union (s t : Finset (Vx V W I)) : pc (s ∪ t) = pc s ∪ pc t := by
  ext x; simp [mem_pc]

lemma po_union (s t : Finset (Vx V W I)) : po (s ∪ t) = po s ∪ po t := by
  ext x; simp [mem_po]

lemma pc_single_cyl (w : W) : pc ({cyl w} : Finset (Vx V W I)) = {w} := by
  ext x; simp [mem_pc]

lemma po_single_cyl (w : W) : po ({cyl w} : Finset (Vx V W I)) = ∅ := by
  ext x; simp [mem_po]

lemma pc_single_old (v : V) : pc ({old v} : Finset (Vx V W I)) = ∅ := by
  ext x; simp [mem_pc]

lemma po_single_old (v : V) : po ({old v} : Finset (Vx V W I)) = {v} := by
  ext x; simp [mem_po]

lemma pc_single_apx (i : I) : pc ({apx i} : Finset (Vx V W I)) = ∅ := by
  ext x; simp [mem_pc]

lemma po_single_apx (i : I) : po ({apx i} : Finset (Vx V W I)) = ∅ := by
  ext x; simp [mem_po]

/-- A cone over a wedge with a suspension. -/
lemma cn_wedge_src {X Y : Type} [Finite X] [Finite Y] [Finite W] {M : Set (Finset X)}
    {A : Set (Finset Y)} (hM : IsCx M) (hA : IsCx A) (hT : IsCx T) {x₀ : X} {a₀ : Y}
    (hx : {x₀} ∈ M) (ha : {a₀} ∈ A) :
    SE (Cn M (Cn A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => ())
      (Cn (Cn M A (fun _ => x₀) fun _ => ()) (Sg T) (fun _ => old x₀) fun _ => ()) := by
  have hsA : Smp T A fun _ => a₀ := smp_const hT ha
  have hB : IsCx (Cn A T (fun _ => a₀) fun _ => ()) := isCx_cn hA hT hsA
  have hN : IsCx (Cn M (Cn A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => ()) :=
    isCx_cn hM hB (smp_const hB hx)
  have hC : IsCx (Cy A T (fun _ => a₀) fun _ => ()) := isCx_cy hA hT hsA
  have hD : IsCx (Cn M (Cy A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => ()) :=
    isCx_cn hM hC (smp_const hC hx)
  have hS := isCx_sg hT
  have hp : {cyl (apx ())} ∈ Cn M (Cn A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => () := by
    rw [mem_cnu, pc_single_cyl, po_single_cyl]
    refine ⟨Finset.singleton_nonempty _, Or.inr ?_, fun _ => rfl, fun _ => ?_⟩
    · rw [mem_cnu, pc_single_apx, po_single_apx]
      exact ⟨Finset.singleton_nonempty _, Or.inl rfl, fun _ => rfl, fun h => absurd (by simp) h⟩
    · simpa using hx
  have h1 := cut hN (cyl (apx ())) hp
  have hDe : {s ∈ Cn M (Cn A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => () |
      cyl (apx ()) ∉ s} = Cn M (Cy A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => () := by
    ext s
    constructor
    · rintro ⟨h0, h4⟩
      rw [mem_cnu] at h0 ⊢
      obtain ⟨h1, h2, h3⟩ := h0
      exact ⟨h1, h2.imp id fun h => ⟨h, fun i hi => h4 (mem_pc.mp hi)⟩, h3⟩
    · intro h0
      rw [mem_cnu] at h0
      obtain ⟨h1, h2, h3⟩ := h0
      refine ⟨mem_cnu.mpr ⟨h1, h2.imp id fun h => h.1, h3⟩, fun h4 => ?_⟩
      rcases h2 with h2 | h2
      · have := mem_pc.mpr h4
        rw [h2] at this
        simp at this
      · exact h2.2 () (mem_pc.mpr h4)
  rw [hDe] at h1
  -- the link
  have hLc := isCx_lk hN (cyl (apx ()))
  have hLs : Smp (lk (Cn M (Cn A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => ())
      (cyl (apx ()))) (Cn M (Cy A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => ()) id := by
    intro β hβ
    rw [Finset.image_id, ← hDe]
    exact ⟨hN.down _ hβ.2.2 _ (Finset.subset_insert _ _) hβ.1, hβ.2.1⟩
  let S : Finset (Vx X (Vx Y W Unit) Unit) := (toFinite {z | ∃ x, x ≠ x₀ ∧ old x = z}).toFinset
  have hSm : ∀ z, z ∈ S ↔ ∃ x, x ≠ x₀ ∧ old x = z := fun z => by simp [S]
  have h2 := src_vr (g := fun _ => ()) hD hLc hLs (fun _ => old x₀) S
    (fun b _ h => by
      obtain ⟨x, hx1, hx2⟩ := (hSm _).mp h
      injection hx2 with hx2
      exact hx1 hx2)
    (fun b hb β hβ hbβ => by
      obtain ⟨x, hx1, rfl⟩ := (hSm _).mp hb
      obtain ⟨h3, h4, h5⟩ := hβ
      refine ⟨Finset.insert_nonempty _ _, by simpa using h4, ?_⟩
      rw [Finset.insert_comm]
      rw [mem_cnu] at h5 ⊢
      have h6 : apx () ∉ insert (cyl (apx ())) β := fun h => by
        have := h5.2.2.1 h
        rw [po_insert_cyl] at this
        have h7 := mem_po.mpr hbβ
        rw [this] at h7
        simp at h7
      have h7 := h5.2.2.2 h6
      refine ⟨Finset.insert_nonempty _ _, ?_, fun h => absurd h (by simpa using h6), fun _ => ?_⟩
      · rw [pc_insert_old]; exact h5.2.1
      · rw [pc_insert_old, po_insert_old, Finset.insert_union]
        rw [Finset.insert_eq_of_mem]
        · exact h7
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨apx (), ?_, rfl⟩)
          rw [pc_insert_cyl]; exact Finset.mem_insert_self _ _)
    (fun _ _ _ _ _ => rfl)
  let j : Vx Unit W Unit → Vx X (Vx Y W Unit) Unit := Vx.map (fun _ : Unit => x₀) cyl id
  have hj : Injective j := map_inj (fun _ _ _ => rfl) (fun _ _ h => by injection h) injective_id
  have hpcj : ∀ s : Finset (Vx Unit W Unit), pc (s.image j) = (pc s).image cyl := fun s => pc_map s
  have hpoj : ∀ s : Finset (Vx Unit W Unit), po (s.image j) = (po s).image fun _ => x₀ :=
    fun s => po_map s
  have hapj : ∀ s : Finset (Vx Unit W Unit), apx () ∈ s.image j ↔ apx () ∈ s :=
    fun s => apx_map s ()
  have hlk : ∀ t, t ∈ {β ∈ lk (Cn M (Cn A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => ())
      (cyl (apx ())) | ∀ b ∈ S, b ∉ β} ↔ ∃ s ∈ Sg T, s.image j = t := by
    intro t
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      rw [mem_cnu, pc_insert_cyl, po_insert_cyl] at h3
      obtain ⟨-, h5, h6, -⟩ := h3
      have h5 := h5.resolve_left (Finset.insert_ne_empty _ _)
      rw [mem_cnu, pc_insert_apx, po_insert_apx] at h5
      have h7 : po (pc t) = ∅ := h5.2.2.1 (Finset.mem_insert_self _ _)
      have h8 : ∀ x ∈ t, ∃ y, j y = x := by
        rintro (x | x | x) hx
        · by_cases hxx : x = x₀
          · exact ⟨old (), by rw [hxx]; rfl⟩
          · exact absurd hx (h4 _ ((hSm _).mpr ⟨x, hxx, rfl⟩))
        · rcases x with y | w | u
          · have : y ∈ po (pc t) := mem_po.mpr (mem_pc.mpr hx)
            rw [h7] at this
            simp at this
          · exact ⟨cyl w, rfl⟩
          · exact absurd hx h2
        · exact ⟨apx (), rfl⟩
      obtain ⟨s, rfl⟩ := exists_image h8
      refine ⟨s, mem_sg.mpr ⟨Finset.image_nonempty.mp h1, ?_, fun h => ?_⟩, rfl⟩
      · have := h5.2.1
        rwa [hpcj, pc_image_cyl] at this
      · have := h6 (Finset.mem_insert_of_mem ((hapj s).mpr h))
        rw [hpoj] at this
        exact Finset.image_eq_empty.mp this
    · rintro ⟨s, hs, rfl⟩
      rw [mem_sg] at hs
      obtain ⟨h1, h2, h3⟩ := hs
      have h4 : cyl (apx ()) ∉ s.image j := by
        intro h
        have := mem_pc.mpr h
        rw [hpcj] at this
        simp at this
      refine ⟨⟨h1.image _, h4, ?_⟩, fun b hb hb' => ?_⟩
      · rw [mem_cnu, pc_insert_cyl, po_insert_cyl, hpcj, hpoj]
        refine ⟨Finset.insert_nonempty _ _, Or.inr ?_, fun h => ?_, fun h => ?_⟩
        · rw [mem_cnu, pc_insert_apx, po_insert_apx, pc_image_cyl, po_image_cyl]
          exact ⟨Finset.insert_nonempty _ _, h2, fun _ => rfl,
            fun h => absurd (Finset.mem_insert_self _ _) h⟩
        · have := h3 ((hapj s).mp (by simpa using h))
          rw [this]; rfl
        · refine union_const_mem hx ?_ ?_
          · exact ⟨x₀, Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨_, Finset.mem_insert_self _ _, rfl⟩)⟩
          · intro v hv
            rcases Finset.mem_union.mp hv with hv | hv
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv; exact h.symm
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv; exact h.symm
      · obtain ⟨x, hx1, rfl⟩ := (hSm _).mp hb
        have := mem_po.mpr hb'
        rw [hpoj] at this
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp this
        exact hx1 h.symm
  -- the attaching map is homotopic to a constant
  have hbig : ∀ β ∈ Sg T, β.image j ∪ β.image (fun _ => cyl (old a₀)) ∈
      Cn M (Cy A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => () := by
    intro β hβ
    rw [mem_sg] at hβ
    obtain ⟨h1, h2, h3⟩ := hβ
    rw [image_const h1, mem_cnu, pc_union, po_union, pc_single_cyl, po_single_cyl, hpcj, hpoj]
    refine ⟨(Finset.singleton_nonempty _).mono Finset.subset_union_right, Or.inr ?_, fun h => ?_,
      fun h => ?_⟩
    · rw [mem_cy, pc_union, po_union, pc_image_cyl, po_image_cyl, pc_single_old, po_single_old,
        Finset.union_empty, Finset.empty_union]
      refine ⟨(Finset.singleton_nonempty _).mono Finset.subset_union_right, h2, by simp, ?_⟩
      refine union_const_mem ha ⟨a₀, by simp⟩ fun v hv => ?_
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_singleton.mp hv
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv; exact h.symm
    · have h4 : apx () ∈ β.image j := by simpa using h
      rw [h3 ((hapj β).mp h4)]; rfl
    · refine union_const_mem hx ⟨x₀, ?_⟩ fun v hv => ?_
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨old a₀, ?_, rfl⟩)
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · rcases Finset.mem_union.mp hv with hv | hv
        · rw [Finset.union_empty] at hv
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv; exact h.symm
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv; exact h.symm
  have hc1 := contig (g := fun _ => ()) hD hS hbig
  have hedge : {cyl (old a₀), old x₀} ∈
      Cn M (Cy A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => () := by
    rw [mem_cnu, pc_insert_cyl, po_insert_cyl, pc_single_old, po_single_old]
    refine ⟨Finset.insert_nonempty _ _, Or.inr ?_, by simp, fun _ => ?_⟩
    · rw [mem_cy]
      simpa [pc_single_old, po_single_old] using ha
    · simpa using hx
  have hc2 := contig (g := fun _ => ()) (φ := fun _ => cyl (old a₀)) (φ' := fun _ => old x₀) hD hS
    fun β hβ => by
      rw [image_const (hS.ne β hβ), image_const (hS.ne β hβ)]
      exact hedge
  have h3 := cn_map (g := fun _ => ()) (φ := j) (j₁ := id) (j₂ := j) (φ' := id)
    (g' := fun _ => ()) (K' := Cn M (Cy A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => ())
    hD hS
    (fun β hβ => hD.down _ (hbig β hβ) _ Finset.subset_union_left ((hS.ne β hβ).image _))
    injective_id hj (fun t => by simp) hlk (fun _ => rfl) (fun _ => rfl)
  have hx' : {x₀} ∈ M := hx
  have h4 : SE (Cn M (Cn A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => ())
      (Cn (Cn M (Cy A T (fun _ => a₀) fun _ => ()) (fun _ => x₀) fun _ => ()) (Sg T)
        (fun _ => old x₀) fun _ => ()) :=
    h1.symm.trans (h2.symm.trans (h3.symm.trans (hc1.trans hc2)))
  have h5 := co_swap (g := fun _ => ()) (g₂ := fun _ => ()) hM hC hS (smp_const hC hx)
    (smp_const hS hx)
  have hE : IsCx (Cn M (Sg T) (fun _ => x₀) fun _ => ()) := isCx_cn hM hS (smp_const hS hx)
  have hxE : {old x₀} ∈ Cn M (Sg T) (fun _ => x₀) fun _ => () := by
    have := old_mem (L := Sg T) (φ := fun _ => x₀) (g := fun _ => ()) hM hx
    simpa using this
  have h6 := cn_const_src hE hxE hC hA (se_cy (g := fun _ => ()) hA hT hsA).symm
  have h7 := co_swap (g := fun _ => ()) (g₂ := fun _ => ()) hM hA hS (smp_const hA hx)
    (smp_const hS hx)
  exact h4.trans (h5.trans (h6.trans h7.symm))

end WedgeSrc

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Rebase
variable {V W : Type} {K : Set (Finset V)} {T : Set (Finset W)}

/-- Attachments after an operator are attachments to the result of the operator. -/
lemma se_rebase {O : Op V} (hO : Gd K O) {l : List (Dt V)} (hl : ∀ d ∈ l, Vd K d) :
    SE ((O.fam l).C K) (((Op.one O.U).fam (l.map (Dt.map O.e))).C (O.C K)) := by
  have h : Rl K O (O.C K) (Op.one O.U) O.e := ⟨fun x => x, fun _ _ h => h, fun t =>
    ⟨fun h => ⟨t, h, Finset.image_id⟩, by
      rintro ⟨s, hs, rfl⟩
      have h2 : s.image (fun x : O.U => x) ∈ O.C K := by
        rw [show s.image (fun x : O.U => x) = s from Finset.image_id]; exact hs
      exact h2⟩, fun _ => rfl⟩
  exact (rl_fam l h).se (gd_fam l hO hl)

variable [Finite V] [Finite W]

lemma wg_add (hK : IsCx K) (hT : IsCx T) {v : V} (hv : {v} ∈ K) (a b : ℕ) :
    SE (wg K v T (a + b)) (wg (wg K v T a) ((wo T v a).e v) T b) := by
  have h1 := se_rebase (gd_wo hK hT hv a) (forall_rep (vd_cst hT hv) b)
  rw [map_rep] at h1
  have h3 : (Op.one V).fam (List.replicate (a + b) (cst T v)) =
      (wo T v a).fam (List.replicate b (cst T v)) := by
    rw [List.replicate_add, fam_append]; rfl
  unfold wg wo at *
  rw [h3]
  exact h1

omit [Finite V] [Finite W] in
lemma eqv_map {U : Type} {r : V → V → Prop} {r' : U → U → Prop} (f : V → U)
    (h : ∀ a b, r a b → r' (f a) (f b)) {x y : V} (hxy : Relation.EqvGen r x y) :
    Relation.EqvGen r' (f x) (f y) := by
  induction hxy with
  | rel x y hr => exact Relation.EqvGen.rel _ _ (h x y hr)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

omit [Finite V] [Finite W] in
lemma conn_cn (hK : IsCx K) (hne : T.Nonempty) (hT : IsCx T) {v : V} (hv : {v} ∈ K)
    (h : Conn K) : Conn (Cn K T (fun _ => v) fun _ => ()) := by
  have hc : ∀ w, {w} ∈ T → {cyl w, old v} ∈ Cn K T (fun _ => v) fun _ => () := by
    intro w hw
    rw [mem_cnu, pc_insert_cyl, po_insert_cyl, pc_single_old, po_single_old]
    refine ⟨Finset.insert_nonempty _ _, Or.inr (by simpa using hw), by simp, fun _ => ?_⟩
    simpa using hv
  have key : ∀ x, {x} ∈ Cn K T (fun _ => v) (fun _ => ()) →
      Relation.EqvGen (fun a b => {a, b} ∈ Cn K T (fun _ => v) fun _ => ()) x (old v) := by
    intro x hx
    rcases x with x | w | u
    · rw [mem_cnu, pc_single_old, po_single_old] at hx
      have h1 : {x} ∈ K := by simpa using hx.2.2.2 (by simp)
      refine eqv_map old (fun a b hab => ?_) (h x v h1 hv)
      have := old_mem (L := T) (φ := fun _ => v) (g := fun _ => ()) hK hab
      rwa [Finset.image_insert, Finset.image_singleton] at this
    · rw [mem_cnu, pc_single_cyl, po_single_cyl] at hx
      exact Relation.EqvGen.rel _ _ (hc w (by simpa using hx.2.1))
    · obtain ⟨t, ht⟩ := hne
      obtain ⟨w, hw⟩ := hT.ne t ht
      have h1 : {w} ∈ T := hT.down t ht _ (by simpa using hw) (Finset.singleton_nonempty _)
      refine Relation.EqvGen.trans _ (cyl w) _ (Relation.EqvGen.rel _ _ ?_)
        (Relation.EqvGen.rel _ _ (hc w h1))
      rw [mem_cnu, pc_insert_apx, po_insert_apx, pc_single_cyl, po_single_cyl]
      exact ⟨Finset.insert_nonempty _ _, Or.inr h1, fun _ => rfl,
        fun h => absurd (Finset.mem_insert_self _ _) h⟩
  exact fun x y hx hy => (key x hx).trans _ _ _ (key y hy).symm

omit [Finite V] in
lemma conn_fam (hT : IsCx T) (hne : T.Nonempty) {v : V} (hv : {v} ∈ K) :
    ∀ (a : ℕ) (O : Op V), Gd K O → Conn (O.C K) →
      Conn ((O.fam (List.replicate a (cst T v))).C K)
  | 0, _, _, h => h
  | a + 1, O, hO, h => by
    have h1 : {O.e v} ∈ O.C K := by simpa using hO.smp _ hv
    exact conn_fam hT hne hv a (O.ext (cst T v)) (gd_ext hO (vd_cst hT hv))
      (conn_cn hO.cx hne hT h1 h)

lemma conn_wg (hK : IsCx K) (hT : IsCx T) (hne : T.Nonempty) {v : V} (hv : {v} ∈ K)
    (h : Conn K) (a : ℕ) : Conn (wg K v T a) :=
  conn_fam hT hne hv a _ (gd_one hK) h

/-- For connected complexes the base point does not matter. -/
lemma wg_transport' {V' : Type} [Finite V'] {K' : Set (Finset V')} (hK : IsCx K) (hK' : IsCx K')
    (hT : IsCx T) (h : SE K K') {v : V} (hv : {v} ∈ K) {v' : V'} (hv' : {v'} ∈ K')
    (hc : Conn K') (a : ℕ) : SE (wg K v T a) (wg K' v' T a) := by
  obtain ⟨x, hx, h1⟩ := wg_transport hK hK' hT h hv a
  exact h1.trans (wg_adj hK' hT (hc x v' hx hv') hx a)

/-- A cone over a wedge of suspensions. -/
lemma cn_wg_src (hK : IsCx K) (hT : IsCx T) {v : V} (hv : {v} ∈ K) (b : ℕ) :
    ∀ {X : Type} [Finite X] {M : Set (Finset X)} (_ : IsCx M) {x₀ : X} (_ : {x₀} ∈ M),
      SE (Cn M (wg K v T b) (fun _ => x₀) fun _ => ())
        (wg (Cn M K (fun _ => x₀) fun _ => ()) (old x₀) (Sg T) b) := by
  induction b with
  | zero =>
    intro X _ M hM x₀ hx
    exact SE.refl (isCx_cn hM hK (smp_const hK hx))
  | succ b ih =>
    intro X _ M hM x₀ hx
    have hS := isCx_sg hT
    have hw := isCx_wg hK hT hv b
    have hv1 : {(wo T v b).e v} ∈ wg K v T b := by
      have := (gd_wo hK hT hv b).smp _ hv
      rwa [Finset.image_singleton] at this
    have hw1 := isCx_cn (g := fun _ => ()) hw hT (smp_const hT hv1)
    have h1 : SE (Cn M (wg K v T (b + 1)) (fun _ => x₀) fun _ => ())
        (Cn M (Cn (wg K v T b) T (fun _ => (wo T v b).e v) fun _ => ()) (fun _ => x₀)
          fun _ => ()) :=
      cn_const_src hM hx (isCx_wg hK hT hv (b + 1)) hw1 (wg_add hK hT hv b 1)
    have h2 := cn_wedge_src hM hw hT hx hv1
    have h3 := co_swap (g := fun _ => ()) (g₂ := fun _ => ()) hM hw hS (smp_const hw hx)
      (smp_const hS hx)
    have hM' : IsCx (Cn M (Sg T) (fun _ => x₀) fun _ => ()) := isCx_cn hM hS (smp_const hS hx)
    have hx' : {old x₀} ∈ Cn M (Sg T) (fun _ => x₀) fun _ => () := by
      have := old_mem (L := Sg T) (φ := fun _ => x₀) (g := fun _ => ()) hM hx
      simpa using this
    have h4 := ih hM' hx'
    -- families over `M`
    have hd1 : Vd M (cst K x₀) := vd_cst hK hx
    have hd2 : Vd M (cst (Sg T) x₀) := vd_cst hS hx
    have hO1 := gd_ext (gd_ext (gd_one hM) hd2) hd1
    have hO2 := gd_ext (gd_one hM) hd1
    have h5 := se_rebase hO1 (forall_rep hd2 b)
    have h6 := se_rebase hO2 (forall_rep hd2 (b + 1))
    rw [map_rep] at h5 h6
    have h8 : Gd M ((Op.one X).fam (cst (Sg T) x₀ :: cst K x₀ ::
        List.replicate b (cst (Sg T) x₀))) :=
      gd_fam (List.replicate b (cst (Sg T) x₀)) hO1 (forall_rep hd2 b)
    have h7 : SE ((((Op.one X).ext (cst (Sg T) x₀)).ext (cst K x₀)).fam
        (List.replicate b (cst (Sg T) x₀)) |>.C M)
        (((Op.one X).ext (cst K x₀)).fam (List.replicate (b + 1) (cst (Sg T) x₀)) |>.C M) :=
      (rl_perm M (List.Perm.swap (cst K x₀) (cst (Sg T) x₀)
        (List.replicate b (cst (Sg T) x₀))) (Op.one X)).se h8
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.symm.trans (h7.trans h6)))))

end Rebase

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Spheres

/-- The vertices of the cross polytope. -/
structure Ov (j : ℕ) where
  i : Fin j
  b : Bool

lemma ov_inj {j : ℕ} {i i' : Fin j} {b b' : Bool} : (⟨i, b⟩ : Ov j) = ⟨i', b'⟩ ↔ i = i' ∧ b = b' := by
  rw [Ov.mk.injEq]

instance (j : ℕ) : Finite (Ov j) :=
  Finite.of_injective (fun x : Ov j => (x.i, x.b)) fun ⟨_, _⟩ ⟨_, _⟩ h =>
    ov_inj.mpr ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩

/-- The boundary of the cross polytope. -/
def Oct (j : ℕ) : Set (Finset (Ov j)) :=
  {s | s.Nonempty ∧ ∀ i, ¬(⟨i, true⟩ ∈ s ∧ ⟨i, false⟩ ∈ s)}

lemma isCx_oct (j : ℕ) : IsCx (Oct j) :=
  ⟨fun _ hs => hs.1, fun _ hs _ hts ht => ⟨ht, fun i h => hs.2 i ⟨hts h.1, hts h.2⟩⟩⟩

lemma single_oct {j : ℕ} (x : Ov j) : {x} ∈ Oct j := by
  refine ⟨Finset.singleton_nonempty _, fun i h => ?_⟩
  have h1 := Finset.mem_singleton.mp h.1
  have h2 := Finset.mem_singleton.mp h.2
  rw [← h1, ov_inj] at h2
  exact absurd h2.2 (by simp)

/-- The vertices of a suspension of a cross polytope. -/
def os (j : ℕ) : Vx Unit (Ov j) Unit → Ov (j + 1)
  | old _ => ⟨Fin.last j, true⟩
  | cyl w => ⟨w.i.castSucc, w.b⟩
  | apx _ => ⟨Fin.last j, false⟩

lemma os_inj (j : ℕ) : Injective (os j) := by
  rintro (x | x | x) (y | y | y) h
  · rfl
  · exact absurd (ov_inj.mp h).1.symm (Fin.castSucc_lt_last _).ne
  · exact absurd (ov_inj.mp h).2 (by simp)
  · exact absurd (ov_inj.mp h).1 (Fin.castSucc_lt_last _).ne
  · obtain ⟨h1, h2⟩ := ov_inj.mp h
    rcases x with ⟨xi, xb⟩
    rcases y with ⟨yi, yb⟩
    rw [ov_inj.mpr ⟨Fin.castSucc_injective _ h1, h2⟩]
  · exact absurd (ov_inj.mp h).1 (Fin.castSucc_lt_last _).ne
  · exact absurd (ov_inj.mp h).2 (by simp)
  · exact absurd (ov_inj.mp h).1.symm (Fin.castSucc_lt_last _).ne
  · rfl

lemma os_surj (j : ℕ) : Surjective (os j) := by
  rintro ⟨i, b⟩
  induction i using Fin.lastCases with
  | last => cases b
            · exact ⟨apx (), rfl⟩
            · exact ⟨old (), rfl⟩
  | cast i => exact ⟨cyl ⟨i, b⟩, rfl⟩
lemma os_iff (j : ℕ) (t : Finset (Ov (j + 1))) :
    t ∈ Oct (j + 1) ↔ ∃ s ∈ Sg (Oct j), s.image (os j) = t := by
  have key : ∀ s : Finset (Vx Unit (Ov j) Unit), s.image (os j) ∈ Oct (j + 1) ↔
      s ∈ Sg (Oct j) := by
    intro s
    have h0 : ∀ x, os j x ∈ s.image (os j) ↔ x ∈ s := fun x =>
      (os_inj j).mem_finset_image
    have h1 : ∀ i b, (⟨i.castSucc, b⟩ : Ov (j + 1)) ∈ s.image (os j) ↔ ⟨i, b⟩ ∈ pc s :=
      fun i b => (h0 (cyl ⟨i, b⟩)).trans mem_pc.symm
    have h2 : (⟨Fin.last j, true⟩ : Ov (j + 1)) ∈ s.image (os j) ↔ old () ∈ s :=
      h0 (old ())
    have h3 : (⟨Fin.last j, false⟩ : Ov (j + 1)) ∈ s.image (os j) ↔ apx () ∈ s :=
      h0 (apx ())
    rw [mem_sg]
    constructor
    · rintro ⟨h4, h5⟩
      refine ⟨Finset.image_nonempty.mp h4, ?_, fun h => ?_⟩
      · rcases (pc s).eq_empty_or_nonempty with h6 | h6
        · exact Or.inl h6
        · refine Or.inr ⟨h6, fun i hi => h5 i.castSucc ?_⟩
          rw [h1, h1]; exact hi
      · by_contra h6
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h6
        refine h5 (Fin.last j) ?_
        rw [h2, h3]
        exact ⟨mem_po.mp hx, h⟩
    · rintro ⟨h4, h5, h6⟩
      refine ⟨h4.image _, fun i => ?_⟩
      induction i using Fin.lastCases with
      | last =>
        rw [h2, h3]
        rintro ⟨h7, h8⟩
        have := mem_po.mpr h7
        rw [h6 h8] at this
        simp at this
      | cast i =>
        rw [h1, h1]
        rcases h5 with h5 | h5
        · rw [h5]; simp
        · exact h5.2 i
  constructor
  · intro ht
    obtain ⟨s, rfl⟩ := exists_image fun x (_ : x ∈ t) => os_surj j x
    exact ⟨s, (key s).mp ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact (key s).mpr hs

lemma sg_oct (j : ℕ) : SE (Sg (Oct j)) (Oct (j + 1)) :=
  se_image (isCx_sg (isCx_oct j)) (os_inj j) (os_iff j)

variable {V : Type}

/-- The boundary of a simplex. -/
def Bd (σ : Finset V) : Set (Finset V) := {t | t.Nonempty ∧ t ⊆ σ ∧ t ≠ σ}

/-- A full simplex. -/
def Fu (σ : Finset V) : Set (Finset V) := {t | t.Nonempty ∧ t ⊆ σ}

lemma isCx_bd (σ : Finset V) : IsCx (Bd σ) := ⟨fun _ hs => hs.1, fun s hs t hts ht =>
  ⟨ht, hts.trans hs.2.1, fun h => hs.2.2 (hs.2.1.antisymm (h ▸ hts))⟩⟩

lemma isCx_fu (σ : Finset V) : IsCx (Fu σ) := ⟨fun _ hs => hs.1, fun _ hs _ hts ht =>
  ⟨ht, hts.trans hs.2⟩⟩

variable [Finite V]

lemma tr_fu {σ : Finset V} (h : σ.Nonempty) : Tr (Fu σ) := by
  obtain ⟨a, ha⟩ := h
  exact tr_cone (isCx_fu σ) a ⟨Finset.singleton_nonempty _, by simpa using ha⟩ fun s hs =>
    ⟨Finset.insert_nonempty _ _, Finset.insert_subset ha hs.2⟩

/-- Adding a simplex is attaching a cone over its boundary. -/
lemma se_insert {M : Set (Finset V)} {σ : Finset V} (hM : IsCx M) (hne : σ.Nonempty) (hσ : σ ∉ M)
    (hf : ∀ t ∈ Bd σ, t ∈ M) : SE (insert σ M) (Cn M (Bd σ) id fun _ => ()) := by
  have hM' : IsCx (insert σ M) := by
    refine ⟨?_, ?_⟩
    · rintro s (rfl | hs)
      · exact hne
      · exact hM.ne s hs
    · rintro s (rfl | hs) t hts ht
      · by_cases h : t = s
        · exact Or.inl h
        · exact Or.inr (hf t ⟨ht, hts, h⟩)
      · exact Or.inr (hM.down s hs t hts ht)
  have hB := isCx_bd σ
  have hF := isCx_fu σ
  have h1 := coneoff (J := id) hM hB hf hB injective_id fun t => by simp
  have hQ : IsCx (Co (insert σ M) (Fu σ)) := isCx_co hM' hF
  have hc : Cl (apx ()) (Co M (Bd σ)) (Co (insert σ M) (Fu σ)) := by
    have key : ∀ s ∈ Co (insert σ M) (Fu σ), s ∉ Co M (Bd σ) → po s = σ := by
      rintro s (h | ⟨h2, h3⟩) hs
      · exact absurd (Or.inl h) hs
      · by_contra h4
        refine hs (Or.inr ⟨h2.resolve_left h4, fun h => ⟨(h3 h).1, (h3 h).2, h4⟩⟩)
    refine ⟨isCx_co hM hB, hQ, ?_, fun s hs hs' => ?_, fun s hs hs' => ?_⟩
    · rintro s (h | ⟨h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr h2, fun h => ⟨(h3 h).1, (h3 h).2.1⟩⟩
    · have h4 := key s hs hs'
      refine Or.inr ?_
      rw [po_insert_apx, h4]
      exact ⟨Or.inl rfl, fun _ => ⟨hne, subset_rfl⟩⟩
    · have h4 := key s hs hs'
      have h5 : po (s.erase (apx ())) = σ := by
        rw [← h4]; ext x; simp [mem_po]
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := hne
        rw [← h5] at hx
        exact ⟨_, mem_po.mp hx⟩
      · rintro (h | h)
        · rw [h5] at h
          exact hne.ne_empty h.1
        · rw [h5] at h
          exact hσ h.1
  have hpoi : ∀ s : Finset V, po (s.image (old : V → Vx V Empty Unit)) = s := fun s => by
    ext x; simp [mem_po]
  have hapi : ∀ s : Finset V, apx () ∉ s.image (old : V → Vx V Empty Unit) := fun s => by simp
  have hback : ∀ s : Finset (Vx V Empty Unit), apx () ∉ s → (po s).image old = s := by
    intro s hs
    ext x
    rcases x with x | x | x
    · simp [mem_po]
    · exact x.elim
    · simpa using hs
  have hlk : ∀ t, t ∈ lk (Co (insert σ M) (Fu σ)) (apx ()) ↔ ∃ s ∈ Fu σ, s.image old = t := by
    intro t
    constructor
    · rintro ⟨h2, h3, h4⟩
      refine ⟨po t, ?_, hback t h3⟩
      rcases h4 with ⟨h4, -⟩ | ⟨-, h4⟩
      · rw [po_insert_apx] at h4
        rw [← hback t h3, h4] at h2
        simp at h2
      · have := h4 (Finset.mem_insert_self _ _)
        rwa [po_insert_apx] at this
    · rintro ⟨s, hs, rfl⟩
      refine ⟨hs.1.image _, hapi s, Or.inr ?_⟩
      rw [po_insert_apx, hpoi]
      refine ⟨?_, fun _ => hs⟩
      by_cases h : s = σ
      · exact Or.inl h
      · exact Or.inr (hf s ⟨hs.1, hs.2, h⟩)
  have h2 : Tr (lk (Co (insert σ M) (Fu σ)) (apx ())) :=
    (se_image hF (fun _ _ h => by injection h) hlk).symm.trans (tr_fu hne)
  have h3 := link_rule hQ (apx ()) h2
  have h4 : SE (insert σ M) {s ∈ Co (insert σ M) (Fu σ) | apx () ∉ s} := by
    refine se_image hM' (j := old) (fun _ _ h => by injection h) fun t => ?_
    constructor
    · rintro ⟨h | h, h5⟩
      · exact absurd h.2 h5
      · exact ⟨po t, h.1, hback t h5⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Or.inr ⟨by rw [hpoi]; exact hs, fun h => absurd h (hapi s)⟩, hapi s⟩
  exact h4.trans (h3.trans (hc.se.symm.trans h1.symm))

lemma se_empty {W : Type} [Finite W] : SE (∅ : Set (Finset V)) (∅ : Set (Finset W)) := by
  intro f g _ _
  have : cod f (∅ : Set (Finset V)) = cod g (∅ : Set (Finset W)) := by
    ext t; rw [mem_cod, mem_cod]; simp
  rw [this]
  exact Relation.EqvGen.refl _

lemma bd_oct (j : ℕ) : ∀ σ : Finset V, σ.card = j + 1 → SE (Bd σ) (Oct j) := by
  induction j with
  | zero =>
    intro σ hσ
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hσ
    have h1 : Bd {v} = ∅ := by
      ext t
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩
      exact (Finset.subset_singleton_iff.mp h2).elim h1.ne_empty h3
    have h2 : Oct 0 = ∅ := by
      ext t
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨⟨x, -⟩, -⟩
      exact x.i.elim0
    rw [h1, h2]
    exact se_empty
  | succ j ih =>
    intro σ hσ
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
    have hc : (σ.erase v).card = j + 1 := by rw [Finset.card_erase_of_mem hv, hσ]; rfl
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (σ.erase v).card)
    have hB := isCx_bd σ
    have hv1 : {v} ∈ Bd σ := ⟨Finset.singleton_nonempty _, by simpa using hv, fun h => by
      rw [← h] at hσ; simp at hσ⟩
    have h1 := cut hB v hv1
    have h2 : {s ∈ Bd σ | v ∉ s} = Fu (σ.erase v) := by
      ext s
      constructor
      · rintro ⟨⟨h1, h2, -⟩, h3⟩
        exact ⟨h1, Finset.subset_erase.mpr ⟨h2, h3⟩⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨h3, h4⟩ := Finset.subset_erase.mp h2
        exact ⟨⟨h1, h3, fun h => h4 (h ▸ hv)⟩, h4⟩
    have h3 : lk (Bd σ) v = Bd (σ.erase v) := by
      ext s
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, Finset.subset_erase.mpr ⟨(Finset.subset_insert _ _).trans h4, h2⟩, ?_⟩
        rintro rfl
        exact h5 (Finset.insert_erase hv)
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨h4, h5⟩ := Finset.subset_erase.mp h2
        refine ⟨h1, h5, Finset.insert_nonempty _ _, Finset.insert_subset hv h4, ?_⟩
        rintro rfl
        exact h3 (Finset.erase_insert h5).symm
    rw [h2, h3] at h1
    have hF := isCx_fu (σ.erase v)
    have hB' := isCx_bd (σ.erase v)
    have hav : {a} ∈ Fu (σ.erase v) := ⟨Finset.singleton_nonempty _, by simpa using ha⟩
    have h4 := contig (g := fun _ => ()) (φ := id) (φ' := fun _ => a) hF hB' fun β hβ => by
      rw [Finset.image_id, image_const hβ.1]
      exact ⟨hβ.1.mono Finset.subset_union_left, Finset.union_subset hβ.2.1 (by simpa using ha)⟩
    have hO := isCx_oct j
    have h5 := cn_const_src hF hav hB' hO (ih _ hc)
    obtain ⟨x, hx, h6⟩ := wg_transport hF (isCx_singleton ()) hO
      (tr_fu (Finset.card_pos.mp (by omega : 0 < (σ.erase v).card))) hav 1
    have h7 : SE (Cn (Fu (σ.erase v)) (Oct j) (fun _ => a) fun _ => ()) (Sg (Oct j)) := h6
    exact h1.symm.trans (h4.trans (h5.trans (h7.trans (sg_oct j))))

end Spheres

section Filling
variable {V W : Type} [Finite V] [Finite W] {T : Set (Finset W)}

lemma conn_pt : Conn Pt := fun _ _ _ _ => Relation.EqvGen.refl _

lemma pt_mem : ({()} : Finset Unit) ∈ Pt := rfl

lemma isCx_pt : IsCx Pt := isCx_singleton ()

/-- One more suspension in a wedge of suspensions. -/
lemma wg_more (hT : IsCx T) {K : Set (Finset V)} (hK : IsCx K) {c : ℕ} (h : SE K (wg Pt () T c))
    {v : V} (hv : {v} ∈ K) (a : ℕ) : SE (wg K v T a) (wg Pt () T (c + a)) := by
  have hw := isCx_wg isCx_pt hT pt_mem c
  have hv1 : {(wo T () c).e ()} ∈ wg Pt () T c := by
    have := (gd_wo isCx_pt hT pt_mem c).smp _ pt_mem
    rwa [Finset.image_singleton] at this
  have h1 := wg_add isCx_pt hT pt_mem c a
  rcases T.eq_empty_or_nonempty with h2 | h2
  · obtain ⟨x, hx, h3⟩ := wg_transport hK hw hT h hv a
    have h4 : Ev (wg Pt () T c) (cst T x) (cst T ((wo T () c).e ())) :=
      ev_contig (d := cst T x) (φ' := fun _ => (wo T () c).e ()) hT fun β hβ => by
        exact absurd hβ (Set.eq_empty_iff_forall_notMem.mp h2 β)
    have h5 : SE (wg (wg Pt () T c) x T a) (wg (wg Pt () T c) ((wo T () c).e ()) T a) :=
      fam_ev (forall₂_rep h4 a) (forall_rep (vd_cst hT hx) a) (forall_rep (vd_cst hT hv1) a) _
        (gd_one hw)
    exact h3.trans (h5.trans h1.symm)
  · exact (wg_transport' hK hw hT h hv hv1 (conn_wg isCx_pt hT h2 pt_mem conn_pt c) a).trans
      h1.symm

/-- Coning off a subcomplex which contains all simplices except some of the top dimension. -/
lemma co_fill (j : ℕ) {A : Set (Finset V)} (hA : IsCx A) : ∀ (n : ℕ) (Y : Set (Finset V)),
    IsCx Y → A ⊆ Y → (∀ s ∈ Y, s ∉ A → s.card = j + 1 ∧ ∀ t ∈ Bd s, t ∈ A) →
    (Y \ A).ncard = n → ∃ c, SE (Co Y A) (wg Pt () (Oct j) c) := by
  intro n
  induction n with
  | zero =>
    intro Y hY hAY _ hn
    have h1 : Y ⊆ A := by
      rw [Set.ncard_eq_zero (Set.toFinite _), Set.diff_eq_empty] at hn
      exact hn
    refine ⟨0, tr_cone (isCx_co hY hA) (apx ()) (Or.inl ⟨po_single_apx _, by simp⟩) ?_⟩
    rintro s (h | h)
    · exact Or.inl ⟨by rw [po_insert_apx]; exact h.1, Finset.mem_insert_self _ _⟩
    · exact Or.inr (by rw [po_insert_apx]; exact ⟨h.1, fun _ => h1 h.1⟩)
  | succ n ih =>
    intro Y hY hAY hs hn
    obtain ⟨σ, hσ, hσA⟩ : (Y \ A).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    obtain ⟨hc, hf⟩ := hs σ hσ hσA
    have hY' : IsCx (Y \ {σ}) := by
      refine ⟨fun s hs => hY.ne s hs.1, fun s hs1 t hts ht => ⟨hY.down s hs1.1 t hts ht, ?_⟩⟩
      rintro rfl
      have h1 : s ∉ A := fun h => hσA (hA.down s h _ hts ht)
      have h2 := (hs s hs1.1 h1).1
      exact hs1.2 (Finset.eq_of_subset_of_card_le hts (by omega)).symm
    have hAY' : A ⊆ Y \ {σ} := fun s hs => ⟨hAY hs, by rintro rfl; exact hσA hs⟩
    obtain ⟨c, hc1⟩ := ih (Y \ {σ}) hY' hAY' (fun s hs1 hs2 => hs s hs1.1 hs2) (by
      have h1 : (Y \ {σ}) \ A = (Y \ A) \ {σ} := by
        ext x; simp only [mem_diff, mem_singleton_iff]; tauto
      rw [h1, Set.ncard_diff_singleton_of_mem (show σ ∈ Y \ A from ⟨hσ, hσA⟩), hn]; rfl)
    have hM : IsCx (Co (Y \ {σ}) A) := isCx_co hY' hA
    have hpoi : ∀ s : Finset V, po (s.image (old : V → Vx V Empty Unit)) = s := fun s => by
      ext x; simp [mem_po]
    have hapi : ∀ s : Finset V, apx () ∉ s.image (old : V → Vx V Empty Unit) := fun s => by simp
    have hback : ∀ s : Finset (Vx V Empty Unit), apx () ∉ s → (po s).image old = s := by
      intro s hs
      ext x
      rcases x with x | x | x
      · simp [mem_po]
      · exact x.elim
      · simpa using hs
    have hne := hY.ne σ hσ
    have h1 : Co Y A = insert (σ.image old) (Co (Y \ {σ}) A) := by
      ext s
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inr (Or.inl h)
        · by_cases h3 : po s = σ
          · left
            rw [← hback s fun h => hσA (h3 ▸ h2 h), h3]
          · exact Or.inr (Or.inr ⟨⟨h1, h3⟩, h2⟩)
      · rintro (rfl | h | ⟨h1, h2⟩)
        · exact Or.inr ⟨by rw [hpoi]; exact hσ, fun h => absurd h (hapi σ)⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1.1, h2⟩
    have hface : ∀ t ∈ Bd (σ.image (old : V → Vx V Empty Unit)), apx () ∉ t ∧ po t ∈ A := by
      rintro t ⟨h1, h2, h3⟩
      have h4 : apx () ∉ t := fun h => hapi σ (h2 h)
      refine ⟨h4, hf _ ⟨?_, ?_, ?_⟩⟩
      · rw [← hback t h4] at h1; exact Finset.image_nonempty.mp h1
      · have := po_mono h2
        rwa [hpoi] at this
      · intro h; exact h3 (by rw [← h, hback t h4])
    have h2 := se_insert (σ := σ.image (old : V → Vx V Empty Unit)) hM (hne.image _)
      (by
        rintro (h | h)
        · exact hapi σ h.2
        · rw [hpoi] at h
          exact h.1.2 rfl)
      fun t ht => Or.inr ⟨hAY' (hface t ht).2, fun h => absurd h (hface t ht).1⟩
    have hB := isCx_bd (σ.image (old : V → Vx V Empty Unit))
    have hap : {apx ()} ∈ Co (Y \ {σ}) A := Or.inl ⟨po_single_apx _, by simp⟩
    have h3 := contig (g := fun _ => ()) (φ := id) (φ' := fun _ => apx ()) hM hB fun β hβ => by
      rw [Finset.image_id, image_const hβ.1]
      refine Or.inr ?_
      rw [po_union, po_single_apx, Finset.union_empty]
      exact ⟨hAY' (hface β hβ).2, fun _ => (hface β hβ).2⟩
    have h4 := cn_const_src hM hap hB (isCx_oct j) (bd_oct j _ (by
      rw [Finset.card_image_of_injective _ fun _ _ h => by injection h, hc]))
    have h5 := wg_more (isCx_oct j) hM hc1 hap 1
    refine ⟨c + 1, ?_⟩
    rw [h1]
    exact h2.trans (h3.trans (h4.trans h5))

end Filling

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Skeleta
variable {V W P I : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {K : Set (Finset V)} {X : Set P}

/-- Skeleta. -/
def sk (K : Set (Finset V)) (j : ℕ) : Set (Finset V) := {s ∈ K | s.card ≤ j}

lemma isCx_sk (hK : IsCx K) (j : ℕ) : IsCx (sk K j) := ⟨fun s hs => hK.ne s hs.1,
  fun s hs t hts ht => ⟨hK.down s hs.1 t hts ht, (Finset.card_le_card hts).trans hs.2⟩⟩

lemma sk_eq {j : ℕ} (h : ∀ s ∈ K, s.card ≤ j) : sk K j = K := by
  ext s; exact ⟨fun h => h.1, fun hs => ⟨hs, h s hs⟩⟩

/-- A bound for the dimension of a stage. -/
def Dm (S : Stg W P) (j : ℕ) : Prop := ∀ β ∈ S.B, β.card ≤ j

lemma dm_next {S : Stg W P} {j : ℕ} (h : Dm S j) : Dm S.next j := by
  rcases next_spec S with ⟨ab, hab, e⟩ | ⟨e, -⟩
  · rw [e]
    intro β hβ
    change β ∈ Hf S.B ab.1 ab.2 at hβ
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hβ
    by_cases hc : cyl () ∈ β
    · have h5 : β ⊆ insert (cyl ()) ((po β).image old) := by
        intro x hx
        rcases x with x | x | x
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_po.mpr hx))
        · exact Finset.mem_insert_self _ _
        · exact x.elim
      have h6 : β.card ≤ (po β).card + 1 := (Finset.card_le_card h5).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
      have h7 : (po β).card + 1 ≤ (insert ab.1 (insert ab.2 (po β))).card := by
        by_cases h8 : ab.1 ∈ po β
        · have h9 : ab.2 ∉ po β := fun h => h4 ⟨mem_po.mp h8, mem_po.mp h⟩
          rw [← Finset.card_insert_of_notMem h9]
          exact Finset.card_le_card (Finset.subset_insert _ _)
        · rw [← Finset.card_insert_of_notMem h8]
          exact Finset.card_le_card (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
      exact h6.trans (h7.trans (h _ (h2 hc)))
    · have h5 : β ⊆ (po β).image old := by
        intro x hx
        rcases x with x | x | x
        · exact Finset.mem_image_of_mem _ (mem_po.mpr hx)
        · exact absurd hx hc
        · exact x.elim
      exact (Finset.card_le_card h5).trans (Finset.card_image_le.trans (h _ (h3 hc)))
  · rw [e]; exact h

lemma dm_iter {S : Stg W P} {j : ℕ} (h : Dm S j) (n : ℕ) : Dm (Stg.next^[n] S) j := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact dm_next ih

/-- Homotopies of small-dimensional sources take place in the skeleton. -/
lemma contig_sk [Finite V] [Finite W] [Finite I] (hK : IsCx K) {L : Set (Finset W)}
    (hL : IsCx L) {j : ℕ} (hj : ∀ β ∈ L, β.card ≤ j) {ψ ψ' : W → V} {g : W → I}
    (h : ∀ β ∈ L, β.image ψ ∪ β.image ψ' ∈ K) :
    SE (Cn (sk K (j + 1)) L ψ g) (Cn (sk K (j + 1)) L ψ' g) := by
  haveI := Fintype.ofFinite W
  have hsk := isCx_sk hK (j + 1)
  have h0 : Smp L (sk K (j + 1)) ψ := fun β hβ =>
    ⟨hK.down _ (h β hβ) _ Finset.subset_union_left ((hL.ne β hβ).image _),
      Finset.card_image_le.trans ((hj β hβ).trans (Nat.le_succ _))⟩
  have key : ∀ U : Finset W, SE (Cn (sk K (j + 1)) L ψ g)
      (Cn (sk K (j + 1)) L (fun w => if w ∈ U then ψ' w else ψ w) g) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      have : (fun w => if w ∈ (∅ : Finset W) then ψ' w else ψ w) = ψ := by
        funext w; simp
      rw [this]
      exact SE.refl (isCx_cn hsk hL h0)
    | insert w U hw ih =>
      refine ih.trans (contig hsk hL fun β hβ => ?_)
      refine ⟨hK.down _ (h β hβ) _ ?_ (((hL.ne β hβ).image _).mono Finset.subset_union_left), ?_⟩
      · refine Finset.union_subset ?_ ?_
        · intro v hv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          by_cases hxU : x ∈ U
          · rw [if_pos hxU]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
          · rw [if_neg hxU]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
        · intro v hv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          by_cases hxU : x ∈ insert w U
          · rw [if_pos hxU]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
          · rw [if_neg hxU]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
      · have h1 : β.image (fun w => if w ∈ U then ψ' w else ψ w) ∪
            β.image (fun x => if x ∈ insert w U then ψ' x else ψ x) ⊆
            insert (ψ' w) (β.image (fun w => if w ∈ U then ψ' w else ψ w)) := by
          refine Finset.union_subset (Finset.subset_insert _ _) fun v hv => ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          by_cases hxw : x = w
          · rw [hxw, if_pos (Finset.mem_insert_self _ _)]
            exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, ?_⟩)
            have : x ∈ insert w U ↔ x ∈ U := by simp [hxw]
            simp only [this]
        exact (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_image_le.trans (hj β hβ)) 1))
  have := key Finset.univ
  simpa using this

/-- Homotopic maps of a small-dimensional complex have equivalent cones already in the skeleton. -/
lemma skel [Fintype V] [Nonempty V] [Finite W] [Finite I] (hK : IsCx K) (hX : IsCompact X)
    {S : Stg W P} (hS : Inn S X) {j : ℕ} (hj : Dm S j) (g : W → I) (H : ℝ → P → V → ℝ)
    (hH : ContinuousOn (fun q : ℝ × P => H q.1 q.2) (Icc 0 1 ×ˢ X))
    (hH' : ∀ t ∈ Icc (0 : ℝ) 1, Into K X (H t)) {φ₀ φ₁ : S.T → V}
    (h0 : App (sk K (j + 1)) S.B S.pos φ₀ (H 0)) (h1 : App (sk K (j + 1)) S.B S.pos φ₁ (H 1)) :
    SE (Cn (sk K (j + 1)) S.B φ₀ fun x => g (S.mu x))
      (Cn (sk K (j + 1)) S.B φ₁ fun x => g (S.mu x)) := by
  have hsk := isCx_sk hK (j + 1)
  have hc : 0 < ((Fintype.card V : ℝ))⁻¹ := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hu := (isCompact_Icc.prod hX).uniformContinuousOn_of_continuous hH
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h2⟩ := hu _ (half_pos hc)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  have hMp : (0 : ℝ) < M + 1 := by positivity
  have ht : ∀ i : ℕ, i ≤ M + 1 → ((i : ℝ) / (M + 1)) ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, by rw [div_le_one hMp]; exact_mod_cast hi⟩
  have h3 : ∀ i : ℕ, ∃ N, i ≤ M + 1 → ∀ n ≥ N, ∃ φ, Fine (Stg.next^[n] S) (H (i / (M + 1))) φ := by
    intro i
    by_cases hi : i ≤ M + 1
    · obtain ⟨N, hN⟩ := exists_fine hX hS (hH' _ (ht i hi))
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Nf hNf using h3
  obtain ⟨n, hn⟩ : ∃ n, ∀ i ≤ M + 1, Nf i ≤ n :=
    ⟨(Finset.range (M + 2)).sup Nf, fun i hi =>
      Finset.le_sup (f := Nf) (Finset.mem_range.mpr (by omega))⟩
  have h4 : ∀ i ≤ M + 1, ∃ φ, Fine (Stg.next^[n] S) (H (i / (M + 1))) φ :=
    fun i hi => hNf i hi n (hn i hi)
  choose! ψ hψ using h4
  have hSn := inn_iter hS n
  have hstep : ∀ i ≤ M, SE (Cn (sk K (j + 1)) (Stg.next^[n] S).B (ψ i)
      fun x => g ((Stg.next^[n] S).mu x)) (Cn (sk K (j + 1)) (Stg.next^[n] S).B (ψ (i + 1))
      fun x => g ((Stg.next^[n] S).mu x)) := by
    intro i hi
    refine contig_sk hK (Stg.next^[n] S).cx (dm_iter hj n) fun β hβ => ?_
    obtain ⟨w, hw⟩ := (Stg.next^[n] S).cx.ne β hβ
    have hp := subset_convexHull ℝ _
      (mem_image_of_mem (Stg.next^[n] S).pos (Finset.mem_coe.mpr hw))
    have hpX := hSn β hβ hp
    have ht1 := ht i (by omega)
    have ht2 := ht (i + 1) (by omega)
    obtain ⟨s, hs, h5, -⟩ := (hH' _ ht1).car _ hpX
    refine hK.down s hs _ (Finset.union_subset ?_ ?_)
      ((Finset.Nonempty.image ⟨w, hw⟩ _).mono Finset.subset_union_left)
    · intro v hv
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
      by_contra h
      have h6 := hψ i (by omega) β hβ _ hp w' hw'
      rw [h5 _ h] at h6
      linarith
    · intro v hv
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
      by_contra h
      have h6 := hψ (i + 1) (by omega) β hβ _ hp w' hw'
      have h7 : dist (((i : ℝ) / (M + 1)), (Stg.next^[n] S).pos w)
          ((((i + 1 : ℕ) : ℝ) / (M + 1)), (Stg.next^[n] S).pos w) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have h4 : (i : ℝ) / (M + 1) - ((i + 1 : ℕ) : ℝ) / (M + 1) = -(1 / (M + 1)) := by
          push_cast; ring
        rw [h4, abs_neg, abs_of_pos (by positivity)]
        exact hM
      have h8 := (dist_le_pi_dist (H ((i : ℝ) / (M + 1)) ((Stg.next^[n] S).pos w))
        (H (((i + 1 : ℕ) : ℝ) / (M + 1)) ((Stg.next^[n] S).pos w)) (ψ (i + 1) w')).trans_lt
        (h2 _ (mk_mem_prod ht1 hpX) _ (mk_mem_prod ht2 hpX) h7)
      rw [Real.dist_eq, h5 _ h, zero_sub, abs_neg] at h8
      have h9 := (le_abs_self _).trans_lt h8
      linarith
  have hchain : ∀ i ≤ M + 1, SE (Cn (sk K (j + 1)) (Stg.next^[n] S).B (ψ 0)
      fun x => g ((Stg.next^[n] S).mu x)) (Cn (sk K (j + 1)) (Stg.next^[n] S).B (ψ i)
      fun x => g ((Stg.next^[n] S).mu x)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h5 := hstep 0 (Nat.zero_le _)
      exact h5.trans h5.symm
    | succ i ih => exact fun hi => (ih (by omega)).trans (hstep i (by omega))
  obtain ⟨χ₀, h5, h6⟩ := app_ge hsk S g 0 h0 n (Nat.zero_le n)
  obtain ⟨χ₁, h7, h8⟩ := app_ge hsk S g 0 h1 n (Nat.zero_le n)
  have hf0 := hψ 0 (Nat.zero_le _)
  have hf1 := hψ (M + 1) le_rfl
  rw [show (((0 : ℕ) : ℝ) / (M + 1)) = 0 by simp] at hf0
  rw [show (((M + 1 : ℕ) : ℝ) / (M + 1)) = 1 by push_cast; exact div_self hMp.ne'] at hf1
  exact h6.trans ((contig_fine hsk _ g h5 hf0).trans ((hchain (M + 1) le_rfl).trans
    ((contig_fine hsk _ g h7 hf1).symm.trans h8.symm)))

end Skeleta

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Real
variable {V W P I : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {K : Set (Finset V)} {X : Set P}

/-- The realization of a complex. -/
def Re (K : Set (Finset V)) : Set (V → ℝ) :=
  {y | (∀ v, 0 ≤ y v) ∧ ∃ s ∈ K, (∀ v, v ∉ s → y v = 0) ∧ ∑ v ∈ s, y v = 1}

lemma into_iff {F : P → V → ℝ} : Into K X F ↔ ContinuousOn F X ∧ ∀ p ∈ X, F p ∈ Re K :=
  ⟨fun h => ⟨h.cont, fun p hp => ⟨h.nn p hp, h.car p hp⟩⟩,
    fun h => ⟨h.1, fun p hp => (h.2 p hp).1, fun p hp => (h.2 p hp).2⟩⟩

lemma re_mono {K' : Set (Finset V)} (h : K ⊆ K') : Re K ⊆ Re K' :=
  fun _ ⟨h1, s, hs, h2⟩ => ⟨h1, s, h hs, h2⟩

/-- A vertex as a point of the realization. -/
noncomputable def pv (v : V) : V → ℝ := fun u => if u = v then 1 else 0

lemma pv_self (v : V) : pv v v = 1 := if_pos rfl

lemma pv_ne {u v : V} (h : u ≠ v) : pv v u = 0 := if_neg h

lemma pv_mem {v : V} (h : {v} ∈ K) : pv v ∈ Re K := by
  refine ⟨fun u => ?_, {v}, h, fun u hu => pv_ne (by simpa using hu), ?_⟩
  · unfold pv; split_ifs <;> norm_num
  · rw [Finset.sum_singleton, pv_self]

/-- A contraction of the realization to a vertex. -/
def Ctr (K : Set (Finset V)) (v₀ : V) : Prop :=
  ∃ H : ℝ × (V → ℝ) → V → ℝ, ContinuousOn H (Icc 0 1 ×ˢ Re K) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Re K, H (t, y) ∈ Re K) ∧ (∀ y ∈ Re K, H (0, y) = y) ∧
      ∀ y ∈ Re K, H (1, y) = pv v₀

/-- The space covered by a stage. -/
def Stg.sp (S : Stg W P) : Set P := ⋃ β ∈ S.B, convexHull ℝ (S.pos '' (β : Set S.T))

lemma isCompact_sp (S : Stg W P) : IsCompact S.sp :=
  (toFinite S.B).isCompact_biUnion fun β _ => (toFinite _).isCompact_convexHull ℝ

lemma inn_sp (S : Stg W P) : Inn S S.sp := fun β hβ _ hx => mem_iUnion₂.mpr ⟨β, hβ, hx⟩

variable [Fintype V]

/-- The standard stage. -/
noncomputable def std (L : Set (Finset V)) (hL : IsCx L) : Stg V (EuclideanSpace ℝ V) :=
  ⟨V, inferInstance, L, hL, fun v => WithLp.toLp 2 (pv v), fun v => v⟩

lemma std_coord {β : Finset V} {p : EuclideanSpace ℝ V}
    (hp : p ∈ convexHull ℝ ((fun v => (WithLp.toLp 2 (pv v) : EuclideanSpace ℝ V)) '' (β : Set V))) :
    (∀ v, 0 ≤ p.ofLp v) ∧ (∀ v, v ∉ β → p.ofLp v = 0) ∧ ∑ v ∈ β, p.ofLp v = 1 := by
  have h1 : Convex ℝ {p : EuclideanSpace ℝ V | (∀ v, 0 ≤ p.ofLp v) ∧ (∀ v, v ∉ β → p.ofLp v = 0) ∧
      ∑ v ∈ β, p.ofLp v = 1} := by
    rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
    refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
    · show 0 ≤ a * x.ofLp v + b * y.ofLp v
      have := hx1 v
      have := hy1 v
      positivity
    · show a * x.ofLp v + b * y.ofLp v = 0
      rw [hx2 v hv, hy2 v hv]; ring
    · show ∑ v ∈ β, (a * x.ofLp v + b * y.ofLp v) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx3, hy3]
      linarith
  refine convexHull_min ?_ h1 hp
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨fun u => ?_, fun u hu => pv_ne fun h => hu (h ▸ hv), ?_⟩
  · show 0 ≤ pv v u
    unfold pv; split_ifs <;> norm_num
  · show ∑ u ∈ β, pv v u = 1
    rw [Finset.sum_eq_single_of_mem v hv fun u _ hu => pv_ne hu, pv_self]

lemma oct_zero : Oct 0 = ∅ := by
  ext t
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨⟨x, -⟩, -⟩
  exact x.i.elim0

omit [Fintype V] in
lemma sk_zero (hK : IsCx K) : sk K 0 = ∅ := by
  ext t
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  have := (hK.ne t h1).card_pos
  omega

/-- The skeleton with a cone over the previous skeleton. -/
lemma star_fill (hK : IsCx K) {v₀ : V} (hv : {v₀} ∈ K) (hc : Ctr K v₀) (i : ℕ) :
    ∃ c, SE (Cn (sk K (i + 1)) (sk K i) (fun _ => v₀) fun _ => ()) (wg Pt () (Oct i) c) := by
  haveI : Nonempty V := ⟨v₀⟩
  have hY := isCx_sk hK (i + 1)
  have hA := isCx_sk hK i
  have hAY : sk K i ⊆ sk K (i + 1) := fun s hs => ⟨hs.1, hs.2.trans (Nat.le_succ _)⟩
  obtain ⟨c, h1⟩ := co_fill i hA _ (sk K (i + 1)) hY hAY (fun s hs hs' => by
    have h2 : s.card = i + 1 := by
      have h3 := hs.2
      have h4 : ¬ s.card ≤ i := fun h => hs' ⟨hs.1, h⟩
      omega
    refine ⟨h2, fun t ht => ⟨hK.down s hs.1 t ht.2.1 ht.1, ?_⟩⟩
    have := Finset.card_lt_card (ht.2.1.ssubset_of_ne ht.2.2)
    omega) rfl
  have h2 := coneoff (J := id) hY hA hAY hA injective_id fun t => by simp
  refine ⟨c, SE.trans (SE.symm ?_) (h2.trans h1)⟩
  obtain ⟨H, hH1, hH2, hH3, hH4⟩ := hc
  have hmem : ∀ p ∈ (std (sk K i) hA).sp, p.ofLp ∈ Re K := by
    intro p hp
    obtain ⟨β, hβ, hp⟩ := mem_iUnion₂.mp hp
    obtain ⟨h3, h4, h5⟩ := std_coord hp
    exact ⟨h3, β, hβ.1, h4, h5⟩
  have hcont : Continuous fun p : EuclideanSpace ℝ V => p.ofLp :=
    PiLp.continuous_ofLp 2 (fun _ : V => ℝ)
  refine skel (S := std (sk K i) hA) hK (isCompact_sp _) (inn_sp _) (j := i)
    (fun β hβ => hβ.2) (fun _ => ()) (fun t p => H (t, p.ofLp)) ?_ (fun t ht => ?_) ?_ ?_
  · refine hH1.comp (f := fun q : ℝ × EuclideanSpace ℝ V => (q.1, q.2.ofLp))
      (by fun_prop) fun q hq => ⟨hq.1, hmem _ hq.2⟩
  · refine into_iff.mpr ⟨hH1.comp (f := fun p : EuclideanSpace ℝ V => (t, p.ofLp))
      (by fun_prop) fun q hq => ⟨ht, hmem _ hq⟩, fun p hp => hH2 t ht _ (hmem p hp)⟩
  · intro β hβ p hp
    obtain ⟨h3, h4, h5⟩ := std_coord hp
    refine ⟨β, hAY hβ, Finset.image_subset_iff.mpr fun x hx => hx, fun v hv => ?_⟩
    have h6 : H (0, p.ofLp) = p.ofLp := hH3 _ ⟨h3, β, hβ.1, h4, h5⟩
    by_contra h
    refine hv ?_
    show H (0, p.ofLp) v = 0
    rw [h6, h4 v h]
  · intro β hβ p hp
    obtain ⟨h3, h4, h5⟩ := std_coord hp
    refine ⟨{v₀}, ⟨hv, by simp⟩, Finset.image_subset_iff.mpr fun x _ =>
      Finset.mem_singleton_self _, fun v hv => ?_⟩
    have h6 : H (1, p.ofLp) = pv v₀ := hH4 _ ⟨h3, β, hβ.1, h4, h5⟩
    by_contra h
    refine hv ?_
    show H (1, p.ofLp) v = 0
    rw [h6]
    exact pv_ne (by simpa using h)

end Real

section Ladder
variable {V W W' : Type} [Finite V] [Finite W] [Finite W'] {K : Set (Finset V)}
  {T : Set (Finset W)} {T' : Set (Finset W')}

/-- Cones over trivial complexes can be omitted from the base. -/
lemma wg_ext_tr (hK : IsCx K) (hT : IsCx T) (hT' : IsCx T') (h : Tr T') {v : V} (hv : {v} ∈ K)
    (a : ℕ) : SE (wg (Cn K T' (fun _ => v) fun _ => ()) (old v) T a) (wg K v T a) := by
  have hd := vd_cst hT hv
  have hd' := vd_cst hT' hv
  have hO := gd_ext (gd_one hK) hd'
  have h1 := se_rebase hO (forall_rep hd a)
  rw [map_rep] at h1
  have h2 := (rl_perm K (List.perm_append_comm (l₁ := [cst T' v])
    (l₂ := List.replicate a (cst T v))) (Op.one V)).se
    (gd_fam (List.replicate a (cst T v)) hO (forall_rep hd a))
  rw [fam_append (Op.one V) (List.replicate a (cst T v)) [cst T' v]] at h2
  have hw := isCx_wg hK hT hv a
  have hv1 : {(wo T v a).e v} ∈ wg K v T a := by
    have := (gd_wo hK hT hv a).smp _ hv
    rwa [Finset.image_singleton] at this
  have h3 := cn_trivial hw hT' (smp_const hT' hv1) h
  exact h1.symm.trans (h2.trans h3)

lemma old_single {I : Type} {v : V} (hK : IsCx K) {φ : W → V} {g : W → I} (hv : {v} ∈ K) :
    {old v} ∈ Cn K T φ g := by
  have := old_mem (L := T) (φ := φ) (g := g) hK hv
  rwa [Finset.image_singleton] at this

/-- The skeleta of a contractible complex are stably wedges of spheres. -/
lemma skel_wedge [Fintype V] (hK : IsCx K) {v₀ : V} (hv : {v₀} ∈ K) (hc : Ctr K v₀) (i : ℕ) :
    ∃ a b, SE (wg (sk K (i + 1)) v₀ (Oct i) a) (wg Pt () (Oct i) b) := by
  have hvs : ∀ i, {v₀} ∈ sk K (i + 1) := fun i => ⟨hv, by simp⟩
  induction i with
  | zero =>
    obtain ⟨c, h1⟩ := star_fill hK hv hc 0
    refine ⟨1, c, SE.trans ?_ h1⟩
    refine cn_const_src (isCx_sk hK 1) (hvs 0) (isCx_oct 0) (isCx_sk hK 0) ?_
    rw [oct_zero, sk_zero hK]
    exact se_empty
  | succ i ih =>
    obtain ⟨c, h1⟩ := star_fill hK hv hc (i + 1)
    obtain ⟨a, b, h2⟩ := ih
    have hX := isCx_sk hK (i + 1 + 1)
    have hY := isCx_sk hK (i + 1)
    have hO := isCx_oct i
    have hO' := isCx_oct (i + 1)
    have hvX := hvs (i + 1)
    have hvY := hvs i
    have h3 := cn_const_src hX hvX (isCx_wg hY hO hvY a) (isCx_wg isCx_pt hO pt_mem b) h2
    have h4 := cn_wg_src hY hO hvY a hX hvX
    have hXY := isCx_cn (g := fun _ => ()) hX hY (smp_const hY hvX)
    have hXP := isCx_cn (g := fun _ => ()) hX isCx_pt (smp_const isCx_pt hvX)
    have hvXY := old_single (T := sk K (i + 1)) (φ := fun _ => v₀) (g := fun _ => ()) hX hvX
    have hvXP := old_single (T := Pt) (φ := fun _ => v₀) (g := fun _ => ()) hX hvX
    have h5 := wg_src hXY (isCx_sg hO) hO' (sg_oct i) hvXY a
    have h6 := wg_more hO' hXY h1 hvXY a
    have h7 := cn_wg_src isCx_pt hO pt_mem b hX hvX
    have h8 := wg_src hXP (isCx_sg hO) hO' (sg_oct i) hvXP b
    have h9 := wg_ext_tr hX hO' isCx_pt (SE.refl isCx_pt) hvX b
    exact ⟨b, c + a, h9.symm.trans (h8.symm.trans (h7.symm.trans (h3.symm.trans
      (h4.trans (h5.trans h6)))))⟩

end Ladder

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Cochains
variable {V W R : Type} [AddCommGroup R]

/-- The alternating sum over the faces of an ordered simplex. -/
def dd {V R : Type} [AddCommGroup R] : (List V → R) → List V → R
  | _, [] => 0
  | f, v :: l => f l - dd (fun l' => f (v :: l')) l

lemma dd_cons (f : List V → R) (v : V) (l : List V) :
    dd f (v :: l) = f l - dd (fun l' => f (v :: l')) l := rfl

lemma dd_congr {f g : List V → R} (l : List V)
    (h : ∀ l₁ v l₂, l = l₁ ++ v :: l₂ → f (l₁ ++ l₂) = g (l₁ ++ l₂)) : dd f l = dd g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons v l ih =>
    have h1 : f l = g l := h [] v l rfl
    have h2 : dd (fun l' => f (v :: l')) l = dd (fun l' => g (v :: l')) l :=
      ih (f := fun l' => f (v :: l')) (g := fun l' => g (v :: l'))
        fun l₁ u l₂ e => h (v :: l₁) u l₂ (by rw [e]; rfl)
    rw [dd_cons, dd_cons, h1, h2]

lemma dd_sub (f g : List V → R) (l : List V) : dd (fun l => f l - g l) l = dd f l - dd g l := by
  induction l generalizing f g with
  | nil => simp [dd]
  | cons v l ih => rw [dd_cons, dd_cons, dd_cons, ih]; abel

lemma dd_add (f g : List V → R) (l : List V) : dd (fun l => f l + g l) l = dd f l + dd g l := by
  induction l generalizing f g with
  | nil => simp [dd]
  | cons v l ih => rw [dd_cons, dd_cons, dd_cons, ih]; abel

lemma dd_zero (l : List V) : dd (fun _ => (0 : R)) l = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [dd_cons, ih, sub_zero]

lemma dd_dd (f : List V → R) (l : List V) : dd (dd f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have h : dd (fun l' => dd f (v :: l')) l = dd f l - dd (dd fun l' => f (v :: l')) l := by
      rw [← dd_sub]; rfl
    rw [dd_cons, h, ih, sub_zero, sub_self]

lemma dd_map (j : V → W) (f : List W → R) (l : List V) :
    dd f (l.map j) = dd (fun l' => f (l'.map j)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih => rw [List.map_cons, dd_cons, dd_cons, ih]; rfl

/-- Lists which span a simplex, or are empty. -/
def Sp (K : Set (Finset V)) (l : List V) : Prop := l = [] ∨ l.toFinset ∈ K

lemma len_face {l l₁ l₂ : List V} {v : V} (h : l = l₁ ++ v :: l₂) :
    (l₁ ++ l₂).length + 1 = l.length := by
  rw [h]; simp; omega

lemma sub_face {l l₁ l₂ : List V} {v : V} (h : l = l₁ ++ v :: l₂) :
    (l₁ ++ l₂).toFinset ⊆ l.toFinset := by
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  rw [h]
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append.mpr (Or.inl hx)
  · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hx))

lemma sp_face {K : Set (Finset V)} (hK : IsCx K) {l l₁ l₂ : List V} {v : V}
    (h : l = l₁ ++ v :: l₂) (hl : l.toFinset ∈ K) : Sp K (l₁ ++ l₂) := by
  by_cases h1 : l₁ ++ l₂ = []
  · exact Or.inl h1
  · refine Or.inr (hK.down _ hl _ (sub_face h) ?_)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h1
    exact ⟨x, List.mem_toFinset.mpr hx⟩

lemma sp_len {K : Set (Finset V)} {l : List V} {m : ℕ} (h : Sp K l) (hl : l.length = m + 1) :
    l.toFinset ∈ K := h.resolve_left fun h => by rw [h] at hl; simp at hl

/-- Vanishing of the reduced cohomology in degree `m - 1`. -/
def Ac (R : Type) [AddCommGroup R] (m : ℕ) (K : Set (Finset V)) : Prop :=
  ∀ f : List V → R, (∀ l, l.length = m + 1 → l.toFinset ∈ K → dd f l = 0) →
    ∃ h : List V → R, ∀ l, l.length = m → Sp K l → dd h l = f l

lemma ac_cone {K : Set (Finset V)} (a : V) (ha : {a} ∈ K) (h : ∀ s ∈ K, insert a s ∈ K) (m : ℕ) :
    Ac R m K := by
  intro f hf
  refine ⟨fun l => f (a :: l), fun l hl hl' => ?_⟩
  have h1 := hf (a :: l) (by rw [List.length_cons, hl]) (by
    rw [List.toFinset_cons]
    rcases hl' with rfl | hl'
    · simpa using ha
    · exact h _ hl')
  rw [dd_cons, sub_eq_zero] at h1
  exact h1.symm

lemma toFinset_map' (i : V → W) (l : List V) : (l.map i).toFinset = l.toFinset.image i := by
  ext x; simp

lemma ac_retract {K : Set (Finset V)} {L : Set (Finset W)} {m : ℕ} (i : V → W) (r : W → V)
    (hi : ∀ s ∈ K, s.image i ∈ L) (hr : ∀ s ∈ L, s.image r ∈ K)
    (h : ∀ s ∈ K, ∀ v ∈ s, r (i v) = v) (hL : Ac R m L) : Ac R m K := by
  intro f hf
  obtain ⟨h', hh⟩ := hL (fun l => f (l.map r)) fun l hl hl' => by
    rw [← dd_map]
    exact hf _ (by rw [List.length_map, hl]) (by rw [toFinset_map']; exact hr _ hl')
  refine ⟨fun l => h' (l.map i), fun l hl hl' => ?_⟩
  rw [← dd_map, hh (l.map i) (by rw [List.length_map, hl]) (by
    rcases hl' with rfl | hl'
    · exact Or.inl rfl
    · exact Or.inr (by rw [toFinset_map']; exact hi _ hl'))]
  show f ((l.map i).map r) = f l
  rw [List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun v hv => ?_
  rcases hl' with rfl | hl'
  · simp at hv
  · exact h _ hl' v (List.mem_toFinset.mpr hv)

/-- The cone operator for a pair of simplices. -/
noncomputable def kp (σ : Finset V) (a : V) (e : List V → R) (l : List V) : R :=
  if insert a l.toFinset = σ then e (a :: l) else 0

lemma insert_cases {σ s : Finset V} {a : V} (h : insert a s = σ) : s = σ ∨ s = σ.erase a := by
  by_cases ha : a ∈ s
  · left; rw [← h, Finset.insert_eq_of_mem ha]
  · right; rw [← h, Finset.erase_insert ha]

section Step
variable {K K' : Set (Finset V)} {σ : Finset V} {a : V} {e : List V → R} {M : ℕ}

lemma kp_zero (hne : (σ.erase a).Nonempty) (hσ : σ ∉ K) (hσ' : σ.erase a ∉ K) {l : List V}
    (hl : Sp K l) : kp σ a e l = 0 := by
  refine if_neg fun h => ?_
  rcases hl with rfl | hl
  · rw [← h] at hne
    simp at hne
  · rcases insert_cases h with h | h
    · exact hσ (h ▸ hl)
    · exact hσ' (h ▸ hl)

lemma dd_kp_old (hK : IsCx K) (hne : (σ.erase a).Nonempty) (hσ : σ ∉ K) (hσ' : σ.erase a ∉ K)
    {l : List V} (hl : l.toFinset ∈ K) : dd (kp σ a e) l = 0 := by
  rw [dd_congr (g := fun _ => 0) l fun l₁ v l₂ h => kp_zero hne hσ hσ' (sp_face hK h hl), dd_zero]

lemma dd_kp_new (hK' : IsCx K') (ha : a ∈ σ)
    (hKK : K' = insert σ (insert (σ.erase a) K)) (he : ∀ l, l.length = M → l.toFinset ∈ K → e l = 0)
    {l : List V} (hlen : l.length = M) (hl : l.toFinset = σ ∨ l.toFinset = σ.erase a) :
    dd (kp σ a e) l = e l - dd e (a :: l) := by
  have hσK : σ ∈ K' := by rw [hKK]; exact Or.inl rfl
  have h1 : dd (kp σ a e) l = dd (fun l' => e (a :: l')) l := by
    refine dd_congr l fun l₁ v l₂ h => ?_
    by_cases h2 : insert a (l₁ ++ l₂).toFinset = σ
    · exact if_pos h2
    · rw [show kp σ a e (l₁ ++ l₂) = 0 from if_neg h2]
      refine (he _ (by rw [List.length_cons, len_face h, hlen]) ?_).symm
      rw [List.toFinset_cons]
      have h3 : insert a (l₁ ++ l₂).toFinset ⊆ σ := by
        refine Finset.insert_subset ha ((sub_face h).trans ?_)
        rcases hl with hl | hl
        · rw [hl]
        · rw [hl]; exact Finset.erase_subset _ _
      have h4 := hK'.down σ hσK _ h3 (Finset.insert_nonempty _ _)
      rw [hKK] at h4
      rcases h4 with h4 | h4 | h4
      · exact absurd h4 h2
      · have h5 := Finset.mem_insert_self a (l₁ ++ l₂).toFinset
        rw [h4] at h5
        exact absurd h5 (Finset.notMem_erase _ _)
      · exact h4
  rw [h1, dd_cons, sub_sub_cancel]

lemma ac_step {m : ℕ} (hK : IsCx K) (hK' : IsCx K') (ha : a ∈ σ) (hne : (σ.erase a).Nonempty)
    (hσ : σ ∉ K) (hσ' : σ.erase a ∉ K) (hKK : K' = insert σ (insert (σ.erase a) K)) :
    Ac R m K ↔ Ac R m K' := by
  have hsub : K ⊆ K' := fun s hs => by rw [hKK]; exact Or.inr (Or.inr hs)
  have hcase : ∀ l : List V, l.toFinset ∈ K' → l.toFinset ∈ K ∨ (l.toFinset = σ ∨
      l.toFinset = σ.erase a) := by
    intro l hl
    rw [hKK] at hl
    rcases hl with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hcone : ∀ l : List V, (l.toFinset = σ ∨ l.toFinset = σ.erase a) →
      (a :: l).toFinset = σ := by
    intro l hl
    rw [List.toFinset_cons]
    rcases hl with h | h
    · rw [h]; exact Finset.insert_eq_of_mem ha
    · rw [h]; exact Finset.insert_erase ha
  have hσK : σ ∈ K' := by rw [hKK]; exact Or.inl rfl
  constructor
  · intro h f hf
    obtain ⟨g, hg⟩ := h f fun l hl hl' => hf l hl (hsub hl')
    rcases m with _ | m
    · refine ⟨g, fun l hl _ => hg l hl (Or.inl (List.length_eq_zero_iff.mp hl))⟩
    · let e : List V → R := fun l => f l - dd g l
      have he : ∀ l, l.length = m + 1 → l.toFinset ∈ K → e l = 0 := fun l hl hl' => by
        show f l - dd g l = 0
        rw [hg l hl (Or.inr hl'), sub_self]
      refine ⟨fun l => g l + kp σ a e l, fun l hl hl' => ?_⟩
      rw [dd_add]
      rcases hcase l (sp_len hl' hl) with h1 | h1
      · rw [dd_kp_old hK hne hσ hσ' h1, hg l hl (Or.inr h1), add_zero]
      · rw [dd_kp_new hK' ha hKK he hl h1]
        have h2 : dd e (a :: l) = 0 := by
          show dd (fun l => f l - dd g l) (a :: l) = 0
          rw [dd_sub, hf (a :: l) (by rw [List.length_cons, hl]) (by rw [hcone l h1]; exact hσK)]
          have h3 : dd (fun l => dd g l) (a :: l) = 0 := dd_dd g (a :: l)
          rw [h3, sub_zero]
        rw [h2]
        show dd g l + (f l - dd g l - 0) = f l
        abel
  · intro h f hf
    have he : ∀ l, l.length = m + 1 → l.toFinset ∈ K → dd f l = 0 := hf
    obtain ⟨g, hg⟩ := h (fun l => f l - kp σ a (dd f) l) fun l hl hl' => by
      rw [dd_sub]
      rcases hcase l hl' with h1 | h1
      · rw [dd_kp_old hK hne hσ hσ' h1, hf l hl h1, sub_zero]
      · rw [dd_kp_new hK' ha hKK he hl h1, dd_dd]
        abel
    refine ⟨g, fun l hl hl' => ?_⟩
    rw [hg l hl (hl'.imp id fun h => hsub h)]
    show f l - kp σ a (dd f) l = f l
    rw [kp_zero hne hσ hσ' hl', sub_zero]

end Step

/-- The vanishing of cohomology is an invariant. -/
lemma ac_se [Finite V] [Finite W] {K : Set (Finset V)} {L : Set (Finset W)} (hK : IsCx K)
    (hL : IsCx L) (h : SE K L) (m : ℕ) : Ac R m K ↔ Ac R m L := by
  refine se_induct (fun (X : Type) [Finite X] (M : Set (Finset X)) => Ac R m M) ?_ ?_ hK hL h
  · intro X X' _ _ M M' j hj hM hM'
    rcases isEmpty_or_nonempty X with hX | hX
    · have h1 : ∀ s ∈ M, False := fun s hs => (hM.ne s hs).elim fun x _ => hX.elim x
      have h2 : ∀ s ∈ M', False := fun s hs => by
        obtain ⟨t, ht, -⟩ := (hM' s).mp hs
        exact h1 t ht
      have h3 : ∀ {Y : Type} {N : Set (Finset Y)}, (∀ s ∈ N, False) → (Ac R m N ↔
          (m = 0 → ∀ x : R, x = 0)) := by
        intro Y N hN
        constructor
        · rintro h rfl x
          obtain ⟨g, hg⟩ := h (fun _ => x) fun l _ hl => (hN _ hl).elim
          exact (hg [] rfl (Or.inl rfl)).symm
        · intro h f _
          refine ⟨fun _ => 0, fun l hl hl' => ?_⟩
          rcases hl' with rfl | hl'
          · exact (h hl.symm _).symm
          · exact (hN _ hl').elim
      rw [h3 h1, h3 h2]
    · have h1 : ∀ x, invFun j (j x) = x := leftInverse_invFun hj
      have h2 : ∀ s ∈ M, s.image j ∈ M' := fun s hs => (hM' _).mpr ⟨s, hs, rfl⟩
      have h3 : ∀ s ∈ M', s.image (invFun j) ∈ M := fun s hs => by
        obtain ⟨t, ht, rfl⟩ := (hM' s).mp hs
        rw [Finset.image_image, show invFun j ∘ j = id from funext h1, Finset.image_id]
        exact ht
      refine ⟨ac_retract (invFun j) j h3 h2 fun s hs v hv => ?_,
        ac_retract j (invFun j) h2 h3 fun s _ v _ => h1 v⟩
      obtain ⟨t, ht, rfl⟩ := (hM' s).mp hs
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
      rw [h1]
  · intro X _ M M' σ b hM hM' hb hne hσ hσ' e
    exact ac_step hM hM' hb hne hσ hσ' e

/-- The Mayer-Vietoris argument. -/
lemma ac_union {Y Y₁ Y₂ : Set (Finset V)} {m : ℕ} (hY₁ : IsCx Y₁) (hY₂ : IsCx Y₂) (h₁ : Y₁ ⊆ Y)
    (h₂ : Y₂ ⊆ Y) (h : ∀ s ∈ Y, s ∈ Y₁ ∨ s ∈ Y₂) (ha₁ : Ac R (m + 1) Y₁) (ha₂ : Ac R (m + 1) Y₂)
    (ha : Ac R m (Y₁ ∩ Y₂)) : Ac R (m + 1) Y := by
  intro f hf
  obtain ⟨g₁, hg₁⟩ := ha₁ f fun l hl hl' => hf l hl (h₁ hl')
  obtain ⟨g₂, hg₂⟩ := ha₂ f fun l hl hl' => hf l hl (h₂ hl')
  obtain ⟨u, hu⟩ := ha (fun l => g₁ l - g₂ l) fun l hl hl' => by
    rw [dd_sub, hg₁ l hl (Or.inr hl'.1), hg₂ l hl (Or.inr hl'.2), sub_self]
  refine ⟨fun l => if Sp Y₁ l then g₁ l - dd u l else g₂ l, fun l hl hl' => ?_⟩
  rcases h _ (sp_len hl' hl) with h3 | h3
  · rw [dd_congr (g := fun l => g₁ l - dd u l) l fun l₁ v l₂ e => if_pos (sp_face hY₁ e h3), dd_sub,
      hg₁ l hl (Or.inr h3)]
    have h4 : dd (fun l => dd u l) l = 0 := dd_dd u l
    rw [h4, sub_zero]
  · rw [dd_congr (g := g₂) l fun l₁ v l₂ e => ?_, hg₂ l hl (Or.inr h3)]
    have h4 := sp_face hY₂ e h3
    by_cases h5 : Sp Y₁ (l₁ ++ l₂)
    · rw [if_pos h5, hu _ (by have := len_face e; omega) ?_, sub_sub_cancel]
      rcases h4 with h4 | h4
      · exact Or.inl h4
      · rcases h5 with h5 | h5
        · exact Or.inl h5
        · exact Or.inr ⟨h5, h4⟩
    · rw [if_neg h5]

/-- The cohomology of a mapping cone. -/
lemma ac_cn [Finite V] [Finite W] {K : Set (Finset V)} {T : Set (Finset W)} {φ : W → V}
    (hK : IsCx K) (hT : IsCx T) (hφ : Smp T K φ) {m : ℕ} (h : Ac R (m + 1) K) (h' : Ac R m T) :
    Ac R (m + 1) (Cn K T φ fun _ => ()) := by
  have hY := isCx_cn (g := fun _ => ()) hK hT hφ
  have hC := isCx_cy (g := fun _ => ()) hK hT hφ
  have hD : IsCx {s ∈ Cn K T φ (fun _ => ()) | po s = ∅} := ⟨fun s hs => hY.ne s hs.1,
    fun s hs t hts ht => ⟨hY.down s hs.1 t hts ht, Finset.subset_empty.mp
      ((po_mono hts).trans (by rw [hs.2]))⟩⟩
  refine ac_union (Y₁ := Cy K T φ fun _ => ()) (Y₂ := {s ∈ Cn K T φ (fun _ => ()) | po s = ∅})
    hC hD (fun s hs => hs.1) (fun s hs => hs.1) (fun s hs => ?_)
    ((ac_se hK hC (se_cy hK hT hφ) _).mp h) (ac_cone (apx ()) ?_ (fun s hs => ?_) _) ?_
  · by_cases h1 : apx () ∈ s
    · exact Or.inr ⟨hs, (mem_cnu.mp hs).2.2.1 h1⟩
    · exact Or.inl ⟨hs, fun _ => h1⟩
  · refine ⟨mem_cnu.mpr ?_, po_single_apx _⟩
    rw [pc_single_apx, po_single_apx]
    exact ⟨Finset.singleton_nonempty _, Or.inl rfl, fun _ => rfl, fun h => absurd (by simp) h⟩
  · refine ⟨mem_cnu.mpr ?_, by rw [po_insert_apx]; exact hs.2⟩
    rw [pc_insert_apx, po_insert_apx]
    exact ⟨Finset.insert_nonempty _ _, (mem_cnu.mp hs.1).2.1, fun _ => hs.2,
      fun h => absurd (Finset.mem_insert_self _ _) h⟩
  · have hI : IsCx (Cy K T φ (fun _ => ()) ∩ {s ∈ Cn K T φ (fun _ => ()) | po s = ∅}) :=
      ⟨fun s hs => hC.ne s hs.1, fun s hs t hts ht =>
        ⟨hC.down s hs.1 t hts ht, hD.down s hs.2 t hts ht⟩⟩
    refine (ac_se hT hI (se_image (j := cyl) hT (fun _ _ h => by injection h) fun t => ?_) m).mp h'
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : (pc t).image cyl = t := by
        ext x
        rcases x with x | x | x
        · have : x ∉ po t := by rw [h3]; simp
          simpa using fun h => this (mem_po.mpr h)
        · simp [mem_pc]
        · simpa using h1.2 x
      refine ⟨pc t, ?_, h4⟩
      rcases (mem_cnu.mp h2).2.1 with h5 | h5
      · rw [h5] at h4
        have := (mem_cnu.mp h2).1
        rw [← h4] at this
        simp at this
      · exact h5
    · rintro ⟨s, hs, rfl⟩
      have h1 : s.image cyl ∈ Cy K T φ fun _ => () := by
        rw [mem_cy, pc_image_cyl, po_image_cyl, Finset.empty_union]
        exact ⟨(hT.ne s hs).image _, Or.inr hs, fun i => apx_image_cyl s i, hφ s hs⟩
      exact ⟨h1, h1.1, po_image_cyl s⟩

end Cochains

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Push
variable {V W U : Type}

/-- The fibre of a map of vertices. -/
noncomputable def fib {V W : Type} [Finite W] (φ : W → V) (v : V) : Finset W :=
  (Set.toFinite {x | φ x = v}).toFinset

lemma mem_fib [Finite W] {φ : W → V} {v : V} {x : W} : x ∈ fib φ v ↔ φ x = v :=
  Set.Finite.mem_toFinset _

/-- The map of realizations induced by a map of vertices. -/
noncomputable def pf {V W : Type} [Finite W] (φ : W → V) (y : W → ℝ) : V → ℝ :=
  fun v => ∑ x ∈ fib φ v, y x

lemma pf_ne [Finite W] {φ : W → V} {y : W → ℝ} {v : V} (h : pf φ y v ≠ 0) :
    ∃ x, φ x = v ∧ y x ≠ 0 := by
  obtain ⟨x, hx, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, mem_fib.mp hx, h1⟩

lemma pf_sum [Finite W] (φ : W → V) (y : W → ℝ) (β : Finset W) (hy : ∀ x, x ∉ β → y x = 0)
    (s : Finset V) (hs : ∀ x ∈ β, φ x ∈ s) : ∑ v ∈ s, pf φ y v = ∑ x ∈ β, y x := by
  rw [← Finset.sum_fiberwise_of_maps_to hs y]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine (Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_).symm
  · exact mem_fib.mpr (Finset.mem_filter.mp hx).2
  · exact hy x fun h => hx' (Finset.mem_filter.mpr ⟨h, mem_fib.mp hx⟩)

lemma pf_re [Finite W] {L : Set (Finset W)} {K : Set (Finset V)} {φ : W → V}
    (hφ : ∀ β ∈ L, β.image φ ∈ K) {y : W → ℝ} (hy : y ∈ Re L) : pf φ y ∈ Re K := by
  obtain ⟨h0, s, hs, h1, h2⟩ := hy
  refine ⟨fun v => Finset.sum_nonneg fun x _ => h0 x, s.image φ, hφ s hs, fun v hv => ?_, ?_⟩
  · by_contra h
    obtain ⟨x, rfl, hx⟩ := pf_ne h
    exact hv (Finset.mem_image_of_mem φ (by_contra fun h3 => hx (h1 x h3)))
  · rw [pf_sum φ y s h1 _ fun x hx => Finset.mem_image_of_mem φ hx]; exact h2

lemma pf_cont [Finite W] (φ : W → V) : Continuous (pf φ) :=
  continuous_pi fun _ => continuous_finsetSum _ fun x _ => continuous_apply x

lemma pf_inj [Finite W] {e : W → V} (he : Injective e) (y : W → ℝ) (w : W) :
    pf e y (e w) = y w := by
  have h : fib e (e w) = {w} := by
    ext x
    rw [mem_fib, Finset.mem_singleton]
    exact he.eq_iff
  show ∑ x ∈ fib e (e w), y x = y w
  rw [h, Finset.sum_singleton]

lemma pf_id [Finite W] (y : W → ℝ) : pf (fun x => x) y = y :=
  funext fun w => pf_inj (e := fun x : W => x) injective_id y w

lemma re_sum {K : Set (Finset V)} {y : V → ℝ} (hy : y ∈ Re K) {s : Finset V}
    (h : ∀ v, v ∉ s → y v = 0) : ∑ v ∈ s, y v = 1 := by
  obtain ⟨-, s', -, h1, h2⟩ := hy
  rw [← h2, Finset.sum_subset (Finset.subset_union_left (s₂ := s')) fun v _ hv => h v hv,
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := s)) fun v _ hv => h1 v hv]

lemma re_mix {K : Set (Finset V)} {y y' : V → ℝ} (hy : y ∈ Re K) (hy' : y' ∈ Re K) {s : Finset V}
    (hs : s ∈ K) (h : ∀ v, v ∉ s → y v = 0) (h' : ∀ v, v ∉ s → y' v = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (fun v => (1 - t) * y v + t * y' v) ∈ Re K := by
  refine ⟨fun v => add_nonneg (mul_nonneg (by linarith [ht.2]) (hy.1 v))
    (mul_nonneg ht.1 (hy'.1 v)), s, hs, fun v hv => ?_, ?_⟩
  · show (1 - t) * y v + t * y' v = 0
    rw [h v hv, h' v hv]; ring
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, re_sum hy h, re_sum hy' h']
    ring

end Push

section Families
variable {V W P U : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {K : Set (Finset V)} {X : Set P} {S : Stg W P} {F F' : P → V → ℝ} {d d' : Dt V}

/-- `d` is a simplicial approximation of the map `F`. -/
def Ap (S : Stg W P) (K : Set (Finset V)) (F : P → V → ℝ) (d : Dt V) : Prop :=
  ∃ n, ∃ φ : (Stg.next^[n] S).T → V, App K (Stg.next^[n] S).B (Stg.next^[n] S).pos φ F ∧
    d = ⟨(Stg.next^[n] S).T, (Stg.next^[n] S).fin, (Stg.next^[n] S).B, φ⟩

lemma ap_vd (hK : IsCx K) (h : Ap S K F d) : Vd K d := by
  obtain ⟨n, φ, h1, rfl⟩ := h
  exact ⟨(Stg.next^[n] S).cx, App.smp hK (Stg.next^[n] S).cx h1⟩

lemma ap_mono {K' : Set (Finset V)} (hs : K ⊆ K') (h : Ap S K F d) : Ap S K' F d := by
  obtain ⟨n, φ, h1, rfl⟩ := h
  refine ⟨n, φ, fun β hβ p hp => ?_, rfl⟩
  obtain ⟨s, h2, h3⟩ := h1 β hβ p hp
  exact ⟨s, hs h2, h3⟩

lemma ap_congr (hS : Inn S X) (h : ∀ p ∈ X, F p = F' p) (h1 : Ap S K F d) : Ap S K F' d := by
  obtain ⟨n, φ, h1, rfl⟩ := h1
  refine ⟨n, φ, fun β hβ p hp => ?_, rfl⟩
  obtain ⟨s, h2, h3, h4⟩ := h1 β hβ p hp
  exact ⟨s, h2, h3, by rwa [← h p (inn_iter hS n β hβ hp)]⟩

lemma ap_push [Finite V] {M : Set (Finset U)} {e : V → U} (he : ∀ s ∈ K, s.image e ∈ M)
    (h : Ap S K F d) : Ap S M (fun p => pf e (F p)) (d.map e) := by
  obtain ⟨n, φ, h1, rfl⟩ := h
  refine ⟨n, fun x => e (φ x), fun β hβ p hp => ?_, rfl⟩
  obtain ⟨s, hs, h2, h3⟩ := h1 β hβ p hp
  refine ⟨s.image e, he s hs, Finset.image_subset_iff.mpr fun x hx =>
    Finset.mem_image_of_mem e (h2 (Finset.mem_image_of_mem φ hx)), fun u hu => ?_⟩
  obtain ⟨v, rfl, hv⟩ := pf_ne hu
  exact Finset.mem_image_of_mem e (h3 v hv)

lemma into_mono {K' : Set (Finset V)} (hs : K ⊆ K') (h : Into K X F) : Into K' X F :=
  into_iff.mpr ⟨h.cont, fun p hp => re_mono hs ((into_iff.mp h).2 p hp)⟩

lemma into_push [Finite V] {M : Set (Finset U)} {e : V → U} (he : ∀ s ∈ K, s.image e ∈ M)
    (h : Into K X F) : Into M X fun p => pf e (F p) :=
  into_iff.mpr ⟨(pf_cont e).comp_continuousOn h.cont,
    fun p hp => pf_re he ((into_iff.mp h).2 p hp)⟩

/-- A homotopy in the realization of `K`. -/
def Hm (K : Set (Finset V)) (X : Set P) (F F' : P → V → ℝ) : Prop :=
  ∃ H : ℝ × P → V → ℝ, ContinuousOn H (Icc 0 1 ×ˢ X) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ X, H (t, p) ∈ Re K) ∧ (∀ p ∈ X, H (0, p) = F p) ∧
      ∀ p ∈ X, H (1, p) = F' p

lemma hm_push [Finite V] {M : Set (Finset U)} {e : V → U} (he : ∀ s ∈ K, s.image e ∈ M)
    (h : Hm K X F F') : Hm M X (fun p => pf e (F p)) fun p => pf e (F' p) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  refine ⟨fun q => pf e (H q), (pf_cont e).comp_continuousOn h1,
    fun t ht p hp => pf_re he (h2 t ht p hp), fun p hp => ?_, fun p hp => ?_⟩
  · show pf e (H (0, p)) = pf e (F p)
    rw [h3 p hp]
  · show pf e (H (1, p)) = pf e (F' p)
    rw [h4 p hp]

lemma hm_refl (h : Into K X F) (h' : ∀ p ∈ X, F p = F' p) : Hm K X F F' :=
  ⟨fun q => F q.2, h.cont.comp continuousOn_snd fun _ hq => hq.2,
    fun _ _ p hp => (into_iff.mp h).2 p hp, fun _ _ => rfl, h'⟩

lemma hm_line (hF : Into K X F) (hF' : Into K X F')
    (h : ∀ p ∈ X, ∃ s ∈ K, (∀ v, v ∉ s → F p v = 0) ∧ ∀ v, v ∉ s → F' p v = 0) :
    Hm K X F F' := by
  refine ⟨fun q v => (1 - q.1) * F q.2 v + q.1 * F' q.2 v, ?_, fun t ht p hp => ?_,
    fun p _ => ?_, fun p _ => ?_⟩
  · refine continuousOn_pi.mpr fun v => ?_
    have h2 : ContinuousOn (fun q : ℝ × P => F q.2 v) (Icc 0 1 ×ˢ X) :=
      (continuousOn_pi.mp hF.cont v).comp continuousOn_snd fun q hq => hq.2
    have h3 : ContinuousOn (fun q : ℝ × P => F' q.2 v) (Icc 0 1 ×ˢ X) :=
      (continuousOn_pi.mp hF'.cont v).comp continuousOn_snd fun q hq => hq.2
    exact ((continuousOn_const.sub continuousOn_fst).mul h2).add (continuousOn_fst.mul h3)
  · obtain ⟨s, hs, h1, h2⟩ := h p hp
    exact re_mix ((into_iff.mp hF).2 p hp) ((into_iff.mp hF').2 p hp) hs h1 h2 ht
  · funext v
    show (1 - 0) * F p v + 0 * F' p v = F p v
    ring
  · funext v
    show (1 - 1) * F p v + 1 * F' p v = F' p v
    ring

lemma re_ne {y : V → ℝ} (h : y ∈ Re K) : Nonempty V := by
  obtain ⟨-, s, -, -, h2⟩ := h
  by_contra h3
  rw [not_nonempty_iff] at h3
  rw [Finset.eq_empty_of_isEmpty s, Finset.sum_empty] at h2
  exact zero_ne_one h2

variable [Finite W]

lemma ct_of_ap [Finite U] {M : Set (Finset U)} (hM : IsCx M) {G : P → U → ℝ} {d : Dt U}
    (h : Ap S M G d) : CT M S (fun _ : W => ()) G (Cn M d.L d.ph fun _ => ()) := by
  have h2 := ap_vd hM h
  obtain ⟨n, φ, h1, rfl⟩ := h
  exact ⟨n, φ, h1, SE.refl (isCx_cn hM h2.cx h2.smp)⟩

variable [Finite V]

/-- Homotopic maps have stably equivalent approximations. -/
lemma ev_ap (hX : X.Nonempty) (hXc : IsCompact X) (hS : Inn S X) (h : Hm K X F F')
    (h1 : Ap S K F d) (h2 : Ap S K F' d') : Ev K d d' := by
  obtain ⟨H, hH, hH1, hH2, hH3⟩ := h
  intro U _ M e hM he hs
  have hU := Fintype.ofFinite U
  have hne : Nonempty U := by
    obtain ⟨p, hp⟩ := hX
    obtain ⟨v⟩ := re_ne (hH1 0 ⟨le_rfl, zero_le_one⟩ p hp)
    exact ⟨e v⟩
  let G : ℝ → P → U → ℝ := fun t p => pf e (H (t, p))
  have hG : ContinuousOn (fun q : ℝ × P => G q.1 q.2) (Icc 0 1 ×ˢ X) :=
    (pf_cont e).comp_continuousOn hH
  have hG' : ∀ t ∈ Icc (0 : ℝ) 1, Into M X (G t) := fun t ht => into_iff.mpr
    ⟨(pf_cont e).comp_continuousOn (hH.comp (continuousOn_const.prodMk continuousOn_id)
      fun p hp => ⟨ht, hp⟩), fun p hp => pf_re hs (hH1 t ht p hp)⟩
  have a1 : CT M S (fun _ : W => ()) (G 0) (Cn M d.L (fun w => e (d.ph w)) fun _ => ()) :=
    ct_of_ap hM (ap_congr hS (fun p hp => by
      show pf e (F p) = pf e (H (0, p))
      rw [hH2 p hp]) (ap_push hs h1))
  have a2 := ct_homotopy hM hXc hS G hG hG' a1
  have a3 : CT M S (fun _ : W => ()) (G 1) (Cn M d'.L (fun w => e (d'.ph w)) fun _ => ()) :=
    ct_of_ap hM (ap_congr hS (fun p hp => by
      show pf e (F' p) = pf e (H (1, p))
      rw [hH3 p hp]) (ap_push hs h2))
  exact ct_unique hM hXc hS (hG' 1 ⟨zero_le_one, le_rfl⟩) a2 a3

lemma ap_exists (hK : IsCx K) (hX : X.Nonempty) (hXc : IsCompact X) (hS : Inn S X)
    (hF : Into K X F) : ∃ d, Ap S K F d := by
  have hV := Fintype.ofFinite V
  have hne : Nonempty V := by
    obtain ⟨p, hp⟩ := hX
    exact re_ne ((into_iff.mp hF).2 p hp)
  obtain ⟨n, φ, n', φ', h, -⟩ := ct_exists hK hXc hS (fun _ : W => ()) hF
  exact ⟨_, n', φ', h, rfl⟩

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] [Finite W] [Finite V] in
lemma exists_forall₂ {α β : Type 1} {Q : β → Prop} {R : α → β → Prop} : ∀ {l : List α},
    (∀ a ∈ l, ∃ b, Q b ∧ R a b) →
      ∃ l' : List β, l'.length = l.length ∧ (∀ b ∈ l', Q b) ∧ List.Forall₂ R l l'
  | [], _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, h1, h2⟩ := h a List.mem_cons_self
    obtain ⟨l', h3, h4, h5⟩ := exists_forall₂ fun x hx => h x (List.mem_cons_of_mem a hx)
    refine ⟨b :: l', by rw [List.length_cons, List.length_cons, h3], fun x hx => ?_,
      List.Forall₂.cons h2 h5⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h4 x hx

/-- Attaching `m` cells to `K` along maps of `S` gives `Z`. -/
def Fm {V W P U : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [Finite V] [Finite U]
    (S : Stg W P) (m : ℕ) (K : Set (Finset V)) (Z : Set (Finset U)) : Prop :=
  ∃ l : List (Dt V), l.length = m ∧ (∀ d ∈ l, ∃ F, Into K S.sp F ∧ Ap S K F d) ∧
    SE (((Op.one V).fam l).C K) Z

variable [Finite U] {Z : Set (Finset U)} {m : ℕ}

omit [Finite W] in
lemma Fm.trans {U' : Type} [Finite U'] {Z' : Set (Finset U')} (h : Fm S m K Z) (h' : SE Z Z') :
    Fm S m K Z' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2, h3.trans h'⟩

lemma fm_step {K' : Set (Finset V)} {σ : Finset V} {a : V} (hK : IsCx K) (hK' : IsCx K')
    (ha : a ∈ σ) (hτ : (σ.erase a).Nonempty) (hσ : σ ∉ K) (hτK : σ.erase a ∉ K)
    (hKK : K' = insert σ (insert (σ.erase a) K)) (hX : S.sp.Nonempty) :
    Fm S m K Z ↔ Fm S m K' Z := by
  have hV := Fintype.ofFinite V
  have hc : Cl a K K' := cl_step hK hK' ha hτ hσ hτK hKK
  constructor
  · rintro ⟨l, hl, h1, h2⟩
    refine ⟨l, hl, fun d hd => ?_, (se_fam_cl hc fun d hd => ?_).symm.trans h2⟩
    · obtain ⟨F, hF, h⟩ := h1 d hd
      exact ⟨F, into_mono hc.sub hF, ap_mono hc.sub h⟩
    · obtain ⟨F, -, h⟩ := h1 d hd
      exact ap_vd hK h
  · rintro ⟨l, hl, h1, h2⟩
    obtain ⟨r, hr, hr2⟩ := exists_retract hK hK' ha hτ hτK hKK
    have h3 : ∀ d ∈ l, ∃ d', (∃ F, Into K S.sp F ∧ Ap S K F d') ∧ Ev K' d d' := by
      intro d hd
      obtain ⟨F, hF, h⟩ := h1 d hd
      have hq := fun p (hp : p ∈ S.sp) => hr2 (F p) (hF.nn p hp) (hF.car p hp)
      have hG : Into K S.sp fun p => r (F p) := ⟨hr.comp_continuousOn hF.cont,
        fun p hp => (hq p hp).1, fun p hp => (hq p hp).2.1⟩
      obtain ⟨d', hd'⟩ := ap_exists hK hX (isCompact_sp S) (inn_sp S) hG
      refine ⟨d', ⟨_, hG, hd'⟩, ev_ap hX (isCompact_sp S) (inn_sp S)
        (hm_line hF (into_mono hc.sub hG) fun p hp => ?_) h (ap_mono hc.sub hd')⟩
      obtain ⟨s, hs, h4, h5, -⟩ := (hq p hp).2.2
      exact ⟨s, hs, h4, h5⟩
    obtain ⟨l', hl', h4, h5⟩ := exists_forall₂ h3
    have h6 : ∀ d ∈ l', Vd K d := fun d hd => by
      obtain ⟨F, -, h⟩ := h4 d hd
      exact ap_vd hK h
    have h7 : ∀ d ∈ l, Vd K' d := fun d hd => by
      obtain ⟨F, -, h⟩ := h1 d hd
      exact ap_vd hK' h
    have h8 := fam_ev h5 h7 (fun d hd => ⟨(h6 d hd).cx, fun β hβ => hc.sub ((h6 d hd).smp β hβ)⟩)
      (Op.one V) (gd_one hK')
    exact ⟨l', hl'.trans hl, h4, (se_fam_cl hc h6).trans (h8.symm.trans h2)⟩

lemma fm_iso {V' : Type} [Finite V'] {K' : Set (Finset V')} {j : V → V'} (hj : Injective j)
    (hK : IsCx K) (hKK : ∀ t, t ∈ K' ↔ ∃ s ∈ K, s.image j = t) (hX : S.sp.Nonempty) :
    Fm S m K Z ↔ Fm S m K' Z := by
  have hK' := isCx_of_image hK hKK
  have he : ∀ s ∈ K, s.image j ∈ K' := fun s hs => (hKK _).mpr ⟨s, hs, rfl⟩
  constructor
  · rintro ⟨l, hl, h1, h2⟩
    refine ⟨l.map (Dt.map j), by rw [List.length_map, hl], fun d hd => ?_,
      (se_fam_iso hj hK hKK fun d hd => ?_).symm.trans h2⟩
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      obtain ⟨F, hF, h⟩ := h1 d' hd'
      exact ⟨_, into_push he hF, ap_push he h⟩
    · obtain ⟨F, -, h⟩ := h1 d hd
      exact ap_vd hK h
  · rintro ⟨l, hl, h1, h2⟩
    have h3 : ∀ d ∈ l, ∃ d', (∃ F, Into K S.sp F ∧ Ap S K F d') ∧ Ev K' d (d'.map j) := by
      intro d hd
      obtain ⟨F', hF', h⟩ := h1 d hd
      have hcar : ∀ p ∈ S.sp, ∃ s ∈ K, (∀ v', v' ∉ s.image j → F' p v' = 0) ∧
          ∑ v' ∈ s.image j, F' p v' = 1 := by
        intro p hp
        obtain ⟨t, ht, h1, h2⟩ := hF'.car p hp
        obtain ⟨s, hs, rfl⟩ := (hKK t).mp ht
        exact ⟨s, hs, h1, h2⟩
      have hF : Into K S.sp fun p v => F' p (j v) := by
        refine ⟨continuousOn_pi.mpr fun v => continuousOn_pi.mp hF'.cont (j v),
          fun p hp v => hF'.nn p hp (j v), fun p hp => ?_⟩
        obtain ⟨s, hs, h1, h2⟩ := hcar p hp
        refine ⟨s, hs, fun v hv => h1 (j v) fun h3 => ?_, ?_⟩
        · obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp h3
          exact hv (hj hxv ▸ hx)
        · rw [Finset.sum_image fun x _ y _ h5 => hj h5] at h2
          exact h2
      obtain ⟨d', hd'⟩ := ap_exists hK hX (isCompact_sp S) (inn_sp S) hF
      refine ⟨d', ⟨_, hF, hd'⟩, ev_ap hX (isCompact_sp S) (inn_sp S) (hm_refl hF' fun p hp => ?_) h
        (ap_push he hd')⟩
      funext v'
      by_cases h5 : ∃ v, j v = v'
      · obtain ⟨v, rfl⟩ := h5
        exact (pf_inj hj (fun v => F' p (j v)) v).symm
      · obtain ⟨s, -, h6, -⟩ := hcar p hp
        rw [h6 v' fun h7 => h5 (by obtain ⟨v, -, h8⟩ := Finset.mem_image.mp h7; exact ⟨v, h8⟩)]
        by_contra h7
        obtain ⟨x, h8, -⟩ := pf_ne (Ne.symm h7)
        exact h5 ⟨x, h8⟩
    obtain ⟨l', hl', h4, h5⟩ := exists_forall₂ h3
    have h6 : ∀ d ∈ l', Vd K d := fun d hd => by
      obtain ⟨F, -, h⟩ := h4 d hd
      exact ap_vd hK h
    have h7 : ∀ d ∈ l, Vd K' d := fun d hd => by
      obtain ⟨F, -, h⟩ := h1 d hd
      exact ap_vd hK' h
    have h8 := fam_ev (List.forall₂_map_right_iff.mpr h5) h7 (fun d hd => by
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      exact ⟨(h6 d' hd').cx, smp_push he (h6 d' hd').smp⟩) (Op.one V') (gd_one hK')
    exact ⟨l', hl'.trans hl, h4, (se_fam_iso hj hK hKK h6).trans (h8.symm.trans h2)⟩

/-- Families of cells can be transported along simple equivalences. -/
lemma fm_transport {V' : Type} [Finite V'] {K' : Set (Finset V')} (hK : IsCx K) (hK' : IsCx K')
    (h : SE K K') (hX : S.sp.Nonempty) : Fm S m K Z ↔ Fm S m K' Z :=
  se_induct (fun V _ K => Fm S m K Z)
    (fun _ _ _ _ _ _ _ hj hK hKK => fm_iso hj hK hKK hX)
    (fun _ _ _ _ _ _ hK hK' ha hτ hσ hτK hKK => fm_step hK hK' ha hτ hσ hτK hKK hX) hK hK' h

omit [Finite W] in
lemma fm_rebase (hK : IsCx K) {l₁ l₂ : List (Dt V)} (h₁ : ∀ d ∈ l₁, Vd K d)
    (h₂ : ∀ d ∈ l₂, ∃ F, Into K S.sp F ∧ Ap S K F d) :
    Fm S l₂.length (((Op.one V).fam l₁).C K) (((Op.one V).fam (l₁ ++ l₂)).C K) := by
  have hg := gd_fam l₁ (gd_one hK) h₁
  refine ⟨l₂.map (Dt.map ((Op.one V).fam l₁).e), List.length_map _, fun d hd => ?_, ?_⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    obtain ⟨F, hF, h⟩ := h₂ d' hd'
    exact ⟨_, into_push hg.smp hF, ap_push hg.smp h⟩
  · rw [fam_append]
    refine (se_rebase hg fun d hd => ?_).symm
    obtain ⟨F, -, h⟩ := h₂ d hd
    exact ap_vd hK h

/-- Two families of cells attached in both orders. -/
lemma fm_diamond {U₁ U₂ : Type} [Finite U₁] [Finite U₂] {Z₁ : Set (Finset U₁)}
    {Z₂ : Set (Finset U₂)} {a b : ℕ} (hK : IsCx K) (hZ₁ : IsCx Z₁) (hZ₂ : IsCx Z₂)
    (h₁ : Fm S a K Z₁) (h₂ : Fm S b K Z₂) (hX : S.sp.Nonempty) :
    ∃ O : Op V, IsCx (O.C K) ∧ Fm S b Z₁ (O.C K) ∧ Fm S a Z₂ (O.C K) := by
  obtain ⟨l₁, rfl, a1, a2⟩ := h₁
  obtain ⟨l₂, rfl, b1, b2⟩ := h₂
  have a3 : ∀ d ∈ l₁, Vd K d := fun d hd => by
    obtain ⟨F, -, h⟩ := a1 d hd
    exact ap_vd hK h
  have b3 : ∀ d ∈ l₂, Vd K d := fun d hd => by
    obtain ⟨F, -, h⟩ := b1 d hd
    exact ap_vd hK h
  have c1 := gd_fam (l₂ ++ l₁) (gd_one hK) fun d hd =>
    (List.mem_append.mp hd).elim (b3 d) (a3 d)
  have c2 := gd_fam (l₁ ++ l₂) (gd_one hK) fun d hd =>
    (List.mem_append.mp hd).elim (a3 d) (b3 d)
  refine ⟨(Op.one V).fam (l₁ ++ l₂), c2.cx, ?_, ?_⟩
  · exact (fm_transport (gd_fam l₁ (gd_one hK) a3).cx hZ₁ a2 hX).mp (fm_rebase hK a3 b1)
  · refine Fm.trans ((fm_transport (gd_fam l₂ (gd_one hK) b3).cx hZ₂ b2 hX).mp
      (fm_rebase hK b3 a1)) ?_
    exact (rl_perm K List.perm_append_comm (Op.one V)).se c1

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] [Finite W] [Finite U] [Finite V] in
lemma forall₂_rep_right {d₀ : Dt V} : ∀ {l : List (Dt V)}, (∀ d ∈ l, Ev K d d₀) →
    List.Forall₂ (Ev K) l (List.replicate l.length d₀)
  | [], _ => List.Forall₂.nil
  | d :: _, h => List.Forall₂.cons (h d List.mem_cons_self)
      (forall₂_rep_right fun x hx => h x (List.mem_cons_of_mem d hx))

omit [Finite W] [Finite V] in
lemma ap_const (S : Stg W P) {v : V} (hv : {v} ∈ K) : Ap S K (fun _ => pv v) (cst S.B v) := by
  refine ⟨0, fun _ => v, fun β _ p _ => ⟨{v}, hv, ?_, fun u hu => ?_⟩, rfl⟩
  · exact Finset.image_subset_iff.mpr fun _ _ => Finset.mem_singleton_self v
  · rw [Finset.mem_singleton]
    exact by_contra fun h => hu (pv_ne h)

/-- Every map into a contractible complex attaches a sphere. -/
lemma fm_null (hK : IsCx K) {v₀ : V} (hv : {v₀} ∈ K) (hc : Ctr K v₀) (hX : S.sp.Nonempty)
    (h : Fm S m K Z) : SE (wg K v₀ S.B m) Z := by
  obtain ⟨l, rfl, h1, h2⟩ := h
  obtain ⟨H, a1, a2, a3, a4⟩ := hc
  have h3 : ∀ d ∈ l, Ev K d (cst S.B v₀) := by
    intro d hd
    obtain ⟨F, hF, h⟩ := h1 d hd
    have hF' := into_iff.mp hF
    refine ev_ap hX (isCompact_sp S) (inn_sp S) (F' := fun _ => pv v₀) ?_ h (ap_const S hv)
    refine ⟨fun q => H (q.1, F q.2), a1.comp (continuousOn_fst.prodMk
      (hF.cont.comp continuousOn_snd fun q hq => hq.2)) fun q hq => ⟨hq.1, hF'.2 _ hq.2⟩,
      fun t ht p hp => a2 t ht _ (hF'.2 p hp), fun p hp => a3 _ (hF'.2 p hp),
      fun p hp => a4 _ (hF'.2 p hp)⟩
  have h4 := fam_ev (forall₂_rep_right h3) (fun d hd => by
    obtain ⟨F, -, h⟩ := h1 d hd
    exact ap_vd hK h) (forall_rep (vd_cst S.cx hv) _) (Op.one V) (gd_one hK)
  exact h4.symm.trans h2

end Families

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Cross
variable {N : ℕ}

/-- The sign of a vertex of the cross polytope. -/
noncomputable def sn (x : Ov N) : ℝ := if x.b then 1 else -1

lemma sn_t (i : Fin N) : sn ⟨i, true⟩ = 1 := rfl

lemma sn_f (i : Fin N) : sn ⟨i, false⟩ = -1 := rfl

/-- The sum of the absolute values of the coordinates. -/
noncomputable def l1 (p : EuclideanSpace ℝ (Fin N)) : ℝ := ∑ i, |p i|

/-- Barycentric coordinates of the radial projection to the cross polytope. -/
noncomputable def ka (p : EuclideanSpace ℝ (Fin N)) (x : Ov N) : ℝ := max (sn x * p x.i) 0 / l1 p

/-- The boundary of the cross polytope with its vertices in the Euclidean space. -/
noncomputable def So (N : ℕ) : Stg (Ov N) (EuclideanSpace ℝ (Fin N)) :=
  ⟨Ov N, inferInstance, Oct N, isCx_oct N, fun x => EuclideanSpace.single x.i (sn x), fun x => x⟩

lemma ov_sum {E : Type} [AddCommMonoid E] (f : Ov N → E) (s : Finset (Ov N))
    (h : ∀ x, x ∉ s → f x = 0) : ∑ x ∈ s, f x = ∑ i, (f ⟨i, true⟩ + f ⟨i, false⟩) := by
  have h1 : ∀ x : Ov N, x ∈ (Finset.univ : Finset (Fin N × Bool)).image
      (fun q => (⟨q.1, q.2⟩ : Ov N)) := fun x =>
    Finset.mem_image.mpr ⟨(x.i, x.b), Finset.mem_univ _, rfl⟩
  rw [Finset.sum_subset (fun x _ => h1 x) fun x _ hx => h x hx, Finset.sum_image fun x _ y _ hxy =>
    Prod.ext (ov_inj.mp hxy).1 (ov_inj.mp hxy).2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_bool _

lemma l1_pos {p : EuclideanSpace ℝ (Fin N)} (hp : p ≠ 0) : 0 < l1 p := by
  have h0 : 0 ≤ l1 p := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine lt_of_le_of_ne h0 fun h => hp ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (p i)).mp h.symm
  ext i
  exact abs_eq_zero.mp (h1 i (Finset.mem_univ i))

lemma l1_smul {r : ℝ} (hr : 0 ≤ r) (p : EuclideanSpace ℝ (Fin N)) : l1 (r • p) = r * l1 p := by
  show ∑ i, |r * p i| = r * ∑ i, |p i|
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg hr]

lemma l1_cont : Continuous (l1 (N := N)) :=
  continuous_finsetSum _ fun i _ => (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin N) => |p i|)

lemma l1_zero : l1 (0 : EuclideanSpace ℝ (Fin N)) = 0 :=
  Finset.sum_eq_zero fun i _ => abs_zero

lemma ne_of_l1 {p : EuclideanSpace ℝ (Fin N)} (h : l1 p = 1) : p ≠ 0 := fun h0 => by
  rw [h0, l1_zero] at h
  exact zero_ne_one h

lemma ka_smul {r : ℝ} (hr : 0 < r) (p : EuclideanSpace ℝ (Fin N)) : ka (r • p) = ka p := by
  funext x
  show max (sn x * (r * p x.i)) 0 / l1 (r • p) = max (sn x * p x.i) 0 / l1 p
  have h : max (sn x * (r * p x.i)) 0 = r * max (sn x * p x.i) 0 := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero]; congr 1; ring
  rw [l1_smul hr.le, h, mul_div_mul_left _ _ hr.ne']

lemma ka_cont : ContinuousOn (ka (N := N)) {0}ᶜ := by
  refine continuousOn_pi.mpr fun x => ContinuousOn.div ?_ l1_cont.continuousOn fun p hp =>
    (l1_pos hp).ne'
  exact (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin N) =>
    max (sn x * p x.i) 0).continuousOn

lemma ka_sum {p : EuclideanSpace ℝ (Fin N)} (hp : p ≠ 0) (s : Finset (Ov N))
    (h : ∀ x, x ∉ s → ka p x = 0) : ∑ x ∈ s, ka p x = 1 := by
  rw [ov_sum _ s h]
  have h1 : ∀ i, ka p ⟨i, true⟩ + ka p ⟨i, false⟩ = |p i| / l1 p := by
    intro i
    show max (1 * p i) 0 / l1 p + max (-1 * p i) 0 / l1 p = |p i| / l1 p
    rw [← add_div]
    congr 1
    rcases le_total 0 (p i) with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_div]
  exact div_self (l1_pos hp).ne'

lemma ka_re {p : EuclideanSpace ℝ (Fin N)} (hp : p ≠ 0) : ka p ∈ Re (Oct N) := by
  have h0 := l1_pos hp
  let s : Finset (Ov N) := (Set.toFinite {x | ka p x ≠ 0}).toFinset
  have hs : ∀ x, x ∈ s ↔ ka p x ≠ 0 := fun x => Set.Finite.mem_toFinset _
  have hs' : ∀ x, x ∉ s → ka p x = 0 := fun x hx => by_contra fun h => hx ((hs x).mpr h)
  have h1 := ka_sum hp s hs'
  refine ⟨fun x => div_nonneg (le_max_right _ _) h0.le, s, ⟨?_, ?_⟩, hs', h1⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  · rintro i ⟨h2, h3⟩
    have h4 : max (1 * p i) 0 / l1 p ≠ 0 := (hs _).mp h2
    have h5 : max (-1 * p i) 0 / l1 p ≠ 0 := (hs _).mp h3
    rcases le_total 0 (p i) with h | h
    · exact h5 (by rw [max_eq_right (by linarith), zero_div])
    · exact h4 (by rw [max_eq_right (by linarith), zero_div])

lemma ka_bary {p : EuclideanSpace ℝ (Fin N)} (hp : l1 p = 1) (s : Finset (Ov N))
    (h : ∀ x, x ∉ s → ka p x = 0) : ∑ x ∈ s, ka p x • (So N).pos x = p := by
  have h1 : ∑ x ∈ s, ka p x • (So N).pos x = ∑ i, (ka p ⟨i, true⟩ • (So N).pos ⟨i, true⟩ +
      ka p ⟨i, false⟩ • (So N).pos ⟨i, false⟩) :=
    ov_sum (fun x => ka p x • (So N).pos x) s fun x hx => by rw [h x hx, zero_smul]
  have h2 : ∀ i : Fin N, ka p ⟨i, true⟩ • (So N).pos ⟨i, true⟩ +
      ka p ⟨i, false⟩ • (So N).pos ⟨i, false⟩ = EuclideanSpace.single i (p i) := by
    intro i
    show (max (1 * p i) 0 / l1 p) • EuclideanSpace.single i (1 : ℝ) +
      (max (-1 * p i) 0 / l1 p) • EuclideanSpace.single i (-1 : ℝ) = _
    rw [hp, div_one, div_one]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj, if_pos hj]
      rcases le_total 0 (p i) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [if_neg hj, if_neg hj, if_neg hj]; ring
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i]
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp

lemma so_hull {β : Finset (Ov N)} (hβ : β ∈ Oct N) {p : EuclideanSpace ℝ (Fin N)}
    (hp : p ∈ convexHull ℝ ((So N).pos '' (β : Set (Ov N)))) :
    l1 p = 1 ∧ ∀ x, x ∉ β → ka p x = 0 := by
  let D : Set (EuclideanSpace ℝ (Fin N)) :=
    {q | (∀ x, x ∉ β → sn x * q x.i ≤ 0) ∧ ∑ x ∈ β, sn x * q x.i = 1}
  have hD : Convex ℝ D := by
    intro q hq q' hq' a b ha hb hab
    refine ⟨fun x hx => ?_, ?_⟩
    · show sn x * (a * q x.i + b * q' x.i) ≤ 0
      have h1 := mul_nonneg ha (neg_nonneg.mpr (hq.1 x hx))
      have h2 := mul_nonneg hb (neg_nonneg.mpr (hq'.1 x hx))
      linarith
    · show ∑ x ∈ β, sn x * (a * q x.i + b * q' x.i) = 1
      have h1 : ∀ x ∈ β, sn x * (a * q x.i + b * q' x.i) =
          a * (sn x * q x.i) + b * (sn x * q' x.i) := fun x _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hq.2, hq'.2]
      linarith
  have hcl : ∀ w : Ov N, w ∈ β → EuclideanSpace.single w.i (sn w) ∈ D := by
    intro w hw'
    have hval : ∀ x : Ov N, (EuclideanSpace.single w.i (sn w) : EuclideanSpace ℝ (Fin N)) x.i =
        if x.i = w.i then sn w else 0 := fun x =>
      EuclideanSpace.single_apply w.i (sn w) x.i
    have hsn : ∀ x : Ov N, sn x * sn x = 1 := by
      rintro ⟨i, b⟩
      cases b
      · rw [sn_f]; norm_num
      · rw [sn_t]; norm_num
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hval]
      by_cases h : x.i = w.i
      · rw [if_pos h]
        obtain ⟨i, b⟩ := x
        obtain ⟨j, c⟩ := w
        have h' : i = j := h
        subst h'
        cases b <;> cases c
        · exact absurd hw' hx
        · rw [sn_f, sn_t]; norm_num
        · rw [sn_f, sn_t]; norm_num
        · exact absurd hw' hx
      · rw [if_neg h, mul_zero]
    · refine (Finset.sum_eq_single w ?_ ?_).trans ?_
      · intro x hx hxw
        rw [hval, if_neg, mul_zero]
        intro h
        obtain ⟨i, b⟩ := x
        obtain ⟨j, c⟩ := w
        have h' : i = j := h
        subst h'
        cases b <;> cases c
        · exact hxw rfl
        · exact hβ.2 i ⟨hw', hx⟩
        · exact hβ.2 i ⟨hx, hw'⟩
        · exact hxw rfl
      · exact fun h => absurd hw' h
      · rw [hval, if_pos rfl, hsn]
  have hsub : (So N).pos '' (β : Set (Ov N)) ⊆ D := by
    rintro _ ⟨w, hw, rfl⟩
    exact hcl w hw
  obtain ⟨h1, h2⟩ := convexHull_min hsub hD hp
  constructor
  · rw [← h2]
    have h3 : ∑ x ∈ β, sn x * p x.i = ∑ x ∈ β, if x ∈ β then sn x * p x.i else 0 :=
      Finset.sum_congr rfl fun x hx => (if_pos hx).symm
    rw [h3, ov_sum _ β fun x hx => if_neg hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    show |p i| = (if _ then 1 * p i else 0) + if _ then -1 * p i else 0
    by_cases h4 : (⟨i, true⟩ : Ov N) ∈ β
    · have h5 : (⟨i, false⟩ : Ov N) ∉ β := fun h => hβ.2 i ⟨h4, h⟩
      have h6 : -1 * p i ≤ 0 := h1 _ h5
      rw [if_pos h4, if_neg h5, abs_of_nonneg (by linarith)]; ring
    · have h6 : 1 * p i ≤ 0 := h1 _ h4
      by_cases h5 : (⟨i, false⟩ : Ov N) ∈ β
      · rw [if_neg h4, if_pos h5, abs_of_nonpos (by linarith)]; ring
      · have h7 : -1 * p i ≤ 0 := h1 _ h5
        rw [if_neg h4, if_neg h5, abs_of_nonpos (by linarith)]; linarith
  · intro x hx
    show max (sn x * p x.i) 0 / l1 p = 0
    rw [max_eq_right (h1 x hx), zero_div]

lemma so_sp {p : EuclideanSpace ℝ (Fin N)} : p ∈ (So N).sp ↔ l1 p = 1 := by
  constructor
  · intro h
    obtain ⟨β, hβ, hp⟩ := mem_iUnion₂.mp h
    exact (so_hull hβ hp).1
  · intro h
    obtain ⟨h0, s, hs, h1, h2⟩ := ka_re (ne_of_l1 h)
    refine mem_iUnion₂.mpr ⟨s, hs, ?_⟩
    rw [← ka_bary h s h1]
    exact (convex_convexHull ℝ _).sum_mem (fun x _ => h0 x) h2 fun x hx =>
      subset_convexHull ℝ _ (mem_image_of_mem _ hx)

lemma so_ne : (So (N + 1)).sp.Nonempty := by
  have h := single_oct (⟨0, true⟩ : Ov (N + 1))
  exact ⟨(So (N + 1)).pos ⟨0, true⟩, mem_iUnion₂.mpr ⟨_, h, subset_convexHull ℝ _
    (mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))⟩⟩

lemma ka_into : Into (Oct N) (So N).sp ka :=
  into_iff.mpr ⟨ka_cont.mono fun _ hp => ne_of_l1 (so_sp.mp hp),
    fun _ hp => ka_re (ne_of_l1 (so_sp.mp hp))⟩

variable {V : Type} {K : Set (Finset V)} {φ : Ov N → V}

lemma smp_into (hφ : Smp (Oct N) K φ) : Into K (So N).sp fun p => pf φ (ka p) :=
  into_push hφ ka_into

lemma smp_ap (hφ : Smp (Oct N) K φ) :
    Ap (So N) K (fun p => pf φ (ka p)) ⟨Ov N, inferInstance, Oct N, φ⟩ := by
  refine ⟨0, φ, fun β hβ p hp => ⟨β.image φ, hφ β hβ, Finset.Subset.refl _, fun v hv => ?_⟩, rfl⟩
  obtain ⟨x, rfl, hx⟩ := pf_ne hv
  exact Finset.mem_image_of_mem φ (by_contra fun h => hx ((so_hull hβ hp).2 x h))

end Cross

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Grid
variable {V U : Type} [Finite V] [Finite U]

/-- The inverse of `os`. -/
noncomputable def osi (n : ℕ) : Ov (n + 1) → Vx Unit (Ov n) Unit := surjInv (os_surj n)

lemma os_osi (n : ℕ) (x : Ov (n + 1)) : os n (osi n x) = x := surjInv_eq (os_surj n) x

lemma osi_os (n : ℕ) (y : Vx Unit (Ov n) Unit) : osi n (os n y) = y := os_inj n (os_osi n _)

/-- The characteristic map of an attached sphere. -/
noncomputable def nw {V : Type} (n : ℕ) (v : V) : Ov (n + 1) → Vx V (Ov n) Unit :=
  fun x => Vx.map (fun _ => v) id id (osi n x)

omit [Finite V] in
lemma smp_wedge {W : Type} {M : Set (Finset V)} {T : Set (Finset W)} {v : V} (hv : {v} ∈ M) :
    Smp (Sg T) (Cn M T (fun _ => v) fun _ => ()) (Vx.map (fun _ => v) id id) := by
  intro s hs
  obtain ⟨h1, h2, h3⟩ := mem_sg.mp hs
  refine mem_cnu.mpr ⟨h1.image _, ?_, fun h => ?_, fun h => ?_⟩
  · rw [pc_map, Finset.image_id]; exact h2
  · rw [po_map, h3 ((apx_map s ()).mp h), Finset.image_empty]
  · refine union_const_mem hv (union_image_nonempty (h1.image _) h) fun x hx => ?_
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [po_map] at hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      rfl
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      rfl

omit [Finite V] in
lemma nw_smp {n : ℕ} {M : Set (Finset V)} {v : V} (hv : {v} ∈ M) :
    Smp (Oct (n + 1)) (Cn M (Oct n) (fun _ => v) fun _ => ()) (nw n v) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := (os_iff n t).mp ht
  have h : (s.image (os n)).image (nw n v) = s.image (Vx.map (fun _ => v) id id) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun y _ => ?_
    show Vx.map (fun _ => v) id id (osi n (os n y)) = _
    rw [osi_os]
  rw [h]
  exact smp_wedge hv s hs

/-- The operator which attaches a wedge summand last. -/
def wdg {V : Type} (n : ℕ) (M : Set (Finset V)) (v : V) (O : Op V) : Op (Vx V (Ov n) Unit) :=
  ⟨Vx O.U (Ov n) Unit, inferInstance, Vx.map O.e id id,
    fun _ => Cn (O.C M) (Oct n) (fun _ => O.e v) fun _ => ()⟩

omit [Finite V] in
lemma rl_wdg (n : ℕ) (M : Set (Finset V)) (v : V) (M₂ : Set (Finset (Vx V (Ov n) Unit))) :
    ∀ (l : List (Dt V)) (O : Op V),
      Rl M₂ ((wdg n M v O).fam (l.map (Dt.map old))) M₂ (wdg n M v (O.fam l)) fun x => x
  | [], O => rl_refl _ _
  | d :: l, O => by
    have h0 : Rl M₂ ((wdg n M v O).ext (d.map old)) M₂ (wdg n M v (O.ext d)) fun x => x := by
      refine ⟨sw, sw_inj, fun t => ?_, ?_⟩
      · exact sw_iff (K := O.C M) (L := Oct n) (φ := fun _ => O.e v) (g := fun _ => ())
          (ψ := fun w => O.e (d.ph w)) (g₂ := fun _ => ()) (L₂ := d.L) t
      · rintro (x | x | x) <;> rfl
    have h1 := rl_fam (l.map (Dt.map old)) h0
    rw [map_id_list] at h1
    exact rl_trans h1 (rl_wdg n M v M₂ l (O.ext d))

omit [Finite V] [Finite U] in
lemma se_op {U : Type} [Finite U] {O O' : Op V} (h : O = O') {K : Set (Finset V)}
    {Z : Set (Finset U)} (h1 : SE (O'.C K) Z) : SE (O.C K) Z := by
  subst h; exact h1

/-- A new wedge summand together with the cell which kills it. -/
lemma fm_ext {n a : ℕ} {M : Set (Finset V)} (hM : IsCx M) {v : V} (hv : {v} ∈ M)
    {Z : Set (Finset U)} (h : Fm (So (n + 1)) a M Z) :
    Fm (So (n + 1)) (a + 1) (Cn M (Oct n) (fun _ => v) fun _ => ()) Z := by
  obtain ⟨l, rfl, h1, h2⟩ := h
  have hO := isCx_oct n
  have hcx : IsCx (Cn M (Oct n) (fun _ => v) fun _ => ()) := isCx_cn hM hO (smp_const hO hv)
  have hold : ∀ s ∈ M, s.image old ∈ Cn M (Oct n) (fun _ => v) fun _ => () :=
    fun s hs => old_mem hM hs
  let dn : Dt (Vx V (Ov n) Unit) := ⟨Ov (n + 1), inferInstance, Oct (n + 1), nw n v⟩
  have hdn := nw_smp (n := n) hv
  have hl : ∀ d ∈ l, Vd M d := fun d hd => by
    obtain ⟨F, -, h⟩ := h1 d hd
    exact ap_vd hM h
  have hl' : ∀ d ∈ l.map (Dt.map old), Vd (Cn M (Oct n) (fun _ => v) fun _ => ()) d :=
    fun d hd => by
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      exact ⟨(hl d' hd').cx, smp_push hold (hl d' hd').smp⟩
  refine ⟨l.map (Dt.map old) ++ [dn], by rw [List.length_append, List.length_map]; rfl,
    fun d hd => ?_, ?_⟩
  · rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      obtain ⟨F, hF, h⟩ := h1 d' hd'
      exact ⟨_, into_push hold hF, ap_push hold h⟩
    · rw [List.mem_singleton.mp hd]
      exact ⟨_, smp_into hdn, smp_ap hdn⟩
  · have hQ : Gd M ((Op.one V).fam l) := gd_fam l (gd_one hM) hl
    have hQv : {((Op.one V).fam l).e v} ∈ ((Op.one V).fam l).C M := by
      have := hQ.smp _ hv
      rwa [Finset.image_singleton] at this
    have r0 : Rl (Cn M (Oct n) (fun _ => v) fun _ => ()) (Op.one (Vx V (Ov n) Unit))
        (Cn M (Oct n) (fun _ => v) fun _ => ()) (wdg n M v (Op.one V)) fun x => x := by
      refine ⟨fun x => x, fun _ _ h => h, fun t => ⟨fun h => ⟨t, h, Finset.image_id⟩, ?_⟩, ?_⟩
      · rintro ⟨s, hs, rfl⟩
        have h3 : s.image (fun x : Vx V (Ov n) Unit => x) = s := Finset.image_id
        exact h3.symm ▸ hs
      · rintro (x | x | x) <;> rfl
    have r1 := rl_fam (l.map (Dt.map old)) r0
    rw [map_id_list] at r1
    have r2 := rl_ext (rl_trans r1 (rl_wdg n M v _ l (Op.one V))) dn
    have s1 := r2.se (gd_ext (gd_fam _ (gd_one hcx) hl') ⟨isCx_oct (n + 1), hdn⟩)
    refine se_op (fam_append (Op.one _) (l.map (Dt.map old)) [dn]) (SE.trans s1 ?_)
    have w1 := cone_wedge hQ.cx hO hQv (fun _ : Ov n => ())
    refine (SE.symm ?_).trans (w1.trans h2)
    refine cn_map (j₁ := fun x => x) (j₂ := os n) (isCx_cn hQ.cx hO (smp_const hO hQv))
      (isCx_sg hO) (smp_wedge hQv) (fun _ _ h => h) (os_inj n) (fun t => ?_) (os_iff n)
      (fun w => ?_) (fun _ => rfl)
    · constructor
      · exact fun h => ⟨t, h, Finset.image_id⟩
      · rintro ⟨s, hs, rfl⟩
        have h3 : s.image (fun x : Vx ((Op.one V).fam l).U (Ov n) Unit => x) = s :=
          Finset.image_id
        exact h3.symm ▸ hs
    · show Vx.map ((Op.one V).fam l).e id id (Vx.map (fun _ => v) id id (osi n (os n w))) = _
      rw [osi_os]
      rcases w with w | w | w <;> rfl

/-- The spheres of a wedge can be killed by cells. -/
lemma fm_wedge {n : ℕ} {M : Set (Finset V)} (hM : IsCx M) {v : V} (hv : {v} ∈ M) (a : ℕ) :
    Fm (So (n + 1)) a (wg M v (Oct n) a) M := by
  induction a with
  | zero => exact ⟨[], rfl, fun d hd => absurd hd List.not_mem_nil, SE.refl hM⟩
  | succ a ih =>
    have h1 := gd_wo hM (isCx_oct n) hv a
    have h2 : {(wo (Oct n) v a).e v} ∈ wg M v (Oct n) a := by
      have := h1.smp _ hv
      rwa [Finset.image_singleton] at this
    have h3 := fm_ext h1.cx h2 ih
    have h4 : wo (Oct n) v (a + 1) = (wo (Oct n) v a).ext (cst (Oct n) v) := by
      show (Op.one V).fam (List.replicate (a + 1) _) = _
      rw [List.replicate_succ', fam_append]
      rfl
    show Fm (So (n + 1)) (a + 1) ((wo (Oct n) v (a + 1)).C M) M
    rw [h4]
    exact h3

/-- The main step: the dimension of the spheres is raised. -/
lemma grid {K : Set (Finset V)} (hK : IsCx K) {v₀ : V} (hv : {v₀} ∈ K) (hc : Ctr K v₀)
    {n a b : ℕ} (h : SE (wg K v₀ (Oct n) a) (wg Pt () (Oct n) (b + 1))) :
    ∃ (U' : Type) (_ : Finite U') (W : Set (Finset U')), IsCx W ∧
      SE (wg K v₀ (Oct (n + 1)) b) W ∧ Fm (So (n + 1)) a (Oct (n + 1)) W := by
  have hT := isCx_oct n
  have hS := isCx_sg hT
  have hA := isCx_wg isCx_pt hT pt_mem (b + 1)
  have hv' : {old ()} ∈ Sg (Oct n) := old_single isCx_pt pt_mem
  have h1 : Fm (So (n + 1)) a (wg Pt () (Oct n) (b + 1)) K :=
    (fm_transport (isCx_wg hK hT hv a) hA h so_ne).mp (fm_wedge hK hv a)
  have h2 : SE (wg Pt () (Oct n) (b + 1)) (wg (Sg (Oct n)) (old ()) (Oct n) b) := by
    rw [add_comm]
    exact wg_add isCx_pt hT pt_mem 1 b
  have h3 : Fm (So (n + 1)) b (wg Pt () (Oct n) (b + 1)) (Oct (n + 1)) :=
    ((fm_transport (isCx_wg hS hT hv' b) hA h2.symm so_ne).mp (fm_wedge hS hv' b)).trans
      (sg_oct n)
  obtain ⟨O, o1, o2, o3⟩ := fm_diamond hA hK (isCx_oct (n + 1)) h1 h3 so_ne
  exact ⟨O.U, inferInstance, O.C _, o1, fm_null hK hv hc so_ne o2, o3⟩

end Grid

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Acy
variable {V W R : Type} [AddCommGroup R] {K : Set (Finset V)} {T : Set (Finset W)} {m : ℕ}

lemma image_emp {V W : Type} (f : V → W) : (∅ : Finset V).image f = ∅ := Finset.image_empty f

lemma ac_single (x : V) (m : ℕ) : Ac R m {{x}} := by
  refine ac_cone x (mem_singleton _) (fun s hs => ?_) m
  rw [mem_singleton_iff.mp hs, mem_singleton_iff]
  exact Finset.insert_eq_of_mem (Finset.mem_singleton_self x)

/-- The retraction of a wedge on its base. -/
def rb (x₀ : V) : Vx V W Unit → V
  | old v => v
  | cyl _ => x₀
  | apx _ => x₀

lemma ac_base (hK : IsCx K) {x₀ : V} (hx : {x₀} ∈ K)
    (h : Ac R m (Cn K T (fun _ => x₀) fun _ => ())) : Ac R m K := by
  refine ac_retract (old : V → Vx V W Unit) (rb x₀) (fun s hs => old_mem hK hs) (fun s hs => ?_)
    (fun s _ v _ => rfl) h
  obtain ⟨h1, h2, h3, h4⟩ := mem_cnu.mp hs
  by_cases h5 : apx () ∈ s
  · refine hK.down _ hx _ (Finset.image_subset_iff.mpr fun x hx' => ?_) (h1.image _)
    rw [Finset.mem_singleton]
    rcases x with x | x | x
    · have := mem_po.mpr hx'
      rw [h3 h5] at this
      exact absurd this (Finset.notMem_empty _)
    · rfl
    · rfl
  · refine hK.down _ (h4 h5) _ (Finset.image_subset_iff.mpr fun x hx' => ?_) (h1.image _)
    rcases x with x | x | x
    · exact Finset.mem_union_left _ (mem_po.mpr hx')
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, mem_pc.mpr hx', rfl⟩)
    · exact absurd hx' h5

lemma ac_sph {x₀ : V} [Finite V] (hx : {x₀} ∈ K)
    (h : Ac R m (Cn K T (fun _ => x₀) fun _ => ())) : Ac R m (Sg T) := by
  refine ac_retract (Vx.map (fun _ => x₀) id id) (Vx.map (fun _ => ()) id id)
    (smp_wedge hx) (fun s hs => ?_) (fun s _ v _ => ?_) h
  · obtain ⟨h1, h2, h3, h4⟩ := mem_cnu.mp hs
    refine mem_sg.mpr ⟨h1.image _, ?_, fun h => ?_⟩
    · rw [pc_map, Finset.image_id]; exact h2
    · rw [po_map, h3 ((apx_map s ()).mp h), image_emp]
  · rcases v with v | v | v <;> rfl

lemma ac_zero {x : V} (hx : {x} ∈ K) : Ac R 0 K := by
  intro f hf
  refine ⟨fun _ => 0, fun l hl _ => ?_⟩
  obtain rfl := List.length_eq_zero_iff.mp hl
  have h := hf [x] rfl (by simpa using hx)
  rw [dd_cons] at h
  simpa [dd] using h.symm

lemma ac_oct (m : ℕ) : Ac R m (Oct (m + 1)) := by
  induction m with
  | zero => exact ac_zero (single_oct ⟨0, true⟩)
  | succ m ih =>
    have hO := isCx_oct (m + 1)
    exact (ac_se (isCx_sg hO) (isCx_oct (m + 1 + 1)) (sg_oct (m + 1)) (m + 1)).mp
      (ac_cn isCx_pt hO (smp_const hO pt_mem) (ac_single () _) ih)

variable [Finite V] [Finite W]

lemma wo_succ (T : Set (Finset W)) (v : V) (a : ℕ) :
    wo T v (a + 1) = (wo T v a).ext (cst T v) := by
  show (Op.one V).fam (List.replicate (a + 1) _) = _
  rw [List.replicate_succ', fam_append]
  rfl

lemma ac_wg (hK : IsCx K) (hT : IsCx T) {v : V} (hv : {v} ∈ K) (h : Ac R (m + 1) K)
    (h' : Ac R m T) (a : ℕ) : Ac R (m + 1) (wg K v T a) := by
  induction a with
  | zero => exact h
  | succ a ih =>
    show Ac R (m + 1) ((wo T v (a + 1)).C K)
    rw [wo_succ]
    have h1 := gd_wo hK hT hv a
    have h2 := h1.smp _ hv
    rw [Finset.image_singleton] at h2
    exact ac_cn h1.cx hT (smp_const hT h2) ih h'

lemma ac_wg_base (hK : IsCx K) (hT : IsCx T) {v : V} (hv : {v} ∈ K) (a : ℕ)
    (h : Ac R m (wg K v T a)) : Ac R m K := by
  induction a with
  | zero => exact h
  | succ a ih =>
    change Ac R m ((wo T v (a + 1)).C K) at h
    rw [wo_succ] at h
    have h1 := gd_wo hK hT hv a
    have h2 := h1.smp _ hv
    rw [Finset.image_singleton] at h2
    exact ih (ac_base h1.cx h2 h)

lemma ac_wg_sph (hK : IsCx K) (hT : IsCx T) {v : V} (hv : {v} ∈ K) (a : ℕ)
    (h : Ac R m (wg K v T (a + 1))) : Ac R m (Sg T) := by
  change Ac R m ((wo T v (a + 1)).C K) at h
  rw [wo_succ] at h
  have h1 := gd_wo hK hT hv a
  have h2 := h1.smp _ hv
  rw [Finset.image_singleton] at h2
  exact ac_sph h2 h

/-- A contractible complex is acyclic. -/
lemma ac_ctr (hK : IsCx K) {v₀ : V} (hv : {v₀} ∈ K) (hc : Ctr K v₀) (m : ℕ) : Ac R m K := by
  have hV := Fintype.ofFinite V
  have h0 : ∀ p ∈ (std K hK).sp, p.ofLp ∈ Re K := by
    intro p hp
    obtain ⟨β, hβ, hp⟩ := mem_iUnion₂.mp hp
    obtain ⟨h3, h4, h5⟩ := std_coord hp
    exact ⟨h3, β, hβ, h4, h5⟩
  have hne : (std K hK).sp.Nonempty :=
    ⟨(std K hK).pos v₀, inn_sp _ _ hv (subset_convexHull ℝ _ (mem_image_of_mem _
      (Finset.mem_coe.mpr (Finset.mem_singleton_self v₀))))⟩
  have hcont : Continuous fun p : EuclideanSpace ℝ V => p.ofLp :=
    PiLp.continuous_ofLp 2 (fun _ : V => ℝ)
  have h1 : Ap (std K hK) K (fun p => p.ofLp) ⟨V, inferInstance, K, fun v => v⟩ := by
    refine ⟨0, fun v => v, fun β hβ p hp => ?_, rfl⟩
    obtain ⟨-, h4, -⟩ := std_coord hp
    exact ⟨β, hβ, Finset.image_subset_iff.mpr fun x hx => hx, fun v hv =>
      by_contra fun h => hv (h4 v h)⟩
  have h2 : Hm K (std K hK).sp (fun p => p.ofLp) fun _ => pv v₀ := by
    obtain ⟨H, hH1, hH2, hH3, hH4⟩ := hc
    exact ⟨fun q => H (q.1, q.2.ofLp), hH1.comp
      (f := fun q : ℝ × EuclideanSpace ℝ V => (q.1, q.2.ofLp)) (by fun_prop)
      fun q hq => ⟨hq.1, h0 _ hq.2⟩, fun t ht p hp => hH2 t ht _ (h0 p hp),
      fun p hp => hH3 _ (h0 p hp), fun p hp => hH4 _ (h0 p hp)⟩
  have h3 := ev_ap hne (isCompact_sp _) (inn_sp _) h2 h1 (ap_const _ hv) V K (fun v => v) hK
    (fun _ _ h => h) fun s hs => by
      have h3 : s.image (fun x : V => x) = s := Finset.image_id
      exact h3.symm ▸ hs
  have h4 := coneoff (J := fun v : V => v) hK hK subset_rfl hK (fun _ _ h => h) fun t => by simp
  have hs : Smp K K fun v : V => v := fun s hs => by
    have h3 : s.image (fun x : V => x) = s := Finset.image_id
    exact h3.symm ▸ hs
  have h5 : Ac R m (Co K K) := by
    refine ac_cone (apx ()) (Or.inl ⟨po_single_apx _, Finset.mem_singleton_self _⟩)
      (fun s hs => ?_) m
    show _ ∨ _
    rw [po_insert_apx]
    rcases hs with hs | hs
    · exact Or.inl ⟨hs.1, Finset.mem_insert_self _ _⟩
    · exact Or.inr ⟨hs.1, fun _ => hs.1⟩
  refine ac_base (T := K) hK hv ?_
  refine (ac_se (isCx_cn hK hK hs) (isCx_cn hK hK (smp_const hK hv)) h3 m).mp ?_
  exact (ac_se (isCx_cn hK hK hs) (isCx_co hK hK) h4 m).mpr h5

end Acy

section Nac
variable {U V W R : Type} [AddCommGroup R] {m : ℕ}

/-- A cocycle which is not a coboundary. -/
def Nb (m : ℕ) (K : Set (Finset U)) (c : List U → R) : Prop :=
  (∀ l, l.length = m + 1 → l.toFinset ∈ K → dd c l = 0) ∧
    ¬∃ h : List U → R, ∀ l, l.length = m → Sp K l → dd h l = c l

lemma Nb.nac {K : Set (Finset U)} {c : List U → R} (h : Nb m K c) : ¬Ac R m K :=
  fun h' => h.2 (h' c h.1)

/-- Extension by zero. -/
noncomputable def ez (P : U → Prop) (c : List U → R) : List U → R :=
  fun l => if ∀ x ∈ l, P x then c l else 0

/-- The suspension of a cochain. -/
noncomputable def stp (P : U → Prop) (t : U) (c : List U → R) : List U → R :=
  fun l => if t ∈ l then dd (ez P c) l else 0

lemma mem_face {l l₁ l₂ : List U} {v x : U} (h : l = l₁ ++ v :: l₂) (hx : x ∈ l₁ ++ l₂) :
    x ∈ l := List.mem_toFinset.mp (sub_face h (List.mem_toFinset.mpr hx))

lemma mem_face' (φ : W → U) {l l₁ l₂ : List W} {v : W} {x : U} (h : l = l₁ ++ v :: l₂)
    (hx : x ∈ (l₁ ++ l₂).map φ) : x ∈ l.map φ := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map_of_mem (mem_face h hw)

lemma ez_dd {P : U → Prop} (c : List U → R) {l : List U} (h : ∀ x ∈ l, P x) :
    dd (ez P c) l = dd c l :=
  dd_congr l fun _ _ _ e => if_pos fun x hx => h x (mem_face e hx)

/-- The combinatorial data of a suspension. -/
structure Ss (Y A : Set (Finset U)) (P : U → Prop) (t f : U) : Prop where
  cx : IsCx Y
  mem : ∀ s, s ∈ A ↔ s ∈ Y ∧ ∀ x ∈ s, P x
  np : ¬P t
  ne : t ≠ f
  ti : ∀ s ∈ Y, t ∈ s → ∀ x ∈ s, x = t ∨ P x
  tn : ∀ s ∈ Y, t ∉ s → ∀ x ∈ s, x = f ∨ P x
  t0 : {t} ∈ Y
  f0 : {f} ∈ Y
  t1 : ∀ s ∈ Y, (∀ x ∈ s, x = t ∨ P x) → insert t s ∈ Y
  f1 : ∀ s ∈ Y, (∀ x ∈ s, x = f ∨ P x) → insert f s ∈ Y

variable {Y A : Set (Finset U)} {P : U → Prop} {t f : U} {c : List U → R}

lemma stp_cocycle (hS : Ss Y A P t f) (hc : ∀ l, l.length = m + 1 → l.toFinset ∈ A → dd c l = 0)
    (l : List U) (hl : l.length = m + 2) (hl' : l.toFinset ∈ Y) : dd (stp P t c) l = 0 := by
  by_cases h : t ∈ l
  · rw [dd_congr (g := dd (ez P c)) l fun l₁ v l₂ e => ?_]
    · exact dd_dd _ _
    · by_cases h1 : t ∈ l₁ ++ l₂
      · exact if_pos h1
      · have h2 : ∀ x ∈ l₁ ++ l₂, P x := fun x hx =>
          (hS.ti _ hl' (List.mem_toFinset.mpr h) x (List.mem_toFinset.mpr
            (mem_face e hx))).resolve_left fun h3 => h1 (h3 ▸ hx)
        have h3 := len_face e
        have h4 : (l₁ ++ l₂).length = m + 1 := by omega
        rw [show stp P t c (l₁ ++ l₂) = 0 from if_neg h1, ez_dd c h2, hc _ h4]
        exact (hS.mem _).mpr ⟨sp_len (sp_face hS.cx e hl') h4, fun x hx =>
          h2 x (List.mem_toFinset.mp hx)⟩
  · rw [dd_congr (g := fun _ => 0) l fun l₁ v l₂ e => if_neg fun h1 => h (mem_face e h1), dd_zero]

lemma stp_cob (hS : Ss Y A P t f) (hc : ∀ l, l.length = m + 1 → l.toFinset ∈ A → dd c l = 0)
    {h : List U → R} (hh : ∀ l, l.length = m + 1 → Sp Y l → dd h l = stp P t c l) :
    ∃ h' : List U → R, ∀ l, l.length = m → Sp A l → dd h' l = c l := by
  have key : ∀ l : List U, l.length = m + 1 → l.toFinset ∈ Y → (∀ x ∈ l, P x) →
      dd (ez P c) l = 0 := fun l hl hl' h1 => by
    rw [ez_dd c h1]
    exact hc l hl ((hS.mem _).mpr ⟨hl', fun x hx => h1 x (List.mem_toFinset.mp hx)⟩)
  have h1 : Ac R m {s ∈ Y | ∀ x ∈ s, x = t ∨ P x} := by
    refine ac_cone t ?_ (fun s hs => ?_) m
    · exact ⟨hS.t0, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩
    refine ⟨hS.t1 s hs.1 hs.2, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact Or.inl hx
    · exact hs.2 x hx
  have h2 : Ac R m {s ∈ Y | ∀ x ∈ s, x = f ∨ P x} := by
    refine ac_cone f ?_ (fun s hs => ?_) m
    · exact ⟨hS.f0, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩
    refine ⟨hS.f1 s hs.1 hs.2, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact Or.inl hx
    · exact hs.2 x hx
  obtain ⟨h₁, hh₁⟩ := h1 (fun l => ez P c l - h l) fun l hl hl' => by
    rw [dd_sub, hh l hl (Or.inr hl'.1), stp]
    split_ifs with h3
    · exact sub_self _
    · rw [sub_zero]
      exact key l hl hl'.1 fun x hx => (hl'.2 x (List.mem_toFinset.mpr hx)).resolve_left
        fun h4 => h3 (h4 ▸ hx)
  obtain ⟨h₂, hh₂⟩ := h2 h fun l hl hl' => by
    rw [hh l hl (Or.inr hl'.1)]
    refine if_neg fun h3 => ?_
    rcases hl'.2 t (List.mem_toFinset.mpr h3) with h4 | h4
    · exact hS.ne h4
    · exact hS.np h4
  refine ⟨fun l => h₁ l + h₂ l, fun l hl hl' => ?_⟩
  have h3 : ∀ x ∈ l, P x := fun x hx => by
    rcases hl' with rfl | hl'
    · simp at hx
    · exact ((hS.mem _).mp hl').2 x (List.mem_toFinset.mpr hx)
  have h4 : ∀ {u : U}, Sp {s ∈ Y | ∀ x ∈ s, x = u ∨ P x} l := fun {u} => by
    rcases hl' with hl' | hl'
    · exact Or.inl hl'
    · exact Or.inr ⟨((hS.mem _).mp hl').1, fun x hx => Or.inr (h3 x (List.mem_toFinset.mp hx))⟩
  rw [dd_add, hh₁ l hl h4, hh₂ l hl h4, sub_add_cancel]
  exact if_pos h3

lemma Nb.stp (hS : Ss Y A P t f) (h : Nb m A c) : Nb (m + 1) Y (stp P t c) :=
  ⟨stp_cocycle hS h.1, fun ⟨_, hh⟩ => h.2 (stp_cob hS h.1 hh)⟩

/-- The suspension of a primitive on the source of a simplicial map. -/
lemma eta_stp (hS : Ss Y A P t f) {T : Set (Finset W)} (hT : IsCx T) {φ : W → U} (hφ : Smp T Y φ)
    (hm : m ≠ 0) {η : List W → R}
    (hη : ∀ l, l.length = m → l.toFinset ∈ T → (∀ w ∈ l, P (φ w)) → c (l.map φ) = dd η l) :
    ∃ η' : List W → R, ∀ l, l.length = m + 1 → l.toFinset ∈ T →
      OMA.H2mo.stp P t c (l.map φ) = dd η' l := by
  refine ⟨fun l => if t ∈ l.map φ then ez P c (l.map φ) - dd (ez (fun w => P (φ w)) η) l else 0,
    fun l hl hl' => ?_⟩
  have hl'' : (l.map φ).toFinset ∈ Y := by rw [toFinset_map']; exact hφ _ hl'
  symm
  by_cases h : t ∈ l.map φ
  · rw [dd_congr (g := fun l => ez P c (l.map φ) - dd (ez (fun w => P (φ w)) η) l) l
      fun l₁ v l₂ e => ?_]
    · rw [dd_sub, ← dd_map, show OMA.H2mo.stp P t c (l.map φ) = _ from if_pos h]
      have h1 : dd (fun l => dd (ez (fun w => P (φ w)) η) l) l = 0 := dd_dd _ _
      rw [h1, sub_zero]
    · by_cases h1 : t ∈ (l₁ ++ l₂).map φ
      · exact if_pos h1
      · have h2 : ∀ w ∈ l₁ ++ l₂, P (φ w) := fun w hw =>
          (hS.ti _ hl'' (List.mem_toFinset.mpr h) (φ w) (List.mem_toFinset.mpr
            (List.mem_map_of_mem (mem_face e hw)))).resolve_left fun h3 =>
              h1 (h3 ▸ List.mem_map_of_mem hw)
        have h3 := len_face e
        have h4 : (l₁ ++ l₂).length = m := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        rw [if_neg h1, ez_dd (P := fun w => P (φ w)) η h2,
          ← hη _ h4 (sp_len (sp_face hT e hl') h4) h2]
        rw [show ez P c ((l₁ ++ l₂).map φ) = _ from if_pos fun x hx => ?_, sub_self]
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        exact h2 w hw
  · rw [show OMA.H2mo.stp P t c (l.map φ) = 0 from if_neg h,
      dd_congr (g := fun _ => 0) l fun l₁ v l₂ e => if_neg fun h1 => h (mem_face' φ e h1), dd_zero]

/-- Transport of a cochain to the cylinder part. -/
noncomputable def uz (U : Type) (η : List W → R) : List (Vx U W Unit) → R :=
  fun l => if h : ∃ l' : List W, l'.map cyl = l then η h.choose else 0

lemma uz_map (η : List W → R) (l : List W) : uz U η (l.map cyl) = η l := by
  have h : ∃ l' : List W, l'.map (cyl : W → Vx U W Unit) = l.map cyl := ⟨l, rfl⟩
  rw [uz, dif_pos h, List.map_injective_iff.mpr (fun _ _ h => by injection h) h.choose_spec]

lemma exists_cyl : ∀ l : List (Vx U W Unit), (∀ x ∈ l, ∃ w, x = cyl w) →
    ∃ l' : List W, l'.map cyl = l
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨w, hw⟩ := h x List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_cyl l fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨w :: l', by rw [List.map_cons, hl', hw]⟩

/-- The projection of the mapping cylinder. -/
def cp (u₀ : U) (φ : W → U) : Vx U W Unit → U
  | old x => x
  | cyl w => φ w
  | apx _ => u₀

/-- The cone of a simplicial map which kills a cocycle on the source is not acyclic. -/
lemma nac_cn {K : Set (Finset U)} {T : Set (Finset W)} (hK : IsCx K) (hT : IsCx T) {φ : W → U}
    (hφ : Smp T K φ) (hm : m ≠ 0) {c : List U → R} (hc : Nb m K c) {η : List W → R}
    (hη : ∀ l, l.length = m → l.toFinset ∈ T → c (l.map φ) = dd η l) :
    ¬Ac R m (Cn K T φ fun _ => ()) := by
  intro hA
  rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
  · refine hc.2 ⟨fun _ => 0, fun l hl _ => ?_⟩
    rcases l with _ | ⟨x, l⟩
    · exact absurd hl.symm hm
    · exact hU.elim x
  have hC := isCx_cn (g := fun _ => ()) hK hT hφ
  have h1 : ∀ l : List (Vx U W Unit), l.toFinset ∈ Cn K T φ (fun _ => ()) → apx () ∈ l →
      ∀ x ∈ l, x ≠ apx () → ∃ w, x = cyl w := by
    intro l hl h x hx hx'
    have h2 := (mem_cnu.mp hl).2.2.1 (List.mem_toFinset.mpr h)
    rcases x with x | x | x
    · have := mem_po.mpr (List.mem_toFinset.mpr hx)
      rw [h2] at this
      exact absurd this (Finset.notMem_empty _)
    · exact ⟨x, rfl⟩
    · exact absurd rfl hx'
  obtain ⟨h, hh⟩ := hA (fun l => if apx () ∈ l then dd (uz U η) l else c (l.map (cp u₀ φ)))
    fun l hl hl' => by
      by_cases h2 : apx () ∈ l
      · rw [dd_congr (g := dd (uz U η)) l fun l₁ v l₂ e => ?_]
        · exact dd_dd _ _
        · by_cases h3 : apx () ∈ l₁ ++ l₂
          · exact if_pos h3
          · have h4 := len_face e
            have h5 : (l₁ ++ l₂).length = m := by omega
            obtain ⟨l', h6⟩ := exists_cyl (l₁ ++ l₂) fun x hx =>
              h1 l hl' h2 x (mem_face e hx) fun h => h3 (h ▸ hx)
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
            have h7 := sp_len (sp_face hC e hl') h5
            rw [if_neg h3, ← h6, dd_map, List.map_map,
              show (fun l' : List W => uz U η (l'.map cyl)) = η from funext (uz_map η)]
            refine hη l' (by rw [← h5, ← h6, List.length_map]) ?_
            have h8 := (mem_cnu.mp h7).2.1
            have h9 : pc (l₁ ++ l₂).toFinset = l'.toFinset := by
              ext x
              rw [mem_pc, ← h6]
              simp
            rw [h9] at h8
            refine h8.resolve_left fun h => ?_
            rw [List.toFinset_eq_empty_iff] at h
            rw [h] at h6
            rw [← h6] at h5
            simp at h5
      · rw [dd_congr (g := fun l => c (l.map (cp u₀ φ))) l fun l₁ v l₂ e =>
          if_neg fun h3 => h2 (mem_face e h3), ← dd_map]
        refine hc.1 _ (by rw [List.length_map, hl]) ?_
        have h3 := (mem_cnu.mp hl').2.2.2 fun h => h2 (List.mem_toFinset.mp h)
        refine hK.down _ h3 _ (fun x hx => ?_) ?_
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
          rcases y with y | y | y
          · exact Finset.mem_union_left _ (mem_po.mpr (List.mem_toFinset.mpr hy))
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨y, mem_pc.mpr (List.mem_toFinset.mpr hy), rfl⟩)
          · exact absurd hy h2
        · rw [toFinset_map']
          exact (hC.ne _ hl').image _
  refine hc.2 ⟨fun l => h (l.map old), fun l hl hl' => ?_⟩
  have h2 : apx () ∉ l.map (old : U → Vx U W Unit) := by simp
  rw [← dd_map, hh _ (by rw [List.length_map, hl]) ?_, if_neg h2, List.map_map]
  · congr 1
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x _ => rfl
  · rcases hl' with rfl | hl'
    · exact Or.inl rfl
    · exact Or.inr (by rw [toFinset_map']; exact old_mem hK hl')

end Nac

section Nob
variable {R : Type} [AddCommGroup R]

/-- The subspheres of an octahedral sphere. -/
def Ob (N j : ℕ) : Set (Finset (Ov N)) := {s ∈ Oct N | ∀ x ∈ s, x.i.val < j}

lemma isCx_ob (N j : ℕ) : IsCx (Ob N j) := ⟨fun s hs => hs.1.1, fun s hs t hts ht =>
  ⟨(isCx_oct N).down s hs.1 t hts ht, fun x hx => hs.2 x (hts hx)⟩⟩

lemma ob_top (N : ℕ) : Ob N N = Oct N := by
  ext s
  exact ⟨fun h => h.1, fun h => ⟨h, fun x _ => x.i.isLt⟩⟩

lemma ss_ob {N j : ℕ} (hj : j < N) :
    Ss (Ob N (j + 1)) (Ob N j) (fun x => x.i.val < j) ⟨⟨j, hj⟩, true⟩ ⟨⟨j, hj⟩, false⟩ := by
  have h1 : ∀ x : Ov N, x.i.val < j + 1 → x = ⟨⟨j, hj⟩, true⟩ ∨ x = ⟨⟨j, hj⟩, false⟩ ∨
      x.i.val < j := by
    rintro ⟨i, b⟩ h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact Or.inr (Or.inr h)
    · obtain rfl : i = ⟨j, hj⟩ := Fin.ext h
      rcases b with _ | _
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have h2 : ∀ (b : Bool) (s : Finset (Ov N)), s ∈ Ob N (j + 1) →
      (∀ x ∈ s, x = ⟨⟨j, hj⟩, b⟩ ∨ x.i.val < j) → insert ⟨⟨j, hj⟩, b⟩ s ∈ Ob N (j + 1) := by
    intro b s hs h
    refine ⟨⟨Finset.insert_nonempty _ _, fun i hi => ?_⟩, fun x hx => ?_⟩
    · have h3 : ∀ b', (⟨i, b'⟩ : Ov N) ∈ insert (⟨⟨j, hj⟩, b⟩ : Ov N) s →
          (i = ⟨j, hj⟩ ∧ b' = b) ∨ (i.val < j ∧ (⟨i, b'⟩ : Ov N) ∈ s) := by
        intro b' hb'
        rcases Finset.mem_insert.mp hb' with h4 | h4
        · exact Or.inl (ov_inj.mp h4)
        · rcases h _ h4 with h5 | h5
          · exact Or.inl (ov_inj.mp h5)
          · exact Or.inr ⟨h5, h4⟩
      rcases h3 _ hi.1 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases h3 _ hi.2 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · rw [← h5] at h7; exact absurd h7 (by simp)
      · rw [h4] at h6; exact lt_irrefl _ h6
      · rw [h6] at h4; exact lt_irrefl _ h4
      · exact hs.1.2 i ⟨h5, h7⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Nat.lt_succ_self j
      · exact hs.2 x hx
  have h3 : ∀ b, ({⟨⟨j, hj⟩, b⟩} : Finset (Ov N)) ∈ Ob N (j + 1) := fun b =>
    ⟨single_oct _, fun x hx => by rw [Finset.mem_singleton.mp hx]; exact Nat.lt_succ_self j⟩
  refine ⟨isCx_ob N _, fun s => ⟨fun h => ⟨⟨h.1, fun x hx => (h.2 x hx).trans (Nat.lt_succ_self j)⟩,
    h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩, lt_irrefl j, fun h => absurd (ov_inj.mp h).2 (by simp), ?_, ?_,
    h3 true, h3 false, h2 true, h2 false⟩
  · intro s hs ht x hx
    rcases h1 x (hs.2 x hx) with h | h | h
    · exact Or.inl h
    · exact absurd ⟨ht, h ▸ hx⟩ (hs.1.2 ⟨j, hj⟩)
    · exact Or.inr h
  · intro s hs ht x hx
    rcases h1 x (hs.2 x hx) with h | h | h
    · exact absurd (h ▸ hx) ht
    · exact Or.inl h
    · exact Or.inr h

lemma nb_ob {r : R} (hr : r ≠ 0) (N : ℕ) : ∀ j ≤ N, ∃ c : List (Ov N) → R, Nb j (Ob N j) c := by
  intro j
  induction j with
  | zero =>
    refine fun _ => ⟨fun _ => r, fun l hl hl' => ?_, fun ⟨h, hh⟩ => hr (hh [] rfl (Or.inl rfl)).symm⟩
    obtain ⟨x, hx⟩ := hl'.1.1
    exact absurd (hl'.2 x hx) (Nat.not_lt_zero _)
  | succ j ih =>
    intro hj
    obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hj)
    exact ⟨_, hc.stp (ss_ob hj)⟩

/-- A sphere is not acyclic. -/
lemma nac_oct {r : R} (hr : r ≠ 0) (N : ℕ) : ¬Ac R N (Oct N) := by
  obtain ⟨c, hc⟩ := nb_ob hr N N le_rfl
  rw [ob_top] at hc
  exact hc.nac

/-- The cone of a map of a sphere with a cochain primitive in dimension two. -/
lemma nac_ob {N : ℕ} (hN : 2 ≤ N) {W : Type} {T : Set (Finset W)} (hT : IsCx T) {φ : W → Ov N}
    (hφ : Smp T (Oct N) φ) {c : List (Ov N) → R} (hc : Nb 2 (Ob N 2) c) {η : List W → R}
    (hη : ∀ l, l.length = 2 → l.toFinset ∈ T → (∀ w ∈ l, (φ w).i.val < 2) →
      c (l.map φ) = dd η l) : ¬Ac R N (Cn (Oct N) T φ fun _ => ()) := by
  have key : ∀ j, 2 ≤ j → j ≤ N → ∃ c : List (Ov N) → R, Nb j (Ob N j) c ∧ ∃ η : List W → R,
      ∀ l, l.length = j → l.toFinset ∈ T → (∀ w ∈ l, (φ w).i.val < j) →
        c (l.map φ) = dd η l := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨c, hc, η, hη⟩
    | succ j hj ih =>
      intro hj'
      obtain ⟨c, h1, η, h2⟩ := ih (Nat.le_of_succ_le hj')
      have hS := ss_ob (N := N) (j := j) hj'
      have hT' : IsCx {β ∈ T | ∀ w ∈ β, (φ w).i.val < j + 1} :=
        ⟨fun s hs => hT.ne s hs.1, fun s hs t hts ht =>
          ⟨hT.down s hs.1 t hts ht, fun w hw => hs.2 w (hts hw)⟩⟩
      obtain ⟨η', h3⟩ := eta_stp hS hT' (φ := φ) (fun β hβ => ⟨hφ β hβ.1, fun x hx => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        exact hβ.2 w hw⟩) (by omega) (η := η) fun l hl hl' h => h2 l hl hl'.1 h
      exact ⟨_, h1.stp hS, η', fun l hl hl' h => h3 l hl ⟨hl', fun w hw =>
        h w (List.mem_toFinset.mp hw)⟩⟩
  obtain ⟨c, h1, η, h2⟩ := key N hN le_rfl
  rw [ob_top] at h1
  exact nac_cn (isCx_oct N) hT hφ (by omega) h1 fun l hl hl' => h2 l hl hl' fun w _ => (φ w).i.isLt

end Nob

end OMA.H2mo

namespace OMA.H2mo
open Set Function Metric
open Classical
open Vx
open OMA.H3mo

section Sph
variable {m : ℕ}

/-- The first two coordinates as a complex number. -/
def cz (p : EuclideanSpace ℝ (Fin (m + 2))) : ℂ := ⟨p 0, p 1⟩

/-- Replace the first two coordinates. -/
noncomputable def up (z : ℂ) (p : EuclideanSpace ℝ (Fin (m + 2))) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  WithLp.toLp 2 fun i => if i = 0 then z.re else if i = 1 then z.im else p i

lemma up_apply (z : ℂ) (p : EuclideanSpace ℝ (Fin (m + 2))) (i : Fin (m + 2)) :
    up z p i = if i = 0 then z.re else if i = 1 then z.im else p i := rfl

lemma cz_up (z : ℂ) (p : EuclideanSpace ℝ (Fin (m + 2))) : cz (up z p) = z := by
  refine Complex.ext ?_ ?_
  · show up z p 0 = z.re
    rw [up_apply, if_pos rfl]
  · show up z p 1 = z.im
    rw [up_apply, if_neg (by simp), if_pos rfl]

lemma up_up (z w : ℂ) (p : EuclideanSpace ℝ (Fin (m + 2))) : up z (up w p) = up z p := by
  ext i
  rw [up_apply, up_apply, up_apply]
  split_ifs <;> rfl

lemma up_cz (p : EuclideanSpace ℝ (Fin (m + 2))) : up (cz p) p = p := by
  ext i
  rw [up_apply]
  split_ifs with h h'
  · rw [h]; rfl
  · rw [h']; rfl
  · rfl

lemma up_smul (r : ℝ) (z : ℂ) (p : EuclideanSpace ℝ (Fin (m + 2))) :
    up (r • z) (r • p) = r • up z p := by
  ext i
  show up (r • z) (r • p) i = r * up z p i
  rw [up_apply, up_apply, Complex.real_smul]
  split_ifs
  · simp
  · simp
  · rfl

lemma cz_smul (r : ℝ) (p : EuclideanSpace ℝ (Fin (m + 2))) : cz (r • p) = r • cz p := by
  refine Complex.ext ?_ ?_
  · show r * p 0 = (r • cz p).re
    rw [Complex.smul_re]; rfl
  · show r * p 1 = (r • cz p).im
    rw [Complex.smul_im]; rfl

lemma up_zero : up 0 (0 : EuclideanSpace ℝ (Fin (m + 2))) = 0 := by
  have := up_smul 0 0 (0 : EuclideanSpace ℝ (Fin (m + 2)))
  simpa using this

lemma cz_cont : Continuous (cz (m := m)) := by
  have h : (cz (m := m)) = fun p => ((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I := by
    funext p
    exact (Complex.mk_eq_add_mul_I _ _)
  rw [h]
  fun_prop

lemma up_cont : Continuous fun q : ℂ × EuclideanSpace ℝ (Fin (m + 2)) => up q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : i = 0
  · simp only [if_pos h]; exact Complex.continuous_re.comp continuous_fst
  · by_cases h' : i = 1
    · simp only [if_neg h, if_pos h']; exact Complex.continuous_im.comp continuous_fst
    · simp only [if_neg h, if_neg h']; fun_prop

/-- The action of a map of the plane on the first two coordinates. -/
noncomputable def lif (c : ℂ → ℂ) (p : EuclideanSpace ℝ (Fin (m + 2))) :
    EuclideanSpace ℝ (Fin (m + 2)) := up (c (cz p)) p

lemma up_nz {z : ℂ} {p : EuclideanSpace ℝ (Fin (m + 2))} (h : up z p = 0) (h' : z = 0 → cz p = 0) :
    p = 0 := by
  have h1 : z = 0 := by
    rw [← cz_up z p, h]
    have := cz_smul 0 (0 : EuclideanSpace ℝ (Fin (m + 2)))
    simpa using this
  rw [← up_cz p, h' h1, ← h1, h]

lemma sim_lif {c c' : ℂ → ℂ} (h : Sim c c') :
    Sim (lif (m := m) c) (lif c') := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  have hc : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin (m + 2)) => up (H (q.1, cz q.2)) q.2 :=
    up_cont.comp ((hH.comp (continuous_fst.prodMk (cz_cont.comp continuous_snd))).prodMk
      continuous_snd)
  refine ⟨_, hc, fun s => ⟨hc.comp (by fun_prop), fun r hr x => ?_, fun x hx => ?_⟩, fun x => ?_,
    fun x => ?_⟩
  · show up (H (s, cz (r • x))) (r • x) = r • up (H (s, cz x)) x
    rw [cz_smul, (hA s).hom r hr, up_smul]
  · exact up_nz hx fun h => (hA s).nz _ h
  · show up (H (0, cz x)) x = _
    rw [h0]; rfl
  · show up (H (1, cz x)) x = _
    rw [h1]; rfl

lemma adm_lif {c : ℂ → ℂ} (hc : Adm c) : Adm (lif (m := m) c) := (sim_lif (Sim.refl hc)).left

lemma cls_zero {f : EuclideanSpace ℝ (Fin (0 + 2)) → EuclideanSpace ℝ (Fin (0 + 2))} (hf : Adm f) :
    ∃ k : ℤ, ∀ q : ℂ → ℂ, Adm q → (∀ z ∈ sphere (0 : ℂ) 1, q z = z ^ k) → Sim f (lif q) := by
  have h0 : ∀ z (p p' : EuclideanSpace ℝ (Fin (0 + 2))), up z p = up z p' := by
    intro z p p'
    ext i
    rw [up_apply, up_apply]
    split_ifs with h h'
    · rfl
    · rfl
    · exfalso
      fin_cases i
      · exact h rfl
      · exact h' rfl
  have hB : Adm (cz (m := 0)) := ⟨cz_cont, fun r _ x => cz_smul r x, fun x hx => by
    rw [← up_cz x, hx, h0 0 x 0, up_zero]⟩
  have hA : Adm fun z => up z (0 : EuclideanSpace ℝ (Fin (0 + 2))) :=
    ⟨up_cont.comp (continuous_id.prodMk continuous_const), fun r _ x => by
      show up (r • x) 0 = r • up x 0
      rw [← up_smul, smul_zero], fun x hx => by
      have := cz_up x (0 : EuclideanSpace ℝ (Fin (0 + 2)))
      rw [← this, show up x 0 = 0 from hx, ← up_zero, cz_up]⟩
  obtain ⟨k, hk⟩ := sim_circle_pow (hB.comp (hf.comp hA))
  refine ⟨k, fun q hq hqk => ?_⟩
  have h1 := (Sim.refl hA).comp ((hk q hq hqk).comp (Sim.refl hB))
  have e1 : ((fun z => up z (0 : EuclideanSpace ℝ (Fin (0 + 2)))) ∘
      ((cz ∘ f ∘ fun z => up z 0) ∘ cz)) = f := by
    funext p
    show up (cz (f (up (cz p) 0))) 0 = f p
    rw [h0 (cz p) 0 p, up_cz, h0 _ 0 (f p), up_cz]
  have e2 : ((fun z => up z (0 : EuclideanSpace ℝ (Fin (0 + 2)))) ∘ (q ∘ cz)) = lif q := by
    funext p
    exact h0 _ _ _
  rw [e1, e2] at h1
  exact h1

/-- Split off the last coordinate. -/
noncomputable def ini (p : EuclideanSpace ℝ (Fin (m + 1 + 2))) : EuclideanSpace ℝ (Fin (m + 2)) × ℝ :=
  (WithLp.toLp 2 fun i => p i.castSucc, p (Fin.last _))

/-- Append the last coordinate. -/
noncomputable def sno (q : EuclideanSpace ℝ (Fin (m + 2)) × ℝ) : EuclideanSpace ℝ (Fin (m + 1 + 2)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => q.1 i) q.2)

lemma sno_last (q : EuclideanSpace ℝ (Fin (m + 2)) × ℝ) : sno q (Fin.last _) = q.2 :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

lemma sno_cast (q : EuclideanSpace ℝ (Fin (m + 2)) × ℝ) (i : Fin (m + 2)) :
    sno q i.castSucc = q.1 i := Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

lemma sno_ini (p : EuclideanSpace ℝ (Fin (m + 1 + 2))) : sno (ini p) = p := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact sno_last _
  · exact sno_cast _ j

lemma ini_sno (q : EuclideanSpace ℝ (Fin (m + 2)) × ℝ) : ini (sno q) = q := by
  refine Prod.ext ?_ (sno_last q)
  ext i
  exact sno_cast q i

lemma adm_ini : Adm (ini (m := m)) := by
  refine ⟨((PiLp.continuous_toLp 2 _).comp (by fun_prop)).prodMk (by fun_prop), fun r _ x => rfl,
    fun x hx => ?_⟩
  rw [← sno_ini x, hx]
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact sno_last _
  · exact sno_cast _ j

lemma adm_sno : Adm (sno (m := m)) := by
  refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_), fun r _ x => ?_,
    fun x hx => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; fun_prop
    · simp only [Fin.snoc_castSucc]; fun_prop
  · ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · show sno (r • x) (Fin.last _) = r * sno x (Fin.last _)
      rw [sno_last, sno_last]; rfl
    · show sno (r • x) j.castSucc = r * sno x j.castSucc
      rw [sno_cast, sno_cast]; rfl
  · rw [← ini_sno x, hx]; rfl

/-- Self maps of spheres are classified by the degree. -/
lemma cls (m : ℕ) : ∀ f : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2)), Adm f →
    ∃ k : ℤ, ∀ q : ℂ → ℂ, Adm q → (∀ z ∈ sphere (0 : ℂ) 1, q z = z ^ k) → Sim f (lif q) := by
  induction m with
  | zero => exact fun f hf => cls_zero hf
  | succ m ih =>
    intro f hf
    obtain ⟨w, hw, h1⟩ := exists_sus rfl (by rw [finrank_euclideanSpace_fin]; omega)
      (adm_ini.comp (hf.comp adm_sno))
    obtain ⟨k, hk⟩ := ih w hw
    refine ⟨k, fun q hq hqk => ?_⟩
    have h2 := (Sim.refl adm_sno).comp ((h1.trans (hk q hq hqk).sus).comp (Sim.refl adm_ini))
    have e1 : (sno ∘ ((ini ∘ f ∘ sno) ∘ ini)) = f := by
      funext p
      show sno (ini (f (sno (ini p)))) = f p
      rw [sno_ini, sno_ini]
    have e2 : (sno ∘ (Sus (lif (m := m) q) ∘ ini)) = lif q := by
      funext p
      show sno (up (q (cz (ini p).1)) (ini p).1, (ini p).2) = up (q (cz p)) p
      have e3 : cz (ini p).1 = cz p := rfl
      rw [e3]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have e4 : (Fin.last (m + 2) : Fin (m + 1 + 2)) ≠ 0 := fun h => by
          have := congrArg Fin.val h
          rw [Fin.val_last, Fin.val_zero] at this
          omega
        have e5 : (Fin.last (m + 2) : Fin (m + 1 + 2)) ≠ 1 := fun h => by
          have := congrArg Fin.val h
          rw [Fin.val_last, Fin.val_one] at this
          omega
        rw [sno_last, up_apply, if_neg e4, if_neg e5]
        rfl
      · rw [sno_cast, up_apply, up_apply]
        have e3 : (j.castSucc).val = j.val := rfl
        have e4 : (j.castSucc = 0) = (j = 0) := by
          rw [Fin.ext_iff, Fin.ext_iff, e3, Fin.val_zero, Fin.val_zero]
        have e5 : (j.castSucc = 1) = (j = 1) := by
          rw [Fin.ext_iff, Fin.ext_iff, e3, Fin.val_one, Fin.val_one]
        simp only [e4, e5]
        rfl
    rw [e1, e2] at h2
    exact h2

end Sph

section Rl2
variable {N : ℕ}

lemma into_adm {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hf : Adm f) :
    Into (Oct N) (So N).sp fun p => ka (f p) :=
  into_iff.mpr ⟨ka_cont.comp hf.cont.continuousOn fun _ hp h =>
    ne_of_l1 (so_sp.mp hp) (hf.nz _ h), fun _ hp => ka_re fun h =>
      ne_of_l1 (so_sp.mp hp) (hf.nz _ h)⟩

lemma hm_of_sim {f g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (h : Sim f g) :
    Hm (Oct N) (So N).sp (fun p => ka (f p)) fun p => ka (g p) := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  refine ⟨fun q => ka (H q), ka_cont.comp hH.continuousOn fun q hq h =>
    ne_of_l1 (so_sp.mp hq.2) ((hA q.1).nz _ h), fun t _ p hp => ka_re fun h =>
      ne_of_l1 (so_sp.mp hp) ((hA t).nz _ h), fun p _ => ?_, fun p _ => ?_⟩
  · show ka (H (0, p)) = _
    rw [h0]
  · show ka (H (1, p)) = _
    rw [h1]

/-- The point with given barycentric coordinates. -/
noncomputable def ev (y : Ov N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => y ⟨i, true⟩ - y ⟨i, false⟩

lemma ev_spec {y : Ov N → ℝ} (hy : y ∈ Re (Oct N)) : l1 (ev y) = 1 ∧ ka (ev y) = y := by
  obtain ⟨h0, s, hs, h1, h2⟩ := hy
  have h3 : ∀ i, y ⟨i, true⟩ = 0 ∨ y ⟨i, false⟩ = 0 := by
    intro i
    by_contra h
    rw [not_or] at h
    exact hs.2 i ⟨by_contra fun h' => h.1 (h1 _ h'), by_contra fun h' => h.2 (h1 _ h')⟩
  have h4 : l1 (ev y) = 1 := by
    rw [← h2, ov_sum _ s h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    show |y ⟨i, true⟩ - y ⟨i, false⟩| = _
    rcases h3 i with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg (h0 _), zero_add]
    · rw [h, sub_zero, abs_of_nonneg (h0 _), add_zero]
  refine ⟨h4, funext fun x => ?_⟩
  show max (sn x * (y ⟨x.i, true⟩ - y ⟨x.i, false⟩)) 0 / l1 (ev y) = y x
  rw [h4, div_one]
  obtain ⟨i, b⟩ := x
  have h5 := h0 ⟨i, true⟩
  have h6 := h0 ⟨i, false⟩
  cases b
  · show max (-1 * (y ⟨i, true⟩ - y ⟨i, false⟩)) 0 = _
    rcases h3 i with h | h
    · rw [h, max_eq_left (by linarith)]; ring
    · rw [h, max_eq_right (by linarith)]
  · show max (1 * (y ⟨i, true⟩ - y ⟨i, false⟩)) 0 = _
    rcases h3 i with h | h
    · rw [h, max_eq_right (by linarith)]
    · rw [h, max_eq_left (by linarith)]; ring

/-- Maps to the octahedral sphere are radial projections of admissible maps. -/
lemma adm_of_into {F : EuclideanSpace ℝ (Fin N) → Ov N → ℝ} (hF : Into (Oct N) (So N).sp F) :
    ∃ f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Adm f ∧
      ∀ p ∈ (So N).sp, ka (f p) = F p := by
  have hn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → (l1 x)⁻¹ • x ∈ (So N).sp := fun x hx => by
    rw [so_sp, l1_smul (inv_nonneg.mpr (l1_pos hx).le), inv_mul_cancel₀ (l1_pos hx).ne']
  have hs : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin N)) 1, x ≠ 0 := fun x hx h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx
    exact zero_ne_one hx
  have hc : ContinuousOn (fun x => ev (F ((l1 x)⁻¹ • x))) (sphere 0 1) := by
    have h1 : ContinuousOn (fun x => F ((l1 x)⁻¹ • x)) (sphere 0 1) :=
      hF.cont.comp ((l1_cont.continuousOn.inv₀ fun x hx => (l1_pos (hs x hx)).ne').smul
        continuousOn_id) fun x hx => hn x (hs x hx)
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    exact (continuousOn_pi.mp h1 _).sub (continuousOn_pi.mp h1 _)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1).exists_bound_of_continuousOn
    hc
  obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_hom_ext
    (fun q : Unit × EuclideanSpace ℝ (Fin N) => ev (F ((l1 q.2)⁻¹ • q.2)))
    (hc.comp continuousOn_snd fun q hq => hq.2) (C := C) fun _ x hx => hC x hx
  refine ⟨fun x => Φ ((), x), adm_of_ext (h1.comp (by fun_prop)) (h2 ()) fun x hx => ?_,
    fun p hp => ?_⟩
  · rw [h3 () x hx]
    exact ne_of_l1 (ev_spec ((into_iff.mp hF).2 _ (hn x (hs x hx)))).1
  · have hp0 := ne_of_l1 (so_sp.mp hp)
    have hp1 : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    show ka (Φ ((), p)) = F p
    rw [h4, ka_smul hp1]
    show ka (ev (F ((l1 (‖p‖⁻¹ • p))⁻¹ • ‖p‖⁻¹ • p))) = F p
    rw [l1_smul (inv_nonneg.mpr hp1.le), so_sp.mp hp, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ hp1.ne', one_smul]
    exact (ev_spec ((into_iff.mp hF).2 p hp)).2

end Rl2

end OMA.H2mo

namespace OMA.H2mo
open Set Function Metric
open Classical
open Vx

section Bary
variable {W P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {X : Set P}

/-- Continuous barycentric coordinates of a stage. -/
structure Br (S : Stg W P) (X : Set P) (b : P → S.T → ℝ) : Prop where
  into : Into S.B X b
  bar : ∀ p ∈ X, ∀ s : Finset S.T, (∀ w, w ∉ s → b p w = 0) → ∑ w ∈ s, b p w • S.pos w = p

/-- Barycentric coordinates after the halving of an edge. -/
noncomputable def hbc {T : Type} (a c : T) (y : T → ℝ) : Vx T Unit Empty → ℝ := fun v =>
  match v with
  | old w => y w - (if w = a then min (y a) (y c) else 0) - (if w = c then min (y a) (y c) else 0)
  | cyl _ => 2 * min (y a) (y c)
  | apx i => i.elim

lemma half_sum {T E : Type} [Finite T] [AddCommGroup E] [Module ℝ E] (a c : T) (y : T → ℝ)
    (G : T → E) (G' : Vx T Unit Empty → E) (h1 : ∀ w, G' (old w) = G w)
    (h2 : G' (cyl ()) = (2⁻¹ : ℝ) • (G a + G c)) (s : Finset T) (hs : ∀ w, w ∉ s → y w = 0)
    (s' : Finset (Vx T Unit Empty)) (hs' : ∀ v, v ∉ s' → hbc a c y v = 0) :
    ∑ v ∈ s', hbc a c y v • G' v = ∑ w ∈ s, y w • G w := by
  have hT := Fintype.ofFinite T
  have hV := Fintype.ofFinite (Vx T Unit Empty)
  rw [Finset.sum_subset (Finset.subset_univ s') fun v _ hv => by rw [hs' v hv, zero_smul],
    Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [hs v hv, zero_smul]]
  have hu : (Finset.univ : Finset (Vx T Unit Empty)) =
      insert (cyl ()) ((Finset.univ : Finset T).image old) := by
    ext v
    rcases v with v | v | v
    · simp
    · simp
    · exact v.elim
  rw [hu, Finset.sum_insert (by simp), Finset.sum_image fun x _ y _ h => by injection h, h2]
  have h3 : ∀ w ∈ (Finset.univ : Finset T), hbc a c y (old w) • G' (old w) =
      y w • G w - (if w = a then min (y a) (y c) • G w else 0) -
        (if w = c then min (y a) (y c) • G w else 0) := by
    intro w _
    show (y w - (if w = a then min (y a) (y c) else 0) -
      (if w = c then min (y a) (y c) else 0)) • G' (old w) = _
    rw [h1, sub_smul, sub_smul, ite_smul, ite_smul, zero_smul]
  rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  show (2 * min (y a) (y c)) • (2⁻¹ : ℝ) • (G a + G c) + _ = _
  generalize min (y a) (y c) = r
  generalize ∑ w, y w • G w = Q
  module

lemma hbc_spec {T : Type} {a c : T} (hac : a ≠ c) {y : T → ℝ} (hy : ∀ w, 0 ≤ y w) :
    (∀ v, 0 ≤ hbc a c y v) ∧ (∀ w, hbc a c y (old w) ≠ 0 → y w ≠ 0) ∧
      (hbc a c y (cyl ()) ≠ 0 → y a ≠ 0 ∧ y c ≠ 0) ∧
        (hbc a c y (old a) = 0 ∨ hbc a c y (old c) = 0) := by
  have h0 : 0 ≤ min (y a) (y c) := le_min (hy a) (hy c)
  have h1 : hbc a c y (old a) = y a - min (y a) (y c) := by
    show y a - (if a = a then _ else _) - (if a = c then _ else _) = _
    rw [if_pos rfl, if_neg hac, sub_zero]
  have h2 : hbc a c y (old c) = y c - min (y a) (y c) := by
    show y c - (if c = a then _ else _) - (if c = c then _ else _) = _
    rw [if_pos rfl, if_neg hac.symm, sub_zero]
  have h3 : ∀ w, w ≠ a → w ≠ c → hbc a c y (old w) = y w := by
    intro w hw hw'
    show y w - (if w = a then _ else _) - (if w = c then _ else _) = _
    rw [if_neg hw, if_neg hw', sub_zero, sub_zero]
  have h4 : hbc a c y (cyl ()) = 2 * min (y a) (y c) := rfl
  refine ⟨fun v => ?_, fun w hw h => hw ?_, fun h => ⟨fun h' => h ?_, fun h' => h ?_⟩, ?_⟩
  · rcases v with w | w | w
    · by_cases ha : w = a
      · rw [ha, h1]; linarith [min_le_left (y a) (y c)]
      · by_cases hc : w = c
        · rw [hc, h2]; linarith [min_le_right (y a) (y c)]
        · rw [h3 w ha hc]; exact hy w
    · show 0 ≤ hbc a c y (cyl ())
      rw [h4]; linarith
    · exact w.elim
  · by_cases ha : w = a
    · rw [ha] at h ⊢
      rw [h1, h] at *
      rw [min_eq_left (hy c), sub_zero]
    · by_cases hc : w = c
      · rw [hc] at h ⊢
        rw [h2, h] at *
        rw [min_eq_right (hy a), sub_zero]
      · rw [h3 w ha hc]; exact h
  · rw [h4, h', min_eq_left (hy c), mul_zero]
  · rw [h4, h', min_eq_right (hy a), mul_zero]
  · rw [h1, h2]
    rcases le_total (y a) (y c) with h | h
    · left; rw [min_eq_left h, sub_self]
    · right; rw [min_eq_right h, sub_self]

lemma br_half {S : Stg W P} {a c : S.T} (hac : a ≠ c) {b : P → S.T → ℝ} (hb : Br S X b) :
    Br (S.half a c) X fun p => hbc a c (b p) := by
  have hbc' : ∀ w, ContinuousOn (fun p => b p w) X := fun w => continuousOn_pi.mp hb.into.cont w
  have hmin : ContinuousOn (fun p => min (b p a) (b p c)) X :=
    continuous_min.comp_continuousOn ((hbc' a).prodMk (hbc' c))
  refine ⟨into_iff.mpr ⟨continuousOn_pi.mpr fun v => ?_, fun p hp => ?_⟩, fun p hp s' hs' => ?_⟩
  · have h1 : ∀ w x : S.T, ContinuousOn (fun p => if w = x then min (b p a) (b p c) else 0) X := by
      intro w x
      by_cases h : w = x
      · simp only [if_pos h]; exact hmin
      · simp only [if_neg h]; exact continuousOn_const
    rcases v with w | w | w
    · exact ((hbc' w).sub (h1 w a)).sub (h1 w c)
    · exact continuousOn_const.mul hmin
    · exact w.elim
  · obtain ⟨h0, s, hs, h1, h2⟩ := (into_iff.mp hb.into).2 p hp
    obtain ⟨g1, g2, g3, g4⟩ := hbc_spec hac h0
    let s' : Finset (Vx S.T Unit Empty) := (toFinite {v | hbc a c (b p) v ≠ 0}).toFinset
    have m' : ∀ v, v ∈ s' ↔ hbc a c (b p) v ≠ 0 := fun v => Set.Finite.mem_toFinset _
    have hs' : ∀ v, v ∉ s' → hbc a c (b p) v = 0 := fun v hv => by_contra fun h => hv ((m' v).mpr h)
    have e1 : ∑ v ∈ s', hbc a c (b p) v = 1 := by
      have := half_sum a c (b p) (fun _ => (1 : ℝ)) (fun _ => 1) (fun _ => rfl)
        (by norm_num) s h1 s' hs'
      simp only [smul_eq_mul, mul_one] at this
      rw [this, h2]
    have h3 : po s' ⊆ s := fun w hw => by_contra fun h =>
      g2 w ((m' _).mp (mem_po.mp hw)) (h1 w h)
    have hne : s'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at e1
      exact zero_ne_one e1
    refine ⟨g1, s', ⟨⟨hne, fun hc => ?_, fun hc => ?_⟩, fun h => ?_⟩, hs', e1⟩
    · obtain ⟨h4, h5⟩ := g3 ((m' _).mp hc)
      refine S.cx.down s hs _ (fun w hw => ?_) (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact by_contra fun h => h4 (h1 _ h)
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact by_contra fun h => h5 (h1 _ h)
        · exact h3 hw
    · refine S.cx.down s hs _ h3 ?_
      rcases nonempty_iff.mp hne with h | ⟨w, hw⟩ | ⟨i, -⟩
      · exact h
      · exact absurd (mem_pc.mp hw) hc
      · exact i.elim
    · rcases g4 with h4 | h4
      · exact (m' _).mp h.1 h4
      · exact (m' _).mp h.2 h4
  · obtain ⟨h0, s, hs, h1, h2⟩ := (into_iff.mp hb.into).2 p hp
    refine (half_sum a c (b p) S.pos (hpos S.pos a c) (fun _ => rfl) rfl s h1 s' hs').trans ?_
    exact hb.bar p hp s h1

lemma br_iter {S : Stg W P} {b : P → S.T → ℝ} (hb : Br S X b) (n : ℕ) :
    ∃ b', Br (Stg.next^[n] S) X b' := by
  induction n with
  | zero => exact ⟨b, hb⟩
  | succ n ih =>
    obtain ⟨b', h⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases next_spec (Stg.next^[n] S) with ⟨ab, hab, e⟩ | ⟨e, -⟩
    · rw [e]; exact ⟨_, br_half hab.1 h⟩
    · rw [e]; exact ⟨b', h⟩

lemma br_hull {S : Stg W P} {b : P → S.T → ℝ} (hb : Br S X b) {p : P} (hp : p ∈ X) :
    ∃ β ∈ S.B, p ∈ convexHull ℝ (S.pos '' (β : Set S.T)) ∧ ∀ w, w ∉ β → b p w = 0 := by
  obtain ⟨h0, s, hs, h1, h2⟩ := (into_iff.mp hb.into).2 p hp
  refine ⟨s, hs, ?_, h1⟩
  rw [← hb.bar p hp s h1]
  exact (convex_convexHull ℝ _).sum_mem (fun x _ => h0 x) h2 fun x hx =>
    subset_convexHull ℝ _ (mem_image_of_mem _ hx)

lemma br_so (N : ℕ) : Br (So N) (So N).sp ka :=
  ⟨ka_into, fun _ hp s h => ka_bary (so_sp.mp hp) s h⟩

lemma glue {α β : Type} [TopologicalSpace α] [TopologicalSpace β] {A B : Set α} (hA : IsClosed A)
    (hB : IsClosed B) {f g h : α → β} (hf : ContinuousOn f A) (hg : ContinuousOn g B)
    (h1 : ∀ x ∈ A, h x = f x) (h2 : ∀ x ∈ B, h x = g x) : ContinuousOn h (A ∪ B) :=
  (hf.congr h1).union_of_isClosed (hg.congr h2) hA hB

variable {V : Type} {K : Set (Finset V)} {F F' F'' : P → V → ℝ}

lemma hm_trans (hX : IsClosed X) (h : Hm K X F F') (h' : Hm K X F' F'') : Hm K X F F'' := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  obtain ⟨H', h1', h2', h3', h4'⟩ := h'
  have e1 : ∀ q : ℝ × P, q.1 ≤ 1 / 2 → (if q.1 ≤ 1 / 2 then H (2 * q.1, q.2)
      else H' (2 * q.1 - 1, q.2)) = H (2 * q.1, q.2) := fun q hq => if_pos hq
  have e2 : ∀ q : ℝ × P, 1 / 2 ≤ q.1 → q.2 ∈ X → (if q.1 ≤ 1 / 2 then H (2 * q.1, q.2)
      else H' (2 * q.1 - 1, q.2)) = H' (2 * q.1 - 1, q.2) := by
    intro q hq hq'
    by_cases h : q.1 ≤ 1 / 2
    · have h5 : q.1 = 1 / 2 := le_antisymm h hq
      rw [if_pos h, h5, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, h4 _ hq', h3' _ hq']
    · exact if_neg h
  refine ⟨fun q => if q.1 ≤ 1 / 2 then H (2 * q.1, q.2) else H' (2 * q.1 - 1, q.2), ?_,
    fun t ht p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine (glue (A := Icc 0 (1 / 2) ×ˢ X) (B := Icc (1 / 2) 1 ×ˢ X) (isClosed_Icc.prod hX)
      (isClosed_Icc.prod hX) (f := fun q => H (2 * q.1, q.2)) (g := fun q => H' (2 * q.1 - 1, q.2))
      (h1.comp (by fun_prop) fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)
      (h1'.comp (by fun_prop) fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)
      (fun q hq => e1 q hq.1.2) fun q hq => e2 q hq.1.1 hq.2).mono fun q hq => ?_
    rcases le_total q.1 (1 / 2) with h | h
    · exact Or.inl ⟨⟨hq.1.1, h⟩, hq.2⟩
    · exact Or.inr ⟨⟨h, hq.1.2⟩, hq.2⟩
  · rcases le_total t (1 / 2) with h | h
    · beta_reduce
      rw [e1 (t, p) h]
      exact h2 _ ⟨by linarith [ht.1], by linarith⟩ p hp
    · beta_reduce
      rw [e2 (t, p) h hp]
      exact h2' _ ⟨by linarith, by linarith [ht.2]⟩ p hp
  · beta_reduce
    rw [e1 (0, p) (by norm_num)]
    show H (2 * 0, p) = F p
    rw [mul_zero, h3 p hp]
  · beta_reduce
    rw [e2 (1, p) (by norm_num) hp]
    show H' (2 * 1 - 1, p) = F'' p
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, h4' p hp]

lemma cyl_mem {T : Type} {B : Set (Finset T)} {φ : T → V} (hs : Smp B K φ) {β : Finset T}
    (hne : β.Nonempty) (hβ : β ∈ B) :
    ((β.image φ).image old ∪ β.image cyl : Finset (Vx V T Unit)) ∈ Cn K B φ fun _ => () := by
  have h1 : pc ((β.image φ).image old ∪ β.image cyl : Finset (Vx V T Unit)) = β := by
    ext x; simp [mem_pc]
  have h2 : po ((β.image φ).image old ∪ β.image cyl : Finset (Vx V T Unit)) = β.image φ := by
    ext x; simp [mem_po]
  refine mem_cnu.mpr ⟨(hne.image _).mono Finset.subset_union_right, ?_, fun h => ?_, fun _ => ?_⟩
  · rw [h1]; exact Or.inr hβ
  · simp at h
  · rw [h1, h2, Finset.union_idempotent]; exact hs β hβ

lemma apx_mem {T : Type} {B : Set (Finset T)} {φ : T → V} {β : Finset T} (hβ : β ∈ B) :
    (insert (apx ()) (β.image cyl) : Finset (Vx V T Unit)) ∈ Cn K B φ fun _ => () := by
  refine mem_cnu.mpr ⟨Finset.insert_nonempty _ _, ?_, fun _ => ?_, fun h => ?_⟩
  · rw [pc_insert_apx, pc_image_cyl]; exact Or.inr hβ
  · rw [po_insert_apx, po_image_cyl]
  · exact absurd (Finset.mem_insert_self _ _) h

/-- A map becomes null homotopic in the cone of its simplicial approximation. -/
lemma hm_cone [Finite V] (hK : IsCx K) {S : Stg W P} (hX : IsClosed X) {b : P → S.T → ℝ}
    (hb : Br S X b) (hF : Into K X F) {φ : S.T → V} (hφ : App K S.B S.pos φ F) :
    Hm (Cn K S.B φ fun _ => ()) X (fun p => pf old (F p)) fun _ => pv (apx ()) := by
  have hs := hφ.smp hK S.cx
  have hM := isCx_cn (g := fun _ => ()) hK S.cx hs
  have i0 : Into (Cn K S.B φ fun _ => ()) X fun p => pf old (F p) :=
    into_push (fun s hs => old_mem hK hs) hF
  have i1 : Into (Cn K S.B φ fun _ => ()) X fun p => pf (fun w => old (φ w)) (b p) :=
    into_push (fun β hβ => hM.down _ (cyl_mem hs (S.cx.ne β hβ) hβ) _ (fun x hx => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem old (Finset.mem_image_of_mem φ hw)))
      ((S.cx.ne β hβ).image _)) hb.into
  have i2 : Into (Cn K S.B φ fun _ => ()) X fun p => pf cyl (b p) :=
    into_push (fun β hβ => hM.down _ (cyl_mem hs (S.cx.ne β hβ) hβ) _
      Finset.subset_union_right ((S.cx.ne β hβ).image _)) hb.into
  have h2 : ∀ {p : P} {β : Finset S.T}, (∀ w, w ∉ β → b p w = 0) →
      ∀ v, v ∉ β.image (cyl : S.T → Vx V S.T Unit) → pf cyl (b p) v = 0 := by
    intro p β h v hv
    by_contra h3
    obtain ⟨w, rfl, hw⟩ := pf_ne h3
    exact hv (Finset.mem_image_of_mem _ (by_contra fun h4 => hw (h w h4)))
  have h1 : ∀ {p : P} {β : Finset S.T}, (∀ w, w ∉ β → b p w = 0) →
      ∀ v, v ∉ (β.image φ).image (old : V → Vx V S.T Unit) →
        pf (fun w => (old (φ w) : Vx V S.T Unit)) (b p) v = 0 := by
    intro p β h v hv
    by_contra h3
    obtain ⟨w, rfl, hw⟩ := pf_ne h3
    exact hv (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (by_contra fun h4 => hw (h w h4))))
  have i3 : Into (Cn K S.B φ fun _ => ()) X fun _ => pv (apx ()) := by
    refine into_iff.mpr ⟨continuousOn_const, fun p hp => pv_mem ?_⟩
    obtain ⟨β, hβ, -, -⟩ := br_hull hb hp
    exact hM.down _ (apx_mem hβ) _ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty _)
  refine hm_trans hX (hm_line i0 i1 fun p hp => ?_) (hm_trans hX (hm_line i1 i2 fun p hp => ?_)
    (hm_line i2 i3 fun p hp => ?_))
  · obtain ⟨β, hβ, hp', h⟩ := br_hull hb hp
    obtain ⟨s, h3, h4, h5⟩ := hφ β hβ p hp'
    refine ⟨s.image old, old_mem hK h3, fun v hv => ?_, fun v hv => h1 h v fun h6 => hv
      (Finset.image_subset_image h4 h6)⟩
    by_contra h6
    obtain ⟨x, rfl, hx⟩ := pf_ne h6
    exact hv (Finset.mem_image_of_mem _ (h5 x hx))
  · obtain ⟨β, hβ, -, h⟩ := br_hull hb hp
    exact ⟨_, cyl_mem hs (S.cx.ne β hβ) hβ, fun v hv => h1 h v fun h3 =>
      hv (Finset.mem_union_left _ h3), fun v hv => h2 h v fun h3 =>
      hv (Finset.mem_union_right _ h3)⟩
  · obtain ⟨β, hβ, -, h⟩ := br_hull hb hp
    refine ⟨_, apx_mem hβ, fun v hv => h2 h v fun h3 => hv (Finset.mem_insert_of_mem h3),
      fun v hv => pv_ne fun h3 => hv ?_⟩
    rw [h3]
    exact Finset.mem_insert_self _ _

/-- A null homotopic map of a sphere extends to the ball. -/
lemma ball_ext {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → V → ℝ} {y₀ : V → ℝ}
    (h : Hm K (So N).sp F fun _ => y₀) (hy : y₀ ∈ Re K) :
    ∃ G : EuclideanSpace ℝ (Fin N) → V → ℝ, ContinuousOn G (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1, G x ∈ Re K) ∧ ∀ x, ‖x‖ = 1 → G x = F ((l1 x)⁻¹ • x) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  have hn : ∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 ≤ ‖x‖ → (l1 x)⁻¹ • x ∈ (So N).sp := fun x hx => by
    have hx' : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; norm_num at hx
    rw [so_sp, l1_smul (inv_nonneg.mpr (l1_pos hx').le), inv_mul_cancel₀ (l1_pos hx').ne']
  have e2 : ∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 ≤ ‖x‖ → (if ‖x‖ ≤ 1 / 2 then y₀
      else H (2 * (1 - ‖x‖), (l1 x)⁻¹ • x)) = H (2 * (1 - ‖x‖), (l1 x)⁻¹ • x) := by
    intro x hx
    by_cases h : ‖x‖ ≤ 1 / 2
    · have h5 : ‖x‖ = 1 / 2 := le_antisymm h hx
      rw [if_pos h, h5, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, h4 _ (hn x hx)]
    · exact if_neg h
  refine ⟨fun x => if ‖x‖ ≤ 1 / 2 then y₀ else H (2 * (1 - ‖x‖), (l1 x)⁻¹ • x), ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · refine (glue (A := {x | ‖x‖ ≤ 1 / 2}) (B := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
      (isClosed_le continuous_norm continuous_const) ((isClosed_le continuous_const
        continuous_norm).inter (isClosed_le continuous_norm continuous_const)) (f := fun _ => y₀)
      (g := fun x => H (2 * (1 - ‖x‖), (l1 x)⁻¹ • x)) continuousOn_const (h1.comp ?_ ?_)
      (fun x hx => if_pos hx) fun x hx => e2 x hx.1).mono fun x hx => ?_
    · refine (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin N) =>
        2 * (1 - ‖x‖)).continuousOn.prodMk ((l1_cont.continuousOn.inv₀ fun x hx => ?_).smul
          continuousOn_id)
      refine (l1_pos fun h => ?_).ne'
      have := hx.1
      rw [h, norm_zero] at this
      norm_num at this
    · exact fun x hx => ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hn x hx.1⟩
    · rw [mem_closedBall_zero_iff] at hx
      rcases le_total ‖x‖ (1 / 2) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
  · rw [mem_closedBall_zero_iff] at hx
    show (if ‖x‖ ≤ 1 / 2 then y₀ else H (2 * (1 - ‖x‖), (l1 x)⁻¹ • x)) ∈ Re K
    by_cases h : ‖x‖ ≤ 1 / 2
    · rw [if_pos h]; exact hy
    · rw [if_neg h]
      exact h2 _ ⟨by linarith, by linarith⟩ _ (hn x (by linarith))
  · show (if ‖x‖ ≤ 1 / 2 then y₀ else H (2 * (1 - ‖x‖), (l1 x)⁻¹ • x)) = _
    rw [e2 x (by rw [hx]; norm_num), hx, sub_self, mul_zero, h3 _ (hn x (by rw [hx]; norm_num))]

end Bary

end OMA.H2mo

namespace OMA.H2mo
open Set Function Metric
open Classical
open Vx
open OMA.H3mo

section Qk

/-- The radial extension of the power map. -/
noncomputable def qk (k : ℤ) : ℂ → ℂ := (exists_circle_pow k).choose

lemma qk_adm (k : ℤ) : Adm (qk k) := (exists_circle_pow k).choose_spec.1

lemma qk_pow (k : ℤ) {z : ℂ} (hz : ‖z‖ = 1) : qk k z = z ^ k :=
  (exists_circle_pow k).choose_spec.2 z (mem_sphere_zero_iff_norm.mpr hz)

lemma norm_unit {z : ℂ} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

lemma adm_unit {c : ℂ → ℂ} (hc : Adm c) {z : ℂ} (hz : z ≠ 0) : c z = ‖z‖ • c (‖z‖⁻¹ • z) := by
  rw [← hc.hom _ (norm_nonneg z), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

lemma qk_norm (k : ℤ) (z : ℂ) : ‖qk k z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · rw [hz, (qk_adm k).zero]
  · rw [adm_unit (qk_adm k) hz, norm_smul, qk_pow k (norm_unit hz), norm_zpow, norm_unit hz,
      one_zpow, mul_one, norm_norm]

lemma qk_real (k : ℤ) {r : ℝ} (hr : 0 ≤ r) : qk k (r : ℂ) = r := by
  have h := (qk_adm k).hom r hr 1
  rw [qk_pow k norm_one, one_zpow] at h
  simpa using h

lemma qk_zero (z : ℂ) : qk 0 z = (‖z‖ : ℝ) := by
  by_cases hz : z = 0
  · rw [hz, (qk_adm 0).zero, norm_zero, Complex.ofReal_zero]
  · rw [adm_unit (qk_adm 0) hz, qk_pow 0 (norm_unit hz), zpow_zero, Complex.real_smul, mul_one]

lemma qk_two {z : ℂ} (h : z.im = 0) : qk 2 z = (‖z‖ : ℝ) := by
  have h1 : z = (z.re : ℂ) := Complex.ext rfl (by rw [h, Complex.ofReal_im])
  rcases le_total 0 z.re with h0 | h0
  · rw [h1, qk_real 2 h0, Complex.norm_real, Real.norm_of_nonneg h0]
  · have h2 : z = (-z.re) • (-1 : ℂ) := by
      rw [Complex.real_smul, Complex.ofReal_neg, neg_mul_neg, mul_one]; exact h1
    have h3 : ‖z‖ = -z.re := by rw [h1, Complex.norm_real, Real.norm_of_nonpos h0, Complex.ofReal_re]
    rw [h3]
    conv_lhs => rw [h2]
    rw [(qk_adm 2).hom _ (by linarith), qk_pow 2 (by rw [norm_neg, norm_one]), Complex.real_smul]
    norm_num

lemma exp_arccos {z : ℂ} (hz : ‖z‖ = 1) (h : 0 ≤ z.im) :
    Complex.exp (Real.arccos z.re * Complex.I) = z := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have h2 : Real.sqrt (1 - z.re ^ 2) = z.im := by
    rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq h]
  have h3 := abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos h3.1 h3.2]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos, h2]

lemma ext_unit {c c' : ℂ → ℂ} (hc : Adm c) (hc' : Adm c') {P : ℝ → Prop}
    (hP : ∀ r x, 0 < r → P x → P (r * x)) (h : ∀ z, ‖z‖ = 1 → P z.im → c z = c' z) (z : ℂ)
    (hz : P z.im) : c z = c' z := by
  by_cases h0 : z = 0
  · rw [h0, hc.zero, hc'.zero]
  · rw [adm_unit hc h0, adm_unit hc' h0, h _ (norm_unit h0)]
    rw [Complex.smul_im, smul_eq_mul]
    exact hP _ _ (inv_pos.mpr (norm_pos_iff.mpr h0)) hz

/-- The power map of degree `a + b` can be folded: it wraps `a` times on the upper half circle
and `b` times on the lower one. -/
lemma exists_fold (a b : ℤ) : ∃ c : ℂ → ℂ, Adm c ∧ Sim (qk (a + b)) c ∧
    (∀ z, 0 ≤ z.im → c z = qk a (qk 2 z)) ∧ ∀ z, z.im ≤ 0 → c z = qk b (qk 2 z) := by
  let H : ℝ × ℂ → ℂ := fun q => qk (a + b) q.2 *
    Complex.exp (q.1 * (((a - b : ℤ) : ℂ) * (Real.arccos q.2.re * Complex.I)))
  have hH : Continuous H := by
    have h1 := (qk_adm (a + b)).cont
    have h2 := Real.continuous_arccos
    have h3 := Complex.continuous_re
    have h4 : Continuous fun q : ℝ × ℂ => ((Real.arccos q.2.re : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (h2.comp (h3.comp continuous_snd))
    exact (h1.comp continuous_snd).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_const.mul (h4.mul continuous_const))))
  have hn : ∀ s : ℝ, ∀ x ∈ sphere (0 : ℂ) 1, ‖H (s, x)‖ = 1 := by
    intro s x hx
    show ‖qk (a + b) x * Complex.exp (s * (((a - b : ℤ) : ℂ) * (Real.arccos x.re * Complex.I)))‖ = 1
    have h1 : (s : ℂ) * (((a - b : ℤ) : ℂ) * (Real.arccos x.re * Complex.I)) =
        ((s * ((a - b : ℤ) : ℝ) * Real.arccos x.re : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, qk_norm, h1, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mem_sphere_zero_iff_norm.mp hx
  obtain ⟨Φ, h1, h2, h3, -⟩ := exists_hom_ext (Z := Unit) (E := ℂ) (F := ℂ)
    (fun q => H (1, q.2)) (hH.comp (continuous_const.prodMk continuous_snd)).continuousOn
    (C := 1) fun _ x hx => (hn 1 x hx).le
  have hc : Adm fun z => Φ ((), z) := adm_of_ext (h1.comp (continuous_const.prodMk continuous_id))
    (h2 ()) fun x hx h => by
      have h4 := hn 1 x hx
      have h5 : H (1, x) = 0 := (h3 () x hx).symm.trans h
      rw [h5, norm_zero] at h4
      exact zero_ne_one h4
  have key : ∀ z : ℂ, ‖z‖ = 1 → Φ ((), z) =
      z ^ (a + b) * Complex.exp (Real.arccos z.re * Complex.I) ^ (a - b) := by
    intro z hz
    rw [h3 () z (mem_sphere_zero_iff_norm.mpr hz)]
    show qk (a + b) z * Complex.exp (((1 : ℝ) : ℂ) * _) = _
    rw [Complex.ofReal_one, one_mul, Complex.exp_int_mul, qk_pow _ hz]
  have hz0 : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 0 := fun z hz h => by
    rw [h, norm_zero] at hz; exact zero_ne_one hz
  have h22 : ∀ z : ℂ, ‖z‖ = 1 → ‖z ^ (2 : ℤ)‖ = 1 := fun z hz => by
    rw [norm_zpow, hz, one_zpow]
  refine ⟨_, hc, sim_of_sphere (qk_adm _) hc H hH.continuousOn (fun s _ x hx h => ?_)
    (fun x _ => ?_) (fun x hx => (h3 () x hx).symm), ?_, ?_⟩
  · have h4 := hn s x hx
    rw [h, norm_zero] at h4
    exact zero_ne_one h4
  · show qk (a + b) x * Complex.exp (((0 : ℝ) : ℂ) * _) = _
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  · refine ext_unit hc ((qk_adm a).comp (qk_adm 2)) (P := fun x => 0 ≤ x)
      (fun r x hr hx => mul_nonneg hr.le hx) fun z hz h => ?_
    show Φ ((), z) = qk a (qk 2 z)
    rw [key z hz, exp_arccos hz h, qk_pow 2 hz, qk_pow a (h22 z hz), ← zpow_add₀ (hz0 z hz),
      ← zpow_mul]
    congr 1; ring
  · refine ext_unit hc ((qk_adm b).comp (qk_adm 2)) (P := fun x => x ≤ 0)
      (fun r x hr hx => mul_nonpos_of_nonneg_of_nonpos hr.le hx) fun z hz h => ?_
    show Φ ((), z) = qk b (qk 2 z)
    have h5 := exp_arccos (z := (starRingEnd ℂ) z) (by rw [Complex.norm_conj, hz])
      (by rw [Complex.conj_im]; linarith)
    rw [Complex.conj_re, ← Complex.inv_eq_conj hz] at h5
    rw [key z hz, h5, qk_pow 2 hz, qk_pow b (h22 z hz), inv_zpow', ← zpow_add₀ (hz0 z hz),
      ← zpow_mul]
    congr 1; ring

end Qk

section Shift
variable {m : ℕ}

lemma up_norm_sq (z : ℂ) (p : EuclideanSpace ℝ (Fin (m + 2))) :
    ‖up z p‖ ^ 2 + ‖cz p‖ ^ 2 = ‖p‖ ^ 2 + ‖z‖ ^ 2 := by
  have h : ∀ w : ℂ, ‖up w p‖ ^ 2 = ‖w‖ ^ 2 + ∑ i : Fin m, (p i.succ.succ) ^ 2 := by
    intro w
    have e0 : up w p 0 = w.re := by rw [up_apply, if_pos rfl]
    have e1 : up w p (Fin.succ 0) = w.im := by
      rw [up_apply, if_neg (Fin.succ_ne_zero _), if_pos Fin.succ_zero_eq_one]
    have e2 : ∀ i : Fin m, up w p i.succ.succ = p i.succ.succ := by
      intro i
      rw [up_apply, if_neg (Fin.succ_ne_zero _), if_neg fun h => ?_]
      have h1 := congrArg Fin.val h
      rw [Fin.val_succ, Fin.val_succ, Fin.val_one] at h1
      omega
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1,
      Finset.sum_congr rfl fun i _ => by rw [e2 i], Complex.sq_norm, Complex.normSq_apply]
    ring
  have h1 := h z
  have h2 := h (cz p)
  rw [up_cz] at h2
  linarith

/-- The standard map of spheres of degree `k`. -/
noncomputable def Fk (m : ℕ) (k : ℤ) (p : EuclideanSpace ℝ (Fin (m + 2))) : Ov (m + 2) → ℝ :=
  ka (lif (qk k) p)

lemma fk_into (m : ℕ) (k : ℤ) : Into (Oct (m + 2)) (So (m + 2)).sp (Fk m k) :=
  into_adm (adm_lif (qk_adm k))

lemma fk_smul (k : ℤ) {r : ℝ} (hr : 0 < r) (p : EuclideanSpace ℝ (Fin (m + 2))) :
    Fk m k (r • p) = Fk m k p := by
  show ka (lif (qk k) (r • p)) = ka (lif (qk k) p)
  rw [(adm_lif (qk_adm k)).hom r hr.le, ka_smul hr]

lemma fk_up (k : ℤ) (w : ℂ) (p : EuclideanSpace ℝ (Fin (m + 2))) :
    Fk m k (up w p) = ka (up (qk k w) p) := by
  show ka (up (qk k (cz (up w p))) (up w p)) = _
  rw [cz_up, up_up]

/-- If the map of degree `b` is null homotopic in `M`, then the maps of degrees `a + b` and `a`
are homotopic in `M`. -/
lemma hm_shift {V : Type} {M : Set (Finset V)} {j : Ov (m + 2) → V}
    (hj : ∀ s ∈ Oct (m + 2), s.image j ∈ M) {b : ℤ} {y₀ : V → ℝ} (hy : y₀ ∈ Re M)
    (h : Hm M (So (m + 2)).sp (fun p => pf j (Fk m b p)) fun _ => y₀) (a : ℤ) :
    Hm M (So (m + 2)).sp (fun p => pf j (Fk m (a + b) p)) fun p => pf j (Fk m a p) := by
  obtain ⟨G, g1, g2, g3⟩ := ball_ext h hy
  obtain ⟨c, hc, hs, hc1, hc2⟩ := exists_fold a b
  obtain ⟨c', hc', hs', hc1', hc2'⟩ := exists_fold a 0
  rw [add_zero] at hs'
  have hX : IsClosed (So (m + 2)).sp := (isCompact_sp _).isClosed
  have hp0 : ∀ p ∈ (So (m + 2)).sp, p ≠ 0 := fun p hp => ne_of_l1 (so_sp.mp hp)
  have hv : ∀ p ∈ (So (m + 2)).sp, ∀ w : ℂ, ‖w‖ = ‖cz p‖ →
      G (‖p‖⁻¹ • up w p) = pf j (ka (up (qk b w) p)) := by
    intro p hp w hw
    have h1 : ‖up w p‖ = ‖p‖ := by
      have := up_norm_sq w p
      rw [hw] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have h2 : 0 < ‖p‖ := norm_pos_iff.mpr (hp0 p hp)
    have h3 : ‖‖p‖⁻¹ • up w p‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, h1, inv_mul_cancel₀ h2.ne']
    have h4 : 0 < l1 (‖p‖⁻¹ • up w p) := l1_pos fun h => by
      rw [h, norm_zero] at h3; exact zero_ne_one h3
    rw [g3 _ h3, smul_smul]
    show pf j (Fk m b _) = _
    rw [fk_smul _ (mul_pos (inv_pos.mpr h4) (inv_pos.mpr h2)), fk_up]
  let Z : ℝ × EuclideanSpace ℝ (Fin (m + 2)) → ℂ := fun q =>
    (1 - q.1) • qk 2 (cz q.2) + q.1 • ((‖cz q.2‖ : ℝ) : ℂ)
  have z0 : ∀ p, Z (0, p) = qk 2 (cz p) := fun p => by
    show (1 - (0 : ℝ)) • qk 2 (cz p) + (0 : ℝ) • ((‖cz p‖ : ℝ) : ℂ) = _
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have z1 : ∀ p, Z (1, p) = (‖cz p‖ : ℝ) := fun p => by
    show (1 - (1 : ℝ)) • qk 2 (cz p) + (1 : ℝ) • ((‖cz p‖ : ℝ) : ℂ) = _
    rw [sub_self, one_smul, zero_smul, zero_add]
  have zr : ∀ t p, (cz p).im = 0 → Z (t, p) = (‖cz p‖ : ℝ) := fun t p hp => by
    show (1 - t) • qk 2 (cz p) + t • ((‖cz p‖ : ℝ) : ℂ) = _
    rw [qk_two hp, ← add_smul, sub_add_cancel, one_smul]
  have zn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ‖Z (t, p)‖ ≤ ‖cz p‖ := fun t ht p => by
    refine (norm_add_le _ _).trans ?_
    show ‖(1 - t) • qk 2 (cz p)‖ + ‖t • ((‖cz p‖ : ℝ) : ℂ)‖ ≤ ‖cz p‖
    rw [norm_smul, norm_smul, qk_norm, Complex.norm_real, norm_norm,
      Real.norm_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t), Real.norm_of_nonneg ht.1]
    linarith
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ (So (m + 2)).sp,
      ‖p‖⁻¹ • up (Z (t, p)) p ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := by
    intro t ht p hp
    have h1 := up_norm_sq (Z (t, p)) p
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (zn t ht p) 2
    have h3 : ‖up (Z (t, p)) p‖ ≤ ‖p‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have h4 : 0 < ‖p‖ := norm_pos_iff.mpr (hp0 p hp)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ h4, mul_one]
    exact h3
  have lo0 : ∀ p ∈ (So (m + 2)).sp, (cz p).im ≤ 0 →
      G (‖p‖⁻¹ • up (Z (0, p)) p) = pf j (ka (lif c p)) := fun p hp h => by
    rw [z0, hv p hp _ (qk_norm 2 _)]
    show pf j (ka (up (qk b (qk 2 (cz p))) p)) = pf j (ka (up (c (cz p)) p))
    rw [hc2 _ h]
  have lo1 : ∀ p ∈ (So (m + 2)).sp, (cz p).im ≤ 0 →
      G (‖p‖⁻¹ • up (Z (1, p)) p) = pf j (ka (lif c' p)) := fun p hp h => by
    rw [z1, hv p hp _ (by rw [Complex.norm_real, norm_norm]), qk_real b (norm_nonneg _)]
    show pf j (ka (up _ p)) = pf j (ka (up (c' (cz p)) p))
    rw [hc2' _ h, qk_zero, qk_norm]
  have hi1 : ∀ p : EuclideanSpace ℝ (Fin (m + 2)), 0 ≤ (cz p).im →
      pf j (ka (lif c p)) = pf j (ka (lif c' p)) := fun p h => by
    show pf j (ka (up (c (cz p)) p)) = pf j (ka (up (c' (cz p)) p))
    rw [hc1 _ h, hc1' _ h]
  let J : ℝ × EuclideanSpace ℝ (Fin (m + 2)) → V → ℝ := fun q =>
    if 0 ≤ (cz q.2).im then pf j (ka (lif c q.2)) else G (‖q.2‖⁻¹ • up (Z q) q.2)
  have e1 : ∀ q : ℝ × EuclideanSpace ℝ (Fin (m + 2)), 0 ≤ (cz q.2).im →
      J q = pf j (ka (lif c q.2)) := fun q h => if_pos h
  have e2 : ∀ q : ℝ × EuclideanSpace ℝ (Fin (m + 2)), q.2 ∈ (So (m + 2)).sp →
      (cz q.2).im ≤ 0 → J q = G (‖q.2‖⁻¹ • up (Z q) q.2) := by
    intro q hq h
    by_cases h' : 0 ≤ (cz q.2).im
    · have h0 := le_antisymm h h'
      rw [e1 q h', ← lo0 q.2 hq h, zr 0 q.2 h0, show Z q = _ from zr q.1 q.2 h0]
    · exact if_neg h'
  have ci : Continuous fun p : EuclideanSpace ℝ (Fin (m + 2)) => (cz p).im :=
    Complex.continuous_im.comp cz_cont
  have cZ : Continuous Z := by
    have h1 : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin (m + 2)) => cz q.2 :=
      cz_cont.comp continuous_snd
    exact ((continuous_const.sub continuous_fst).smul ((qk_adm 2).cont.comp h1)).add
      (continuous_fst.smul (Complex.continuous_ofReal.comp h1.norm))
  refine hm_trans hX (hm_push hj (hm_of_sim (sim_lif hs))) (hm_trans hX
    (F' := fun p => pf j (ka (lif c' p))) ⟨J, ?_, fun t ht p hp => ?_, fun p hp => ?_,
      fun p hp => ?_⟩ (hm_push hj (hm_of_sim (sim_lif hs'.symm))))
  · refine (glue (A := Icc 0 1 ×ˢ ((So (m + 2)).sp ∩ {p | 0 ≤ (cz p).im}))
      (B := Icc 0 1 ×ˢ ((So (m + 2)).sp ∩ {p | (cz p).im ≤ 0}))
      (isClosed_Icc.prod (hX.inter (isClosed_le continuous_const ci)))
      (isClosed_Icc.prod (hX.inter (isClosed_le ci continuous_const)))
      (f := fun q => pf j (ka (lif c q.2))) (g := fun q => G (‖q.2‖⁻¹ • up (Z q) q.2))
      ((pf_cont j).comp_continuousOn ((into_adm (adm_lif hc)).cont.comp continuousOn_snd
        fun q hq => hq.2.1)) (g1.comp ?_ fun q hq => hb q.1 hq.1 q.2 hq.2.1)
      (fun q hq => e1 q hq.2.2) fun q hq => e2 q hq.2.1 hq.2.2).mono fun q hq => ?_
    · exact (continuousOn_snd.norm.inv₀ fun q hq => norm_ne_zero_iff.mpr (hp0 _ hq.2.1)).smul
        (up_cont.comp (cZ.prodMk continuous_snd)).continuousOn
    · rcases le_total 0 (cz q.2).im with h | h
      · exact Or.inl ⟨hq.1, hq.2, h⟩
      · exact Or.inr ⟨hq.1, hq.2, h⟩
  · rcases le_total 0 (cz p).im with h | h
    · rw [e1 (t, p) h]
      exact pf_re hj ((into_iff.mp (into_adm (adm_lif hc))).2 p hp)
    · rw [e2 (t, p) hp h]
      exact g2 _ (hb t ht p hp)
  · rcases le_total 0 (cz p).im with h | h
    · exact e1 (0, p) h
    · rw [e2 (0, p) hp h]; exact lo0 p hp h
  · rcases le_total 0 (cz p).im with h | h
    · rw [e1 (1, p) h]; exact hi1 p h
    · rw [e2 (1, p) hp h]; exact lo1 p hp h

lemma ev_shift {a b : ℤ} {d d₁ d₂ : Dt (Ov (m + 2))}
    (h : Ap (So (m + 2)) (Oct (m + 2)) (Fk m b) d)
    (h₁ : Ap (So (m + 2)) (Oct (m + 2)) (Fk m (a + b)) d₁)
    (h₂ : Ap (So (m + 2)) (Oct (m + 2)) (Fk m a) d₂) :
    Ev (Cn (Oct (m + 2)) d.L d.ph fun _ => ()) (d₁.map old) (d₂.map old) := by
  obtain ⟨n, φ, h3, rfl⟩ := h
  obtain ⟨b', hb⟩ := br_iter (br_so (m + 2)) n
  have hO := isCx_oct (m + 2)
  have hX : IsClosed (So (m + 2)).sp := (isCompact_sp _).isClosed
  have h4 := hm_cone hO hX hb (fk_into m b) h3
  have hold : ∀ s ∈ Oct (m + 2), s.image old ∈
      Cn (Oct (m + 2)) (Stg.next^[n] (So (m + 2))).B φ fun _ => () := fun s hs => old_mem hO hs
  have hy : pv (apx ()) ∈ Re (Cn (Oct (m + 2)) (Stg.next^[n] (So (m + 2))).B φ fun _ => ()) := by
    obtain ⟨H, -, h5, -, h6⟩ := h4
    obtain ⟨p, hp⟩ := so_ne (N := m + 1)
    have := h5 1 ⟨zero_le_one, le_rfl⟩ p hp
    rwa [h6 p hp] at this
  exact ev_ap (so_ne (N := m + 1)) (isCompact_sp _) (inn_sp _) (hm_shift hold hy h4 a)
    (ap_push hold h₁) (ap_push hold h₂)

lemma dk_ex (m : ℕ) (k : ℤ) : ∃ d, Ap (So (m + 2)) (Oct (m + 2)) (Fk m k) d :=
  ap_exists (isCx_oct _) (so_ne (N := m + 1)) (isCompact_sp _) (inn_sp _) (fk_into m k)

/-- The attaching map of degree `k`. -/
noncomputable def dk (m : ℕ) (k : ℤ) : Dt (Ov (m + 2)) := (dk_ex m k).choose

lemma dk_ap (m : ℕ) (k : ℤ) : Ap (So (m + 2)) (Oct (m + 2)) (Fk m k) (dk m k) :=
  (dk_ex m k).choose_spec

lemma dk_vd (m : ℕ) (k : ℤ) : Vd (Oct (m + 2)) (dk m k) := ap_vd (isCx_oct _) (dk_ap m k)

lemma dks_vd (m : ℕ) (c : List ℤ) : ∀ d ∈ c.map (dk m), Vd (Oct (m + 2)) d := by
  intro d hd
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
  exact dk_vd m k

/-- The sphere with cells attached by maps of the given degrees. -/
noncomputable def Mo (m : ℕ) (c : List ℤ) :
    Set (Finset ((Op.one (Ov (m + 2))).fam (c.map (dk m))).U) :=
  ((Op.one (Ov (m + 2))).fam (c.map (dk m))).C (Oct (m + 2))

lemma isCx_mo (m : ℕ) (c : List ℤ) : IsCx (Mo m c) :=
  (gd_fam _ (gd_one (isCx_oct _)) (dks_vd m c)).cx

lemma mo_shift (m : ℕ) (a b : ℤ) (c : List ℤ) :
    SE (Mo m (b :: (a + b) :: c)) (Mo m (b :: a :: c)) := by
  have hO := gd_ext (gd_one (isCx_oct (m + 2))) (dk_vd m b)
  have e : ∀ l : List ℤ, SE (Mo m (b :: l)) (((Op.one _).fam ((l.map (dk m)).map (Dt.map old))).C
      (Cn (Oct (m + 2)) (dk m b).L (dk m b).ph fun _ => ())) := fun l =>
    se_rebase hO (dks_vd m l)
  have hv : ∀ l : List ℤ, ∀ d ∈ (l.map (dk m)).map (Dt.map old),
      Vd (Cn (Oct (m + 2)) (dk m b).L (dk m b).ph fun _ => ()) d := by
    intro l d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact ⟨(dks_vd m l d' hd').cx, smp_push hO.smp (dks_vd m l d' hd').smp⟩
  refine (e _).trans (SE.trans (fam_ev ?_ (hv _) (hv _) (Op.one _) (gd_one hO.cx)) (e _).symm)
  refine List.Forall₂.cons (ev_shift (dk_ap m b) (dk_ap m (a + b)) (dk_ap m a)) ?_
  rw [List.forall₂_same]
  exact fun d hd => Ev.refl (hv c d hd)

end Shift

end OMA.H2mo

namespace OMA.H2mo
open Set Function Metric
open Classical
open Vx
open OMA.H3mo

section Euclid
variable {m : ℕ}

lemma mo_perm (m : ℕ) {c c' : List ℤ} (h : c.Perm c') : SE (Mo m c) (Mo m c') :=
  (rl_perm (Oct (m + 2)) (h.map (dk m)) (Op.one _)).se
    (gd_fam _ (gd_one (isCx_oct _)) (dks_vd m c))

lemma mo_mul (m : ℕ) (a b q : ℤ) (c : List ℤ) :
    SE (Mo m (b :: (a + q * b) :: c)) (Mo m (b :: a :: c)) := by
  induction q using Int.induction_on with
  | zero => rw [zero_mul, add_zero]; exact SE.refl (isCx_mo m _)
  | succ q ih =>
    rw [show a + ((q : ℤ) + 1) * b = (a + q * b) + b by ring]
    exact (mo_shift m _ b c).trans ih
  | pred q ih =>
    rw [show a + (-(q : ℤ)) * b = (a + (-(q : ℤ) - 1) * b) + b by ring] at ih
    exact (mo_shift m _ b c).symm.trans ih

/-- The Euclidean algorithm for two cells. -/
lemma mo_pair (m : ℕ) : ∀ (n : ℕ) (x y : ℤ), y.natAbs = n →
    ∃ g : ℤ, ∀ c, SE (Mo m (x :: y :: c)) (Mo m (g :: 0 :: c)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hy
    by_cases h0 : y = 0
    · exact ⟨x, fun c => by rw [h0]; exact SE.refl (isCx_mo m _)⟩
    · have h1 := Int.emod_nonneg x h0
      have h2 := Int.emod_lt_abs x h0
      rw [Int.abs_eq_natAbs] at h2
      obtain ⟨g, hg⟩ := ih (x % y).natAbs (by omega) y (x % y) rfl
      refine ⟨g, fun c => (mo_perm m (List.Perm.swap y x c)).trans (SE.trans ?_ (hg c))⟩
      have h3 := mo_mul m (x % y) y (x / y) c
      rwa [show x % y + x / y * y = x from Int.emod_add_ediv_mul x y] at h3

/-- The Euclidean algorithm for a list of cells. -/
lemma mo_list (m : ℕ) : ∀ (c : List ℤ) (x : ℤ), ∃ g : ℤ, ∀ s,
    SE (Mo m (x :: (c ++ s))) (Mo m (g :: (List.replicate c.length 0 ++ s))) := by
  intro c
  induction c with
  | nil => exact fun x => ⟨x, fun s => SE.refl (isCx_mo m _)⟩
  | cons y c ih =>
    intro x
    obtain ⟨g₁, h1⟩ := mo_pair m _ x y rfl
    obtain ⟨g, h2⟩ := ih g₁
    refine ⟨g, fun s => (h1 (c ++ s)).trans (SE.trans (mo_perm m ?_) ((h2 (0 :: s)).trans
      (mo_perm m ?_)))⟩
    · exact List.Perm.cons g₁ List.perm_middle.symm
    · exact List.Perm.cons g List.perm_middle

lemma Ev.push {V U : Type} {K : Set (Finset V)} {M : Set (Finset U)} {d d' : Dt V}
    (h : Ev K d d') {e : V → U} (he : Injective e) (hs : ∀ s ∈ K, s.image e ∈ M) :
    Ev M (d.map e) (d'.map e) := fun U' _ M' e' h1 h2 h3 =>
  h U' M' (fun v => e' (e v)) h1 (h2.comp he) fun s hs' => by
    have := h3 _ (hs s hs')
    rwa [Finset.image_image] at this

lemma ev_dk_zero (m : ℕ) : Ev (Oct (m + 2)) (dk m 0) (cst (Oct (m + 2)) ⟨0, true⟩) := by
  have hv : {(⟨0, true⟩ : Ov (m + 2))} ∈ Oct (m + 2) := single_oct _
  refine ev_ap (so_ne (N := m + 1)) (isCompact_sp _) (inn_sp _) (F' := fun _ => pv ⟨0, true⟩)
    (hm_line (fk_into m 0) (into_iff.mpr ⟨continuousOn_const, fun _ _ => pv_mem hv⟩)
      fun p hp => ?_) (dk_ap m 0) (ap_const _ hv)
  obtain ⟨h0, β, hβ, h1, -⟩ := (into_iff.mp (fk_into m 0)).2 p hp
  have h2 : Fk m 0 p ⟨0, false⟩ = 0 := by
    show max (-1 * up (qk 0 (cz p)) p 0) 0 / _ = 0
    rw [up_apply, if_pos rfl, qk_zero, Complex.ofReal_re,
      max_eq_right (by linarith [norm_nonneg (cz p)]), zero_div]
  refine ⟨insert ⟨0, true⟩ (β.erase ⟨0, false⟩), ⟨Finset.insert_nonempty _ _, ?_⟩, ?_, ?_⟩
  · rintro i ⟨h3, h4⟩
    have h5 : (⟨i, false⟩ : Ov (m + 2)) ∈ β ∧ i ≠ 0 := by
      rcases Finset.mem_insert.mp h4 with h | h
      · exact absurd (ov_inj.mp h).2 (by simp)
      · have := Finset.mem_erase.mp h
        exact ⟨this.2, fun h => this.1 (by rw [h])⟩
    rcases Finset.mem_insert.mp h3 with h | h
    · exact h5.2 (ov_inj.mp h).1
    · exact hβ.2 i ⟨(Finset.mem_erase.mp h).2, h5.1⟩
  · intro v hv
    by_cases h3 : v = ⟨0, false⟩
    · rw [h3]; exact h2
    · exact h1 v fun h => hv (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h3, h⟩))
  · intro v hv
    exact pv_ne fun h => hv (by rw [h]; exact Finset.mem_insert_self _ _)

lemma mo_wg (m : ℕ) (g : ℤ) (j : ℕ) : SE (Mo m (g :: List.replicate j 0))
    (wg (Cn (Oct (m + 2)) (dk m g).L (dk m g).ph fun _ => ()) (old ⟨0, true⟩) (Oct (m + 2)) j) := by
  have hO := gd_ext (gd_one (isCx_oct (m + 2))) (dk_vd m g)
  have hv : Vd (Oct (m + 2)) (cst (Oct (m + 2)) ⟨0, true⟩) := vd_cst (isCx_oct _) (single_oct _)
  have h1 := se_rebase hO (dks_vd m (List.replicate j 0))
  rw [List.map_replicate, List.map_replicate] at h1
  have h2 := fam_ev (forall₂_rep ((ev_dk_zero m).push hO.inj hO.smp) j)
    (forall_rep ⟨(dk_vd m 0).cx, smp_push hO.smp (dk_vd m 0).smp⟩ j)
    (forall_rep ⟨hv.cx, smp_push hO.smp hv.smp⟩ j) (Op.one _) (gd_one hO.cx)
  have h3 : SE (Mo m (g :: List.replicate j 0)) _ := se_rebase hO (dks_vd m (List.replicate j 0))
  refine h3.trans ?_
  rw [List.map_replicate, List.map_replicate]
  exact h2

lemma ex_deg {F : EuclideanSpace ℝ (Fin (m + 2)) → Ov (m + 2) → ℝ}
    (hF : Into (Oct (m + 2)) (So (m + 2)).sp F) {d : Dt (Ov (m + 2))}
    (h : Ap (So (m + 2)) (Oct (m + 2)) F d) : ∃ k : ℤ, Ev (Oct (m + 2)) d (dk m k) := by
  obtain ⟨f, hf, h1⟩ := adm_of_into hF
  obtain ⟨k, hk⟩ := cls m f hf
  exact ⟨k, ev_ap (so_ne (N := m + 1)) (isCompact_sp _) (inn_sp _) (hm_of_sim (hk (qk k) (qk_adm k)
    fun z hz => qk_pow k (mem_sphere_zero_iff_norm.mp hz)))
    (ap_congr (inn_sp _) (fun p hp => (h1 p hp).symm) h) (dk_ap m k)⟩

lemma ex_degs : ∀ l : List (Dt (Ov (m + 2))),
    (∀ d ∈ l, ∃ F, Into (Oct (m + 2)) (So (m + 2)).sp F ∧ Ap (So (m + 2)) (Oct (m + 2)) F d) →
      ∃ c : List ℤ, c.length = l.length ∧ List.Forall₂ (Ev (Oct (m + 2))) l (c.map (dk m))
  | [], _ => ⟨[], rfl, List.Forall₂.nil⟩
  | d :: l, h => by
    obtain ⟨F, h1, h2⟩ := h d List.mem_cons_self
    obtain ⟨k, hk⟩ := ex_deg h1 h2
    obtain ⟨c, h3, h4⟩ := ex_degs l fun x hx => h x (List.mem_cons_of_mem d hx)
    exact ⟨k :: c, by rw [List.length_cons, List.length_cons, h3], List.Forall₂.cons hk h4⟩

lemma fm_mo {U : Type} [Finite U] {W : Set (Finset U)} {a : ℕ}
    (h : Fm (So (m + 2)) a (Oct (m + 2)) W) : ∃ c : List ℤ, c.length = a ∧ SE (Mo m c) W := by
  obtain ⟨l, rfl, h1, h2⟩ := h
  obtain ⟨c, h3, h4⟩ := ex_degs l h1
  refine ⟨c, h3, (fam_ev h4 ?_ (dks_vd m c) (Op.one _) (gd_one (isCx_oct _))).symm.trans h2⟩
  intro d hd
  obtain ⟨F, -, h⟩ := h1 d hd
  exact ap_vd (isCx_oct _) h

/-- Cells attached to a sphere: only one attaching map may be nontrivial. -/
lemma fm_one {U : Type} [Finite U] {W : Set (Finset U)} {a : ℕ}
    (h : Fm (So (m + 2)) (a + 1) (Oct (m + 2)) W) : ∃ g : ℤ,
      SE (wg (Cn (Oct (m + 2)) (dk m g).L (dk m g).ph fun _ => ()) (old ⟨0, true⟩)
        (Oct (m + 2)) a) W := by
  obtain ⟨c, h1, h2⟩ := fm_mo h
  rcases c with _ | ⟨x, c⟩
  · simp at h1
  · obtain ⟨g, hg⟩ := mo_list m c x
    have h3 := hg []
    rw [List.append_nil, List.append_nil] at h3
    rw [List.length_cons, add_left_inj] at h1
    rw [h1] at h3
    exact ⟨g, (mo_wg m g a).symm.trans (h3.symm.trans h2)⟩

lemma tr_refl {J : Ov (m + 2) → Ov (m + 2)} (hJ : Injective J)
    (hJO : ∀ t, t ∈ Oct (m + 2) ↔ ∃ s ∈ Oct (m + 2), s.image J = t) {g : ℤ}
    (h : ∀ p ∈ (So (m + 2)).sp, pf J (ka p) = Fk m g p) :
    Tr (Cn (Oct (m + 2)) (dk m g).L (dk m g).ph fun _ => ()) := by
  have hO := isCx_oct (m + 2)
  have hsm : Smp (Oct (m + 2)) (Oct (m + 2)) J := fun s hs => (hJO _).mpr ⟨s, hs, rfl⟩
  have h2 : Ev (Oct (m + 2)) (dk m g) ⟨Ov (m + 2), inferInstance, Oct (m + 2), J⟩ :=
    ev_ap (so_ne (N := m + 1)) (isCompact_sp _) (inn_sp _)
      (hm_refl (fk_into m g) fun p hp => (h p hp).symm) (dk_ap m g) (smp_ap hsm)
  have h3 := h2 _ (Oct (m + 2)) (fun v => v) hO (fun _ _ h => h) fun s hs => by
    have h3 : s.image (fun x : Ov (m + 2) => x) = s := Finset.image_id
    exact h3.symm ▸ hs
  refine h3.trans ((coneoff hO hO subset_rfl hO hJ hJO).trans (tr_cone (isCx_co hO hO) (apx ())
    (Or.inl ⟨po_single_apx _, Finset.mem_singleton_self _⟩) fun s hs => ?_))
  show _ ∨ _
  rw [po_insert_apx]
  rcases hs with hs | hs
  · exact Or.inl ⟨hs.1, Finset.mem_insert_self _ _⟩
  · exact Or.inr ⟨hs.1, fun _ => hs.1⟩

lemma qk_one (z : ℂ) : qk 1 z = z :=
  ext_unit (qk_adm 1) adm_id (P := fun _ => True) (fun _ _ _ _ => trivial)
    (fun z hz _ => by rw [qk_pow _ hz, zpow_one]; rfl) z trivial

lemma qk_neg_one (z : ℂ) : qk (-1) z = (starRingEnd ℂ) z :=
  ext_unit (qk_adm (-1)) (adm_equiv Complex.conjCLE) (P := fun _ => True)
    (fun _ _ _ _ => trivial)
    (fun z hz _ => by rw [qk_pow _ hz, zpow_neg_one, Complex.inv_eq_conj hz]; rfl) z trivial

lemma tr_one (m : ℕ) : Tr (Cn (Oct (m + 2)) (dk m 1).L (dk m 1).ph fun _ => ()) := by
  refine tr_refl (J := fun v => v) (fun _ _ h => h) (fun t => by simp) fun p _ => ?_
  rw [pf_id]
  show ka p = ka (up (qk 1 (cz p)) p)
  rw [qk_one, up_cz]

/-- The reflection in the second coordinate. -/
def fl (x : Ov (m + 2)) : Ov (m + 2) := ⟨x.i, if x.i = 1 then !x.b else x.b⟩

lemma fl_fl (x : Ov (m + 2)) : fl (fl x) = x := by
  obtain ⟨i, b⟩ := x
  by_cases h : i = 1
  · simp [fl, h]
  · simp [fl, h]

lemma fl_oct {s : Finset (Ov (m + 2))} (hs : s ∈ Oct (m + 2)) : s.image fl ∈ Oct (m + 2) := by
  refine ⟨hs.1.image _, fun i h => ?_⟩
  have h1 : ∀ y : Ov (m + 2), y ∈ s.image fl → fl y ∈ s := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rwa [fl_fl]
  have h2 := h1 _ h.1
  have h3 := h1 _ h.2
  by_cases h4 : i = 1
  · simp only [fl, h4, if_true, Bool.not_true, Bool.not_false] at h2 h3
    exact hs.2 1 ⟨h3, h2⟩
  · simp only [fl, h4, if_false] at h2 h3
    exact hs.2 i ⟨h2, h3⟩

lemma tr_neg_one (m : ℕ) : Tr (Cn (Oct (m + 2)) (dk m (-1)).L (dk m (-1)).ph fun _ => ()) := by
  have hinj : Injective (fl (m := m)) := fun x y h => by rw [← fl_fl x, h, fl_fl]
  refine tr_refl (J := fl) hinj (fun t => ⟨fun h => ⟨t.image fl, fl_oct h, ?_⟩, ?_⟩) fun p _ => ?_
  · rw [Finset.image_image]
    have : (fl ∘ fl : Ov (m + 2) → Ov (m + 2)) = id := funext fl_fl
    rw [this, Finset.image_id]
  · rintro ⟨s, hs, rfl⟩
    exact fl_oct hs
  · funext y
    have h1 : pf fl (ka p) (fl (fl y)) = ka p (fl y) := pf_inj hinj _ _
    rw [fl_fl] at h1
    rw [h1]
    show ka p (fl y) = ka (up (qk (-1) (cz p)) p) y
    rw [qk_neg_one]
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by
      intro h
      have h1 := congrArg Fin.val h
      rw [Fin.val_zero, Fin.val_one] at h1
      exact zero_ne_one h1
    have hu : ∀ i, up ((starRingEnd ℂ) (cz p)) p i = if i = 1 then -p i else p i := by
      intro i
      rw [up_apply]
      by_cases h0 : i = 0
      · rw [if_pos h0, if_neg (by rw [h0]; exact h01), h0, Complex.conj_re]; rfl
      · rw [if_neg h0]
        by_cases h1 : i = 1
        · rw [if_pos h1, if_pos h1, h1, Complex.conj_im]; rfl
        · rw [if_neg h1, if_neg h1]
    have hl : l1 (up ((starRingEnd ℂ) (cz p)) p) = l1 p := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu]
      split_ifs
      · exact abs_neg _
      · rfl
    show max (sn (fl y) * p y.i) 0 / l1 p = max (sn y * up _ p y.i) 0 / l1 (up _ p)
    rw [hl, hu]
    obtain ⟨i, b⟩ := y
    by_cases h1 : i = 1
    · cases b
      · simp [fl, sn, h1]
      · simp [fl, sn, h1]
    · simp [fl, sn, h1]

end Euclid

end OMA.H2mo

namespace OMA.H2mo
open Set Function Metric
open Classical
open Vx
open OMA.H3mo

section Angle

/-- Nonzero complex numbers, written additively. -/
noncomputable def Ua (z : ℂ) : Additive ℂˣ :=
  if h : z ≠ 0 then Additive.ofMul (Units.mk0 z h) else 0

lemma ua_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : Ua (a * b) = Ua a + Ua b := by
  unfold Ua
  rw [dif_pos ha, dif_pos hb, dif_pos (mul_ne_zero ha hb), Units.mk0_mul, ofMul_mul]

lemma ua_one : Ua 1 = 0 := by
  have h := ua_mul one_ne_zero one_ne_zero
  rw [mul_one] at h
  exact left_eq_add.mp h

lemma ua_inv {a : ℂ} (ha : a ≠ 0) : Ua a⁻¹ = -Ua a := by
  have h := ua_mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, ua_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma ua_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : Ua (a / b) = Ua a - Ua b := by
  rw [div_eq_mul_inv, ua_mul ha (inv_ne_zero hb), ua_inv hb, sub_eq_add_neg]

lemma ua_eq_zero {a : ℂ} (ha : a ≠ 0) (h : Ua a = 0) : a = 1 := by
  unfold Ua at h
  rw [dif_pos ha] at h
  have h1 : Units.mk0 a ha = 1 := h
  have h2 := congrArg Units.val h1
  simpa using h2

/-- The principal branch of the root of degree `G`. -/
noncomputable def rt (G : ℕ) (z : ℂ) : ℂ := Complex.exp (Complex.log z / G)

lemma rt_ne (G : ℕ) (z : ℂ) : rt G z ≠ 0 := Complex.exp_ne_zero _

lemma rt_one (G : ℕ) : rt G 1 = 1 := by
  unfold rt
  rw [Complex.log_one, zero_div, Complex.exp_zero]

lemma rt_pow {G : ℕ} (hG : G ≠ 0) {z : ℂ} (hz : z ≠ 0) : rt G z ^ G = z := by
  unfold rt
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hG), Complex.exp_log hz]

lemma rt_inv (G : ℕ) {z : ℂ} (hz : z.arg ≠ Real.pi) : rt G z⁻¹ = (rt G z)⁻¹ := by
  unfold rt
  rw [Complex.log_inv z hz, neg_div, Complex.exp_neg]

lemma re_ne_zero {a : ℂ} (ha : 0 < a.re) : a ≠ 0 := fun h => by
  rw [h, Complex.zero_re] at ha
  exact lt_irrefl _ ha

lemma rt_div (G : ℕ) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    rt G (a / b) = rt G a / rt G b := by
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have h3 : b.arg ≠ Real.pi := fun h => by
    rw [h, abs_of_pos Real.pi_pos] at h2
    linarith [Real.pi_pos]
  have h4 : Complex.log (a * b⁻¹) = Complex.log a + Complex.log b⁻¹ := by
    rw [Complex.log_mul_eq_add_log_iff (re_ne_zero ha) (inv_ne_zero (re_ne_zero hb)),
      Complex.arg_inv, if_neg h3]
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  unfold rt
  rw [div_eq_mul_inv a b, h4, Complex.log_inv _ h3, add_div, neg_div, Complex.exp_add,
    Complex.exp_neg, ← div_eq_mul_inv]

variable {N : ℕ}

lemma sn_cases (x : Ov N) : sn x = 1 ∨ sn x = -1 := by
  unfold sn
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The four vertices of the square as complex numbers. -/
noncomputable def ex (x : Ov N) : ℂ := if x.i.val = 0 then (sn x : ℂ) else sn x * Complex.I

lemma ex_ne (x : Ov N) : ex x ≠ 0 := by
  have h1 : (sn x : ℂ) ≠ 0 := by rcases sn_cases x with h | h <;> rw [h] <;> norm_num
  unfold ex
  split_ifs
  · exact h1
  · exact mul_ne_zero h1 Complex.I_ne_zero

lemma ex_re {x : Ov N} (hi : x.i.val = 0) (q : ℂ) : (q / ex x).re = sn x * q.re := by
  unfold ex
  rw [if_pos hi]
  rcases sn_cases x with h | h <;> rw [h] <;> simp [neg_div, div_neg]

lemma ex_im {x : Ov N} (hi : x.i.val ≠ 0) (q : ℂ) : (q / ex x).re = sn x * q.im := by
  unfold ex
  rw [if_neg hi]
  rcases sn_cases x with h | h <;> rw [h] <;> simp [Complex.div_I, div_neg]

/-- The angular cochain on the square. -/
noncomputable def ca (G : ℕ) : List (Ov N) → Additive ℂˣ
  | [x, y] => Ua (rt G (ex y / ex x))
  | _ => 0

lemma ca_two (G : ℕ) (x y : Ov N) : ca G [x, y] = Ua (rt G (ex y / ex x)) := rfl

lemma dd_two {V R : Type} [AddCommGroup R] (f : List V → R) (x y : V) :
    dd f [x, y] = f [y] - f [x] := by
  show f [y] - (f [x] - 0) = _
  rw [sub_zero]

lemma dd_three {V R : Type} [AddCommGroup R] (f : List V → R) (x y z : V) :
    dd f [x, y, z] = f [y, z] - (f [x, z] - f [x, y]) := by
  show f [y, z] - (f [x, z] - (f [x, y] - 0)) = _
  rw [sub_zero]

lemma ex_quot {x y : Ov N} (hxy : (x.i.val = 0 ∧ y.i.val ≠ 0) ∨ (x.i.val ≠ 0 ∧ y.i.val = 0)) :
    (ex y / ex x).re = 0 := by
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ex_re h1]
    unfold ex
    rw [if_neg h2]
    simp
  · rw [ex_im h1]
    unfold ex
    rw [if_pos h2]
    simp

lemma nb_ca {G : ℕ} (hG : 2 ≤ G) (hN : 2 ≤ N) : Nb 2 (Ob N 2) (ca (N := N) G) := by
  have h1 : ∀ x : Ov N, ca G [x, x] = 0 := fun x => by
    rw [ca_two, div_self (ex_ne x), rt_one, ua_one]
  refine ⟨fun l hl hs => ?_, ?_⟩
  · obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hl
    rw [dd_three]
    have hmem : ∀ u ∈ [x, y, z], u ∈ [x, y, z].toFinset := fun u hu => List.mem_toFinset.mpr hu
    have h2 : ∀ u ∈ [x, y, z], ∀ v ∈ [x, y, z], u.i.val = v.i.val → u = v := by
      intro u hu v hv huv
      have h4 := hmem _ hu
      have h5 := hmem _ hv
      obtain ⟨i, b⟩ := u
      obtain ⟨i', b'⟩ := v
      obtain rfl : i = i' := Fin.ext huv
      have h3 := hs.1.2 i
      cases b <;> cases b'
      · rfl
      · exact absurd ⟨h5, h4⟩ h3
      · exact absurd ⟨h4, h5⟩ h3
      · rfl
    have h3 : ∀ u ∈ [x, y, z], u.i.val < 2 := fun u hu => hs.2 u (hmem u hu)
    have hx : x ∈ [x, y, z] := by simp
    have hy : y ∈ [x, y, z] := by simp
    have hz : z ∈ [x, y, z] := by simp
    by_cases h4 : x.i.val = y.i.val
    · rw [h2 x hx y hy h4, h1, sub_zero, sub_self]
    · by_cases h5 : y.i.val = z.i.val
      · rw [← h2 y hy z hz h5, h1, sub_self, sub_zero]
      · have h6 : x = z := h2 x hx z hz (by
          have := h3 x hx
          have := h3 y hy
          have := h3 z hz
          omega)
        have a1 := h3 x hx
        have a2 := h3 y hy
        have h7 : ca G [y, x] = -ca G [x, y] := by
          rw [ca_two, ca_two, ← inv_div (ex y) (ex x), rt_inv G fun h => ?_, ua_inv (rt_ne _ _)]
          have h8 := (Complex.arg_eq_pi_iff.mp h).1
          rw [ex_quot (by omega)] at h8
          exact lt_irrefl _ h8
        rw [← h6, h1, h7, zero_sub, sub_self]
  · rintro ⟨h, hh⟩
    have edge : ∀ x y : Ov N, x.i.val < 2 → y.i.val < 2 → x.i.val ≠ y.i.val →
        h [y] - h [x] = ca G [x, y] := by
      intro x y hx hy hxy
      rw [← dd_two]
      refine hh [x, y] rfl (Or.inr ⟨⟨⟨x, by simp⟩, fun i hi => hxy ?_⟩, fun u hu => ?_⟩)
      · have h3 := hi.1
        have h4 := hi.2
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h3 h4
        rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
        · exact absurd (ov_inj.mp (h3.trans h4.symm)).2 (by simp)
        · rw [← h3, ← h4]
        · rw [← h3, ← h4]
        · exact absurd (ov_inj.mp (h3.trans h4.symm)).2 (by simp)
      · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hx
        · exact hy
    let v0 : Ov N := ⟨⟨0, by omega⟩, true⟩
    let v1 : Ov N := ⟨⟨1, by omega⟩, true⟩
    let v2 : Ov N := ⟨⟨0, by omega⟩, false⟩
    let v3 : Ov N := ⟨⟨1, by omega⟩, false⟩
    have x0 : ex v0 = 1 := by
      show (if (0 : ℕ) = 0 then ((1 : ℝ) : ℂ) else ((1 : ℝ) : ℂ) * Complex.I) = 1
      simp
    have x1 : ex v1 = Complex.I := by
      show (if (1 : ℕ) = 0 then ((1 : ℝ) : ℂ) else ((1 : ℝ) : ℂ) * Complex.I) = Complex.I
      simp
    have x2 : ex v2 = -1 := by
      show (if (0 : ℕ) = 0 then ((-1 : ℝ) : ℂ) else ((-1 : ℝ) : ℂ) * Complex.I) = -1
      simp
    have x3 : ex v3 = -Complex.I := by
      show (if (1 : ℕ) = 0 then ((-1 : ℝ) : ℂ) else ((-1 : ℝ) : ℂ) * Complex.I) = -Complex.I
      simp
    have l0 : (0 : ℕ) < 2 := by norm_num
    have l1 : (1 : ℕ) < 2 := by norm_num
    have e1 := edge v0 v1 l0 l1 zero_ne_one
    have e2 := edge v1 v2 l1 l0 one_ne_zero
    have e3 := edge v2 v3 l0 l1 zero_ne_one
    have e4 := edge v3 v0 l1 l0 one_ne_zero
    rw [ca_two, x0, x1, div_one] at e1
    rw [ca_two, x1, x2, show (-1 : ℂ) / Complex.I = Complex.I by simp [Complex.div_I]] at e2
    rw [ca_two, x2, x3, neg_div_neg_eq, div_one] at e3
    rw [ca_two, x3, x0, show (1 : ℂ) / -Complex.I = Complex.I by
      rw [div_neg, Complex.div_I]; simp] at e4
    have hr := rt_ne G Complex.I
    have h5 : Ua (rt G Complex.I * rt G Complex.I * rt G Complex.I * rt G Complex.I) = 0 := by
      rw [ua_mul (mul_ne_zero (mul_ne_zero hr hr) hr) hr, ua_mul (mul_ne_zero hr hr) hr,
        ua_mul hr hr]
      nth_rewrite 1 [← e1]
      nth_rewrite 1 [← e2]
      nth_rewrite 1 [← e3]
      rw [← e4]
      abel
    have h6 := ua_eq_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hr) hr) hr) h5
    unfold rt at h6
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, Complex.log_I,
      Complex.exp_eq_one_iff] at h6
    obtain ⟨n, hn⟩ := h6
    have hG0 : (G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h7 : ((n * G : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = ((1 : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I) := by
      have h8 : ((n * G : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
          G * (n * (2 * Real.pi * Complex.I)) := by push_cast; ring
      rw [h8, ← hn]
      field_simp
      push_cast
      ring
    have h8 := Int.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero h7)
    rcases le_or_gt n 0 with h9 | h9
    · nlinarith
    · have : (2 : ℤ) ≤ G := by exact_mod_cast hG
      nlinarith

end Angle

section Fin
variable {m : ℕ}

lemma pow_qk (g : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ qk g.sign z ^ g.natAbs = r • qk g z := by
  have h0 := norm_pos_iff.mpr hz
  have h1 := norm_unit hz
  refine ⟨‖z‖ ^ g.natAbs * ‖z‖⁻¹, mul_pos (pow_pos h0 _) (inv_pos.mpr h0), ?_⟩
  rw [adm_unit (qk_adm g.sign) hz, adm_unit (qk_adm g) hz, qk_pow _ h1, qk_pow _ h1, smul_pow,
    smul_smul, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one,
    ← zpow_natCast ((‖z‖⁻¹ • z) ^ g.sign), ← zpow_mul, Int.sign_mul_natAbs]

lemma fine_re {g : ℤ} {x : Ov (m + 2)} (hx : x.i.val < 2) {p : EuclideanSpace ℝ (Fin (m + 2))}
    (h : 0 < Fk m g p x) : 0 < (qk g.sign (cz p) ^ g.natAbs / ex x).re := by
  have h1 : 0 < sn x * up (qk g (cz p)) p x.i := by
    by_contra h'
    push Not at h'
    change 0 < max (sn x * up (qk g (cz p)) p x.i) 0 / _ at h
    rw [max_eq_right h', zero_div] at h
    exact lt_irrefl _ h
  have h2 : 0 < (qk g (cz p) / ex x).re := by
    by_cases hi : x.i.val = 0
    · have h3 : x.i = 0 := Fin.ext hi
      rw [ex_re hi]
      rwa [h3, up_apply, if_pos rfl] at h1
    · have h3 : x.i = 1 := Fin.ext (by rw [Fin.val_one]; omega)
      have h4 : (1 : Fin (m + 2)) ≠ 0 := fun h => hi (by rw [h3, h]; rfl)
      rw [ex_im hi]
      rwa [h3, up_apply, if_neg h4, if_pos rfl] at h1
  have hz : cz p ≠ 0 := fun h => by
    rw [h, (qk_adm g).zero, zero_div, Complex.zero_re] at h2
    exact lt_irrefl _ h2
  obtain ⟨r, hr, e⟩ := pow_qk g hz
  rw [e, smul_div_assoc, Complex.smul_re, smul_eq_mul]
  exact mul_pos hr h2

/-- The branch of the root which follows the angle of `p`. -/
noncomputable def xi (g : ℤ) (x : Ov (m + 2)) (p : EuclideanSpace ℝ (Fin (m + 2))) : ℂ :=
  qk g.sign (cz p) / rt g.natAbs (qk g.sign (cz p) ^ g.natAbs / ex x)

lemma xi_nz {g : ℤ} (hg : g.natAbs ≠ 0) {x : Ov (m + 2)} {p : EuclideanSpace ℝ (Fin (m + 2))}
    (h : 0 < (qk g.sign (cz p) ^ g.natAbs / ex x).re) : qk g.sign (cz p) ≠ 0 := fun h' => by
  rw [h', zero_pow hg, zero_div, Complex.zero_re] at h
  exact lt_irrefl _ h

lemma xi_pow {g : ℤ} (hg : g.natAbs ≠ 0) {x : Ov (m + 2)} {p : EuclideanSpace ℝ (Fin (m + 2))}
    (h : 0 < (qk g.sign (cz p) ^ g.natAbs / ex x).re) : xi g x p ^ g.natAbs = ex x := by
  unfold xi
  rw [div_pow, rt_pow hg (re_ne_zero h), div_div_cancel₀ (pow_ne_zero _ (xi_nz hg h))]

lemma xi_const {g : ℤ} (hg : g.natAbs ≠ 0) {x : Ov (m + 2)}
    {D : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hD : IsPreconnected D)
    (h : ∀ p ∈ D, 0 < (qk g.sign (cz p) ^ g.natAbs / ex x).re)
    {p q : EuclideanSpace ℝ (Fin (m + 2))} (hp : p ∈ D) (hq : q ∈ D) : xi g x p = xi g x q := by
  have hfin : {ζ : ℂ | ζ ^ g.natAbs = ex x}.Finite :=
    (Polynomial.nthRoots g.natAbs (ex x)).toFinset.finite_toSet.subset fun ζ hζ => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hg)]
      exact hζ
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin (m + 2)) => qk g.sign (cz p) :=
    (qk_adm _).cont.comp cz_cont
  refine hD.constant_of_mapsTo hfin.isDiscrete (f := xi g x) ?_ (fun p hp => xi_pow hg (h p hp))
    hp hq
  refine h1.continuousOn.div (Complex.continuous_exp.comp_continuousOn
    ((ContinuousOn.clog ((h1.pow _).div_const _).continuousOn fun p hp =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (h p hp))).div_const _)) fun _ _ => rt_ne _ _

lemma xi_sub {g : ℤ} (hg : g.natAbs ≠ 0) {x y : Ov (m + 2)} {p : EuclideanSpace ℝ (Fin (m + 2))}
    (hx : 0 < (qk g.sign (cz p) ^ g.natAbs / ex x).re)
    (hy : 0 < (qk g.sign (cz p) ^ g.natAbs / ex y).re) :
    Ua (rt g.natAbs (ex y / ex x)) = Ua (xi g y p) - Ua (xi g x p) := by
  have h0 := xi_nz hg hx
  rw [← div_div_div_cancel_left' (ex x) (ex y) (pow_ne_zero g.natAbs h0), rt_div _ hx hy,
    ua_div (rt_ne _ _) (rt_ne _ _)]
  unfold xi
  rw [ua_div h0 (rt_ne _ _), ua_div h0 (rt_ne _ _)]
  abel

/-- A cochain which depends on the first vertex only. -/
def hd {W R : Type} [Zero R] (f : W → R) : List W → R
  | [] => 0
  | w :: _ => f w

/-- The cone of a map of degree `g` is acyclic only for `g = ±1`. -/
lemma nac_mo {g : ℤ} (h1 : g ≠ 1) (h2 : g ≠ -1) (m : ℕ) :
    ¬Ac (Additive ℂˣ) (m + 2) (Cn (Oct (m + 2)) (dk m g).L (dk m g).ph fun _ => ()) := by
  have hO := isCx_oct (m + 2)
  have himg : ∀ s ∈ Oct (m + 2), s.image (fun v : Ov (m + 2) => v) ∈ Oct (m + 2) := fun s hs => by
    have h3 : s.image (fun x : Ov (m + 2) => x) = s := Finset.image_id
    exact h3.symm ▸ hs
  intro hA
  by_cases h0 : g = 0
  · rw [h0] at hA
    have h3 := ev_dk_zero m _ (Oct (m + 2)) (fun v => v) hO (fun _ _ h => h) himg
    have h4 := (ac_se (isCx_cn hO (dk_vd m 0).cx (dk_vd m 0).smp)
      (isCx_cn hO hO (smp_const hO (single_oct _))) h3 (m + 2)).mp hA
    refine nac_oct (r := Ua (-1)) (fun h => ?_) (m + 2) (ac_base hO (single_oct _) h4)
    have h5 := ua_eq_zero (neg_ne_zero.mpr one_ne_zero) h
    norm_num at h5
  have hG : 2 ≤ g.natAbs := by omega
  have hG0 : g.natAbs ≠ 0 := by omega
  have hX : IsCompact (So (m + 2)).sp := isCompact_sp _
  have hS : Inn (So (m + 2)) (So (m + 2)).sp := inn_sp _
  have hF := fk_into m g
  have hV := Fintype.ofFinite (Ov (m + 2))
  have hVn : Nonempty (Ov (m + 2)) := ⟨⟨0, true⟩⟩
  obtain ⟨n, hn⟩ := exists_fine hX hS hF
  obtain ⟨φ, hφ⟩ := hn n le_rfl
  have happ : App (Oct (m + 2)) (Stg.next^[n] (So (m + 2))).B (Stg.next^[n] (So (m + 2))).pos φ
      (Fk m g) := app_of_fine (inn_iter hS n) hF hφ fun p _ v => by
    rw [sub_self, abs_zero]; positivity
  have hT := (Stg.next^[n] (So (m + 2))).cx
  have hsm := happ.smp hO hT
  have h3 := ev_ap (so_ne (N := m + 1)) hX hS (hm_refl hF fun _ _ => rfl) (dk_ap m g)
    ⟨n, φ, happ, rfl⟩ _ (Oct (m + 2)) (fun v => v) hO (fun _ _ h => h) himg
  have h4 := (ac_se (isCx_cn hO (dk_vd m g).cx (dk_vd m g).smp) (isCx_cn hO hT hsm) h3
    (m + 2)).mp hA
  have hpos : ∀ β ∈ (Stg.next^[n] (So (m + 2))).B, ∀ w ∈ β, (φ w).i.val < 2 →
      ∀ p ∈ convexHull ℝ ((Stg.next^[n] (So (m + 2))).pos '' (β : Set _)),
        0 < (qk g.sign (cz p) ^ g.natAbs / ex (φ w)).re := fun β hβ w hw hi p hp =>
    fine_re hi (lt_trans (by positivity) (hφ β hβ p hp w hw))
  refine nac_ob (Nat.le_add_left 2 m) hT hsm (nb_ca hG (Nat.le_add_left 2 m))
    (η := hd fun w => Ua (xi g (φ w) ((Stg.next^[n] (So (m + 2))).pos w))) (fun l hl hs hi => ?_) h4
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  have ha : a ∈ [a, b].toFinset := by simp
  have hb : b ∈ [a, b].toFinset := by simp
  have pa := hpos _ hs a ha (hi a (by simp))
  have pb := hpos _ hs b hb (hi b (by simp))
  have qa := subset_convexHull ℝ _ (mem_image_of_mem (Stg.next^[n] (So (m + 2))).pos
    (Finset.mem_coe.mpr ha))
  have qb := subset_convexHull ℝ _ (mem_image_of_mem (Stg.next^[n] (So (m + 2))).pos
    (Finset.mem_coe.mpr hb))
  rw [dd_two]
  show Ua (rt g.natAbs (ex (φ b) / ex (φ a))) = Ua (xi g (φ b) _) - Ua (xi g (φ a) _)
  rw [xi_const hG0 (convex_convexHull ℝ _).isPreconnected pb qb qa, xi_sub hG0 (pa _ qa) (pb _ qa)]

end Fin

end OMA.H2mo

namespace OMA.H2mo
open Set Function
open Classical
open Vx

section Final
variable {V : Type} [Finite V] {K : Set (Finset V)}

lemma ua_nz : Ua (-1) ≠ 0 := fun h => by
  have h5 := ua_eq_zero (neg_ne_zero.mpr one_ne_zero) h
  norm_num at h5

lemma nac_sg (n : ℕ) : ¬Ac (Additive ℂˣ) (n + 1) (Sg (Oct n)) := fun h =>
  nac_oct ua_nz (n + 1)
    ((ac_se (isCx_sg (isCx_oct n)) (isCx_oct (n + 1)) (sg_oct n) (n + 1)).mp h)

/-- The main induction: spheres on both sides are removed in pairs. -/
lemma main_ind (hK : IsCx K) {v₀ : V} (hv : {v₀} ∈ K) (hc : Ctr K v₀) :
    ∀ s n a b : ℕ, a + b = s →
      SE (wg K v₀ (Oct (n + 1)) a) (wg Pt () (Oct (n + 1)) b) → Tr K := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n a b hs h
    have hT := isCx_oct (n + 1)
    have hA := isCx_wg hK hT hv a
    have hB := isCx_wg isCx_pt hT pt_mem b
    rcases a with _ | a
    · rcases b with _ | b
      · exact h
      · exact absurd (ac_wg_sph isCx_pt hT pt_mem b
          ((ac_se hK hB h (n + 1 + 1)).mp (ac_ctr hK hv hc _))) (nac_sg (n + 1))
    · rcases b with _ | b
      · exact absurd (ac_wg_sph hK hT hv a
          ((ac_se hA isCx_pt h (n + 1 + 1)).mpr (ac_single () _))) (nac_sg (n + 1))
      · obtain ⟨U', hU', W, hW, h1, h2⟩ := grid hK hv hc h
        obtain ⟨g, h3⟩ := fm_one (m := n) h2
        have hT' := isCx_oct (n + 2)
        have hQ : IsCx (Cn (Oct (n + 2)) (dk n g).L (dk n g).ph fun _ => ()) :=
          isCx_cn hT' (dk_vd n g).cx (dk_vd n g).smp
        have hv1 : {old ⟨0, true⟩} ∈ Cn (Oct (n + 2)) (dk n g).L (dk n g).ph fun _ => () :=
          old_single hT' (single_oct _)
        have h4 : Tr (Cn (Oct (n + 2)) (dk n g).L (dk n g).ph fun _ => ()) := by
          by_cases g1 : g = 1
          · subst g1; exact tr_one n
          · by_cases g2 : g = -1
            · subst g2; exact tr_neg_one n
            · exfalso
              refine nac_mo g1 g2 n (ac_wg_base hQ hT' hv1 a ?_)
              refine (ac_se (isCx_wg hQ hT' hv1 a) hW h3 (n + 2)).mpr ?_
              refine (ac_se (isCx_wg hK hT' hv b) hW h1 (n + 2)).mp ?_
              exact ac_wg hK hT' hv (ac_ctr hK hv hc _) (ac_oct (n + 1)) b
        exact ih (b + a) (by omega) (n + 1) b a rfl (h1.trans (h3.symm.trans
          (wg_transport' hQ isCx_pt hT' h4 hv1 pt_mem conn_pt a)))

/-- A contractible complex is equivalent to a point. -/
lemma tr_of_ctr (hK : IsCx K) {v₀ : V} (hv : {v₀} ∈ K) (hc : Ctr K v₀) : Tr K := by
  have hV := Fintype.ofFinite V
  have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  obtain ⟨a, b, h⟩ := skel_wedge hK hv hc (n + 1)
  rw [sk_eq fun s _ => s.card_le_univ.trans (by omega)] at h
  exact main_ind hK hv hc _ n a b rfl h

end Final

/-- The theorem of Whitehead for finite complexes on natural numbers. -/
lemma whitehead (K : Finset (Finset ℕ)) (h1 : ∀ s ∈ K, s.Nonempty)
    (h2 : ∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K)
    (h3 : ContractibleSpace {y : ℕ → ℝ | (∀ i, 0 ≤ y i) ∧
      ∃ s ∈ K, (∀ i ∉ s, y i = 0) ∧ ∑ i ∈ s, y i = 1}) : Relation.EqvGen El K {{0}} := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ s ∈ K, ∀ i ∈ s, i < N := by
    refine ⟨(K.sup id).sup id + 1, fun s hs i hi => Nat.lt_succ_of_le ?_⟩
    exact Finset.le_sup (f := id) (Finset.mem_sup.mpr ⟨s, hs, hi⟩)
  have himg : ∀ (t : Finset ℕ) (ht : t ∈ K), (t.attachFin (hN t ht)).image Fin.val = t := by
    intro t ht
    ext i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_attachFin _).mp hx
    · exact fun hi => ⟨⟨i, hN t ht i hi⟩, (Finset.mem_attachFin _).mpr hi, rfl⟩
  let L : Set (Finset (Fin N)) := {t | t.image Fin.val ∈ K}
  have hL : IsCx L := ⟨fun s hs => Finset.image_nonempty.mp (h1 _ hs), fun s hs t ht hne =>
    h2 _ hs _ (Finset.image_subset_image ht) (hne.image _)⟩
  let B : (Fin N → ℝ) → ℕ → ℝ := fun z i => if h : i < N then z ⟨i, h⟩ else 0
  have b1 : ∀ z i (h : i < N), B z i = z ⟨i, h⟩ := fun z i h => dif_pos h
  have b2 : ∀ z i, ¬i < N → B z i = 0 := fun z i h => dif_neg h
  have hBc : Continuous B := continuous_pi fun i => by
    by_cases h : i < N
    · simp only [b1 _ i h]; exact continuous_apply _
    · simp only [b2 _ i h]; exact continuous_const
  have hB1 : ∀ z ∈ Re L, B z ∈ {y : ℕ → ℝ | (∀ i, 0 ≤ y i) ∧
      ∃ s ∈ K, (∀ i ∉ s, y i = 0) ∧ ∑ i ∈ s, y i = 1} := by
    rintro z ⟨g0, s, hs, g1, g2⟩
    refine ⟨fun i => ?_, s.image Fin.val, hs, fun i hi => ?_, ?_⟩
    · by_cases h : i < N
      · rw [b1 z i h]; exact g0 _
      · rw [b2 z i h]
    · by_cases h : i < N
      · rw [b1 z i h]
        exact g1 _ fun h' => hi (Finset.mem_image.mpr ⟨_, h', rfl⟩)
      · exact b2 z i h
    · rw [Finset.sum_image fun _ _ _ _ h => Fin.ext h, ← g2]
      exact Finset.sum_congr rfl fun v _ => b1 z v.val v.isLt
  have hA1 : ∀ y ∈ {y : ℕ → ℝ | (∀ i, 0 ≤ y i) ∧
      ∃ s ∈ K, (∀ i ∉ s, y i = 0) ∧ ∑ i ∈ s, y i = 1}, (fun v : Fin N => y v.val) ∈ Re L := by
    rintro y ⟨g0, s, hs, g1, g2⟩
    refine ⟨fun v => g0 _, s.attachFin (hN s hs), ?_, fun v hv => g1 _ fun h =>
      hv ((Finset.mem_attachFin _).mpr h), ?_⟩
    · show _ ∈ K
      rw [himg s hs]; exact hs
    · rw [← g2]
      conv_rhs => rw [← himg s hs]
      rw [Finset.sum_image fun _ _ _ _ h => Fin.ext h]
  obtain ⟨y₁, ⟨F₁⟩⟩ := (contractible_iff_id_nullhomotopic _).mp h3
  obtain ⟨-, s₀, hs₀, -, -⟩ := y₁.2
  obtain ⟨i₀, hi₀⟩ := h1 s₀ hs₀
  let v₀ : Fin N := ⟨i₀, hN s₀ hs₀ i₀ hi₀⟩
  have hv : {v₀} ∈ L := by
    show ({v₀} : Finset (Fin N)).image Fin.val ∈ K
    rw [Finset.image_singleton]
    exact h2 s₀ hs₀ _ (Finset.singleton_subset_iff.mpr hi₀) (Finset.singleton_nonempty _)
  let x₀ : {y : ℕ → ℝ | (∀ i, 0 ≤ y i) ∧ ∃ s ∈ K, (∀ i ∉ s, y i = 0) ∧ ∑ i ∈ s, y i = 1} :=
    ⟨B (pv v₀), hB1 _ (pv_mem hv)⟩
  let F := F₁.trans (PathConnectedSpace.somePath y₁ x₀).toHomotopyConst
  have hF0 : ∀ x, F (0, x) = x := fun x => F.apply_zero x
  have hF1 : ∀ x, F (1, x) = x₀ := fun x => F.apply_one x
  have hc : Ctr L v₀ := by
    refine ⟨fun q => if h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Re L then
      fun v => (F (⟨q.1, h.1⟩, ⟨B q.2, hB1 _ h.2⟩)).1 v.val else 0, ?_, fun t ht y hy => ?_,
      fun y hy => ?_, fun y hy => ?_⟩
    · rw [continuousOn_iff_continuous_restrict]
      have e : (domRestrict (Icc (0 : ℝ) 1 ×ˢ Re L) fun q : ℝ × (Fin N → ℝ) =>
          if h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Re L then
            fun v : Fin N => (F (⟨q.1, h.1⟩, ⟨B q.2, hB1 _ h.2⟩)).1 v.val else 0) =
          fun q : ↥(Icc (0 : ℝ) 1 ×ˢ Re L) => fun v : Fin N =>
            (F (⟨q.1.1, q.2.1⟩, ⟨B q.1.2, hB1 _ q.2.2⟩)).1 v.val := funext fun q => dif_pos q.2
      rw [e]
      refine continuous_pi fun v => (continuous_apply v.val).comp
        (continuous_subtype_val.comp (F.continuous.comp ?_))
      exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((hBc.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    · show (dite _ _ _ : Fin N → ℝ) ∈ Re L
      rw [dif_pos ⟨ht, hy⟩]
      exact hA1 _ (F _).2
    · show (dite _ _ _ : Fin N → ℝ) = y
      rw [dif_pos ⟨⟨le_rfl, zero_le_one⟩, hy⟩]
      funext v
      show (F (0, _)).1 v.val = y v
      rw [hF0]
      exact b1 y v.val v.isLt
    · show (dite _ _ _ : Fin N → ℝ) = _
      rw [dif_pos ⟨⟨zero_le_one, le_rfl⟩, hy⟩]
      funext v
      show (F (1, _)).1 v.val = _
      rw [hF1]
      exact b1 _ v.val v.isLt
  have h5 := tr_of_ctr hL hv hc Fin.val (fun _ => 0) Fin.val_injective fun _ _ _ => rfl
  have e1 : cod Fin.val L = K := by
    ext t
    rw [mem_cod]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro ht
      exact ⟨t.attachFin (hN t ht), by show _ ∈ K; rw [himg t ht]; exact ht, himg t ht⟩
  have e2 : cod (fun _ : Unit => 0) Pt = {{0}} := by
    ext t
    rw [mem_cod, Finset.mem_singleton]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [mem_singleton_iff.mp hs, Finset.image_singleton]
    · rintro rfl
      exact ⟨{()}, rfl, Finset.image_singleton _ _⟩
  rwa [e1, e2] at h5

end OMA.H2mo

/-- The step H2: a contractible finite simplicial complex reduces to a point. -/
theorem OMA.solution : OMA.R_mo_238034_R1.H2 := fun K h1 h2 h3 =>
  OMA.H2mo.whitehead K h1 h2 h3
