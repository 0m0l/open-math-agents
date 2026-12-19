import OMAStatements.S_mo_349165

open Bundle Filter Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold
noncomputable section

namespace MO349165

universe uM

variable {E H : Type*} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- On compact sets finitely many locally Lipschitz chart expressions suffice.
omit [IsManifold I ∞ M] in
private theorem compact_image_dim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {K : Set M} (hK : IsCompact K) :
    dimH (f '' K) ≤ finrank ℝ E := by
  classical
  have hloc (x : M) : ∃ V ∈ 𝓝 x, dimH (f '' V) ≤ finrank ℝ E := by
    have hdf := (contMDiffAt_iff_source.mp (hf x)).contDiffWithinAt
    obtain ⟨C, t, ht, hLip⟩ := hdf.exists_lipschitzOnWith I.convex_range
    let e := extChartAt I x
    refine ⟨e.source ∩ e ⁻¹' t, inter_mem (extChartAt_source_mem_nhds x)
      (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x) ht), ?_⟩
    apply le_trans (dimH_mono (t := (f ∘ e.symm) '' t) ?_)
    · exact hLip.dimH_image_le.trans ((dimH_mono (subset_univ t)).trans_eq (Real.dimH_univ_eq_finrank E))
    · rintro _ ⟨y, ⟨hy, hyt⟩, rfl⟩
      exact ⟨e y, hyt, by simp only [comp_apply, e.left_inv hy]⟩
  choose V hV hdim using hloc
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover V fun x _ => hV x
  refine (dimH_mono (image_mono hs)).trans ?_
  rw [image_iUnion₂]
  change dimH (⋃ i ∈ (↑s : Set M), f '' V i) ≤ _
  rw [dimH_bUnion s.finite_toSet.countable]
  exact iSup₂_le fun x _ => hdim x

private theorem open_comp_injective {α : Type*} {m : ℕ} (e : Fin m ↪ α) :
    IsOpenMap (fun a : α → ℝ => a ∘ e) := by
  classical
  let p := Homeomorph.piEquivPiSubtypeProd (· ∈ range e) (fun _ => ℝ)
  let q := Homeomorph.piCongrLeft (Y := fun (_ : range e) => ℝ)
    (Equiv.ofInjective e e.injective)
  exact q.symm.isOpenMap.comp (isOpenMap_fst.comp p.isOpenMap)

private theorem open_arctan : IsOpenMap Real.arctan := by
  intro s hs
  exact Real.tanPartialHomeomorph.symm.isOpen_image_of_subset_source hs
    (show s ⊆ univ from subset_univ s)

omit [IsManifold I ∞ M] in
private theorem generic_shifts [SigmaCompactSpace M] {ι : Type*} [Countable ι] (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) :
    ∃ a : ι → ℝ, ∀ (x : M) (e : Fin (finrank ℝ E + 2) ↪ ι),
      ¬ ∀ j : Fin (finrank ℝ E + 1),
        2 * Real.pi * f (e j.succ) x - (Real.pi + Real.arctan (a (e j.succ))) =
          2 * Real.pi * f (e 0) x - (Real.pi + Real.arctan (a (e 0))) := by
  classical
  let d := finrank ℝ E
  let L : (Fin (d+2) → ℝ) →L[ℝ] (Fin (d+1) → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin (d+1) =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d+2) => ℝ) j.succ -
        ContinuousLinearMap.proj (R := ℝ) 0
  have hL : Surjective L := by
    intro b
    refine ⟨Fin.cons 0 b, ?_⟩
    ext j
    simp [L]
  let R (e : Fin (d+2) ↪ ι) (a : ι → ℝ) : Fin (d+1) → ℝ :=
    L (fun j => Real.arctan (a (e j)))
  have hRo (e : Fin (d+2) ↪ ι) : IsOpenMap (R e) := by
    have ho : IsOpenMap (fun b : Fin (d+2) → ℝ => fun j => Real.arctan (b j)) :=
      IsOpenMap.piMap (f := fun _ => Real.arctan) (fun _ => open_arctan) (by simp [Filter.cofinite_eq_bot])
    exact (L.isOpenMap hL).comp (ho.comp (open_comp_injective e))
  have hRc (e : Fin (d+2) ↪ ι) : Continuous (R e) :=
    L.continuous.comp (continuous_pi fun j => Real.continuous_arctan.comp (continuous_apply (e j)))
  let g (e : Fin (d+2) ↪ ι) (x : M) (j : Fin (d+1)) :=
    2 * Real.pi * f (e j.succ) x - 2 * Real.pi * f (e 0) x
  have hg (e : Fin (d+2) ↪ ι) : ContMDiff I 𝓘(ℝ, Fin (d+1) → ℝ) ∞ (g e) :=
    contMDiff_pi_space.2 fun j =>
      (contMDiff_const.mul (hf _)).sub (contMDiff_const.mul (hf _))
  -- Each equality obstruction is the preimage of a compact, lower-dimensional image.
  let S (p : (Fin (d+2) ↪ ι) × ℕ) : Set (ι → ℝ) :=
    R p.1 ⁻¹' (g p.1 '' compactCovering M p.2)ᶜ
  have hSo (p) : IsOpen (S p) :=
    (hRc _).isOpen_preimage _ ((isCompact_compactCovering M p.2).image (hg p.1).continuous).isClosed.isOpen_compl
  have hSd (p) : Dense (S p) := by
    apply Dense.preimage _ (hRo p.1)
    apply dense_compl_of_dimH_lt_finrank
    refine (compact_image_dim ((hg p.1).of_le (by simp)) (isCompact_compactCovering M p.2)).trans_lt ?_
    simpa [d] using (Nat.cast_lt (α := ENNReal)).2 (Nat.lt_succ_self d)
  have : Countable (Fin (d+2) ↪ ι) :=
    Function.Injective.countable (f := fun e : Fin (d+2) ↪ ι => (e : Fin (d+2) → ι))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen hSo hSd).nonempty
  refine ⟨a, fun x e he => ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_compactCovering x
  have hbad : R e a ∈ g e '' compactCovering M n := by
    refine ⟨x, hn, ?_⟩
    ext j
    simp [g, R, L]
    linarith [he j]
  exact (mem_iInter.1 ha (e, n)) hbad

-- The smallest score inside s is positive and strictly exceeds every score outside s.
private def TopSet {ι : Type*} (g : ι → M → ℝ) (s : Finset ι) : Set M :=
  {x | ∀ i ∈ s, 0 < g i x ∧ ∀ j ∉ s, g j x < g i x}

private theorem isOpen_topSet {ι : Type*} {g : ι → M → ℝ}
    (hg : ∀ i, Continuous (g i)) {f : ι → M → ℝ}
    (hl : LocallyFinite fun i => Function.support (f i))
    (hn : ∀ i x, f i x = 0 → g i x ≤ 0) (s : Finset ι) :
    IsOpen (TopSet g s) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨V, hV, hfin⟩ := hl x
  let t := hfin.toFinset
  have hpos : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, 0 < g i y :=
    (s.eventually_all.2 fun i hi => continuousAt_const.eventually_lt (hg i).continuousAt (hx i hi).1)
  have hcmp : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ∀ j ∈ t \ s, g j y < g i y :=
    s.eventually_all.2 fun i hi => (t \ s).eventually_all.2 fun j hj =>
      (hg j).continuousAt.eventually_lt (hg i).continuousAt ((hx i hi).2 j (Finset.mem_sdiff.1 hj).2)
  filter_upwards [hV, hpos, hcmp] with y hy hp hc i hi
  refine ⟨hp i hi, fun j hj => ?_⟩
  by_cases ht : j ∈ t
  · exact hc i hi j (Finset.mem_sdiff.2 ⟨ht, hj⟩)
  · have hz : f j y = 0 := by
      by_contra h
      exact ht (hfin.mem_toFinset.2 ⟨y, h, hy⟩)
    exact (hn j y hz).trans_lt (hp i hi)

omit [TopologicalSpace M] in
private theorem topSet_unique {ι : Type*} {g : ι → M → ℝ} {x : M} {s t : Finset ι}
    (hc : s.card = t.card) (hs : x ∈ TopSet g s) (ht : x ∈ TopSet g t) : s = t := by
  classical
  by_contra hne
  have hst : ¬ s ⊆ t := fun h => hne (Finset.eq_of_subset_of_card_le h hc.ge)
  have hts : ¬ t ⊆ s := fun h => hne (Finset.eq_of_subset_of_card_le h hc.le).symm
  obtain ⟨i, hi, hit⟩ := Finset.not_subset.1 hst
  obtain ⟨j, hj, hjs⟩ := Finset.not_subset.1 hts
  exact (lt_asymm ((hs i hi).2 j hjs) ((ht j hj).2 i hit))

private theorem bounded_trivializing_cover [T2Space M] [SigmaCompactSpace M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (ι : Type uM) (V : ι → Set M) (c : ι → Fin (finrank ℝ E + 2)) (b : ι → M),
      (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧ (∀ i, V i ⊆ U (b i)) ∧
      (∀ {i j x}, c i = c j → x ∈ V i → x ∈ V j → i = j) := by
  classical
  obtain ⟨ι, f, hf⟩ := SmoothBumpCovering.exists_isSubordinate I isClosed_univ (fun x _ => hU x)
  have : Countable ι := Set.countable_univ_iff.mp
    (f.locallyFinite.countable_univ fun i => (f i).nonempty_support)
  obtain ⟨a, ha⟩ := generic_shifts (I := I) (fun i => f i) (fun i => (f i).contMDiff)
  let g (i : ι) (x : M) := 2 * Real.pi * f i x - (Real.pi + Real.arctan (a i))
  have hn i x (h : f i x = 0) : g i x ≤ 0 := by
    have := Real.neg_pi_div_two_lt_arctan (a i)
    have := Real.pi_pos
    simp only [g, h, mul_zero]
    linarith
  let J := {s : Finset ι // s.Nonempty ∧ s.card < finrank ℝ E + 2}
  refine ⟨J, fun s => TopSet g s.1, fun s => ⟨s.1.card, s.2.2⟩,
    fun s => f.c s.2.1.choose, ?_, ?_, ?_, ?_⟩
  · intro s
    apply isOpen_topSet (fun i => ?_) f.locallyFinite hn
    exact (continuous_const.mul (f i).continuous).sub continuous_const
  · intro x
    let t := (f.point_finite x).toFinset
    let i := f.ind x trivial
    have hi : i ∈ t := by simpa [t] using (f.mem_support_ind x trivial)
    have hip : 0 < g i x := by
      have := Real.arctan_lt_pi_div_two (a i)
      have := Real.pi_pos
      have hfi : f i x = 1 := f.apply_ind x trivial
      simp only [g, hfi, mul_one]
      linarith
    obtain ⟨j, hj, hjm⟩ := t.exists_max_image (g · x) ⟨i, hi⟩
    have hjp := hip.trans_le (hjm i hi)
    -- Take all the maximizers. Their cardinality gives the color.
    let s := t.filter fun k => g k x = g j x
    have hsn : s.Nonempty := ⟨j, Finset.mem_filter.2 ⟨hj, rfl⟩⟩
    have hsc : s.card < finrank ℝ E + 2 := by
      by_contra! h
      obtain ⟨q, hqs, hq⟩ := s.exists_subset_card_eq h
      let eq : (↑q : Type _) ≃ Fin (finrank ℝ E + 2) := hq ▸ q.equivFin
      let e := eq.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
      have he (k : Fin (finrank ℝ E + 2)) : g (e k) x = g j x :=
        (Finset.mem_filter.1 (hqs (eq.symm k).2)).2
      exact ha x e fun k => (he k.succ).trans (he 0).symm
    refine ⟨⟨s, hsn, hsc⟩, fun k hk => ?_⟩
    have he := (Finset.mem_filter.1 hk).2
    refine ⟨he ▸ hjp, fun l hl => ?_⟩
    rw [he]
    by_cases hlt : l ∈ t
    · exact lt_of_le_of_ne (hjm l hlt) (fun h => hl (Finset.mem_filter.2 ⟨hlt, h⟩))
    · exact (hn l x (by simpa [t] using hlt)).trans_lt hjp
  · intro s x hx
    apply hf.support_subset s.2.1.choose
    by_contra hz
    exact (not_lt_of_ge (hn _ _ (notMem_support.1 hz))) (hx _ s.2.1.choose_spec).1
  · intro s t x hc hs ht
    exact Subtype.ext (topSet_unique (congrArg Fin.val hc) hs ht)

end MO349165

open Bundle Filter Function InnerProductSpace Module Set Topology
open scoped ContDiff Manifold Bundle InnerProductSpace BigOperators
noncomputable section

namespace MO349165

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I] in
private theorem smooth_local_orthonormal_frame {k : ℕ} {U : Set M}
    {s : Fin k → (x : M) → V x} (hs : IsLocalFrameOn I F ∞ s U) :
    ∃ r : Fin k → (x : M) → V x,
      (∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun x => TotalSpace.mk' F x (r i x)) U) ∧
      (∀ x ∈ U, ∃ B : OrthonormalBasis (Fin k) ℝ (V x), ∀ i, B i = r i x) := by
  classical
  let u (i : Fin k) (x : M) := gramSchmidt ℝ (fun j => s j x) i
  have hn (x) (hx : x ∈ U) (i) : u i x ≠ 0 :=
    gramSchmidt_ne_zero _ (hs.linearIndependent hx)
  have hu (i : Fin k) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (u i)) U := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hterm (j : Fin k) (hj : j ∈ Finset.Iio i) :
          ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
            (T% (fun x => (inner ℝ (u j x) (s i x) / inner ℝ (u j x) (u j x)) • u j x)) U := by
        have hj' := ih j (Finset.mem_Iio.1 hj)
        refine ((hj'.inner_bundle (hs.contMDiffOn i)).div₀ (hj'.inner_bundle hj') ?_).smul_section hj'
        intro x hx
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero _ (norm_ne_zero_iff.2 (hn x hx j))
      refine ((hs.contMDiffOn i).sub_section (ContMDiffOn.sum_section hterm)).congr ?_
      intro x hx
      congr 1
      change u i x = s i x - _
      have hg : s i x = u i x + ∑ j ∈ Finset.Iio i,
          (inner ℝ (u j x) (s i x) / inner ℝ (u j x) (u j x)) • u j x := by
        simpa only [u, real_inner_self_eq_norm_sq, RCLike.ofReal_real_eq_id, id_eq]
          using gramSchmidt_def'' ℝ (fun j => s j x) i
      rw [hg, add_sub_cancel_right]
  let r (i : Fin k) (x : M) := gramSchmidtNormed ℝ (fun j => s j x) i
  refine ⟨r, fun i x hx => ?_, fun x hx => ?_⟩
  · have hinner := (hu i).inner_bundle (hu i) x hx
    have hpos : 0 < inner ℝ (u i x) (u i x) := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 (hn x hx i)) _
    have hsqrt : ContMDiffWithinAt I 𝓘(ℝ) ∞
        (fun y => Real.sqrt (inner ℝ (u i y) (u i y))) U x :=
      (Real.contDiffAt_sqrt hpos.ne').comp_contMDiffWithinAt (f := fun y => inner ℝ (u i y) (u i y)) hinner
    have hh := (hsqrt.inv₀ (Real.sqrt_ne_zero'.2 hpos)).smul_section (hu i x hx)
    have heq (y : M) : r i y =
        ((fun z => (Real.sqrt (inner ℝ (u i z) (u i z)))⁻¹) • u i) y := by
      change (‖u i y‖ : ℝ)⁻¹ • u i y = (Real.sqrt (inner ℝ (u i y) (u i y)))⁻¹ • u i y
      rw [norm_eq_sqrt_real_inner]
    exact hh.congr (fun y _ => congrArg (TotalSpace.mk' F y) (heq y))
      (congrArg (TotalSpace.mk' F x) (heq x))
  · have ho : Orthonormal ℝ (fun i => r i x) :=
      gramSchmidtNormed_orthonormal (hs.linearIndependent hx)
    have hsp : ⊤ ≤ Submodule.span ℝ (range (fun i => r i x)) := by
      change ⊤ ≤ Submodule.span ℝ (range (gramSchmidtNormed ℝ (fun i => s i x)))
      rw [span_gramSchmidtNormed_range, span_gramSchmidt]
      exact hs.generating hx
    exact ⟨OrthonormalBasis.mk ho hsp, fun i => by simp⟩

private theorem square_partition [T2Space M] [SigmaCompactSpace M] {C : Type*} [Fintype C]
    (U : C → Set M) (hU : ∀ c, IsOpen (U c)) (hcov : ∀ x : M, ∃ c, x ∈ U c) :
    ∃ w : C → M → ℝ, (∀ c, ContMDiff I 𝓘(ℝ) ∞ (w c)) ∧
      (∀ c, tsupport (w c) ⊆ U c) ∧ (∀ x, ∑ c, w c x ^ 2 = 1) := by
  classical
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU
    (fun x _ => mem_iUnion.2 (hcov x))
  let d (x : M) := ∑ c, p c x ^ 2
  have hd (x : M) : 0 < d x := by
    obtain ⟨c, hc⟩ := p.exists_pos_of_mem (mem_univ x)
    exact Finset.sum_pos' (fun a _ => sq_nonneg (p a x)) ⟨c, Finset.mem_univ _, pow_pos hc _⟩
  have hds : ContMDiff I 𝓘(ℝ) ∞ d :=
    contMDiff_finsetSum fun c _ => (p c).contMDiff.pow 2
  let w (c : C) (x : M) := p c x / Real.sqrt (d x)
  refine ⟨w, fun c x => ?_, fun c => ?_, fun x => ?_⟩
  · have hh := (Real.contDiffAt_sqrt (hd x).ne').comp_contMDiffAt (hds x)
    exact (p c).contMDiff.contMDiffAt.div₀ hh (Real.sqrt_ne_zero'.2 (hd x))
  · apply (closure_mono ?_).trans (hp c)
    intro x hx
    exact fun hz => hx (by simp [w, hz])
  · simp only [w, div_pow, ← Finset.sum_div, Real.sq_sqrt (hd x).le]
    exact div_self (hd x).ne'

set_option maxHeartbeats 1000000 in
private theorem embedding_from_cover [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F]
    {ι C : Type*} [Fintype C] (S : ι → Set M) (c : ι → C) (b : ι → M)
    (hSo : ∀ i, IsOpen (S i)) (hcov : ∀ x, ∃ i, x ∈ S i)
    (hsub : ∀ i, S i ⊆ (trivializationAt F V (b i)).baseSet)
    (hdis : ∀ {i j x}, c i = c j → x ∈ S i → x ∈ S j → i = j) :
    ∃ (n : ℕ) (A : ∀ x : M, V x →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun p : TotalSpace F V => A p.proj p.2) ∧
      ∀ (x : M) (v w : V x), inner ℝ (A x v) (A x w) = inner ℝ v w := by
  classical
  let k := finrank ℝ F
  let m := Module.finBasis ℝ F
  have hframe (i : ι) := (trivializationAt F V (b i)).isLocalFrameOn_localFrame_baseSet I ∞ m
  choose r hr hrB using fun i => smooth_local_orthonormal_frame ((hframe i).mono (hsub i))
  -- The open sets of one color are disjoint, so their frames glue on the union.
  let U (j : C) : Set M := ⋃ (i : ι) (_ : c i = j), S i
  have hU (j : C) : IsOpen (U j) := isOpen_iUnion fun i => isOpen_iUnion fun _ => hSo i
  have hUcov (x : M) : ∃ j, x ∈ U j := by
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨c i, mem_iUnion₂.2 ⟨i, rfl, hi⟩⟩
  obtain ⟨w, hw, hwU, hw2⟩ := square_partition (I := I) U hU hUcov
  have hindex {j : C} {x : M} (hx : x ∈ U j) : ∃ i, c i = j ∧ x ∈ S i := by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨i, hi, hx⟩
  let R (j : C) (l : Fin k) (x : M) : V x :=
    if hx : x ∈ U j then r (hindex hx).choose l x else 0
  have hR (i : ι) (l : Fin k) {x : M} (hx : x ∈ S i) : R (c i) l x = r i l x := by
    have hxU : x ∈ U (c i) := mem_iUnion₂.2 ⟨i, rfl, hx⟩
    simp only [R, dif_pos hxU]
    exact congrArg (fun i' => r i' l x) (hdis (hindex hxU).choose_spec.1 (hindex hxU).choose_spec.2 hx)
  have hRs (j : C) (l : Fin k) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (R j l)) (U j) := by
    intro x hx
    obtain ⟨i, rfl, hi⟩ := hindex hx
    apply ContMDiffAt.contMDiffWithinAt
    refine ((hr i l x hi).contMDiffAt ((hSo i).mem_nhds hi)).congr_of_eventuallyEq ?_
    filter_upwards [(hSo i).mem_nhds hi] with y hy
    simp only [hR i l hy]
  let W (j : C) (l : Fin k) (x : M) : V x := w j x • R j l x
  have hWs (j : C) (l : Fin k) : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (W j l)) :=
    (hw j).contMDiffOn.smul_section_of_tsupport (hU j) (hwU j) (hRs j l)
  have hblock (j : C) (x : M) (v z : V x) :
      ∑ l : Fin k, inner ℝ (W j l x) v * inner ℝ (W j l x) z =
        w j x ^ 2 * inner ℝ v z := by
    by_cases hx : x ∈ U j
    · obtain ⟨i, rfl, hi⟩ := hindex hx
      obtain ⟨B, hB⟩ := hrB i x hi
      simp only [W, hR i _ hi, ← hB, real_inner_smul_left]
      calc
        _ = ∑ l : Fin k, w (c i) x ^ 2 * (inner ℝ v (B l) * inner ℝ (B l) z) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [real_inner_comm v (B l)]
          ring
        _ = _ := by rw [← Finset.mul_sum, B.sum_inner_mul_inner]
    · have hz : w j x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hwU j h))
      simp [W, hz]
  let P := C × Fin k
  let n := Fintype.card P
  let e : Fin n ≃ P := (Fintype.equivFin P).symm
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let A (x : M) : V x →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.toLinearEquiv.toLinearMap.comp
      (LinearMap.pi fun i => (innerSL ℝ (W (e i).1 (e i).2 x)).toLinearMap)
  have hA (x : M) (v : V x) (i : Fin n) :
      A x v i = inner ℝ (W (e i).1 (e i).2 x) v := rfl
  refine ⟨n, A, ?_, fun x v z => ?_⟩
  · have hp : ContMDiff (I.prod 𝓘(ℝ, F)) I ∞ (π F V) := contMDiff_proj V
    have hid : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun p : TotalSpace F V => TotalSpace.mk' F p.proj p.2) := contMDiff_id
    have hcoords : ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : TotalSpace F V => fun i => inner ℝ (W (e i).1 (e i).2 p.proj) p.2) :=
      contMDiff_pi_space.2 fun i => ((hWs _ _).comp hp).inner_bundle hid
    exact L.contDiff.comp_contMDiff hcoords
  · simp only [PiLp.inner_apply, hA, Real.inner_apply]
    calc
      _ = ∑ p : P, inner ℝ (W p.1 p.2 x) v * inner ℝ (W p.1 p.2 x) z :=
        e.sum_comp (fun p : P => inner ℝ (W p.1 p.2 x) v * inner ℝ (W p.1 p.2 x) z)
      _ = ∑ j : C, w j x ^ 2 * inner ℝ v z := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun j _ => hblock j x v z
      _ = inner ℝ v z := by rw [← Finset.sum_mul, hw2 x, one_mul]

end MO349165

open Bundle Filter Set Topology
open scoped ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_349165.main := by
  intro D _ _ _ M _ _ _ _ _ F _ _ _ V _ _ _ _ _ _ _
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace D M
  let U (x : M) := (trivializationAt F V x).baseSet
  have hU (x : M) : U x ∈ 𝓝 x :=
    (trivializationAt F V x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x)
  obtain ⟨ι, S, c, b, hSo, hcov, hsub, hdis⟩ :=
    MO349165.bounded_trivializing_cover 𝓘(ℝ, D) U hU
  exact MO349165.embedding_from_cover S c b hSo hcov hsub hdis
