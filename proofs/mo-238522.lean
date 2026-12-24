import OMAStatements.S_mo_238522

/-
Crux. For every Hausdorff locally compact topological group G, equip its
center Z with a Borel measurable space and let η be any Haar measure on Z.
For every compact K, C ⊆ G and every real δ > 0, there exist a real
continuous compactly supported h on G and a real a > 0 such that
0 ≤ h(x) ≤ 1 for every x ∈ G and, for every x ∈ K and g ∈ C,
  a ≤ ∫ z : Z, h(xz) h(gxz) dη(z) ≤ (1 + δ) a.
The finite covering of a compact square by translates gives polynomial
growth on the abelian center. A compact set with small relative growth
then controls both integrals in the estimate.
-/

open Set Filter MeasureTheory Measure
open scoped Pointwise ENNReal BigOperators Topology ComplexConjugate
open OMA.S_mo_238522

private instance : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

private noncomputable def growthBox {A : Type*} [CommGroup A] [DecidableEq A] (s : Finset A) (n : ℕ) :
    Finset A :=
  ∏ a ∈ s, (Finset.range (n + 1)).image (fun i => a ^ i)

private lemma growthBox_mono {A : Type*} [CommGroup A] [DecidableEq A] (s : Finset A) (n : ℕ) :
    growthBox s n ⊆ growthBox s (n + 1) := by
  induction s using Finset.induction_on with
  | empty => simp [growthBox]
  | @insert a s ha ih =>
    simp only [growthBox, Finset.prod_insert ha] at *
    exact Finset.mul_subset_mul (Finset.image_subset_image (Finset.range_mono (by omega))) ih

private lemma one_mem_growthBox {A : Type*} [CommGroup A] [DecidableEq A] (s : Finset A) (n : ℕ) :
    1 ∈ growthBox s n := by
  induction s using Finset.induction_on with
  | empty => simp [growthBox]
  | @insert a s ha ih =>
    simp only [growthBox, Finset.prod_insert ha] at *
    exact Finset.mem_mul.mpr ⟨1, Finset.mem_image.mpr ⟨0, by simp, pow_zero a⟩, 1, ih,
      one_mul _⟩

private lemma pow_subset_growthBox {A : Type*} [CommGroup A] [DecidableEq A] (s : Finset A) (n : ℕ) :
    s ^ n ⊆ growthBox s n := by
  induction n with
  | zero => simpa using one_mem_growthBox s 0
  | succ n ih =>
    rw [pow_succ']
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    have hb := ih hy
    unfold growthBox at hb ⊢
    rw [← Finset.insert_erase ha, Finset.prod_insert (Finset.notMem_erase a s)] at hb ⊢
    obtain ⟨b, hbm, c, hcm, hbc⟩ := Finset.mem_mul.mp hb
    obtain ⟨i, hi, hib⟩ := Finset.mem_image.mp hbm
    rw [← hbc, ← hib]
    refine Finset.mem_mul.mpr ⟨a ^ (i+1), Finset.mem_image.mpr ⟨i+1, ?_, rfl⟩, c,
      growthBox_mono (s.erase a) n hcm, ?_⟩
    · simp only [Finset.mem_range] at hi ⊢
      omega
    · rw [pow_succ', mul_assoc]

private lemma card_growthBox {A : Type*} [CommGroup A] [DecidableEq A] (s : Finset A) (n : ℕ) :
    (growthBox s n).card ≤ (n + 1) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [growthBox]
  | @insert a s ha ih =>
    simp only [growthBox, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ'] at *
    exact Finset.card_mul_le.trans (Nat.mul_le_mul
      ((Finset.card_image_le).trans_eq (Finset.card_range _)) ih)

private lemma measure_finset_mul_le {A : Type*} [Group A] [MeasurableSpace A]
    [MeasurableMul A] (η : Measure A) [IsMulLeftInvariant η] (s : Finset A) (K : Set A) :
    η ((s : Set A) * K) ≤ s.card * η K := by
  classical
  rw [← iUnion_mul_left_image]
  change η (⋃ a ∈ s, a • K) ≤ _
  calc
    _ ≤ ∑ a ∈ s, η (a • K) := measure_biUnion_finset_le _ _
    _ = _ := by simp

private lemma compact_folner {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (η : Measure A) [IsHaarMeasure η]
    (D : Set A) (hD : IsCompact D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ F : Set A, IsCompact F ∧ 0 < η.real F ∧ η.real (D * F) ≤ (1 + δ) * η.real F := by
  classical
  obtain ⟨K₀, hK₀, hN₀⟩ := exists_compact_mem_nhds (1 : A)
  let K := D ∪ K₀
  have hK : IsCompact K := hD.union hK₀
  have hN : K ∈ 𝓝 (1 : A) := mem_of_superset hN₀ subset_union_right
  have h1 : (1 : A) ∈ K := mem_of_mem_nhds hN
  have hKpos : 0 < η.real K := by
    rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨(isOpen_interior.measure_pos η ⟨1, mem_interior_iff_mem_nhds.mpr hN⟩).trans_le
      (measure_mono interior_subset), hK.measure_lt_top⟩
  obtain ⟨S, _, hS⟩ := (hK.mul hK).elim_nhds_subcover (fun a : A => a • K)
    (fun a _ => by simpa using smul_mem_nhds_smul a hN)
  have hsq : K ^ 2 ⊆ (S : Set A) * K := by
    rw [pow_two]
    conv_rhs => rw [← iUnion_mul_left_image]
    exact hS
  have hpow (n : ℕ) : IsCompact (K ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact isCompact_singleton
    | succ n ih => rw [pow_succ]; exact ih.mul hK
  let m (n : ℕ) : ℝ := η.real (K ^ (n + 1))
  have hmp : ∀ n, 0 < m n := by
    intro n
    exact hKpos.trans_le (measureReal_mono (Set.subset_pow h1 (by omega)) (hpow _).measure_ne_top)
  have upper (n : ℕ) : m n ≤ (n + 1 : ℝ) ^ S.card * η.real K := by
    have hsub : K ^ (n + 1) ⊆ (growthBox S n : Set A) * K := calc
      _ ⊆ ((S : Set A) ^ n) * K := by
        simpa only [Nat.add_sub_cancel] using Set.pow_subset_pow_mul_of_sq_subset_mul hsq
          (n := n + 1) (by omega)
      _ ⊆ _ := Set.mul_subset_mul_right (by
        rw [← Finset.coe_pow]
        exact pow_subset_growthBox S n)
    have hbound : η (K ^ (n + 1)) ≤ ((growthBox S n).card : ℝ≥0∞) * η K :=
      (measure_mono hsub).trans (measure_finset_mul_le η (growthBox S n) K)
    calc
      m n ≤ (growthBox S n).card * η.real K := by
        rw [Measure.real_def, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK.measure_ne_top) hbound
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_growthBox S n) measureReal_nonneg
  by_contra! hn
  have hg (n : ℕ) : (1 + δ) ^ n * η.real K ≤ m n := by
    induction n with
    | zero => simp [m]
    | succ n ih =>
      have h := hn (K ^ (n + 1)) (hpow _) (hmp n)
      have hh : η.real (D * K ^ (n + 1)) ≤ m (n + 1) := by
        apply measureReal_mono _ (hpow _).measure_ne_top
        rw [pow_succ' K (n + 1)]
        exact Set.mul_subset_mul_right subset_union_left
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + δ by positivity)).trans
        (h.le.trans hh)
  have hbase : 1 < 1 + δ := by linarith
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) S.card hbase).bound
    (show 0 < (1 / (2 * (1 + δ)) : ℝ) by positivity)
  obtain ⟨n, hn'⟩ := eventually_atTop.1 hl
  have ht := hn' (n + 1) (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), pow_succ] at ht
  push_cast at ht
  have ht' : (n + 1 : ℝ) ^ S.card ≤ (1 + δ) ^ n / 2 := by
    have hpos : 0 < 2 * (1 + δ) := by positivity
    rw [one_div, inv_mul_eq_div] at ht
    convert ht using 1
    field_simp
  have hh := (hg n).trans ((upper n).trans (mul_le_mul_of_nonneg_right ht' hKpos.le))
  have hpos : 0 < (1 + δ) ^ n * η.real K := by positivity
  linarith only [hh, hpos, show (1 + δ) ^ n / 2 * η.real K =
    ((1 + δ) ^ n * η.real K) / 2 by ring]

section Central

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]

private lemma centerClosed : IsClosed (Subgroup.center G : Set G) := by
  change IsClosed (Set.center G)
  convert Set.isClosed_centralizer (Set.univ : Set G) using 1
  ext x
  simp [Set.mem_center_iff, Set.mem_centralizer_iff]

private lemma centerSES : TopologicalGroup.IsSES (Subgroup.center G).subtype
    (QuotientGroup.mk' (Subgroup.center G)) :=
  TopologicalGroup.IsSES.ofClosedSubgroup _ centerClosed

private lemma compact_lift (A : Set (G ⧸ Subgroup.center G)) (hA : IsCompact A) :
    ∃ K : Set G, IsCompact K ∧ A ⊆ QuotientGroup.mk '' K := by
  classical
  let q := QuotientGroup.mk' (Subgroup.center G)
  choose x hx using (centerSES (G := G)).isOpenQuotientMap.surjective
  choose V hV hNV using (fun a => exists_compact_mem_nhds (x a))
  let U (a : G ⧸ Subgroup.center G) := q '' interior (V a)
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U
    (fun a => (centerSES (G := G)).isOpenQuotientMap.isOpenMap _ isOpen_interior)
    (fun a _ => mem_iUnion.mpr ⟨a, x a, mem_interior_iff_mem_nhds.mpr (hNV a), hx a⟩)
  refine ⟨⋃ a ∈ s, V a, s.isCompact_biUnion (fun a _ => hV a), ?_⟩
  intro a ha
  obtain ⟨b, hb, y, hy, hyq⟩ := mem_iUnion₂.mp (hs ha)
  exact ⟨y, mem_iUnion₂.mpr ⟨b, hb, interior_subset hy⟩, hyq⟩

private def centralCutProduct (h : CompactlySupportedContinuousMap G ℝ) (g : G) :
    CompactlySupportedContinuousMap G ℝ :=
  h * h.comp (Homeomorph.mulLeft g).toCocompactMap

private lemma centralCutProduct_apply (h : CompactlySupportedContinuousMap G ℝ) (g x : G) :
    centralCutProduct h g x = h x * h (g * x) := rfl

variable [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]

private lemma central_cutoff (η : Measure (Subgroup.center G)) [IsHaarMeasure η]
    (K C : Set G) (hK : IsCompact K) (hC : IsCompact C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (h : CompactlySupportedContinuousMap G ℝ) (a : ℝ), 0 < a ∧
      (∀ x : G, 0 ≤ h x ∧ h x ≤ 1) ∧
      ∀ x ∈ K, ∀ g ∈ C,
        a ≤ ∫ z : Subgroup.center G, h (x * (z : G)) * h (g * (x * (z : G))) ∂η ∧
        (∫ z : Subgroup.center G, h (x * (z : G)) * h (g * (x * (z : G))) ∂η) ≤ (1 + δ) * a := by
  let L := K ∪ C * K
  have hL : IsCompact L := hK.union (hC.mul hK)
  obtain ⟨V, hV, hNV⟩ := exists_compact_mem_nhds (1 : G)
  let U := interior V
  have hU1 : (1 : G) ∈ U := mem_interior_iff_mem_nhds.mpr hNV
  let D : Set (Subgroup.center G) := Subtype.val ⁻¹' (K⁻¹ * (V * L))
  have hD : IsCompact D :=
    (centerSES (G := G)).isClosedEmbedding.isCompact_preimage (hK.inv.mul (hV.mul hL))
  letI : LocallyCompactSpace (Subgroup.center G) :=
    (centerSES (G := G)).isClosedEmbedding.locallyCompactSpace
  letI : CommGroup (Subgroup.center G) := { (inferInstance : Group (Subgroup.center G)) with
    mul_comm := fun a b => Subtype.ext (IsMulCentral.comm a.property (b : G)).eq }
  obtain ⟨F, hF, ha, hFbound⟩ := compact_folner η D hD δ hδ
  let I : Set G := Subtype.val '' F
  have hI : IsCompact I := hF.image continuous_subtype_val
  have hop : IsOpen ((U * L) * I) :=
    (isOpen_interior.mul_right (t := L)).mul_right
  have hin : L * I ⊆ (U * L) * I := by
    apply Set.mul_subset_mul_right
    intro x hx
    exact Set.mem_mul.mpr ⟨1, hU1, x, hx, one_mul _⟩
  obtain ⟨h, hOne, hSupport, hSub, hr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (hL.mul hI) hop hin
  refine ⟨⟨h, hSupport⟩, η.real F, ha, hr, ?_⟩
  intro x hx g hg
  let p (z : Subgroup.center G) := h (x * (z : G)) * h (g * (x * (z : G)))
  have hp : Integrable p η :=
    ((centerSES (G := G)).pullback (centralCutProduct ⟨h, hSupport⟩ g) x).integrable
  have hp₀ z : 0 ≤ p z := mul_nonneg (hr _).1 (hr _).1
  have hp₁ z : p z ≤ 1 := mul_le_one₀ (hr _).2 (hr _).1 (hr _).2
  have hone z (hz : z ∈ F) : p z = 1 := by
    have hzI : (z : G) ∈ I := mem_image_of_mem _ hz
    have hfirst : x * (z : G) ∈ L * I := Set.mul_mem_mul (Or.inl hx) hzI
    have hsecond : g * (x * (z : G)) ∈ L * I := by
      rw [← mul_assoc]
      exact Set.mul_mem_mul (Or.inr (Set.mul_mem_mul hg hx)) hzI
    change h _ * h _ = _
    rw [show h _ = 1 from hOne hfirst, show h _ = 1 from hOne hsecond, one_mul]
  have hzero z (hz : z ∉ D * F) : p z = 0 := by
    suffices ht : h (x * (z : G)) = 0 by simp [p, ht]
    by_contra hn
    obtain ⟨y, hy, _, ⟨t, ht, rfl⟩, hyz⟩ := Set.mem_mul.mp
      (hSub (subset_tsupport _ hn))
    let w : Subgroup.center G := z * t⁻¹
    have hw : w ∈ D := by
      have hh : (w : G) = x⁻¹ * y := by
        change (z : G) * (t : G)⁻¹ = _
        calc
          _ = x⁻¹ * ((x * (z : G)) * (t : G)⁻¹) := by group
          _ = x⁻¹ * y := by rw [← hyz]; group
      change (w : G) ∈ K⁻¹ * (V * L)
      rw [hh]
      exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hx)
        (Set.mul_subset_mul_right interior_subset hy)
    exact hz (Set.mem_mul.mpr ⟨w, hw, t, ht, by simp [w]⟩)
  change η.real F ≤ (∫ z, p z ∂η) ∧ (∫ z, p z ∂η) ≤ _
  constructor
  · have hi : Integrable (F.indicator fun _ => (1 : ℝ)) η :=
      (integrable_indicator_iff hF.isClosed.measurableSet).2 (integrableOn_const hF.measure_ne_top)
    have hh := integral_mono hi hp (fun z => by
      by_cases hz : z ∈ F
      · simp [indicator_of_mem hz, hone z hz]
      · simpa [indicator_of_notMem hz] using hp₀ z)
    rwa [integral_indicator hF.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_one] at hh
  · have hc : IsCompact (D * F) := hD.mul hF
    have hi : Integrable ((D * F).indicator fun _ => (1 : ℝ)) η :=
      (integrable_indicator_iff hc.isClosed.measurableSet).2 (integrableOn_const hc.measure_ne_top)
    have hh := integral_mono hp hi (fun z => by
      by_cases hz : z ∈ D * F
      · simpa [indicator_of_mem hz] using hp₁ z
      · simp [indicator_of_notMem hz, hzero z hz])
    rw [integral_indicator hc.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_one] at hh
    exact hh.trans hFbound

end Central

section Schur

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

private lemma commuting_injective (π : G →* (H ≃ₗᵢ[ℂ] H)) (hπ : IsIrreducible π)
    (B : H →L[ℂ] H) (hB : B ≠ 0)
    (hComm : ∀ g, Commute B (π g).toContinuousLinearEquiv.toContinuousLinearMap) :
    Function.Injective B := by
  apply LinearMap.ker_eq_bot.mp
  have hinv (g : G) (x : H) (hx : x ∈ B.toLinearMap.ker) :
      π g x ∈ B.toLinearMap.ker := by
    change B x = 0 at hx
    change B (π g x) = 0
    have hh := congrArg (fun T : H →L[ℂ] H => T x) (hComm g).eq
    change B (π g x) = π g (B x) at hh
    rw [hh, hx, map_zero]
  rcases hπ.2 B.toLinearMap.ker B.isClosed_ker hinv with h | h
  · exact h
  · exfalso
    apply hB
    ext x
    have hx : x ∈ B.toLinearMap.ker := by simp [h]
    exact hx

private lemma schur_selfAdjoint (π : G →* (H ≃ₗᵢ[ℂ] H)) (hπ : IsIrreducible π)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hComm : ∀ g, Commute A (π g).toContinuousLinearEquiv.toContinuousLinearMap) :
    ∃ r : ℝ, A = algebraMap ℝ (H →L[ℂ] H) r := by
  letI : Nontrivial H := hπ.1
  obtain ⟨r, hr⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA
  have hs (x y : ℝ) (hx : x ∈ spectrum ℝ A) (hy : y ∈ spectrum ℝ A) :
      ¬ x < y := by
    intro hxy
    let t : ℝ := (x + y) / 2
    have ht₁ : x < t := by dsimp [t]; linarith
    have ht₂ : t < y := by dsimp [t]; linarith
    let f (s : ℝ) := max (t - s) 0
    let k (s : ℝ) := max (s - t) 0
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hk : Continuous k := by dsimp [k]; fun_prop
    have hfc : cfc f A ≠ 0 := by
      intro h
      have he := eqOn_of_cfc_eq_cfc (h.trans (cfc_const_zero ℝ A).symm)
        hf.continuousOn continuous_const.continuousOn hA hx
      simpa [f, max_eq_left (sub_nonneg.mpr ht₁.le), sub_ne_zero.mpr ht₁.ne'] using he
    have hinj := commuting_injective π hπ (cfc f A) hfc
      (fun g => hA.commute_cfc (hComm g) f)
    have hkc : cfc k A ≠ 0 := by
      intro h
      have he := eqOn_of_cfc_eq_cfc (h.trans (cfc_const_zero ℝ A).symm)
        hk.continuousOn continuous_const.continuousOn hA hy
      simpa [k, max_eq_left (sub_nonneg.mpr ht₂.le), sub_ne_zero.mpr ht₂.ne'] using he
    have hprod : cfc f A * cfc k A = 0 := by
      rw [← cfc_mul f k A hf.continuousOn hk.continuousOn, ← cfc_const_zero ℝ A]
      apply cfc_congr
      intro s _
      rcases le_total s t with hst | hts
      · simp [f, k, max_eq_right (sub_nonpos.mpr hst)]
      · simp [f, k, max_eq_right (sub_nonpos.mpr hts)]
    apply hkc
    ext z
    apply hinj
    have hz := congrArg (fun T : H →L[ℂ] H => T z) hprod
    change cfc f A (cfc k A z) = 0 at hz
    simpa only [ContinuousLinearMap.zero_apply, map_zero] using hz
  refine ⟨r, ?_⟩
  rw [← cfc_id ℝ A hA, ← cfc_const r A hA]
  apply cfc_congr
  intro x hx
  exact (not_lt.mp (hs r x hr hx)).antisymm (not_lt.mp (hs x r hx hr))

end Schur

section RegularCoeff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsMulRightInvariant μ]

private lemma rightTranslate_toLp_inner (f : G → ℂ) (hf : MemLp f 2 μ) (g : G) :
    inner ℂ (hf.toLp f) (rightTranslate μ g (hf.toLp f)) =
      ∫ x, conj (f x) * f (x * g) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have h1 := hf.coeFn_toLp
  have h2 := Lp.coeFn_compMeasurePreserving (hf.toLp f) (measurePreserving_mul_right μ g)
  have h3 := (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae h1
  filter_upwards [h1, h2, h3] with x h1x h2x h3x
  change inner ℂ (hf.toLp f x) (rightTranslate μ g (hf.toLp f) x) = _
  rw [h1x, show rightTranslate μ g (hf.toLp f) x = hf.toLp f (x * g) from h2x, h3x]
  rw [RCLike.inner_apply, mul_comm]

private lemma normalize_regular (ψ : Lp ℂ 2 μ) (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (C : Set G) (b : G → ℂ) (hb1 : b 1 = 1) (hb : ∀ g, ‖b g‖ ≤ 1)
    (h : ∀ g ∈ insert 1 C,
      ‖inner ℂ ψ (rightTranslate μ g ψ) - (c : ℂ) * b g‖ ≤ min (ε / 8) (1 / 4) * c) :
    ∃ φ : Lp ℂ 2 μ, ‖φ‖ = 1 ∧
      ∀ g ∈ C, ‖b g - inner ℂ φ (rightTranslate μ g φ)‖ < ε := by
  let δ := min (ε / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  let d := ‖ψ‖ ^ 2
  have hself : rightTranslate μ 1 ψ = ψ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving ψ (measurePreserving_mul_right μ (1 : G))]
      with x hx
    simpa [rightTranslate] using hx
  have hd' : |d - c| ≤ δ * c := by
    have hh := h 1 (mem_insert 1 C)
    rw [hself, hb1, mul_one, inner_self_eq_norm_sq_to_K] at hh
    simpa [d, δ, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real] using hh
  have hdc : c / 2 ≤ d := by
    have h₁ := (abs_le.mp hd').1
    have h₂ : δ * c ≤ (1 / 4) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
    linarith
  have hd : 0 < d := (half_pos hc).trans_le hdc
  have hψ : ‖ψ‖ ≠ 0 := by
    intro hzero
    simp [d, hzero] at hd
  let φ : Lp ℂ 2 μ := ((‖ψ‖ : ℂ)⁻¹) • ψ
  refine ⟨φ, ?_, ?_⟩
  · simp [φ, norm_smul, Complex.norm_real, abs_of_nonneg (norm_nonneg ψ), hψ]
  intro g hg
  have heq : inner ℂ φ (rightTranslate μ g φ) =
      (d : ℂ)⁻¹ * inner ℂ ψ (rightTranslate μ g ψ) := by
    change inner ℂ φ ((Lp.compMeasurePreservingₗᵢ ℂ (fun x : G => x * g)
      (measurePreserving_mul_right μ g)) φ) = _
    rw [show φ = ((‖ψ‖ : ℂ)⁻¹) • ψ by rfl, map_smul, inner_smul_left, inner_smul_right]
    change conj ((‖ψ‖ : ℂ)⁻¹) * (((‖ψ‖ : ℂ)⁻¹) *
      inner ℂ ψ (rightTranslate μ g ψ)) = _
    simp [d, pow_two, mul_inv_rev, mul_assoc]
  let a := inner ℂ ψ (rightTranslate μ g ψ)
  have hmain : ‖(d : ℂ) * b g - a‖ ≤ 2 * δ * c := by
    have h₁ : ‖(d : ℂ) * b g - (c : ℂ) * b g‖ ≤ δ * c := by
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
      simpa using mul_le_mul hd' (hb g) (norm_nonneg _) (mul_nonneg hδ.le hc.le)
    have h₂ : ‖(c : ℂ) * b g - a‖ ≤ δ * c := by
      rw [norm_sub_rev]
      exact h g (mem_insert_of_mem _ hg)
    have ht := dist_triangle ((d : ℂ) * b g) ((c : ℂ) * b g) a
    simp only [dist_eq_norm] at ht
    linarith
  have hεd : 2 * δ * c < ε * d := by
    have h₁ : δ * c ≤ (ε / 8) * c := mul_le_mul_of_nonneg_right (min_le_left _ _) hc.le
    have h₂ := mul_le_mul_of_nonneg_left hdc hε.le
    nlinarith
  rw [heq]
  have hdn : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have he : b g - (d : ℂ)⁻¹ * a = (d : ℂ)⁻¹ * ((d : ℂ) * b g - a) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hdn, one_mul]
  change ‖b g - (d : ℂ)⁻¹ * a‖ < ε
  rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, inv_mul_eq_div]
  exact (div_lt_iff₀ hd).mpr (hmain.trans_lt hεd)

end RegularCoeff

section QuotientCoefficients

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]


private noncomputable def representative : (G ⧸ Subgroup.center G) → G := Function.surjInv (QuotientGroup.mk'_surjective (Subgroup.center G))

private lemma mk_representative (y : (G ⧸ Subgroup.center G)) : (QuotientGroup.mk' (Subgroup.center G)) (representative y) = y :=
  Function.rightInverse_surjInv (QuotientGroup.mk'_surjective (Subgroup.center G)) y

private lemma descend_eval {E : Type*} (f : G → E)
    (hf : ∀ x (z : (Subgroup.center G)), f (x * z) = f x) (x : G) : f (representative ((QuotientGroup.mk' (Subgroup.center G)) x)) = f x := by
  let y := representative ((QuotientGroup.mk' (Subgroup.center G)) x)
  have hy : (QuotientGroup.mk' (Subgroup.center G)) (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, mk_representative]; simp
  let z : (Subgroup.center G) := ⟨x⁻¹ * y, (QuotientGroup.eq_one_iff _).mp hy⟩
  simpa [z, y] using hf x z

variable (π : G →* (H ≃ₗᵢ[ℂ] H)) (v : H)
    (ω : (Subgroup.center G) →* Circle) (hω : ∀ (z : (Subgroup.center G)) (u : H), π (z : G) u = (ω z : ℂ) • u)

private noncomputable def inverseCoeff (u : H) (x : G) : ℂ := inner ℂ v (π x⁻¹ u)

private lemma inverseCoeff_continuous (hp : ∀ u : H, Continuous fun x : G => π x u) (u : H) :
    Continuous (inverseCoeff π v u) :=
  continuous_const.inner ((hp u).comp continuous_inv)

private lemma pi_mul_eval (x y : G) (u : H) : π (x * y) u = π x (π y u) := by
  rw [map_mul]
  rfl

private lemma inverseCoeff_translate (u : H) (g x : G) :
    inverseCoeff π v (π g u) x = inverseCoeff π v u (g⁻¹ * x) := by
  simp only [inverseCoeff, mul_inv_rev, inv_inv, pi_mul_eval]

include ω hω in
private lemma inverseCoeff_center (u : H) (x : G) (z : (Subgroup.center G)) :
    inverseCoeff π v u (x * z) = (ω z⁻¹ : ℂ) * inverseCoeff π v u x := by
  rw [inverseCoeff, mul_inv_rev, pi_mul_eval]
  rw [show (z : G)⁻¹ = (↑(z⁻¹) : G) from rfl, hω, inner_smul_right]
  rfl

private noncomputable def quotientNorm (u : H) (y : (G ⧸ Subgroup.center G)) : ℝ :=
  ‖inverseCoeff π v u (representative y)‖

private noncomputable def quotientPair (u w : H) (y : (G ⧸ Subgroup.center G)) : ℂ :=
  conj (inverseCoeff π v u (representative y)) * inverseCoeff π v w (representative y)

include ω hω in
private lemma quotientNorm_eval (u : H) (x : G) :
    quotientNorm π v u ((QuotientGroup.mk' (Subgroup.center G)) x) = ‖inverseCoeff π v u x‖ := by
  refine descend_eval (fun y => ‖inverseCoeff π v u y‖) ?_ x
  intro y z
  rw [inverseCoeff_center π v ω hω, norm_mul, Circle.norm_coe, one_mul]

include ω hω in
private lemma quotientPair_eval (u w : H) (x : G) :
    quotientPair π v u w ((QuotientGroup.mk' (Subgroup.center G)) x) = conj (inverseCoeff π v u x) * inverseCoeff π v w x := by
  refine descend_eval (fun y => conj (inverseCoeff π v u y) * inverseCoeff π v w y) ?_ x
  intro y z
  rw [inverseCoeff_center π v ω hω, inverseCoeff_center π v ω hω, map_mul]
  have h : conj (ω z⁻¹ : ℂ) * (ω z⁻¹ : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  linear_combination (conj (inverseCoeff π v u y) * inverseCoeff π v w y) * h

include ω hω in
private lemma quotientNorm_continuous (hp : ∀ u : H, Continuous fun x : G => π x u) (u : H) :
    Continuous (quotientNorm π v u) := by
  apply (QuotientGroup.isQuotientMap_mk (Subgroup.center G)).continuous_iff.mpr
  have he : (quotientNorm π v u) ∘ (QuotientGroup.mk : G → (G ⧸ Subgroup.center G)) =
      fun x => ‖inverseCoeff π v u x‖ := funext (quotientNorm_eval π v ω hω u)
  rw [he]
  exact (inverseCoeff_continuous π v hp u).norm

include ω hω in
private lemma quotientPair_continuous (hp : ∀ u : H, Continuous fun x : G => π x u) (u w : H) :
    Continuous (quotientPair π v u w) := by
  apply (QuotientGroup.isQuotientMap_mk (Subgroup.center G)).continuous_iff.mpr
  have he : (quotientPair π v u w) ∘ (QuotientGroup.mk : G → (G ⧸ Subgroup.center G)) =
      fun x => conj (inverseCoeff π v u x) * inverseCoeff π v w x :=
    funext (quotientPair_eval π v ω hω u w)
  rw [he]
  exact (Complex.continuous_conj.comp (inverseCoeff_continuous π v hp u)).mul
    (inverseCoeff_continuous π v hp w)

private lemma inverseCoeff_norm (u : H) (x : G) :
    ‖inverseCoeff π v u x‖ = ‖inner ℂ u (π x v)‖ := by
  rw [inverseCoeff, ← (π x).inner_map_map, ← pi_mul_eval, mul_inv_cancel, map_one]
  change ‖inner ℂ (π x v) u‖ = _
  exact norm_inner_symm _ _

variable [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)] (ν : Measure (G ⧸ Subgroup.center G))

include ω hω in
private lemma quotientNorm_memLp (hsq : SquareIntegrableModCenter ν π) (u : H) :
    MemLp (quotientNorm π v u) 2 ν := by
  obtain ⟨f, hf, hLp⟩ := hsq v u
  have he : quotientNorm π v u = f := by
    funext y
    obtain ⟨x, rfl⟩ := (QuotientGroup.mk'_surjective (Subgroup.center G)) y
    rw [quotientNorm_eval π v ω hω, inverseCoeff_norm]
    exact (hf x).symm
  rwa [he]

private lemma quotientPair_norm (u w : H) (y : (G ⧸ Subgroup.center G)) :
    ‖quotientPair π v u w y‖ = quotientNorm π v u y * quotientNorm π v w y := by
  simp [quotientPair, quotientNorm, norm_mul]

include ω hω in
private lemma quotientPair_integrable (hp : ∀ u : H, Continuous fun x : G => π x u)
    (hsq : SquareIntegrableModCenter ν π) (u w : H) :
    Integrable (quotientPair π v u w) ν := by
  letI : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
  have hu := quotientNorm_memLp π v ω hω ν hsq u
  have hw := quotientNorm_memLp π v ω hω ν hsq w
  exact Integrable.mono' (hu.integrable_mul hw)
    (quotientPair_continuous π v ω hω hp u w).aestronglyMeasurable
    (Eventually.of_forall fun y => (quotientPair_norm π v u w y).le)

end QuotientCoefficients

private lemma integral_mul_le_eLpNorm_two {Q : Type*} [MeasurableSpace Q] (ν : Measure Q)
    {f k : Q → ℝ} (hf : MemLp f 2 ν) (hk : MemLp k 2 ν) :
    (∫ y, f y * k y ∂ν) ≤ (eLpNorm f 2 ν).toReal * (eLpNorm k 2 ν).toReal := by
  have hre : (∫ y, f y * k y ∂ν) = inner ℝ (hf.toLp f) (hk.toLp k) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hk.coeFn_toLp] with y hy hz
    rw [hy, hz, RCLike.inner_apply]
    simp [mul_comm]
  rw [hre, ← Lp.norm_toLp, ← Lp.norm_toLp]
  exact real_inner_le_norm _ _

section Orthogonality

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    (ν : Measure (G ⧸ Subgroup.center G)) [IsHaarMeasure ν]
    (π : G →* (H ≃ₗᵢ[ℂ] H)) (v : H)
    (ω : Subgroup.center G →* Circle)
    (hω : ∀ (z : Subgroup.center G) (u : H), π (z : G) u = (ω z : ℂ) • u)
    (hp : ∀ u : H, Continuous fun x : G => π x u)
    (hsq : SquareIntegrableModCenter ν π)

include ω hω hsq in
private lemma quotientNorm_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ u, (eLpNorm (quotientNorm π v u) 2 ν).toReal ≤ M * ‖u‖ := by
  let N := quotientNorm π v
  have hN := quotientNorm_memLp π v ω hω ν hsq
  let p : Seminorm ℂ H :=
    { toFun := fun u => (eLpNorm (N u) 2 ν).toReal
      map_zero' := by
        have e : N 0 = 0 := by funext y; simp [N, quotientNorm, inverseCoeff]
        rw [e, eLpNorm_zero, ENNReal.toReal_zero]
      neg' := by
        intro u
        have e : N (-u) = N u := by funext y; simp [N, quotientNorm, inverseCoeff]
        rw [e]
      add_le' := fun u w => by
        have hmono : eLpNorm (N (u + w)) 2 ν ≤ eLpNorm (N u + N w) 2 ν := by
          apply eLpNorm_mono_real
          intro y
          simpa [N, quotientNorm, inverseCoeff, map_add, inner_add_right] using
            (norm_add_le (inverseCoeff π v u (representative y))
              (inverseCoeff π v w (representative y)))
        have ht := eLpNorm_add_le (hN u).1 (hN w).1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        rw [← ENNReal.toReal_add (hN u).2.ne (hN w).2.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hN u).2.ne, (hN w).2.ne⟩)
          (hmono.trans ht)
      smul' := fun c u => by
        have he : N (c • u) = ‖c‖ • N u := by
          funext y
          simp [N, quotientNorm, inverseCoeff, map_smul, inner_smul_right, norm_mul]
        rw [he, eLpNorm_const_smul, ENNReal.toReal_mul]
        simp }
  have hl : LowerSemicontinuous p := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu hux
    have hr : 0 ≤ r := ENNReal.toReal_nonneg.trans (hu 0)
    have hb (n : ℕ) : eLpNorm (N (u n)) 2 ν ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal (hN (u n)).2.ne]
      exact ENNReal.ofReal_le_ofReal (hu n)
    have ht : eLpNorm (N x) 2 ν ≤ ENNReal.ofReal r := by
      apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℕ)) (Eventually.of_forall hb) (fun n => (hN (u n)).1)
      filter_upwards with y
      have hc : Continuous (fun x => N x y) := by
        change Continuous (fun x => ‖inner ℂ v (π (representative y)⁻¹ x)‖)
        exact (continuous_const.inner (π (representative y)⁻¹).continuous).norm
      exact (hc.tendsto x).comp hux
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal hr)
  obtain ⟨M, hM, h⟩ := p.bound_of_continuous_normedSpace (p.continuous_of_lowerSemicontinuous hl)
  exact ⟨M, hM, h⟩

include ω hω hsq hp in
private lemma inner_form_of_coefficients :
    ∃ A : H →L[ℂ] H, IsSelfAdjoint A ∧
      (∀ g, Commute A (π g).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      ∀ u w, inner ℂ (A u) w = ∫ y, quotientPair π v u w y ∂ν := by
  let P := quotientPair π v
  let B (u w : H) := ∫ y, P u w y ∂ν
  have hi := quotientPair_integrable π v ω hω ν hp hsq
  have hN := quotientNorm_memLp π v ω hω ν hsq
  obtain ⟨M, hM, hnorm⟩ := quotientNorm_bound ν π v ω hω hsq
  let L : H →ₛₗ[starRingEnd ℂ] H →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) B
      (fun u u' w => by
        have e : P (u + u') w = fun y => P u w y + P u' w y := by
          funext y
          simp [P, quotientPair, inverseCoeff, map_add, inner_add_right, add_mul]
        simp only [B, e]
        exact integral_add (hi u w) (hi u' w))
      (fun c u w => by
        have e : P (c • u) w = fun y => conj c * P u w y := by
          funext y
          simp [P, quotientPair, inverseCoeff, map_smul, inner_smul_right, mul_assoc]
        simp [B, e, integral_const_mul])
      (fun u w w' => by
        have e : P u (w + w') = fun y => P u w y + P u w' y := by
          funext y
          simp [P, quotientPair, inverseCoeff, map_add, inner_add_right, mul_add]
        simp only [B, e]
        exact integral_add (hi u w) (hi u w'))
      (fun c u w => by
        have e : P u (c • w) = fun y => c * P u w y := by
          funext y
          simp [P, quotientPair, inverseCoeff, map_smul, inner_smul_right, mul_left_comm]
        simp [B, e, integral_const_mul])
  have hbound (u w : H) : ‖L u w‖ ≤ (M * M) * ‖u‖ * ‖w‖ := by
    change ‖B u w‖ ≤ _
    calc
      _ ≤ ∫ y, ‖P u w y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ (eLpNorm (quotientNorm π v u) 2 ν).toReal *
          (eLpNorm (quotientNorm π v w) 2 ν).toReal := by
        simp_rw [P, quotientPair_norm]
        exact integral_mul_le_eLpNorm_two ν (hN u) (hN w)
      _ ≤ (M * ‖u‖) * (M * ‖w‖) :=
        mul_le_mul (hnorm u) (hnorm w) ENNReal.toReal_nonneg (by positivity)
      _ = _ := by ring
  let A := InnerProductSpace.continuousLinearMapOfBilin (L.mkContinuous₂ (M * M) hbound)
  have hA (u w : H) : inner ℂ (A u) w = B u w :=
    InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _
  have hadj : IsSelfAdjoint A := by
    change A.adjoint = A
    ext u
    apply ext_inner_right ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, hA, ← inner_conj_symm, hA, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with y
    simp [P, quotientPair, mul_comm]
  have hinv (g : G) (u w : H) : B (π g u) (π g w) = B u w := by
    change (∫ y, P (π g u) (π g w) y ∂ν) = _
    change (∫ y, P (π g u) (π g w) y ∂ν) = ∫ y, P u w y ∂ν
    rw [← integral_mul_left_eq_self (μ := ν) (P u w) (QuotientGroup.mk' (Subgroup.center G) g⁻¹)]
    apply integral_congr_ae
    filter_upwards with y
    obtain ⟨x, rfl⟩ := (QuotientGroup.mk'_surjective (Subgroup.center G)) y
    rw [← map_mul]
    simp only [P, quotientPair_eval π v ω hω, inverseCoeff_translate]
  refine ⟨A, hadj, ?_, hA⟩
  intro g
  apply SemiconjBy.eq
  ext u
  apply ext_inner_right ℂ
  intro w
  have e : π g (π g⁻¹ w) = w := by rw [← pi_mul_eval, mul_inv_cancel, map_one]; rfl
  calc
    inner ℂ (A (π g u)) w = B (π g u) (π g (π g⁻¹ w)) := by rw [e, hA]
    _ = B u (π g⁻¹ w) := hinv g u _
    _ = inner ℂ (π g (A u)) w := by rw [← hA, ← (π g).inner_map_map, e]

end Orthogonality

section Truncation
variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [LocallyCompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (ν : Measure Q) [IsHaarMeasure ν] [ν.Regular]

private lemma translated_mul_bound (N : Q → ℝ) (hN : MemLp N 2 ν) (g : Q) :
    (∫ y, N y * N (g⁻¹ * y) ∂ν) ≤ (eLpNorm N 2 ν).toReal ^ 2 := by
  have hmp := measurePreserving_mul_left ν g⁻¹
  have hc := hN.comp_measurePreserving hmp
  have he : eLpNorm (fun y => N (g⁻¹ * y)) 2 ν = eLpNorm N 2 ν :=
    eLpNorm_comp_measurePreserving (p := 2) hN.1 hmp
  simpa only [Function.comp_def, he, pow_two] using integral_mul_le_eLpNorm_two ν hN hc

private lemma compact_support_approximation {N : Q → ℝ} (hN : MemLp N 2 ν)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ f : Q → ℝ, eLpNorm (N - f) 2 ν ≤ ε ∧ MemLp f 2 ν ∧ HasCompactSupport f := by
  apply hN.induction_dense (by norm_num) (fun f => MemLp f 2 ν ∧ HasCompactSupport f) _ _ _ hε
  rotate_left
  · rintro f g ⟨hf, hfc⟩ ⟨hg, hgc⟩
    exact ⟨hf.add hg, hfc.add hgc⟩
  · exact fun f hf => hf.1.1
  intro c t ht htμ ε hε
  obtain ⟨η, hη, hδ⟩ :=
    exists_eLpNorm_indicator_le (μ := ν) (p := 2) (by norm_num) c hε
  obtain ⟨s, hst, hsc, hs, hsmall⟩ :=
    ht.exists_isCompact_isClosed_sdiff_lt htμ.ne (ENNReal.coe_pos.mpr hη).ne'
  let f := s.indicator (fun _ : Q => c)
  refine ⟨f, ?_, ?_, ?_⟩
  · change eLpNorm (s.indicator (fun _ : Q => c) - t.indicator (fun _ : Q => c)) 2 ν ≤ ε
    rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hst]
    exact hδ _ hsmall.le
  · exact memLp_indicator_const 2 hs.measurableSet c (Or.inr ((measure_mono hst).trans_lt htμ).ne)
  · exact HasCompactSupport.intro hsc fun x hx => indicator_of_notMem hx _

private lemma quotient_truncation (N : Q → ℝ) (hN : MemLp N 2 ν) (hN0 : ∀ y, 0 ≤ N y)
    (C : Set Q) (hC : IsCompact C) (t : ℝ) (ht : 0 < t) :
    ∃ χ : CompactlySupportedContinuousMap Q ℝ, (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      ∀ g ∈ C, (∫ y, (1 - χ y * χ (g⁻¹ * y)) * (N y * N (g⁻¹ * y)) ∂ν) ≤ t := by
  let L := (eLpNorm N 2 ν).toReal
  let d := t / (1 + L)
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hd : 0 < d := div_pos ht (by positivity)
  obtain ⟨f, hf, _, hfK⟩ :=
    compact_support_approximation ν hN (ENNReal.ofReal_ne_zero_iff.mpr hd)
  let A := tsupport f
  have hA : IsCompact A := hfK
  have hAc : MeasurableSet Aᶜ := (isClosed_closure : IsClosed A).measurableSet.compl
  have hbig : IsCompact (A ∪ C⁻¹ * A) := hA.union (hC.inv.mul hA)
  obtain ⟨χ, hχ1, hχK, _, hχ⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hbig isOpen_univ (subset_univ _)
  refine ⟨⟨χ, hχK⟩, hχ, ?_⟩
  intro g hg
  change (∫ y, (1 - χ y * χ (g⁻¹ * y)) * (N y * N (g⁻¹ * y)) ∂ν) ≤ _
  let NT := Aᶜ.indicator N
  have hNT : MemLp NT 2 ν := hN.indicator hAc
  have heNT : (eLpNorm NT 2 ν).toReal ≤ d := by
    have he : eLpNorm NT 2 ν ≤ eLpNorm (N - f) 2 ν := by
      apply eLpNorm_mono
      intro y
      by_cases hy : y ∈ A
      · simp [NT, indicator_of_notMem (notMem_compl_iff.mpr hy)]
      · have hfy : f y = 0 := Function.notMem_support.mp fun hh => hy (subset_tsupport _ hh)
        simp [NT, indicator_of_mem (mem_compl hy), hfy]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans hf)).trans_eq
      (ENNReal.toReal_ofReal hd.le)
  have hmp := measurePreserving_mul_left ν g⁻¹
  have hG := hN.comp_measurePreserving hmp
  have heG : eLpNorm (fun y => N (g⁻¹ * y)) 2 ν = eLpNorm N 2 ν :=
    eLpNorm_comp_measurePreserving (p := 2) hN.1 hmp
  have hupper : Integrable (fun y => NT y * N (g⁻¹ * y)) ν := hNT.integrable_mul hG
  have hm (y : Q) : (1 - χ y * χ (g⁻¹ * y)) * (N y * N (g⁻¹ * y)) ≤
      NT y * N (g⁻¹ * y) := by
    by_cases hy : y ∈ A
    · have hc₁ : χ y = 1 := hχ1 (Or.inl hy)
      have hc₂ : χ (g⁻¹ * y) = 1 := hχ1 (Or.inr (Set.mul_mem_mul (Set.inv_mem_inv.mpr hg) hy))
      simp [hc₁, hc₂, NT, indicator_of_notMem (notMem_compl_iff.mpr hy)]
    · rw [show NT y = N y from indicator_of_mem (mem_compl hy) _]
      apply mul_le_of_le_one_left (mul_nonneg (hN0 _) (hN0 _))
      linarith only [mul_nonneg (hχ y).1 (hχ (g⁻¹ * y)).1]
  have hmeas : AEStronglyMeasurable
      (fun y => (1 - χ y * χ (g⁻¹ * y)) * (N y * N (g⁻¹ * y))) ν :=
    (aestronglyMeasurable_const.sub (χ.continuous.aestronglyMeasurable.mul
      (χ.continuous.comp (continuous_const_mul _)).aestronglyMeasurable)).mul
        (hN.1.mul hG.1)
  have hnon (y : Q) : 0 ≤ (1 - χ y * χ (g⁻¹ * y)) * (N y * N (g⁻¹ * y)) :=
    mul_nonneg (sub_nonneg.mpr (mul_le_one₀ (hχ _).2 (hχ _).1 (hχ _).2))
      (mul_nonneg (hN0 _) (hN0 _))
  have hlow : Integrable (fun y => (1 - χ y * χ (g⁻¹ * y)) * (N y * N (g⁻¹ * y))) ν :=
    hupper.mono' hmeas (Eventually.of_forall fun y => by
      simpa only [Real.norm_of_nonneg (hnon y)] using hm y)
  calc
    _ ≤ ∫ y, NT y * N (g⁻¹ * y) ∂ν := integral_mono hlow hupper hm
    _ ≤ (eLpNorm NT 2 ν).toReal * L := by
      simpa only [Function.comp_def, heG, L] using integral_mul_le_eLpNorm_two ν hNT hG
    _ ≤ d * L := mul_le_mul_of_nonneg_right heNT hL
    _ ≤ t := by
      have he : d * (1 + L) = t := div_mul_cancel₀ _ (by positivity)
      linarith [hd.le]

end Truncation


section Weil

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    (η : Measure (Subgroup.center G)) [IsHaarMeasure η]
    (ν : Measure (G ⧸ Subgroup.center G)) [IsHaarMeasure ν]

private lemma weil_complex (f : CompactlySupportedContinuousMap G ℂ) :
    (∫ x, f x ∂(centerSES.inducedMeasure η ν)) =
      ∫ y, centerSES.pushforward η f y ∂ν := by
  let S := centerSES (G := G)
  let μ := S.inducedMeasure η ν
  let fp := S.pushforward η f
  change (∫ x, f x ∂μ) = ∫ y, fp y ∂ν
  let fr : CompactlySupportedContinuousMap G ℝ :=
    ⟨⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩,
      f.hasCompactSupport.comp_left Complex.zero_re⟩
  let fi : CompactlySupportedContinuousMap G ℝ :=
    ⟨⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩,
      f.hasCompactSupport.comp_left Complex.zero_im⟩
  have eRe (y : G ⧸ Subgroup.center G) : S.pushforward η fr y = (fp y).re := by
    obtain ⟨x, rfl⟩ := S.isOpenQuotientMap.surjective y
    rw [show fp = S.pushforward η f from rfl, S.pushforward_apply_apply, S.pushforward_apply_apply]
    exact integral_re (S.pullback f x).integrable
  have eIm (y : G ⧸ Subgroup.center G) : S.pushforward η fi y = (fp y).im := by
    obtain ⟨x, rfl⟩ := S.isOpenQuotientMap.surjective y
    rw [show fp = S.pushforward η f from rfl, S.pushforward_apply_apply, S.pushforward_apply_apply]
    exact integral_im (S.pullback f x).integrable
  apply Complex.ext
  · change RCLike.re (∫ x, f x ∂μ) = RCLike.re (∫ y, fp y ∂ν)
    rw [← integral_re (f.integrable : Integrable f μ), ← integral_re (fp.integrable : Integrable fp ν)]
    change (∫ x, fr x ∂μ) = ∫ y, (fp y).re ∂ν
    rw [S.integral_inducedMeasure η ν fr, S.integrate_apply]
    simp_rw [eRe]
  · change RCLike.im (∫ x, f x ∂μ) = RCLike.im (∫ y, fp y ∂ν)
    rw [← integral_im (f.integrable : Integrable f μ), ← integral_im (fp.integrable : Integrable fp ν)]
    change (∫ x, fi x ∂μ) = ∫ y, (fp y).im ∂ν
    rw [S.integral_inducedMeasure η ν fi, S.integrate_apply]
    simp_rw [eIm]

private lemma scaled_weil (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ] [μ.Regular] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : CompactlySupportedContinuousMap G ℂ,
      (∫ x, f x ∂μ.inv) = (c : ℂ) * ∫ y, centerSES.pushforward η f y ∂ν := by
  letI : IsHaarMeasure μ.inv :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsMulLeftInvariant := inferInstance
      toIsOpenPosMeasure := inferInstance }
  let S := centerSES (G := G)
  let m := S.inducedMeasure η ν
  let c := haarScalarFactor μ.inv m
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure _ _
  have hm : μ.inv = c • m := isMulLeftInvariant_eq_smul_of_regular _ _
  refine ⟨(c : ℝ), by exact_mod_cast hc, ?_⟩
  intro f
  rw [hm]
  change (∫ x, f x ∂((c : ℝ≥0∞) • m)) = _
  rw [integral_smul_measure]
  rw [show (∫ x, f x ∂m) = _ from weil_complex η ν f]
  rw [ENNReal.coe_toReal, Algebra.smul_def]
  rfl

end Weil


section Transfer

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η : Measure (Subgroup.center G)) [IsHaarMeasure η]
    (ν : Measure (G ⧸ Subgroup.center G)) [IsHaarMeasure ν] [ν.Regular]
    (π : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (ω : Subgroup.center G →* Circle)
    (hω : ∀ (z : Subgroup.center G) (u : H), π (z : G) u = (ω z : ℂ) • u)
    (hp : ∀ u : H, Continuous fun x : G => π x u)
    (hsq : SquareIntegrableModCenter ν π)

private noncomputable def cutCoeff (h : CompactlySupportedContinuousMap G ℝ)
    (χ : CompactlySupportedContinuousMap (G ⧸ Subgroup.center G) ℝ) :
    CompactlySupportedContinuousMap G ℂ := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let f (x : G) := (h x : ℂ) * (χ (q x) : ℂ) * inverseCoeff π v v x
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hf : Continuous f :=
    ((Complex.continuous_ofReal.comp h.continuous).mul
      (Complex.continuous_ofReal.comp (χ.continuous.comp hq))).mul
        (inverseCoeff_continuous π v hp v)
  refine ⟨⟨f, hf⟩, h.hasCompactSupport.mono ?_⟩
  intro x hx
  contrapose! hx
  simp [f, Function.notMem_support.mp hx]

private noncomputable def pairTranslate (f : CompactlySupportedContinuousMap G ℂ) (g : G) :
    CompactlySupportedContinuousMap G ℂ := by
  let F (x : G) := conj (f x) * f (g⁻¹ * x)
  refine ⟨⟨F, (Complex.continuous_conj.comp f.continuous).mul
    (f.continuous.comp (continuous_const.mul continuous_id))⟩, f.hasCompactSupport.mono ?_⟩
  intro x hx
  contrapose! hx
  simp [F, Function.notMem_support.mp hx]

include ω hω in
private lemma pushforward_cutCoeff (h : CompactlySupportedContinuousMap G ℝ)
    (χ : CompactlySupportedContinuousMap (G ⧸ Subgroup.center G) ℝ) (x g : G) :
    centerSES.pushforward η (pairTranslate (cutCoeff π v hp h χ) g)
        (QuotientGroup.mk x) =
      (Complex.ofReal (∫ z : Subgroup.center G, h (x * (z : G)) * h (g⁻¹ * (x * (z : G))) ∂η)) *
        (↑(χ (QuotientGroup.mk x)) * ↑(χ (QuotientGroup.mk (g⁻¹ * x))) *
          quotientPair π v v (π g v) (QuotientGroup.mk x)) := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let b (z : Subgroup.center G) : ℝ := h (x * (z : G)) * h (g⁻¹ * (x * (z : G)))
  let P := (↑(χ (q x)) * ↑(χ (q (g⁻¹ * x))) * quotientPair π v v (π g v) (q x) : ℂ)
  change centerSES.pushforward η (pairTranslate (cutCoeff π v hp h χ) g) (q x) = _ * P
  change centerSES.pushforward η (pairTranslate (cutCoeff π v hp h χ) g) (q x) =
    (↑(∫ z, b z ∂η) : ℂ) * P
  rw [centerSES.pushforward_apply_apply]
  conv_rhs => rw [← integral_complex_ofReal (f := b), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  change conj ((h (x * (z : G)) : ℂ) * (χ (q (x * (z : G))) : ℂ) *
      inverseCoeff π v v (x * (z : G))) *
      ((h (g⁻¹ * (x * (z : G))) : ℂ) * (χ (q (g⁻¹ * (x * (z : G)))) : ℂ) *
      inverseCoeff π v v (g⁻¹ * (x * (z : G)))) = (b z : ℂ) * P
  have hz : q (z : G) = 1 := (QuotientGroup.eq_one_iff _).2 z.property
  have e₁ : q (x * (z : G)) = q x := by rw [map_mul, hz, mul_one]
  have e₂ : q (g⁻¹ * (x * (z : G))) = q (g⁻¹ * x) := by rw [map_mul, e₁, map_mul]
  have hc : conj (ω z⁻¹ : ℂ) * (ω z⁻¹ : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rw [e₁, e₂, ← mul_assoc g⁻¹ x, inverseCoeff_center π v ω hω, inverseCoeff_center π v ω hω]
  dsimp only [b, P]
  rw [quotientPair_eval π v ω hω, inverseCoeff_translate]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  simp only [mul_assoc g⁻¹ x, ← map_mul q]
  linear_combination
    ((h (x * (z : G)) : ℂ) * (h (g⁻¹ * (x * (z : G))) : ℂ) *
      (χ (q x) : ℂ) * (χ (q (g⁻¹ * x)) : ℂ) *
      conj (inverseCoeff π v v x) * inverseCoeff π v v (g⁻¹ * x)) * hc

include ω hω hsq hp in
private lemma approximate_quotient_coefficients
    (C : Set G) (hC : IsCompact C) (t : ℝ) (ht : 0 < t) :
    ∃ (f : CompactlySupportedContinuousMap G ℂ) (a : ℝ), 0 < a ∧
      ∀ g ∈ C, ‖(∫ y, centerSES.pushforward η (pairTranslate f g) y ∂ν) -
          (a : ℂ) * ∫ y, quotientPair π v v (π g v) y ∂ν‖ ≤ a * t := by
  letI : T1Space (G ⧸ Subgroup.center G) := QuotientGroup.t1Space_iff.mpr centerClosed
  let q := QuotientGroup.mk' (Subgroup.center G)
  let N := quotientNorm π v v
  let L := (eLpNorm N 2 ν).toReal ^ 2
  let δ := t / (2 * (1 + L))
  have hL : 0 ≤ L := sq_nonneg _
  have hδ : 0 < δ := div_pos ht (by positivity)
  have hN : MemLp N 2 ν := quotientNorm_memLp π v ω hω ν hsq v
  have hq : Continuous q := QuotientGroup.continuous_mk
  obtain ⟨χ, hχ, htrunc⟩ := quotient_truncation ν N hN (fun _ => norm_nonneg _)
    (q '' C) (hC.image hq) (t/2) (by positivity)
  obtain ⟨K, hK, hLift⟩ := compact_lift (tsupport χ) χ.hasCompactSupport
  obtain ⟨h, a, ha, _, hCut⟩ := central_cutoff η K C⁻¹ hK hC.inv δ hδ
  refine ⟨cutCoeff π v hp h χ, a, ha, ?_⟩
  intro g hg
  let F := centerSES.pushforward η (pairTranslate (cutCoeff π v hp h χ) g)
  let P := quotientPair π v v (π g v)
  let T (y : G ⧸ Subgroup.center G) := χ y * χ (q g⁻¹ * y)
  let U (y : G ⧸ Subgroup.center G) := N y * N (q g⁻¹ * y)
  have hT y : 0 ≤ T y ∧ T y ≤ 1 :=
    ⟨mul_nonneg (hχ _).1 (hχ _).1, mul_le_one₀ (hχ _).2 (hχ _).1 (hχ _).2⟩
  have hU y : 0 ≤ U y := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hP y : ‖P y‖ = U y := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
    change ‖P (q x)‖ = N (q x) * N (q g⁻¹ * q x)
    rw [show P = quotientPair π v v (π g v) from rfl, quotientPair_norm, ← map_mul]
    rw [show N = quotientNorm π v v from rfl, quotientNorm_eval π v ω hω v (g⁻¹ * x),
      quotientNorm_eval π v ω hω ((π g) v) x, inverseCoeff_translate]
  have hUi : Integrable U ν := hN.integrable_mul (hN.comp_measurePreserving
    (measurePreserving_mul_left ν (q g⁻¹)))
  have hPi : Integrable P ν := quotientPair_integrable π v ω hω ν hp hsq v (π g v)
  have hTi : Integrable (fun y => (1 - T y) * U y) ν := by
    have hc : Continuous T := χ.continuous.mul
      (χ.continuous.comp (continuous_const_mul (q g⁻¹)))
    apply hUi.mono' ((aestronglyMeasurable_const.sub hc.aestronglyMeasurable).mul hUi.1)
    filter_upwards with y
    change ‖(1 - T y) * U y‖ ≤ U y
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hT y).2) (hU y))]
    exact mul_le_of_le_one_left (hU y) (by linarith [(hT y).1])
  have hFormula (x : G) :
      F (q x) = Complex.ofReal (∫ z : Subgroup.center G,
        h (x * (z : G)) * h (g⁻¹ * (x * (z : G))) ∂η) * ((T (q x) : ℂ) * P (q x)) := by
    have he := pushforward_cutCoeff η π v ω hω hp h χ x g
    change F (q x) = _ at he
    rw [he]
    change _ * ((χ (q x) : ℂ) * ↑(χ (q (g⁻¹ * x))) * P (q x)) =
      _ * (Complex.ofReal (χ (q x) * χ (q g⁻¹ * q x)) * P (q x))
    rw [map_mul, Complex.ofReal_mul]
  have hpoint (y : G ⧸ Subgroup.center G) :
      ‖F y - (a : ℂ) * P y‖ ≤ (δ * a) * U y + a * ((1 - T y) * U y) := by
    by_cases hy : y ∈ tsupport χ
    · obtain ⟨x, hx, rfl⟩ := hLift hy
      let b := ∫ z : Subgroup.center G, h (x * (z : G)) * h (g⁻¹ * (x * (z : G))) ∂η
      have hb : a ≤ b ∧ b ≤ (1 + δ) * a := hCut x hx _ (Set.inv_mem_inv.mpr hg)
      have e : F (q x) = (b : ℂ) * ((T (q x) : ℂ) * P (q x)) := hFormula x
      change ‖F (q x) - (a : ℂ) * P (q x)‖ ≤ (δ * a) * U (q x) + a * ((1 - T (q x)) * U (q x))
      rw [e, ← mul_assoc, ← sub_mul, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, hP]
      apply (mul_le_mul_of_nonneg_right _ (hU _)).trans_eq
        (show ((δ * a) + a * (1 - T (q x))) * U (q x) = _ by ring)
      apply abs_le.mpr
      have hf : 0 ≤ (b - a) * T (q x) := mul_nonneg (sub_nonneg.mpr hb.1) (hT _).1
      have ht' : (b - a) * T (q x) ≤ δ * a :=
        (mul_le_of_le_one_right (sub_nonneg.mpr hb.1) (hT _).2).trans (by linarith [hb.2])
      constructor <;> nlinarith only [hf, ht', mul_nonneg ha.le (sub_nonneg.mpr (hT (q x)).2),
        mul_nonneg hδ.le ha.le]
    · have hχy : χ y = 0 := Function.notMem_support.mp fun hh => hy (subset_tsupport _ hh)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
      have hTy : T (q x) = 0 := by change χ (q x) * _ = _; rw [hχy, zero_mul]
      have hF : F (q x) = 0 := by
        rw [hFormula x, hTy, Complex.ofReal_zero, zero_mul, mul_zero]
      change ‖F (q x) - (a : ℂ) * P (q x)‖ ≤ (δ * a) * U (q x) + a * ((1 - T (q x)) * U (q x))
      rw [hF, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, hP]
      rw [hTy, sub_zero, one_mul]
      exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hδ.le ha.le) (hU _))
  have hInt := integral_mono ((F.integrable.sub (hPi.const_mul (a : ℂ))).norm)
    ((hUi.const_mul (δ*a)).add (hTi.const_mul a)) hpoint
  change ‖(∫ y, F y ∂ν) - (a : ℂ) * ∫ y, P y ∂ν‖ ≤ _
  rw [← integral_const_mul, ← integral_sub F.integrable (hPi.const_mul _)]
  apply (norm_integral_le_integral_norm _).trans (hInt.trans ?_)
  change (∫ y, (δ * a) * U y + a * ((1 - T y) * U y) ∂ν) ≤ a * t
  rw [integral_add (hUi.const_mul (δ*a)) (hTi.const_mul a), integral_const_mul, integral_const_mul]
  have hgU : (∫ y, U y ∂ν) ≤ L := by
    simpa only [U, L, map_inv] using translated_mul_bound ν N hN (q g)
  have hgT : (∫ y, (1 - T y) * U y ∂ν) ≤ t / 2 := by
    simpa only [U, T, map_inv] using htrunc (q g) (mem_image_of_mem q hg)
  have hδL : δ * L ≤ t / 2 := by
    have he : δ * (2 * (1 + L)) = t := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he, hδ.le]
  calc
    _ ≤ (δ * a) * L + a * (t / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hgU (by positivity))
        (mul_le_mul_of_nonneg_left hgT ha.le)
    _ ≤ a * t := by nlinarith only [mul_le_mul_of_nonneg_left hδL ha.le]

end Transfer


section QuotientScalar

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ν : Measure (G ⧸ Subgroup.center G)) [IsHaarMeasure ν]
    (π : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (ω : Subgroup.center G →* Circle)

private lemma quotient_orthogonality
    (hω : ∀ (z : Subgroup.center G) (u : H), π (z : G) u = (ω z : ℂ) • u)
    (hp : ∀ u : H, Continuous fun x : G => π x u) (hi : IsIrreducible π)
    (hsq : SquareIntegrableModCenter ν π) (hv : ‖v‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ g, (∫ y, quotientPair π v v (π g v) y ∂ν) =
      (r : ℂ) * inner ℂ v (π g v) := by
  obtain ⟨A, hA, hc, hform⟩ := inner_form_of_coefficients ν π v ω hω hp hsq
  obtain ⟨r, hr⟩ := schur_selfAdjoint π hi A hA hc
  have hid (w : H) : (∫ y, quotientPair π v v w y ∂ν) = (r : ℂ) * inner ℂ v w := by
    rw [← hform, hr, Algebra.algebraMap_eq_smul_one]
    change inner ℂ (r • v) w = _
    simpa using (inner_smul_real_left (𝕜 := ℂ) v w r)
  have hre : (∫ y, (quotientNorm π v v y) ^ 2 ∂ν) = r := by
    have h : (fun y => (quotientPair π v v v y).re) = fun y => (quotientNorm π v v y)^2 := by
      funext y
      simp only [quotientPair, quotientNorm]
      rw [mul_comm, Complex.mul_conj]
      exact Complex.normSq_eq_norm_sq _
    have he : RCLike.re (∫ y, quotientPair π v v v y ∂ν) = r := by
      rw [hid, inner_self_eq_norm_sq_to_K]
      simp [hv]
    rw [← h]
    exact (integral_re (quotientPair_integrable π v ω hω ν hp hsq v v)).trans he
  refine ⟨r, ?_, fun g => hid _⟩
  rw [← hre]
  let N := quotientNorm π v v
  have hn := quotientNorm_memLp π v ω hω ν hsq v
  apply (integral_pos_iff_support_of_nonneg (μ := ν) (fun _ => sq_nonneg _) (by
    simp only [pow_two]
    exact hn.integrable_mul hn)).2
  have hcon : Continuous (fun y => (N y) ^ 2) := (quotientNorm_continuous π v ω hω hp v).pow 2
  apply (isOpen_ne_fun hcon continuous_const).measure_pos ν
  refine ⟨QuotientGroup.mk (1 : G), ?_⟩
  change (N (QuotientGroup.mk (1 : G))) ^ 2 ≠ 0
  change (quotientNorm π v v ((QuotientGroup.mk' (Subgroup.center G)) 1)) ^ 2 ≠ 0
  rw [quotientNorm_eval π v ω hω]
  simp [inverseCoeff, inner_self_eq_norm_sq_to_K, hv]

end QuotientScalar

theorem OMA.solution : type_of% @OMA.S_mo_238522.main := by
  intro G _ _ H _ _ _ _ _ _ _ _ _ _ μ _ _ hμ ν _ hν ω _ π hp hi hω hsq
  letI := hμ
  letI := hν
  letI : MeasurableSpace (Subgroup.center G) := borel _
  letI : BorelSpace (Subgroup.center G) := ⟨rfl⟩
  letI : LocallyCompactSpace (Subgroup.center G) :=
    (centerSES (G := G)).isClosedEmbedding.locallyCompactSpace
  let η : Measure (Subgroup.center G) := haar
  obtain ⟨c, hc, hWeil⟩ := scaled_weil η ν μ
  intro C hC ε hε v hv
  let τ := min (ε / 8) (1 / 4)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  obtain ⟨r, hr, hOrth⟩ := quotient_orthogonality ν π v ω hω hp hi hsq hv
  obtain ⟨f, a, ha, hf⟩ :=
    approximate_quotient_coefficients η ν π v ω hω hp hsq (insert 1 C) (hC.insert _)
      (τ * r) (mul_pos hτ hr)
  let fInv (x : G) := f x⁻¹
  have hmp : MeasurePreserving (fun x : G => x⁻¹) μ μ.inv := ⟨measurable_inv, rfl⟩
  have hLf : MemLp (f : G → ℂ) 2 μ.inv := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hfi : MemLp fInv 2 μ := hLf.comp_measurePreserving hmp
  let ψ := hfi.toLp fInv
  let b (g : G) := inner ℂ v (π g v)
  have hb₁ : b 1 = 1 := by simp [b, inner_self_eq_norm_sq_to_K, hv]
  have hb (g : G) : ‖b g‖ ≤ 1 := by
    simpa [b, hv] using norm_inner_le_norm (𝕜 := ℂ) v (π g v)
  apply normalize_regular μ ψ (c * a * r) ε (by positivity) hε C b hb₁ hb
  intro g hg
  have hreg : inner ℂ ψ (rightTranslate μ g ψ) =
      ∫ x, pairTranslate f g x ∂μ.inv := by
    rw [rightTranslate_toLp_inner μ fInv hfi g]
    change (∫ x, conj (f x⁻¹) * f (x * g)⁻¹ ∂μ) = _
    rw [show (∫ x, pairTranslate f g x ∂μ.inv) =
      ∫ x, pairTranslate f g x⁻¹ ∂μ from
      (MeasurableEquiv.inv G).measurableEmbedding.integral_map (pairTranslate f g)]
    simp only [mul_inv_rev]
    rfl
  rw [hreg, hWeil]
  have hraw := hf g hg
  rw [hOrth g] at hraw
  change ‖(c : ℂ) * (∫ y, centerSES.pushforward η (pairTranslate f g) y ∂ν) -
      (↑(c * a * r) : ℂ) * b g‖ ≤ τ * (c * a * r)
  rw [show (↑(c * a * r) : ℂ) * b g = (c : ℂ) * ((a : ℂ) * ((r : ℂ) * b g)) by push_cast; ring,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  exact (mul_le_mul_of_nonneg_left hraw hc.le).trans_eq (by ring)
