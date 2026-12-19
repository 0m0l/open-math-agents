import OMAStatements.S_mo_183123

open OMA.S_mo_183123
open Set Filter Topology

namespace OMA.P_mo_183123

private def ratDiffSet : Set (ℝ × ℝ) :=
  {p | p.1 - p.2 ∈ range ((↑) : ℚ → ℝ)}

private lemma ratDiffSet_measurable :
    @MeasurableSet (ℝ × ℝ) (borel (ℝ × ℝ)) ratDiffSet := by
  have heq : ratDiffSet = ⋃ q : ℚ, {p : ℝ × ℝ | p.1 - p.2 = (q : ℝ)} := by
    ext p
    simp [ratDiffSet, eq_comm]
  rw [heq]
  borelize (ℝ × ℝ)
  refine MeasurableSet.iUnion fun q => ?_
  exact (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet

private lemma continuous_indicator_of_clopen {X : Type*} [TopologicalSpace X]
    {s : Set X} (ho : IsOpen s) (hc : IsClosed s) (c : ℝ) :
    Continuous (s.indicator (fun _ => c)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ s
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ho.mem_nhds hx] with y hy
    simp [Set.indicator, hx, hy]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
    have hy' : y ∉ s := hy
    simp [Set.indicator, hx, hy']

private lemma exists_nonempty_open_prod_subset {S : Set (ℝ × ℝ)} (h : (interior S).Nonempty) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ U ×ˢ V ⊆ S := by
  rcases h with ⟨⟨x, y⟩, hxy⟩
  rcases isOpen_prod_iff.mp isOpen_interior x y hxy with ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩
  exact ⟨U, V, hUo, hVo, ⟨x, hxU⟩, ⟨y, hyV⟩, hUV.trans interior_subset⟩

end OMA.P_mo_183123

open OMA.P_mo_183123 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_183123.main) := by
  intro hmain
  let : SecondCountableTopology (Multiplicative ℝ) :=
    inferInstanceAs (SecondCountableTopology ℝ)
  let f : Multiplicative ℝ × Multiplicative ℝ → ℝ :=
    ratDiffSet.indicator (fun _ => (1 : ℝ))
  have hf_meas : @Measurable (Multiplicative ℝ × Multiplicative ℝ) ℝ
      (borel (Multiplicative ℝ × Multiplicative ℝ)) (borel ℝ) f := by
    change @Measurable (ℝ × ℝ) ℝ (borel (ℝ × ℝ)) (borel ℝ)
      (ratDiffSet.indicator (fun _ => (1 : ℝ)))
    borelize (ℝ × ℝ) ℝ
    exact measurable_const.indicator ratDiffSet_measurable
  obtain ⟨m, E, F, b, hEF_meas, hlim⟩ := hmain (Multiplicative ℝ) ℝ f hf_meas
  let E' : (n : ℕ) → Fin (m n) → Set ℝ := E
  let F' : (n : ℕ) → Fin (m n) → Set ℝ := F
  have hE_open : ∀ n k, ∃ u : Set ℝ, IsOpen u ∧ E' n k =ᵇ u := fun n k => by
    have hm : @MeasurableSet ℝ (borel ℝ) (E' n k) := (hEF_meas n k).1
    borelize ℝ
    exact hm.residualEq_isOpen
  have hF_open : ∀ n k, ∃ v : Set ℝ, IsOpen v ∧ F' n k =ᵇ v := fun n k => by
    have hm : @MeasurableSet ℝ (borel ℝ) (F' n k) := (hEF_meas n k).2
    borelize ℝ
    exact hm.residualEq_isOpen
  choose UE hUE_open hUE_eq using hE_open
  choose VF hVF_open hVF_eq using hF_open
  have hR0 : ∀ᶠ x in residual ℝ, ∀ (n : ℕ) (k : Fin (m n)),
      (x ∈ E' n k ↔ x ∈ UE n k) ∧
      (x ∈ closure (UE n k) ↔ x ∈ UE n k) ∧
      (x ∈ F' n k ↔ x ∈ VF n k) ∧
      (x ∈ closure (VF n k) ↔ x ∈ VF n k) := by
    rw [eventually_countable_forall]
    intro n
    rw [eventually_countable_forall]
    intro k
    have h1 : ∀ᶠ x in residual ℝ, x ∈ E' n k ↔ x ∈ UE n k := by
      simpa [Filter.eventuallyEq_set] using hUE_eq n k
    have h2 : ∀ᶠ x in residual ℝ, x ∈ closure (UE n k) ↔ x ∈ UE n k := by
      simpa [Filter.eventuallyEq_set] using closure_residualEq (hUE_open n k).isLocallyClosed
    have h3 : ∀ᶠ x in residual ℝ, x ∈ F' n k ↔ x ∈ VF n k := by
      simpa [Filter.eventuallyEq_set] using hVF_eq n k
    have h4 : ∀ᶠ x in residual ℝ, x ∈ closure (VF n k) ↔ x ∈ VF n k := by
      simpa [Filter.eventuallyEq_set] using closure_residualEq (hVF_open n k).isLocallyClosed
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    exact ⟨hx1, hx2, hx3, hx4⟩
  obtain ⟨t, ht_Gδ, ht_dense, ht_prop⟩ := eventually_residual.1 hR0
  let R : Set ℝ := ⋂ q : ℚ, (fun x : ℝ => x + (q : ℝ)) ⁻¹' t
  have hR_sub : R ⊆ t := by
    intro x hx
    have h0 := mem_iInter.1 hx 0
    simpa using h0
  have hR_Gδ : IsGδ R :=
    IsGδ.iInter fun q => ht_Gδ.preimage (continuous_id.add continuous_const)
  have hR_dense : Dense R :=
    dense_iInter_of_Gδ
      (fun q => ht_Gδ.preimage (continuous_id.add continuous_const))
      (fun q => ht_dense.preimage (Homeomorph.addRight (q : ℝ)).isOpenMap)
  have hR_add_rat : ∀ x ∈ R, ∀ q : ℚ, x + (q : ℝ) ∈ R := by
    intro x hx q
    refine mem_iInter.2 fun r => ?_
    have hqr := mem_iInter.1 hx (q + r)
    simpa [mem_preimage, Rat.cast_add, add_assoc] using hqr
  let g : ℕ → ℝ × ℝ → ℝ := fun n p =>
    ∑ k : Fin (m n), (E' n k ×ˢ F' n k).indicator (fun _ => b n k) p
  have hg_cont : ∀ n, Continuous (fun p : ↥(R ×ˢ R) => g n p.1) := by
    intro n
    refine continuous_finsetSum _ fun k _ => ?_
    have h_eq_open : Subtype.val ⁻¹' (E' n k ×ˢ F' n k) =
        (Subtype.val ⁻¹' (UE n k ×ˢ VF n k) : Set ↥(R ×ˢ R)) := by
      ext ⟨⟨x, y⟩, hxR, hyR⟩
      have hx := ht_prop x (hR_sub hxR) n k
      have hy := ht_prop y (hR_sub hyR) n k
      simp [hx.1, hy.2.2.1]
    have h_eq_closed : Subtype.val ⁻¹' (E' n k ×ˢ F' n k) =
        (Subtype.val ⁻¹' (closure (UE n k) ×ˢ closure (VF n k)) : Set ↥(R ×ˢ R)) := by
      ext ⟨⟨x, y⟩, hxR, hyR⟩
      have hx := ht_prop x (hR_sub hxR) n k
      have hy := ht_prop y (hR_sub hyR) n k
      simp [hx.1, hx.2.1, hy.2.2.1, hy.2.2.2]
    have ho : IsOpen (Subtype.val ⁻¹' (E' n k ×ˢ F' n k) : Set ↥(R ×ˢ R)) := by
      rw [h_eq_open]
      exact ((hUE_open n k).prod (hVF_open n k)).preimage continuous_subtype_val
    have hc : IsClosed (Subtype.val ⁻¹' (E' n k ×ˢ F' n k) : Set ↥(R ×ˢ R)) := by
      rw [h_eq_closed]
      exact (isClosed_closure.prod isClosed_closure).preimage continuous_subtype_val
    have hcomp : (fun p : ↥(R ×ˢ R) => (E' n k ×ˢ F' n k).indicator (fun _ => b n k) p.1) =
        (Subtype.val ⁻¹' (E' n k ×ˢ F' n k) : Set ↥(R ×ˢ R)).indicator (fun _ => b n k) := by
      ext ⟨p, hp⟩
      by_cases hmem : p ∈ E' n k ×ˢ F' n k <;> simp [Set.indicator, hmem]
    rw [hcomp]
    exact continuous_indicator_of_clopen ho hc (b n k)
  have hK_ex : ∀ N : ℕ, ∃ K : Set (ℝ × ℝ), IsClosed K ∧
      ∀ p ∈ R ×ˢ R, p ∈ K ↔ ∀ n ≥ N, (1 / 2 : ℝ) ≤ g n p := by
    intro N
    have hcl : IsClosed (⋂ n ≥ N, (fun p : ↥(R ×ˢ R) => g n p.1) ⁻¹' Ici (1 / 2 : ℝ)) :=
      isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_Ici.preimage (hg_cont n)
    rcases isClosed_induced_iff.mp hcl with ⟨K, hKc, hKeq⟩
    refine ⟨K, hKc, fun p hp => ?_⟩
    have hmem : (⟨p, hp⟩ : ↥(R ×ˢ R)) ∈ Subtype.val ⁻¹' K ↔
        (⟨p, hp⟩ : ↥(R ×ˢ R)) ∈ ⋂ n ≥ N, (fun q : ↥(R ×ˢ R) => g n q.1) ⁻¹' Ici (1 / 2 : ℝ) := by
      rw [hKeq]
    simpa [mem_iInter, mem_preimage, mem_Ici] using hmem
  have hL_ex : ∀ N : ℕ, ∃ L : Set (ℝ × ℝ), IsClosed L ∧
      ∀ p ∈ R ×ˢ R, p ∈ L ↔ ∀ n ≥ N, g n p ≤ (1 / 2 : ℝ) := by
    intro N
    have hcl : IsClosed (⋂ n ≥ N, (fun p : ↥(R ×ˢ R) => g n p.1) ⁻¹' Iic (1 / 2 : ℝ)) :=
      isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_Iic.preimage (hg_cont n)
    rcases isClosed_induced_iff.mp hcl with ⟨L, hLc, hLeq⟩
    refine ⟨L, hLc, fun p hp => ?_⟩
    have hmem : (⟨p, hp⟩ : ↥(R ×ˢ R)) ∈ Subtype.val ⁻¹' L ↔
        (⟨p, hp⟩ : ↥(R ×ˢ R)) ∈ ⋂ n ≥ N, (fun q : ↥(R ×ˢ R) => g n q.1) ⁻¹' Iic (1 / 2 : ℝ) := by
      rw [hLeq]
    simpa [mem_iInter, mem_preimage, mem_Iic] using hmem
  choose K hKc hKiff using hK_ex
  choose L hLc hLiff using hL_ex
  have hcover : R ×ˢ R ⊆ ⋃ i : ℕ ⊕ ℕ, Sum.elim K L i := by
    intro p hp
    have htp : Tendsto (fun n => g n p) atTop (nhds (ratDiffSet.indicator (fun _ => (1 : ℝ)) p)) :=
      hlim p
    by_cases hrat : p ∈ ratDiffSet
    · simp only [Set.indicator_of_mem hrat] at htp
      have hev : ∀ᶠ n in atTop, (1 / 2 : ℝ) < g n p :=
        htp.eventually (Ioi_mem_nhds (by norm_num))
      rcases eventually_atTop.1 hev with ⟨N, hN⟩
      refine mem_iUnion.2 ⟨Sum.inl N, ?_⟩
      exact (hKiff N p hp).2 fun n hn => le_of_lt (hN n hn)
    · simp only [Set.indicator_of_notMem hrat] at htp
      have hev : ∀ᶠ n in atTop, g n p < (1 / 2 : ℝ) :=
        htp.eventually (Iio_mem_nhds (by norm_num))
      rcases eventually_atTop.1 hev with ⟨N, hN⟩
      refine mem_iUnion.2 ⟨Sum.inr N, ?_⟩
      exact (hLiff N p hp).2 fun n hn => le_of_lt (hN n hn)
  have hRR_Gδ : IsGδ (R ×ˢ R) :=
    (hR_Gδ.preimage continuous_fst).inter (hR_Gδ.preimage continuous_snd)
  have hRR_dense : Dense (R ×ˢ R) := hR_dense.prod hR_dense
  have hclosed_all : ∀ i : ℕ ⊕ ℕ, IsClosed (Sum.elim K L i) := by
    rintro (N | N)
    · exact hKc N
    · exact hLc N
  have hdense_int : Dense (⋃ i : ℕ ⊕ ℕ, interior (Sum.elim K L i)) :=
    hRR_Gδ.dense_iUnion_interior_of_closed hRR_dense hclosed_all hcover
  rcases hdense_int.nonempty with ⟨p0, hp0⟩
  rcases mem_iUnion.1 hp0 with ⟨i, hi⟩
  cases i with
  | inl N =>
    rcases exists_nonempty_open_prod_subset ⟨p0, hi⟩ with ⟨U, V, hUo, hVo, hUne, hVne, hUV⟩
    rcases hR_dense.inter_open_nonempty U hUo hUne with ⟨x, hxU, hxR⟩
    have hQ_Gδ : IsGδ (⋂ q : ℚ, ({x - (q : ℝ)}ᶜ : Set ℝ)) :=
      IsGδ.iInter_of_isOpen fun q => isClosed_singleton.isOpen_compl
    have hQ_dense : Dense (⋂ q : ℚ, ({x - (q : ℝ)}ᶜ : Set ℝ)) :=
      dense_iInter_of_isOpen (fun q => isClosed_singleton.isOpen_compl)
        (fun q => dense_compl_singleton (x - (q : ℝ)))
    have hRQ_dense : Dense (R ∩ ⋂ q : ℚ, ({x - (q : ℝ)}ᶜ : Set ℝ)) :=
      hR_dense.inter_of_Gδ hR_Gδ hQ_Gδ hQ_dense
    rcases hRQ_dense.inter_open_nonempty V hVo hVne with ⟨y, hyV, hyR, hyQ⟩
    have hnotrat : (x, y) ∉ ratDiffSet := by
      rintro ⟨q, hq⟩
      have hmem := mem_iInter.1 hyQ q
      apply hmem
      show y = x - (q : ℝ)
      linarith
    have hmemK : (x, y) ∈ K N := hUV ⟨hxU, hyV⟩
    have hge : ∀ n ≥ N, (1 / 2 : ℝ) ≤ g n (x, y) := (hKiff N (x, y) ⟨hxR, hyR⟩).1 hmemK
    have hlim_xy : Tendsto (fun n => g n (x, y)) atTop (nhds (0 : ℝ)) := by
      have h := hlim (x, y)
      change Tendsto (fun n => g n (x, y)) atTop
        (nhds (ratDiffSet.indicator (fun _ => (1 : ℝ)) (x, y))) at h
      rwa [Set.indicator_of_notMem hnotrat] at h
    have hle0 : (1 / 2 : ℝ) ≤ 0 :=
      ge_of_tendsto hlim_xy (eventually_atTop.2 ⟨N, hge⟩)
    linarith
  | inr N =>
    rcases exists_nonempty_open_prod_subset ⟨p0, hi⟩ with ⟨U, V, hUo, hVo, hUne, hVne, hUV⟩
    rcases hR_dense.inter_open_nonempty U hUo hUne with ⟨x, hxU, hxR⟩
    rcases hVne with ⟨v, hvV⟩
    have hWo : IsOpen ((fun z : ℝ => x - z) ⁻¹' V) :=
      hVo.preimage (continuous_const.sub continuous_id)
    have hWne : ((fun z : ℝ => x - z) ⁻¹' V).Nonempty :=
      ⟨x - v, by simpa [mem_preimage] using hvV⟩
    rcases Rat.denseRange_cast.inter_open_nonempty _ hWo hWne with ⟨z, hzW, ⟨q, rfl⟩⟩
    have hyV : x - (q : ℝ) ∈ V := hzW
    have hyR : x - (q : ℝ) ∈ R := by
      have h := hR_add_rat x hxR (-q)
      simpa [sub_eq_add_neg] using h
    have hrat : (x, x - (q : ℝ)) ∈ ratDiffSet := ⟨q, by ring⟩
    have hmemL : (x, x - (q : ℝ)) ∈ L N := hUV ⟨hxU, hyV⟩
    have hle : ∀ n ≥ N, g n (x, x - (q : ℝ)) ≤ (1 / 2 : ℝ) :=
      (hLiff N (x, x - (q : ℝ)) ⟨hxR, hyR⟩).1 hmemL
    have hlim_xy : Tendsto (fun n => g n (x, x - (q : ℝ))) atTop (nhds (1 : ℝ)) := by
      have h := hlim (x, x - (q : ℝ))
      change Tendsto (fun n => g n (x, x - (q : ℝ))) atTop
        (nhds (ratDiffSet.indicator (fun _ => (1 : ℝ)) (x, x - (q : ℝ)))) at h
      rwa [Set.indicator_of_mem hrat] at h
    have hle1 : (1 : ℝ) ≤ 1 / 2 :=
      le_of_tendsto hlim_xy (eventually_atTop.2 ⟨N, hle⟩)
    linarith
