import OMAStatements.S_mo_488016

open OMA.S_mo_488016 InnerProductSpace
open scoped InnerProductSpace lp ComplexConjugate LinearPMap

namespace OMA.P_mo_488016

section CCR

variable {I : Type} [DecidableEq I]

private lemma w_zero : w 0 = 0 := by
  simp [w]

private lemma w_one : w 1 = 1 := by
  simp [w]

private lemma w_sq (k : ℕ) : w k * w k = (k : ℂ) := by
  rw [w, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k), Complex.ofReal_natCast]

private lemma add_e_sub_e (n : Occ I) (i : I) : n + e i - e i = n := by
  ext k
  simp [e, Finsupp.single_apply]

private lemma sub_e_add_e {n : Occ I} {i : I} (hi : 0 < n i) : n - e i + e i = n := by
  ext k
  simp [e, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · omega

private lemma add_e_sub_e_comm {n : Occ I} {i j : I} (hij : i ≠ j) (hj : 0 < n j) :
    n + e i - e j = n - e j + e i := by
  ext k
  simp only [Finsupp.tsub_apply, Finsupp.coe_add, Pi.add_apply, e, Finsupp.single_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; exact absurd hkj hij
  · subst hki; simp [hij, Ne.symm hkj]
  · subst hkj; simp [hij]
  · simp [Ne.symm hki, Ne.symm hkj]

private lemma ccr_ann_cre (i j : I) (f : Occ I → ℂ) (n : Occ I) :
    ann i (cre j f) n - cre j (ann i f) n = if i = j then f n else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ann, cre, add_e_sub_e]
    have h1 : (n + e i) i = n i + 1 := by simp [e]
    rw [h1]
    rcases hni : n i with _ | k
    · simp [w_zero, w_one]
    · have h2 : 0 < n i := by omega
      have h3 : (n - e i) i + 1 = n i := by
        simp [e, hni]
      rw [sub_e_add_e h2, h3, hni]
      have hA : w (k + 1 + 1) * (w (k + 1 + 1) * f n) = ((k : ℂ) + 2) * f n := by
        rw [← mul_assoc, w_sq]
        push_cast
        ring
      have hB : w (k + 1) * (w (k + 1) * f n) = ((k : ℂ) + 1) * f n := by
        rw [← mul_assoc, w_sq]
        push_cast
        ring
      rw [hA, hB]
      ring
  · simp only [hij, ↓reduceIte, ann, cre]
    rcases hnj : n j with _ | k
    · have h1 : (n + e i) j = 0 := by simp [e, Finsupp.single_apply, hij, hnj]
      rw [h1, w_zero]
      ring
    · have hjpos : 0 < n j := by omega
      have h1 : (n + e i) j = n j := by simp [e, Finsupp.single_apply, hij]
      have h2 : (n - e j) i = n i := by simp [e, Finsupp.single_apply, Ne.symm hij]
      rw [h1, h2, add_e_sub_e_comm hij hjpos, hnj]
      ring

private lemma ccr_ann_ann (i j : I) (f : Occ I → ℂ) (n : Occ I) :
    ann i (ann j f) n = ann j (ann i f) n := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [ann]
    have h1 : (n + e i) j = n j := by simp [e, hij]
    have h2 : (n + e j) i = n i := by simp [e, Ne.symm hij]
    rw [h1, h2, add_right_comm n (e i) (e j)]
    ring

private lemma ccr_cre_cre (i j : I) (f : Occ I → ℂ) (n : Occ I) :
    cre i (cre j f) n = cre j (cre i f) n := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [cre]
    have h1 : (n - e i) j = n j := by simp [e, hij]
    have h2 : (n - e j) i = n i := by simp [e, Ne.symm hij]
    have h3 : n - e i - e j = n - e j - e i := by
      ext k
      simp [e, Finsupp.single_apply]
      split_ifs <;> omega
    rw [h1, h2, h3]
    ring

private lemma cre_ann_ket_eq_ite (n m : Occ I) (i j : I) :
    cre i (ann j (ket n)) m =
      if 0 < m i ∧ 0 < n j ∧ m = n - e j + e i then w (m i) * w (n j) else 0 := by
  simp only [cre, ann, ket, Finsupp.single_apply]
  by_cases hm : 0 < m i
  · by_cases h : n = m - e i + e j
    · have hj : 0 < n j := by
        rw [h]
        simp [e]
      have hm_eq : m = n - e j + e i := by
        rw [h, add_e_sub_e, sub_e_add_e hm]
      have h_sub : (m - e i) j + 1 = n j := by
        rw [h]
        simp [e]
      rw [if_pos h, if_pos ⟨hm, hj, hm_eq⟩, h_sub]
      ring
    · have hne : ¬ (0 < m i ∧ 0 < n j ∧ m = n - e j + e i) := by
        rintro ⟨_, hj, hm_eq⟩
        apply h
        rw [hm_eq, add_e_sub_e, sub_e_add_e hj]
      rw [if_neg h, if_neg hne]
      ring
  · have hm0 : m i = 0 := by omega
    rw [hm0, w_zero, zero_mul]
    simp

private lemma cre_ann_ket_ej_ei (i j : I) :
    cre i (ann j (ket (e j))) (e i) = 1 := by
  rw [cre_ann_ket_eq_ite]
  have h1 : 0 < (e i) i := by simp [e]
  have h2 : 0 < (e j) j := by simp [e]
  have h3 : e i = e j - e j + e i := by simp
  rw [if_pos ⟨h1, h2, h3⟩]
  have hi1 : (e i) i = 1 := by simp [e]
  have hj1 : (e j) j = 1 := by simp [e]
  rw [hi1, hj1, w_one, mul_one]

end CCR

section FockBuilder

variable {I : Type} [DecidableEq I]

private noncomputable def step (n : Occ I) (j i : I) : Occ I := n - e j + e i

omit [DecidableEq I] in
private lemma step_injective (n : Occ I) (j : I) : Function.Injective (step n j) := by
  intro i₁ i₂ h
  have h' : e i₁ = e i₂ := add_left_cancel h
  exact Finsupp.single_left_injective one_ne_zero h'

private noncomputable def bFun (coeff : I → I → ℂ) (n m : Occ I) : ℂ :=
  ∑ j ∈ n.support, ∑ i ∈ m.support, coeff i j * cre i (ann j (ket n)) m

private lemma bFun_ej_ei (coeff : I → I → ℂ) (i j : I) :
    bFun coeff (e j) (e i) = coeff i j := by
  have hsj : (e j : Occ I).support = {j} := by
    ext k
    simp [e, eq_comm]
  have hsi : (e i : Occ I).support = {i} := by
    ext k
    simp [e, eq_comm]
  simp only [bFun, hsj, hsi, Finset.sum_singleton, cre_ann_ket_ej_ei, mul_one]

private lemma bFun_symm (coeff : I → I → ℂ)
    (hcoeff : ∀ i j, coeff j i = starRingEnd ℂ (coeff i j)) (n m : Occ I) :
    bFun coeff n m = starRingEnd ℂ (bFun coeff m n) := by
  unfold bFun
  rw [map_sum]
  simp_rw [map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have hmj : 0 < m j := (Finsupp.mem_support_iff.mp hj).pos
  have hni : 0 < n i := (Finsupp.mem_support_iff.mp hi).pos
  rw [cre_ann_ket_eq_ite, cre_ann_ket_eq_ite]
  by_cases hmn : m = n - e i + e j
  · have hnm : n = m - e j + e i := by
      rw [hmn, add_e_sub_e, sub_e_add_e hni]
    rw [if_pos ⟨hmj, hni, hmn⟩, if_pos ⟨hni, hmj, hnm⟩]
    have hw_conj : ∀ k : ℕ, starRingEnd ℂ (w k) = w k := fun k => by
      rw [w, Complex.conj_ofReal]
    rw [map_mul, hw_conj, hw_conj, hcoeff i j]
    ring
  · have hnm : ¬ (n = m - e j + e i) := by
      intro hc
      apply hmn
      rw [hc, add_e_sub_e, sub_e_add_e hmj]
    rw [if_neg (fun hc => hmn hc.2.2), if_neg (fun hc => hnm hc.2.2)]
    simp

private lemma bFun_mem_lp (coeff : I → I → ℂ)
    (hmem : ∀ j, Memℓp (fun i => coeff i j) 2) (n : Occ I) :
    Memℓp (bFun coeff n) 2 := by
  refine Memℓp.finsetSum n.support fun j hj => ?_
  have hnj : 0 < n j := (Finsupp.mem_support_iff.mp hj).pos
  let g : Occ I → ℂ := fun m => ∑ i ∈ m.support, coeff i j * cre i (ann j (ket n)) m
  refine memℓp_gen ?_
  have h_eq : ∀ (m : Occ I),
      g m = ∑ i ∈ m.support,
        if m = step n j i then coeff i j * (w (m i) * w (n j)) else 0 := by
    intro m
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmi : 0 < m i := (Finsupp.mem_support_iff.mp hi).pos
    rw [cre_ann_ket_eq_ite]
    split_ifs with hc1 hc2 hc2
    · rfl
    · exact absurd hc1.2.2 hc2
    · exact absurd ⟨hmi, hnj, hc2⟩ hc1
    · simp
  have h_bound_step : ∀ i : I,
      ‖g (step n j i)‖ ≤ ‖coeff i j‖ * (Real.sqrt ((n.support.sup n) + 1) * Real.sqrt (n j)) := by
    intro i
    rw [h_eq (step n j i)]
    have hi_mem : i ∈ (step n j i).support := by
      rw [Finsupp.mem_support_iff]
      simp [step, e]
    have h_sum_single :
        (∑ i' ∈ (step n j i).support,
          if step n j i = step n j i' then coeff i' j * (w ((step n j i) i') * w (n j)) else 0) =
        coeff i j * (w ((step n j i) i) * w (n j)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hii'
        rw [if_neg]
        intro heq
        exact hii' (step_injective n j heq).symm
      · intro hnot
        exact absurd hi_mem hnot
    rw [h_sum_single, norm_mul, norm_mul]
    have hw1 : ‖w ((step n j i) i)‖ ≤ Real.sqrt ((n.support.sup n) + 1) := by
      rw [w, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hle_sup : n i ≤ n.support.sup n := by
        by_cases hni : i ∈ n.support
        · exact Finset.le_sup hni
        · rw [Finsupp.notMem_support_iff.mp hni]
          exact Nat.zero_le _
      have hstep_le : (step n j i) i ≤ n i + 1 := by
        simp only [step, Finsupp.coe_add, Finsupp.tsub_apply, Pi.add_apply, e,
          Finsupp.single_eq_same]
        omega
      exact_mod_cast le_trans hstep_le (Nat.add_le_add_right hle_sup 1)
    have hw2 : ‖w (n j)‖ = Real.sqrt (n j) := by
      rw [w, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hw2]
    gcongr
  have h_zero_outside : ∀ m : Occ I, m ∉ Set.range (step n j) → g m = 0 := by
    intro m hm
    rw [h_eq m]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro heq
    exact hm ⟨i, heq.symm⟩
  let C : ℝ := Real.sqrt ((n.support.sup n) + 1) * Real.sqrt (n j)
  let h : I → ℝ := fun i => (‖coeff i j‖ * C) ^ (2 : ℝ)
  have h_summ : Summable h := by
    have hcoeff_summ : Summable (fun i => ‖coeff i j‖ ^ (2 : ℝ)) := by
      simpa using (hmem j).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have hC0 : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have heq_h : h = fun i => C ^ (2 : ℝ) * ‖coeff i j‖ ^ (2 : ℝ) := by
      ext i
      dsimp [h]
      rw [Real.mul_rpow (norm_nonneg _) hC0]
      ring
    rw [heq_h]
    exact hcoeff_summ.mul_left _
  have h_ext_summ : Summable (Function.extend (step n j) h 0) :=
    (summable_extend_zero (step_injective n j)).mpr h_summ
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h_ext_summ
  by_cases hm : m ∈ Set.range (step n j)
  · rcases hm with ⟨i, rfl⟩
    rw [(step_injective n j).extend_apply]
    dsimp [h]
    have hC0 : 0 ≤ ‖coeff i j‖ * C :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact Real.rpow_le_rpow (norm_nonneg _) (h_bound_step i) (by norm_num)
  · change ‖g m‖ ^ (2 : ENNReal).toReal ≤ Function.extend (step n j) h 0 m
    rw [h_zero_outside m hm, Function.extend_apply' _ _ _ hm]
    simp

private noncomputable def mkB (coeff : I → I → ℂ)
    (hmem : ∀ j, Memℓp (fun i => coeff i j) 2) : Core I →ₗ[ℂ] Fock I :=
  Finsupp.linearCombination ℂ fun n => ⟨bFun coeff n, bFun_mem_lp coeff hmem n⟩

private lemma mkB_ket (coeff : I → I → ℂ)
    (hmem : ∀ j, Memℓp (fun i => coeff i j) 2) (n m : Occ I) :
    mkB coeff hmem (ket n) m = bFun coeff n m := by
  simp [mkB, ket]

end FockBuilder

end OMA.P_mo_488016

theorem OMA.solution : type_of% @OMA.S_mo_488016.main := by
  intro T hT
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology H := inferInstance
  have : TopologicalSpace.SeparableSpace T.graph :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  have hne_graph : (Set.univ : Set T.graph).Nonempty := ⟨⟨0, T.graph.zero_mem⟩, trivial⟩
  obtain ⟨p, hp⟩ := TopologicalSpace.exists_dense_seq T.graph
  let u : ℕ → H := fun k => (p k).1.1
  have hu_dom : ∀ k : ℕ, u k ∈ T.domain := fun k => by
    rcases (LinearPMap.mem_graph_iff T).mp (p k).2 with ⟨y, hy, _⟩
    dsimp only [u]
    rw [← hy]
    exact y.2
  have hp_eq : ∀ k : ℕ, (p k).1 = (u k, T ⟨u k, hu_dom k⟩) := fun k => by
    rcases (LinearPMap.mem_graph_iff T).mp (p k).2 with ⟨y, hy1, hy2⟩
    have hy_sub : y = ⟨u k, hu_dom k⟩ := Subtype.ext hy1
    subst hy_sub
    exact Prod.ext hy1.symm hy2.symm
  let I : Type := { k : ℕ | gramSchmidtNormed ℂ u k ≠ 0 }
  let : DecidableEq I := Classical.decEq I
  let v : I → H := fun i => gramSchmidtNormed ℂ u i.1
  have hv_ortho : Orthonormal ℂ v := gramSchmidtNormed_orthonormal' u
  have hv_dom : ∀ i : I, v i ∈ T.domain := by
    intro i
    have hgs : gramSchmidt ℂ u i.1 ∈ Submodule.span ℂ (u '' Set.Iic i.1) :=
      gramSchmidt_mem_span ℂ u le_rfl
    have hspan_dom : Submodule.span ℂ (u '' Set.Iic i.1) ≤ T.domain := by
      refine Submodule.span_le.mpr ?_
      rintro x ⟨k, _, rfl⟩
      exact hu_dom k
    have h1 : gramSchmidt ℂ u i.1 ∈ T.domain := hspan_dom hgs
    exact T.domain.smul_mem _ h1
  have hu_dense_H : (Set.univ : Set H) ⊆ closure (Set.range u) := by
    have hproj : Continuous (fun q : T.graph => q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hdom_sub : (T.domain : Set H) ⊆ closure (Set.range u) := by
      intro x hx
      let q₀ : T.graph := ⟨(x, T ⟨x, hx⟩), T.mem_graph ⟨x, hx⟩⟩
      have hq₀ : q₀ ∈ closure (Set.range p) := by
        rw [hp.closure_range]
        trivial
      have him : (fun q : T.graph => q.1.1) q₀ ∈
          (fun q : T.graph => q.1.1) '' closure (Set.range p) := ⟨q₀, hq₀, rfl⟩
      have hcl : (fun q : T.graph => q.1.1) q₀ ∈
          closure ((fun q : T.graph => q.1.1) '' Set.range p) :=
        image_closure_subset_closure_image hproj him
      have hrange_eq : (fun q : T.graph => q.1.1) '' Set.range p = Set.range u := by
        ext y
        simp [u]
      rw [hrange_eq] at hcl
      exact hcl
    have hcl_dom : closure (T.domain : Set H) ⊆ closure (Set.range u) :=
      closure_minimal hdom_sub isClosed_closure
    rw [hT.dense_domain.closure_eq] at hcl_dom
    exact hcl_dom
  have hspan_v_eq_u : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range u) := by
    rw [← span_gramSchmidt ℂ u, ← span_gramSchmidtNormed_range u]
    refine Submodule.span_eq_span ?_ ?_
    · refine Set.range_subset_iff.mpr fun i => Submodule.subset_span ⟨i.1, rfl⟩
    · refine Set.range_subset_iff.mpr fun k => ?_
      by_cases hk : gramSchmidtNormed ℂ u k = 0
      · rw [hk]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  have h_top : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    intro x _
    have h1 : x ∈ closure (Set.range u) := hu_dense_H (Set.mem_univ x)
    have h2 : closure (Set.range u) ⊆ (Submodule.span ℂ (Set.range u)).topologicalClosure :=
      Submodule.closure_subset_topologicalClosure_span (Set.range u)
    rw [← hspan_v_eq_u] at h2
    exact h2 h1
  let b : HilbertBasis I ℂ H := HilbertBasis.mk hv_ortho h_top
  have hb : ∀ i : I, b i ∈ T.domain := fun i => by
    change (HilbertBasis.mk hv_ortho h_top) i ∈ T.domain
    rw [HilbertBasis.coe_mk]
    exact hv_dom i
  let coeff : I → I → ℂ := fun i j => ⟪b i, T ⟨b j, hb j⟩⟫_ℂ
  have hmem : ∀ j, Memℓp (fun i => coeff i j) 2 := fun j => by
    have hrepr : Memℓp (b.repr (T ⟨b j, hb j⟩)) 2 := lp.memℓp (b.repr (T ⟨b j, hb j⟩))
    convert hrepr using 1
    ext i
    exact (b.repr_apply_apply (T ⟨b j, hb j⟩) i).symm
  have hcoeff_symm : ∀ i j, coeff j i = starRingEnd ℂ (coeff i j) := fun i j => by
    have hT_eq : T† = T := LinearPMap.isSelfAdjoint_def.mp hT
    have hadj := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
    have hmem_adj : b j ∈ T†.domain := by
      rw [hT_eq]
      exact hb j
    have happ_adj : T† ⟨b j, hmem_adj⟩ = T ⟨b j, hb j⟩ := by
      have hgraph : ((b j, T ⟨b j, hb j⟩) : H × H) ∈ T†.graph := by
        rw [hT_eq]
        exact T.mem_graph ⟨b j, hb j⟩
      rcases (LinearPMap.mem_graph_iff T†).mp hgraph with ⟨y, hy1, hy2⟩
      have hy_sub : y = ⟨b j, hmem_adj⟩ := Subtype.ext hy1
      subst hy_sub
      exact hy2
    have hform : ⟪T† ⟨b j, hmem_adj⟩, b i⟫_ℂ = ⟪b j, T ⟨b i, hb i⟩⟫_ℂ :=
      hadj ⟨b j, hmem_adj⟩ ⟨b i, hb i⟩
    dsimp only [coeff]
    rw [← hform, happ_adj, inner_conj_symm]
  let B : Core I →ₗ[ℂ] Fock I := OMA.P_mo_488016.mkB coeff hmem
  have h_tsum : ∀ j : I, (∑' i : I, B (ket (e j)) (e i) • b i) = T ⟨b j, hb j⟩ := fun j => by
    have h1 : ∀ i : I, B (ket (e j)) (e i) = b.repr (T ⟨b j, hb j⟩) i := fun i => by
      dsimp only [B]
      rw [OMA.P_mo_488016.mkB_ket, OMA.P_mo_488016.bFun_ej_ei]
      exact (b.repr_apply_apply (T ⟨b j, hb j⟩) i).symm
    simp_rw [h1]
    exact (b.hasSum_repr (T ⟨b j, hb j⟩)).tsum_eq
  refine ⟨I, inferInstance, b, hb, B, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun i j f n =>
        ⟨OMA.P_mo_488016.ccr_ann_cre i j f n,
         OMA.P_mo_488016.ccr_ann_ann i j f n,
         OMA.P_mo_488016.ccr_cre_cre i j f n⟩
    · exact fun n m => OMA.P_mo_488016.mkB_ket coeff hmem n m
    · exact fun i j =>
        (OMA.P_mo_488016.mkB_ket coeff hmem (e j) (e i)).trans
          (OMA.P_mo_488016.bFun_ej_ei coeff i j)
    · intro n m
      dsimp only [B]
      simp_rw [OMA.P_mo_488016.mkB_ket]
      exact OMA.P_mo_488016.bFun_symm coeff hcoeff_symm n m
  · simp_rw [h_tsum]
    set G : Submodule ℂ (H × H) :=
      Submodule.span ℂ (Set.range fun j : I => (b j, T ⟨b j, hb j⟩))
    refine le_antisymm ?_ ?_
    · have hG_le : G ≤ T.graph := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        exact T.mem_graph ⟨b j, hb j⟩
      exact G.topologicalClosure_minimal hG_le hT.isClosed
    · have hp_in_G : ∀ k : ℕ, (p k).1 ∈ G := fun k => by
        have huk : u k ∈ Submodule.span ℂ (Set.range b) := by
          have hb_range : Set.range b = Set.range v := by
            dsimp only [b]
            rw [HilbertBasis.coe_mk]
          rw [hb_range, hspan_v_eq_u]
          exact Submodule.subset_span ⟨k, rfl⟩
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at huk
        rcases huk with ⟨c, hc⟩
        have hc_dom : (⟨u k, hu_dom k⟩ : T.domain) = c.sum fun j a => a • ⟨b j, hb j⟩ := by
          apply Subtype.ext
          simpa [Finsupp.sum] using hc.symm
        let graphMap : T.domain →ₗ[ℂ] H × H :=
          { toFun := fun x => (x.1, T x)
            map_add' := fun x y => Prod.ext rfl (T.map_add x y)
            map_smul' := fun r x => Prod.ext rfl (T.map_smul r x) }
        have hp_eq' : (p k).1 = graphMap ⟨u k, hu_dom k⟩ := hp_eq k
        rw [hp_eq', hc_dom, map_finsuppSum, Finsupp.sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_smul]
        exact G.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      intro q hq
      have hq_cl : q ∈ closure (Set.range (fun k : ℕ => (p k).1)) := by
        have hq' : (⟨q, hq⟩ : T.graph) ∈ closure (Set.range p) := by
          rw [hp.closure_range]
          trivial
        have him := image_closure_subset_closure_image continuous_subtype_val ⟨⟨q, hq⟩, hq', rfl⟩
        simpa only [Set.range_comp'] using him
      have hrange_sub : Set.range (fun k : ℕ => (p k).1) ⊆ (G.topologicalClosure : Set (H × H)) := by
        rintro _ ⟨k, rfl⟩
        exact G.le_topologicalClosure (hp_in_G k)
      exact (closure_minimal hrange_sub G.isClosed_topologicalClosure) hq_cl
  · intro a Z _ _ hw j
    rw [h_tsum j]
    exact hw ⟨b j, hb j⟩
