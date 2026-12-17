import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1

open Set Function Topology
open scoped Manifold

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1.H2 := by
  intro n E _ _ _ _ p hp
  let V := EuclideanSpace ℝ (Fin (n + 3))
  let S := Metric.sphere (0 : V) 1
  have hcov : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.mp hp
  have hV_rank : 1 < Module.rank ℝ V := by
    have hfr : Module.finrank ℝ V = n + 3 := finrank_euclideanSpace_fin
    rw [← Module.finrank_eq_rank, hfr]
    norm_cast
    omega
  have hS_conn_set : IsConnected S :=
    isConnected_sphere hV_rank (0 : V) (by norm_num : (0 : ℝ) ≤ 1)
  haveI : Nonempty S := hS_conn_set.nonempty.to_subtype
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS_conn_set.isPreconnected
  haveI : ConnectedSpace S := ⟨hS_conn_set.nonempty.to_subtype⟩
  -- 1. p is surjective
  have hp_surj : Function.Surjective p := by
    have hne : (Set.range p).Nonempty := Set.range_nonempty p
    have hopen : IsOpen (Set.range p) := hcov.isOpenMap.isOpen_range
    have hclosed : IsClosed (Set.range p) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image hcov.continuous).isClosed
    have huniv : Set.range p = Set.univ :=
      (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
    exact Set.range_eq_univ.mp huniv
  -- 2. Two stereographic charts on S
  let v : V := EuclideanSpace.single 0 1
  let w_vec : V := EuclideanSpace.single 1 1
  have hv : ‖v‖ = 1 := by
    change ‖EuclideanSpace.single (0 : Fin (n + 3)) (1 : ℝ)‖ = 1
    rw [PiLp.norm_single]
    norm_num
  have hnv : ‖-v‖ = 1 := by simp [hv]
  have hw : ‖w_vec‖ = 1 := by
    change ‖EuclideanSpace.single (1 : Fin (n + 3)) (1 : ℝ)‖ = 1
    rw [PiLp.norm_single]
    norm_num
  let v_S : S := ⟨v, by simp [S, Metric.mem_sphere, hv]⟩
  let nv_S : S := ⟨-v, by simp [S, Metric.mem_sphere, hnv]⟩
  let w_S : S := ⟨w_vec, by simp [S, Metric.mem_sphere, hw]⟩
  have hv_ne_nv : v_S ≠ nv_S := by
    intro h
    have h0 := congrArg (fun x : S => x.val 0) h
    have hneg : ((-v : V) : V) 0 = -(v 0) := rfl
    change v 0 = (-v : V) 0 at h0
    rw [hneg] at h0
    simp [v] at h0
    norm_num at h0
  have h01 : (0 : Fin (n + 3)) ≠ 1 := by
    intro heq
    have := congrArg Fin.val heq
    simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at this
  have hw_ne_v : w_S ≠ v_S := by
    intro h
    have h0 := congrArg (fun x : S => x.val 0) h
    simp [w_S, v_S, w_vec, v, h01] at h0
  have hw_ne_nv : w_S ≠ nv_S := by
    intro h
    have h0 := congrArg (fun x : S => x.val 0) h
    have hneg : ((-v : V) : V) 0 = -(v 0) := rfl
    change w_vec 0 = (-v : V) 0 at h0
    rw [hneg] at h0
    simp [w_vec, v, h01] at h0
  obtain ⟨e₀, he₀⟩ := hp_surj w_S
  let st₁ : OpenPartialHomeomorph S (ℝ ∙ v)ᗮ := stereographic hv
  let st₂ : OpenPartialHomeomorph S (ℝ ∙ (-v))ᗮ := stereographic hnv
  have hst₁_src : st₁.source = {v_S}ᶜ := rfl
  have hst₂_src : st₂.source = {nv_S}ᶜ := rfl
  have hst₁_tgt : st₁.target = Set.univ := rfl
  have hst₂_tgt : st₂.target = Set.univ := rfl
  have hst₁_symm_cont : Continuous st₁.symm :=
    continuousOn_univ.mp (by simpa [hst₁_tgt] using st₁.continuousOn_symm)
  have hst₂_symm_cont : Continuous st₂.symm :=
    continuousOn_univ.mp (by simpa [hst₂_tgt] using st₂.continuousOn_symm)
  -- 3. Lift st₁.symm and st₂.symm along p
  have hw_st₁ : st₁.symm (st₁ w_S) = w_S := st₁.left_inv (by simp [hst₁_src, hw_ne_v])
  have hw_st₂ : st₂.symm (st₂ w_S) = w_S := st₂.left_inv (by simp [hst₂_src, hw_ne_nv])
  obtain ⟨F₁, ⟨hF₁_base, hF₁_comp⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts ⟨st₁.symm, hst₁_symm_cont⟩ (st₁ w_S) e₀
      (by simp [hw_st₁, he₀])
  obtain ⟨F₂, ⟨hF₂_base, hF₂_comp⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts ⟨st₂.symm, hst₂_symm_cont⟩ (st₂ w_S) e₀
      (by simp [hw_st₂, he₀])
  let s₁ : S → E := fun y => F₁ (st₁ y)
  let s₂ : S → E := fun y => F₂ (st₂ y)
  have hs₁_sec : ∀ y : S, y ≠ v_S → p (s₁ y) = y := by
    intro y hy
    have h1 := congrArg (fun f : (ℝ ∙ v)ᗮ → S => f (st₁ y)) hF₁_comp
    dsimp [s₁] at h1 ⊢
    rw [h1]
    exact st₁.left_inv (by simp [hst₁_src, hy])
  have hs₂_sec : ∀ y : S, y ≠ nv_S → p (s₂ y) = y := by
    intro y hy
    have h1 := congrArg (fun f : (ℝ ∙ (-v))ᗮ → S => f (st₂ y)) hF₂_comp
    dsimp [s₂] at h1 ⊢
    rw [h1]
    exact st₂.left_inv (by simp [hst₂_src, hy])
  -- 4. U₁₂ = {v_S}ᶜ ∩ {nv_S}ᶜ is connected, so s₁ = s₂ on U₁₂
  let U₁₂ : Set S := {v_S}ᶜ ∩ {nv_S}ᶜ
  have hU₁₂_conn : IsConnected U₁₂ := by
    have hrank_orth : 1 < Module.rank ℝ (ℝ ∙ v)ᗮ := by
      have hfin : Module.finrank ℝ (ℝ ∙ v)ᗮ = n + 2 := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
        have hline : Module.finrank ℝ (ℝ ∙ v) = 1 :=
          finrank_span_singleton (by intro h0; rw [h0, norm_zero] at hv; norm_num at hv)
        have hVfin : Module.finrank ℝ V = n + 3 := by simp [V]
        omega
      rw [← Module.finrank_eq_rank]
      rw [hfin]
      exact_mod_cast (show 1 < n + 2 by omega)
    have hcompl_conn : IsConnected ({st₁ nv_S}ᶜ : Set (ℝ ∙ v)ᗮ) :=
      isConnected_compl_singleton_of_one_lt_rank hrank_orth (st₁ nv_S)
    have himg : st₁.symm '' ({st₁ nv_S}ᶜ : Set (ℝ ∙ v)ᗮ) = U₁₂ := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hmem_src : st₁.symm u ∈ st₁.source := st₁.map_target (by simp [hst₁_tgt])
        have hne_v : st₁.symm u ≠ v_S := by simpa [hst₁_src] using hmem_src
        have hne_nv : st₁.symm u ≠ nv_S := by
          intro h
          apply hu
          rw [Set.mem_singleton_iff, ← h, st₁.right_inv (by simp [hst₁_tgt])]
        exact ⟨hne_v, hne_nv⟩
      · rintro ⟨hne_v, hne_nv⟩
        refine ⟨st₁ y, ?_, st₁.left_inv (by simp [hst₁_src, hne_v])⟩
        intro h
        rw [Set.mem_singleton_iff] at h
        have h1 := st₁.injOn (by simp [hst₁_src, hne_v]) (by simp [hst₁_src, hv_ne_nv.symm]) h
        exact hne_nv h1
    rw [← himg]
    exact hcompl_conn.image st₁.symm hst₁_symm_cont.continuousOn
  have hs_agree : ∀ y ∈ U₁₂, s₁ y = s₂ y := by
    haveI : PreconnectedSpace U₁₂ := isPreconnected_iff_preconnectedSpace.mp hU₁₂_conn.isPreconnected
    have hcont1 : Continuous (fun y : U₁₂ => s₁ y.val) :=
      F₁.continuous.comp (st₁.continuousOn.comp_continuous continuous_subtype_val
        (fun y => by simp [hst₁_src, y.property.1]))
    have hcont2 : Continuous (fun y : U₁₂ => s₂ y.val) :=
      F₂.continuous.comp (st₂.continuousOn.comp_continuous continuous_subtype_val
        (fun y => by simp [hst₂_src, y.property.2]))
    have hcomp : p ∘ (fun y : U₁₂ => s₁ y.val) = p ∘ (fun y : U₁₂ => s₂ y.val) := by
      ext y
      simp only [Function.comp_apply, hs₁_sec y.val y.property.1, hs₂_sec y.val y.property.2]
    have hw_mem : w_S ∈ U₁₂ := ⟨hw_ne_v, hw_ne_nv⟩
    have heq_at_w : (fun y : U₁₂ => s₁ y.val) ⟨w_S, hw_mem⟩ =
        (fun y : U₁₂ => s₂ y.val) ⟨w_S, hw_mem⟩ := by
      dsimp [s₁, s₂]; rw [hF₁_base, hF₂_base]
    have hall := hcov.eq_of_comp_eq hcont1 hcont2 hcomp ⟨w_S, hw_mem⟩ heq_at_w
    intro y hy
    exact congrFun hall ⟨y, hy⟩
  -- 5. Glue s₁ and s₂ into a continuous global section s : S → E
  let s : S → E := fun y => if y = v_S then s₂ y else s₁ y
  have hs_sec : ∀ y : S, p (s y) = y := by
    intro y
    dsimp [s]
    split_ifs with h
    · subst h; exact hs₂_sec v_S hv_ne_nv
    · exact hs₁_sec y h
  have hs_cont : Continuous s := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyv : y = v_S
    · subst hyv
      have hopen : IsOpen ({nv_S}ᶜ : Set S) := isOpen_compl_singleton
      have hmem : v_S ∈ ({nv_S}ᶜ : Set S) := hv_ne_nv
      have heq_on : Set.EqOn s s₂ {nv_S}ᶜ := by
        intro z hz
        dsimp [s]
        split_ifs with hzv
        · rfl
        · exact hs_agree z ⟨hzv, hz⟩
      have hcont2 : ContinuousOn s₂ {nv_S}ᶜ :=
        F₂.continuous.comp_continuousOn (by simpa [hst₂_src] using st₂.continuousOn)
      exact (hcont2.congr heq_on).continuousAt (hopen.mem_nhds hmem)
    · have hopen : IsOpen ({v_S}ᶜ : Set S) := isOpen_compl_singleton
      have hmem : y ∈ ({v_S}ᶜ : Set S) := hyv
      have heq_on : Set.EqOn s s₁ {v_S}ᶜ := by
        intro z hz
        dsimp [s]
        rw [if_neg (by simpa using hz)]
      have hcont1 : ContinuousOn s₁ {v_S}ᶜ :=
        F₁.continuous.comp_continuousOn (by simpa [hst₁_src] using st₁.continuousOn)
      exact (hcont1.congr heq_on).continuousAt (hopen.mem_nhds hmem)
  -- 6. Range of s is nonempty, closed, and open in connected E, hence univ
  have hs_surj : Function.Surjective s := by
    have hne : (Set.range s).Nonempty := ⟨s w_S, w_S, rfl⟩
    have hclosed : IsClosed (Set.range s) := by
      simpa [Set.image_univ] using (isCompact_univ.image hs_cont).isClosed
    have hopen : IsOpen (Set.range s) := by
      rw [isOpen_iff_mem_nhds]
      rintro e ⟨y, rfl⟩
      obtain ⟨φ, hφ_src, hφ_eq⟩ := hp (s y)
      let W : Set E := φ.source ∩ φ ⁻¹' (s ⁻¹' φ.source)
      have hW_open : IsOpen W := by
        have h1 := φ.continuousOn.isOpen_inter_preimage φ.open_source
          (φ.open_source.preimage hs_cont)
        exact h1
      have he_W : s y ∈ W := by
        refine ⟨hφ_src, ?_⟩
        simp only [Set.mem_preimage, ← hφ_eq, hs_sec y]
        exact hφ_src
      refine Filter.mem_of_superset (hW_open.mem_nhds he_W) ?_
      intro e' he'
      have he'_src : e' ∈ φ.source := he'.1
      have hse'_src : s (φ e') ∈ φ.source := he'.2
      have hφ_eq' : φ (s (φ e')) = φ e' := by
        rw [← hφ_eq]; exact hs_sec (p e')
      exact ⟨φ e', φ.injOn hse'_src he'_src hφ_eq'⟩
    have huniv : Set.range s = Set.univ :=
      (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
    exact Set.range_eq_univ.mp huniv
  -- 7. Conclude Bijective p
  refine ⟨?_, hp_surj⟩
  intro e₁ e₂ heq
  obtain ⟨y₁, rfl⟩ := hs_surj e₁
  obtain ⟨y₂, rfl⟩ := hs_surj e₂
  rw [hs_sec y₁, hs_sec y₂] at heq
  rw [heq]
