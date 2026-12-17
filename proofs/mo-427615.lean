import OMAStatements.S_mo_427615

/- Crux: for every natural n with 2 ≤ n, every compact totally disconnected
   C ⊆ Sphere n, every c ∈ C, and every open U ⊆ Sphere n with c ∈ U,
   there is an open V ⊆ U containing c such that V \ C is nonempty and connected. -/

open OMA.S_mo_427615 Set Topology Function Filter Metric unitInterval

namespace OMA.Mo427615

private theorem circle_homotopy_lift {X : Type*} [MetricSpace X] [CompactSpace X]
    (H : I × X → AddCircle (1 : ℝ)) (hH : Continuous H)
    (a : ℝ) (h₀ : ∀ x, H (0, x) = (a : AddCircle (1 : ℝ))) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x, (g x : AddCircle (1 : ℝ)) = H (1, x) := by
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  obtain ⟨e, he, heq⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) 0
  have hz : (0 : AddCircle (1 : ℝ)) ∈ e.target := by
    simpa [← heq] using e.map_source he
  obtain ⟨ε, hε, hεe⟩ := Metric.isOpen_iff.1 e.open_target 0 hz
  obtain ⟨δ, hδ, hδH⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hH) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) δ⁻¹)
  have hN₀ : 0 < (N : ℝ) := by
    have := (le_max_left (1 : ℝ) δ⁻¹).trans_lt hN
    linarith
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN₀, mul_comm, ← inv_lt_iff_one_lt_mul₀ hδ]
    exact (le_max_right (1 : ℝ) δ⁻¹).trans_lt hN
  let t (i : ℕ) (hi : i ≤ N) : I := ⟨(i : ℝ) / (N : ℝ), div_nonneg (by positivity) hN₀.le,
    (div_le_one hN₀).2 (by exact_mod_cast hi)⟩
  have ht₀ (h : 0 ≤ N) : t 0 h = 0 := by ext; simp [t]
  have ht₁ (h : N ≤ N) : t N h = 1 := by ext; simp [t, hN₀.ne']
  have aux (i : ℕ) (hi : i ≤ N) :
      ∃ g : X → ℝ, Continuous g ∧ ∀ x, q (g x) = H (t i hi, x) := by
    induction i with
    | zero => exact ⟨fun _ => a, continuous_const, fun x => by simp [q, ht₀, h₀]⟩
    | succ i ih =>
      have hi' : i ≤ N := (Nat.le_succ i).trans hi
      obtain ⟨g, hg, hqg⟩ := ih hi'
      let d (x : X) := H (t (i + 1) hi, x) - H (t i hi', x)
      have hd : Continuous d := by
        exact (hH.comp (continuous_const.prodMk continuous_id)).sub
          (hH.comp (continuous_const.prodMk continuous_id))
      have hde (x : X) : d x ∈ e.target := by
        apply hεe
        rw [mem_ball, dist_zero_right]
        change ‖H (t (i + 1) hi, x) - H (t i hi', x)‖ < ε
        rw [← dist_eq_norm]
        apply hδH
        rw [dist_prod_same_right, Subtype.dist_eq, Real.dist_eq]
        change |((i + 1 : ℕ) : ℝ) / (N : ℝ) - (i : ℝ) / (N : ℝ)| < δ
        rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        exact hNδ
      refine ⟨fun x => g x + e.symm (d x),
        hg.add (e.continuousOn_invFun.comp_continuous hd hde), fun x => ?_⟩
      have hx : (e.symm (d x) : AddCircle (1 : ℝ)) = d x := by
        rw [heq]
        exact e.right_inv (hde x)
      change ((g x + e.symm (d x) : ℝ) : AddCircle (1 : ℝ)) = _
      rw [AddCircle.coe_add, show (g x : AddCircle (1 : ℝ)) = _ from hqg x, hx]
      exact add_sub_cancel _ _
  obtain ⟨g, hg, hqg⟩ := aux N le_rfl
  exact ⟨g, hg, fun x => by simpa [ht₁] using hqg x⟩

private theorem joinedIn_compl_union {X : Type*} [MetricSpace X] [LocallyPathConnectedSpace X]
    (lift : ∀ F : X → AddCircle (1 : ℝ), Continuous F →
      ∃ g : X → ℝ, Continuous g ∧ ∀ z, (g z : AddCircle (1 : ℝ)) = F z)
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    {x y : X} (hxyA : JoinedIn Aᶜ x y) (hxyB : JoinedIn Bᶜ x y) :
    JoinedIn (A ∪ B)ᶜ x y := by
  classical
  by_contra hxy
  let P := pathComponentIn (A ∪ B)ᶜ x
  let Q := (A ∪ B)ᶜ \ P
  have hP : IsOpen P := (hA.union hB).isOpen_compl.pathComponentIn _
  have hQ : IsOpen Q := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    refine mem_of_superset (((hA.union hB).isOpen_compl.pathComponentIn z).mem_nhds
      (mem_pathComponentIn_self hz.1)) ?_
    intro w hw
    exact ⟨hw.target_mem, fun hp => hz.2 (hp.trans hw.symm)⟩
  have hPQ : Disjoint Q P := disjoint_left.2 fun _ hz hp => hz.2 hp
  have hfront : frontier P ⊆ A ∪ B := by
    intro z hz
    by_contra h
    have hp : z ∉ P := (hP.frontier_eq ▸ hz).2
    exact disjoint_left.1 (hPQ.frontier_right hQ) ⟨h, hp⟩ hz
  obtain ⟨f, hfA, hfB, _⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  let t (z : X) : ℝ := f z / 2
  have ht : Continuous t := f.continuous.div_const 2
  have htA : ∀ z ∈ A, t z = 0 := fun z hz => by simp [t, hfA hz]
  have htB : ∀ z ∈ B, t z = 1 / 2 := fun z hz => by simp [t, hfB hz]
  let small := P.piecewise t fun z => -t z
  let large := P.piecewise t fun z => 1 - t z
  have hsmall : ContinuousOn small Bᶜ := by
    apply ContinuousOn.piecewise _ ht.continuousOn ht.neg.continuousOn
    intro z hz
    rcases hfront hz.2 with ha | hb
    · simp [htA z ha]
    · exact (hz.1 hb).elim
  have hlarge : ContinuousOn large Aᶜ := by
    apply ContinuousOn.piecewise _ ht.continuousOn (continuous_const.sub ht).continuousOn
    intro z hz
    rcases hfront hz.2 with ha | hb
    · exact (hz.1 ha).elim
    · change t z = 1 - t z
      rw [htB z hb]
      norm_num
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  have hcover : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hvalues (z : X) : q (large z) = q (small z) := by
    by_cases hz : z ∈ P
    · simp [large, small, hz]
    · simp only [large, small, piecewise_eq_of_notMem P _ _ hz]
      rw [show 1 - t z = -t z + 1 by ring]
      exact AddCircle.coe_add_period (1 : ℝ) (-t z)
  let F : X → AddCircle (1 : ℝ) := q ∘ small
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← show Aᶜ ∪ Bᶜ = univ by
      rw [← compl_inter, hAB.inter_eq, compl_empty],
      continuousOn_union_iff_of_isOpen hA.isOpen_compl hB.isOpen_compl]
    exact ⟨(hcover.continuous.comp_continuousOn hlarge).congr (fun z _ => (hvalues z).symm),
      hcover.continuous.comp_continuousOn hsmall⟩
  obtain ⟨g, hg, hgF⟩ := lift F hF
  have hx : x ∈ P :=
    mem_pathComponentIn_self (by simpa using ⟨hxyA.source_mem, hxyB.source_mem⟩)
  have hsa : small x = t x := piecewise_eq_of_mem P _ _ hx
  have hla : large x = t x := piecewise_eq_of_mem P _ _ hx
  let g' (z : X) := g z - (g x - small x)
  have hg' : Continuous g' := hg.sub continuous_const
  have hg'F (z : X) : q (g' z) = F z := by
    change ((g z - (g x - small x) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hgF z, hgF x]
    change F z - (F x - F x) = F z
    simp
  have hg'x : g' x = small x := by dsimp [g']; ring
  let R := range hxyA.somePath
  let S := range hxyB.somePath
  have hR : IsPreconnected R := isPreconnected_range hxyA.somePath.continuous
  have hS : IsPreconnected S := isPreconnected_range hxyB.somePath.continuous
  have hRA : R ⊆ Aᶜ := by rintro _ ⟨s, rfl⟩; exact hxyA.somePath_mem s
  have hSB : S ⊆ Bᶜ := by rintro _ ⟨s, rfl⟩; exact hxyB.somePath_mem s
  have hR' := hcover.eqOn_of_comp_eqOn hR hg'.continuousOn (hlarge.mono hRA)
    (fun z _ => (hg'F z).trans (hvalues z).symm)
    (show x ∈ R from ⟨0, hxyA.somePath.source⟩) (hg'x.trans (hsa.trans hla.symm))
    (show y ∈ R from ⟨1, hxyA.somePath.target⟩)
  have hS' := hcover.eqOn_of_comp_eqOn hS hg'.continuousOn (hsmall.mono hSB)
    (fun z _ => hg'F z) (show x ∈ S from ⟨0, hxyB.somePath.source⟩) hg'x
    (show y ∈ S from ⟨1, hxyB.somePath.target⟩)
  have hy : y ∉ P := hxy
  have heq := hR'.symm.trans hS'
  simp only [small, large, piecewise_eq_of_notMem P _ _ hy] at heq
  linarith

private theorem compact_split {X : Type*} [TopologicalSpace X] [T2Space X]
    {D : Set X} (hD : IsCompact D) (hTD : IsTotallyDisconnected D)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    ∃ A B : Set X, IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧ A ∪ B = D ∧ x ∈ A ∧ y ∈ B := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have : TotallyDisconnectedSpace D := totallyDisconnectedSpace_subtype_iff.mpr hTD
  let x' : D := ⟨x, hx⟩
  let y' : D := ⟨y, hy⟩
  have hne : x' ∈ ({y'} : Set D)ᶜ := by
    exact fun hz => hxy (congrArg Subtype.val (mem_singleton_iff.1 hz))
  obtain ⟨W, hW, hxW, hWy⟩ := compact_exists_isClopen_in_isOpen isOpen_compl_singleton hne
  refine ⟨Subtype.val '' W, Subtype.val '' Wᶜ, hW.isClosed.isCompact.image continuous_subtype_val,
    hW.compl.isClosed.isCompact.image continuous_subtype_val, ?_, ?_,
    ⟨x', hxW, rfl⟩, ⟨y', fun hyW => hWy hyW (mem_singleton _), rfl⟩⟩
  · exact disjoint_compl_right.image (Subtype.val_injective.injOn (s := univ))
      (subset_univ _) (subset_univ _)
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_val]

private theorem joinedIn_compl_of_totallyDisconnected {X : Type*}
    [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
    (lift : ∀ F : X → AddCircle (1 : ℝ), Continuous F →
      ∃ g : X → ℝ, Continuous g ∧ ∀ z, (g z : AddCircle (1 : ℝ)) = F z)
    {D : Set X} (hD : IsClosed D) (hTD : IsTotallyDisconnected D) {x y : X}
    (hjoin : Joined x y)
    (hpoints : ∀ p ∈ D, JoinedIn ({p} : Set X)ᶜ x y) :
    JoinedIn Dᶜ x y := by
  classical
  by_contra hxy
  let cuts : Set (Set X) := {s | s ⊆ D ∧ IsClosed s ∧ ¬ JoinedIn sᶜ x y}
  have hcuts : D ∈ cuts := ⟨Subset.rfl, hD, hxy⟩
  obtain ⟨M, _, hM⟩ := zorn_superset_nonempty cuts (fun c hc hchain hne => by
    have : Nonempty c := ⟨⟨hne.some, hne.some_mem⟩⟩
    have hclosed (s : c) : IsClosed s.val := (hc s.property).2.1
    have hdir : Directed (· ⊇ ·) (fun s : c => s.val) := by
      intro s t
      by_cases heq : s.val = t.val
      · exact ⟨s, Subset.rfl, by change t.val ⊇ s.val; rw [heq]⟩
      rcases hchain s.2 t.2 heq with h | h
      · exact ⟨s, Subset.rfl, h⟩
      · exact ⟨t, h, Subset.rfl⟩
    refine ⟨⋂ s : c, s.val, ⟨?_, isClosed_iInter hclosed, ?_⟩, ?_⟩
    · exact (iInter_subset _ (⟨hne.some, hne.some_mem⟩ : c)).trans (hc hne.some_mem).1
    · rintro ⟨γ, hγ⟩
      have hU : ∀ z ∈ ⋂ s : c, s.val, (range γ)ᶜ ∈ 𝓝 z := by
        intro z hz
        apply (isCompact_range γ.continuous).isClosed.isOpen_compl.mem_nhds
        rintro ⟨t, rfl⟩
        exact hγ t hz
      obtain ⟨s, hs⟩ := exists_subset_nhds_of_compactSpace hdir hclosed hU
      exact (hc s.property).2.2 ⟨γ, fun t ht => hs ht ⟨t, rfl⟩⟩
    · intro s hs
      exact iInter_subset _ (⟨s, hs⟩ : c)) D hcuts
  have hsub : M.Subsingleton := by
    intro p hp q hq
    by_contra hpq
    obtain ⟨A, B, hA, hB, hd, heq, hpA, hqB⟩ :=
      compact_split hM.1.2.1.isCompact (fun u hu => hTD u (hu.trans hM.1.1)) hp hq hpq
    have hAM : A ⊆ M := heq ▸ subset_union_left
    have hBM : B ⊆ M := heq ▸ subset_union_right
    have hxyA : JoinedIn Aᶜ x y := by
      by_contra hcut
      have hEq := hM.eq_of_superset ⟨hAM.trans hM.1.1, hA.isClosed, hcut⟩ hAM
      exact disjoint_left.1 hd (hEq ▸ hq) hqB
    have hxyB : JoinedIn Bᶜ x y := by
      by_contra hcut
      have hEq := hM.eq_of_superset ⟨hBM.trans hM.1.1, hB.isClosed, hcut⟩ hBM
      exact disjoint_left.1 hd hpA (hEq ▸ hp)
    exact hM.1.2.2 (heq ▸ joinedIn_compl_union lift hA.isClosed hB.isClosed hd hxyA hxyB)
  rcases M.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · exact hM.1.2.2 (by simpa [h] using joinedIn_univ.2 hjoin)
  · have hEq : M = {p} := Subset.antisymm (fun z hz => mem_singleton_iff.2 (hsub hz hp))
      (singleton_subset_iff.2 hp)
    exact hM.1.2.2 (hEq.symm ▸ hpoints p (hM.1.1 hp))

private noncomputable def ballHomeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {r : ℝ} (hr : 0 < r) : E ≃ₜ ball a r :=
  (Homeomorph.Set.univ E).symm.trans <|
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source a r).symm).trans <|
    ((OpenPartialHomeomorph.univBall a r).toHomeomorphSourceTarget).trans <|
    Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target a hr)

private theorem pathConnected_compl_closed_totallyDisconnected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hrank : 1 < Module.rank ℝ E) {D : Set E} (hD : IsClosed D)
    (hTD : IsTotallyDisconnected D) : IsPathConnected Dᶜ := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hrank)
  rw [isPathConnected_iff]
  refine ⟨?_, ?_⟩
  · by_contra h
    have hsub : Set.univ ⊆ D := by
      intro z _
      by_contra hz
      exact h ⟨z, hz⟩
    obtain ⟨a, b, hab⟩ := exists_pair_ne E
    exact hab (hTD univ hsub isPreconnected_univ (mem_univ a) (mem_univ b))
  intro x hx y hy
  let r : ℝ := max ‖x‖ ‖y‖ + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_left ‖x‖ ‖y‖, norm_nonneg x]
  have hxB : x ∈ ball (0 : E) r := by
    rw [mem_ball, dist_zero_right]
    dsimp [r]
    linarith [le_max_left ‖x‖ ‖y‖]
  have hyB : y ∈ ball (0 : E) r := by
    rw [mem_ball, dist_zero_right]
    dsimp [r]
    linarith [le_max_right ‖x‖ ‖y‖]
  let S := closedBall (0 : E) r
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hS : Convex ℝ S := convex_closedBall _ _
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  let x' : S := ⟨x, ball_subset_closedBall hxB⟩
  let y' : S := ⟨y, ball_subset_closedBall hyB⟩
  let D' := (Subtype.val : S → E) ⁻¹' D
  have hD' : IsClosed D' := hD.preimage continuous_subtype_val
  have hTD' : IsTotallyDisconnected D' := by
    apply Topology.IsEmbedding.subtypeVal.isTotallyDisconnected_image.mp
    exact fun u hu => hTD u (hu.trans (image_preimage_subset _ _))
  have hlift (F : S → AddCircle (1 : ℝ)) (hF : Continuous F) :
      ∃ g : S → ℝ, Continuous g ∧ ∀ z, (g z : AddCircle (1 : ℝ)) = F z := by
    let H (p : I × S) : S :=
      ⟨(1 - (p.1 : ℝ)) • x + (p.1 : ℝ) • (p.2 : E), hS x'.2 p.2.2
        (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)⟩
    have hH : Continuous H := by fun_prop
    have h₀ (z : S) : H (0, z) = x' := by apply Subtype.ext; simp [H, x']
    have h₁ (z : S) : H (1, z) = z := by apply Subtype.ext; simp [H]
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (F x')
    obtain ⟨g, hg, hqg⟩ := circle_homotopy_lift (F ∘ H) (hF.comp hH) a
      (fun z => by simp [h₀, ha])
    exact ⟨g, hg, fun z => by simpa [h₁] using hqg z⟩
  have : PathConnectedSpace S :=
    isPathConnected_iff_pathConnectedSpace.mp (hS.isPathConnected ⟨x, x'.2⟩)
  have hjoin : Joined x' y' := PathConnectedSpace.joined _ _
  have hs (p : S) (hpD : p ∈ D') : JoinedIn ({p} : Set S)ᶜ x' y' := by
    have hball : JoinedIn (ball (0 : E) r \ {(p : E)}) x y := by
      by_cases hp : (p : E) ∈ ball (0 : E) r
      · let e := ballHomeomorph (0 : E) hr
        let p' : ball (0 : E) r := ⟨p, hp⟩
        have hset : e.symm ⁻¹' ({e.symm p'} : Set E)ᶜ =
            ({p'} : Set (ball (0 : E) r))ᶜ := by ext z; simp
        have hpcon : IsPathConnected (({p'} : Set (ball (0 : E) r))ᶜ) := by
          rw [← hset, e.symm.isPathConnected_preimage]
          exact isPathConnected_compl_singleton_of_one_lt_rank hrank _
        have ha : (⟨x, hxB⟩ : ball (0 : E) r) ∈ ({p'} : Set (ball (0 : E) r))ᶜ := by
          intro h
          have eq : x = (p : E) := congrArg Subtype.val (mem_singleton_iff.1 h)
          exact hx (by rw [eq]; exact hpD)
        have hb : (⟨y, hyB⟩ : ball (0 : E) r) ∈ ({p'} : Set (ball (0 : E) r))ᶜ := by
          intro h
          have eq : y = (p : E) := congrArg Subtype.val (mem_singleton_iff.1 h)
          exact hy (by rw [eq]; exact hpD)
        exact ((hpcon.joinedIn _ ha _ hb).map continuous_subtype_val).mono
          (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z.2, fun h => hz (Subtype.ext (mem_singleton_iff.1 h))⟩)
      · exact ((isPathConnected_ball hr).joinedIn _ hxB _ hyB).mono
          (fun z hz => ⟨hz, fun he => hp ((mem_singleton_iff.1 he) ▸ hz)⟩)
    obtain ⟨γ, hγ⟩ := hball
    refine ⟨⟨⟨fun t => ⟨γ t, ball_subset_closedBall (hγ t).1⟩, ?_⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩, ?_⟩
    · exact γ.continuous.subtype_mk _
    · intro t ht
      exact (hγ t).2 (congrArg Subtype.val (mem_singleton_iff.1 ht))
  exact ((joinedIn_compl_of_totallyDisconnected hlift hD' hTD' hjoin hs).map
    continuous_subtype_val).mono (by rintro _ ⟨z, hz, rfl⟩; exact hz)

private theorem sphere_punctured_basis (n : ℕ) (hn : 2 ≤ n) (C : Set (Sphere n))
    (hC : IsCompact C) (hTD : IsTotallyDisconnected C)
    (c : Sphere n) (_hc : c ∈ C) (U : Set (Sphere n)) (hU : IsOpen U) (hcU : c ∈ U) :
    ∃ V, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ IsConnected (V \ C) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let e : OpenPartialHomeomorph (Sphere n) E := chartAt E c
  have hce : c ∈ e.source := mem_chart_source E c
  have he : e.target = univ := stereographic'_target _
  have hej : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding (by simpa using he)
  have hcj : e.symm (e c) = c := e.left_inv hce
  have hcpre : e c ∈ e.symm ⁻¹' U := by rwa [mem_preimage, hcj]
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (hU.preimage hej.continuous) (e c) hcpre
  let b := ballHomeomorph (e c) hr
  let g : E → Sphere n := fun z => e.symm (b z : E)
  have hg : IsOpenEmbedding g :=
    hej.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp b.isOpenEmbedding)
  refine ⟨range g, hg.isOpenMap.isOpen_range, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := b.surjective ⟨e c, mem_ball_self hr⟩
    exact ⟨z, (congrArg (fun p : ball (e c) r => e.symm p) hz).trans hcj⟩
  · rintro _ ⟨z, rfl⟩
    exact hrs (b z).2
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E by simpa [E] using (show 1 < n from hn))
  have hd : IsTotallyDisconnected (g ⁻¹' C) := by
    apply hg.isEmbedding.isTotallyDisconnected_image.mp
    exact fun u hu => hTD u (hu.trans (image_preimage_subset _ _))
  have hp := (pathConnected_compl_closed_totallyDisconnected hrank
    (hC.isClosed.preimage hg.continuous) hd).image hg.continuous
  have heq : g '' (g ⁻¹' C)ᶜ = range g \ C := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨mem_range_self _, hv⟩
    · rintro ⟨⟨v, rfl⟩, hv⟩
      exact ⟨v, hv, rfl⟩
  exact heq ▸ hp.isConnected

private theorem compactification_of_punctured_basis {Y : Type*}
    [MetricSpace Y] [CompactSpace Y] [LocallyConnectedSpace Y]
    (C : Set Y) (hC : IsCompact C) (hTD : IsTotallyDisconnected C)
    (basis : ∀ c ∈ C, ∀ U, IsOpen U → c ∈ U →
      ∃ V, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ IsConnected (V \ C)) :
    Nonempty (FreudenthalCompactification (Cᶜ : Set Y) ≃ₜ Y) := by
  classical
  let X := (Cᶜ : Set Y)
  let j : X → Y := Subtype.val
  let K := {s : Set X // IsCompact s}
  let E := FreudenthalEnd X
  let P := FreudenthalCompactification X
  let pt : X → P := FreudenthalCompactification.point
  let en : E → P := FreudenthalCompactification.endPoint
  let comp (k : K) (x : X) := connectedComponentIn k.valᶜ x
  have hX : IsOpen (Cᶜ : Set Y) := hC.isClosed.isOpen_compl
  have hj : IsOpenEmbedding j := hX.isOpenEmbedding_subtypeVal
  have : LocallyConnectedSpace X := hX.locallyConnectedSpace
  have : LocallyCompactSpace X := hX.locallyCompactSpace
  have : Nonempty K := ⟨⟨∅, isCompact_empty⟩⟩
  have image_pre (V : Set Y) : j '' (j ⁻¹' V) = V \ C := by
    change Subtype.val '' (Subtype.val ⁻¹' V : Set X) = V \ C
    rw [Subtype.image_preimage_coe, inter_comm]
    rfl
  have densej : DenseRange j := by
    intro y
    apply mem_closure_iff_nhds.2
    intro U hU
    by_cases hy : y ∈ C
    · obtain ⟨W, hWU, hWo, hyW⟩ := _root_.mem_nhds_iff.1 hU
      obtain ⟨V, _, _, hVW, hV⟩ := basis y hy W hWo hyW
      obtain ⟨z, hzV, hzC⟩ := hV.nonempty
      exact ⟨z, hWU (hVW hzV), ⟨⟨z, hzC⟩, rfl⟩⟩
    · exact ⟨y, mem_of_mem_nhds hU, ⟨⟨y, hy⟩, rfl⟩⟩
  have near_closure {V : Set Y} {S : Set X} (hV : IsOpen V) (hVS : j ⁻¹' V ⊆ S) :
      V ⊆ closure (j '' S) := by
    intro c hc
    apply mem_closure_iff_nhds.2
    intro U hU
    obtain ⟨y, hy, ⟨z, rfl⟩⟩ :=
      mem_closure_iff_nhds.1 (densej c) (U ∩ V) (inter_mem hU (hV.mem_nhds hc))
    exact ⟨j z, hy.1, ⟨z, hVS hy.2, rfl⟩⟩
  have punctured (c : C) (k : K) :
      ∃ V, IsOpen V ∧ (c : Y) ∈ V ∧ j ⁻¹' V ⊆ k.valᶜ ∧
        IsPreconnected (j ⁻¹' V) ∧ (j ⁻¹' V).Nonempty := by
    have hok : IsOpen (j '' k.val)ᶜ := (k.2.image hj.continuous).isClosed.isOpen_compl
    have hck : (c : Y) ∈ (j '' k.val)ᶜ := by
      rintro ⟨z, _, hz⟩
      apply z.2
      change z.val ∈ C
      change z.val = c.val at hz
      rw [hz]
      exact c.2
    obtain ⟨V, hV, hcV, hVk, hconn⟩ := basis c c.2 _ hok hck
    refine ⟨V, hV, hcV, fun z hz hzk => hVk hz ⟨z, hzk, rfl⟩, ?_, ?_⟩
    · apply hj.isInducing.isPreconnected_image.mp
      rw [image_pre]
      exact hconn.isPreconnected
    · obtain ⟨z, hz, hzC⟩ := hconn.nonempty
      exact ⟨⟨z, hzC⟩, hz⟩
  have stay {k : K} {a : X} {V : Set Y} {c : Y} (hV : IsOpen V) (hcV : c ∈ V)
      (hVk : j ⁻¹' V ⊆ k.valᶜ) (hconn : IsPreconnected (j ⁻¹' V))
      (hc : c ∈ closure (j '' comp k a)) :
      j ⁻¹' V ⊆ comp k a := by
    obtain ⟨_, hwV, ⟨w, hw, rfl⟩⟩ := mem_closure_iff_nhds.1 hc V (hV.mem_nhds hcV)
    have hsub := hconn.subset_connectedComponentIn hwV hVk
    change j ⁻¹' V ⊆ connectedComponentIn k.valᶜ a
    rwa [connectedComponentIn_eq hw]
  let Good (c : C) (k : K) (S : Set X) :=
    (∃ x ∈ k.valᶜ, S = comp k x) ∧ (c : Y) ∈ closure (j '' S)
  have unique (c : C) (k : K) : ∃! S, Good c k S := by
    obtain ⟨V, hV, hcV, hVk, hconn, ⟨x, hxV⟩⟩ := punctured c k
    have hsub := hconn.subset_connectedComponentIn hxV hVk
    refine ⟨comp k x, ⟨⟨x, hVk hxV, rfl⟩, near_closure hV hsub hcV⟩, ?_⟩
    rintro _ ⟨⟨y, _, rfl⟩, hy⟩
    exact connectedComponentIn_eq (stay hV hcV hVk hconn hy hxV)
  let pick (c : C) (k : K) := (unique c k).exists.choose
  have good (c : C) (k : K) : Good c k (pick c k) := (unique c k).exists.choose_spec
  have eq_pick {c : C} {k : K} {S : Set X} (h : Good c k S) : S = pick c k :=
    (unique c k).unique h (good c k)
  let endOf (c : C) : E :=
    ⟨pick c, fun k => (good c k).1, fun k l hkl => by
      obtain ⟨x, hx, heq⟩ := (good c l).1
      have hcl := compl_subset_compl.mpr hkl
      have hm : pick c l ⊆ comp k x := heq ▸ connectedComponentIn_mono x hcl
      have he := eq_pick ⟨⟨x, hcl hx, rfl⟩,
        closure_mono (image_mono hm) (good c l).2⟩
      exact he ▸ hm⟩
  let limit (e : E) : Set Y := ⋂ k : K, closure (j '' e.component k)
  have directed (e : E) : Directed (· ⊇ ·) (fun k : K => closure (j '' e.component k)) := by
    intro k l
    exact ⟨⟨k.val ∪ l.val, k.2.union l.2⟩,
      closure_mono (image_mono (e.nested _ _ subset_union_left)),
      closure_mono (image_mono (e.nested _ _ subset_union_right))⟩
  have limit_ne (e : E) : (limit e).Nonempty := by
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (directed e)
    · intro k
      obtain ⟨x, hx, heq⟩ := e.isComponent k
      exact ⟨j x, subset_closure ⟨x, heq.symm ▸ mem_connectedComponentIn hx, rfl⟩⟩
    · exact fun _ => isClosed_closure.isCompact
    · exact fun _ => isClosed_closure
  have limit_in (e : E) : limit e ⊆ C := by
    intro y hy
    by_contra hyC
    let x : X := ⟨y, hyC⟩
    obtain ⟨s, hs, hxs⟩ := exists_compact_mem_nhds x
    let k : K := ⟨s, hs⟩
    obtain ⟨a, _, heq⟩ := e.isComponent k
    obtain ⟨_, ⟨v, hvs, hv⟩, ⟨w, hw, hw'⟩⟩ :=
      mem_closure_iff_nhds.1 (mem_iInter.1 hy k) (j '' s) (hj.isOpenMap.image_mem_nhds hxs)
    have hvw := hj.injective (hv.trans hw'.symm)
    exact (connectedComponentIn_subset k.valᶜ a (heq ▸ hw)) (hvw ▸ hvs)
  have limit_sub (e : E) : (limit e).Subsingleton := by
    intro a ha b hb
    by_contra hab
    obtain ⟨A, B, hA, hB, hAB, heq, haA, hbB⟩ :=
      compact_split hC hTD (limit_in e ha) (limit_in e hb) hab
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA.isClosed hB.isClosed hAB
    let s := (U ∪ V)ᶜ
    have hs : IsCompact (j ⁻¹' s) := by
      apply hj.isInducing.isCompact_iff.2
      rw [image_pre, sdiff_eq_left.2]
      · exact (hU.union hV).isClosed_compl.isCompact
      · rw [← heq]
        exact disjoint_compl_left.mono_right (union_subset_union hAU hBV)
    let k : K := ⟨j ⁻¹' s, hs⟩
    obtain ⟨x, _, hx⟩ := e.isComponent k
    have hsub : comp k x ⊆ j ⁻¹' U ∪ j ⁻¹' V := by
      intro z hz
      exact Classical.not_not.mp (connectedComponentIn_subset k.valᶜ x hz)
    have hd : comp k x ∩ (j ⁻¹' U ∩ j ⁻¹' V) = ∅ := by
      rw [← preimage_inter, hUV.inter_eq, preimage_empty, inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn _ _
      (hU.preimage hj.continuous) (hV.preimage hj.continuous) hsub hd with h | h
    · obtain ⟨_, hz, ⟨w, hw, rfl⟩⟩ :=
        mem_closure_iff_nhds.1 (mem_iInter.1 hb k) V (hV.mem_nhds (hBV hbB))
      exact disjoint_left.1 hUV (h (hx ▸ hw)) hz
    · obtain ⟨_, hz, ⟨w, hw, rfl⟩⟩ :=
        mem_closure_iff_nhds.1 (mem_iInter.1 ha k) U (hU.mem_nhds (hAU haA))
      exact disjoint_left.1 hUV hz (h (hx ▸ hw))
  let f : P → Y := fun z => match z with
    | .point x => j x
    | .endPoint e => (limit_ne e).some
  let g (y : Y) : P := if h : y ∈ C then en (endOf ⟨y, h⟩) else pt ⟨y, h⟩
  have gpt (x : X) : g (j x) = pt x := dif_neg x.2
  have gen (c : C) : g c = en (endOf c) := dif_pos c.2
  have fend (e : E) : f (en e) ∈ limit e := (limit_ne e).some_mem
  have end_ext (u v : E) (h : u.component = v.component) : u = v := by
    cases u
    cases v
    cases h
    rfl
  have left : LeftInverse g f := by
    intro z
    cases z with
    | point x => exact gpt x
    | endPoint e =>
      let c : C := ⟨f (en e), limit_in e (fend e)⟩
      rw [show f (FreudenthalCompactification.endPoint e) = (c : Y) from rfl, gen]
      have he : e.component = (endOf c).component :=
        funext fun k => eq_pick ⟨e.isComponent k, mem_iInter.1 (fend e) k⟩
      exact congrArg en (end_ext e (endOf c) he).symm
  have right : RightInverse g f := by
    intro y
    by_cases hy : y ∈ C
    · rw [show g y = en (endOf ⟨y, hy⟩) from gen ⟨y, hy⟩]
      exact limit_sub _ (fend _) (mem_iInter.2 fun k => (good ⟨y, hy⟩ k).2)
    · rw [show g y = pt ⟨y, hy⟩ from gpt ⟨y, hy⟩]
  let sector (k : K) (a : X) : Set P :=
    (pt '' comp k a) ∪ (en '' {e | e.component k = comp k a})
  have point_open {U : Set X} (hU : IsOpen U) : IsOpen (pt '' U) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)
  have sector_open {k : K} {a : X} (ha : a ∈ k.valᶜ) : IsOpen (sector k a) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨k, a, ha, rfl⟩)
  have hf : Continuous f := by
    apply continuous_def.2
    intro U hU
    rw [isOpen_iff_mem_nhds]
    intro z hz
    cases z with
    | point x =>
      exact mem_of_superset ((point_open (hU.preimage hj.continuous)).mem_nhds
        ⟨x, hz, rfl⟩) (by rintro _ ⟨w, hw, rfl⟩; exact hw)
    | endPoint e =>
      obtain ⟨k, hk⟩ := exists_subset_nhds_of_compactSpace (directed e) (fun _ => isClosed_closure)
        (U := U) (fun y hy => hU.mem_nhds ((limit_sub e (fend e) hy) ▸ hz))
      obtain ⟨a, ha, he⟩ := e.isComponent k
      refine mem_of_superset ((sector_open ha).mem_nhds (Or.inr ⟨e, he, rfl⟩)) ?_
      rintro _ (⟨x, hx, rfl⟩ | ⟨e', he', rfl⟩)
      · exact hk (subset_closure ⟨x, he.symm ▸ hx, rfl⟩)
      · exact hk ((he'.trans he.symm) ▸ mem_iInter.1 (fend e') k)
  have hg : Continuous g := by
    apply continuous_generateFrom_iff.2
    rintro _ (⟨U, hU, rfl⟩ | ⟨k, a, ha, rfl⟩)
    · have heq : g ⁻¹' (pt '' U) = j '' U := by
        ext y
        constructor
        · rintro ⟨x, hx, he⟩
          exact ⟨x, hx, (congrArg f he).trans (right y)⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, (gpt x).symm⟩
      exact heq.symm ▸ hj.isOpenMap U hU
    change IsOpen (g ⁻¹' sector k a)
    rw [isOpen_iff_mem_nhds]
    intro y hy
    by_cases hyC : y ∈ C
    · let c : C := ⟨y, hyC⟩
      have hy' : en (endOf c) ∈ sector k a := by
        rw [← gen c]
        exact hy
      have hp : pick c k = comp k a := by
        rcases hy' with ⟨x, _, h⟩ | ⟨e, he, h⟩
        · cases h
        · exact (congrArg (fun w : E => w.component k)
            (FreudenthalCompactification.endPoint.inj h)).symm.trans he
      obtain ⟨V, hV, hc, hVk, hconn, _⟩ := punctured c k
      have hsub : j ⁻¹' V ⊆ comp k a :=
        stay hV hc hVk hconn (hp ▸ (good c k).2)
      refine mem_of_superset (hV.mem_nhds hc) (fun z hz => ?_)
      by_cases hzC : z ∈ C
      · let d : C := ⟨z, hzC⟩
        have he := eq_pick (c := d) (k := k)
          ⟨⟨a, ha, rfl⟩, near_closure hV hsub hz⟩
        exact Or.inr ⟨endOf d, he.symm, (gen d).symm⟩
      · let x : X := ⟨z, hzC⟩
        exact Or.inl ⟨x, hsub hz, (gpt x).symm⟩
    · let x : X := ⟨y, hyC⟩
      have hy' : pt x ∈ sector k a := by rw [← gpt x]; exact hy
      have hx : x ∈ comp k a := by
        rcases hy' with ⟨w, hw, h⟩ | ⟨e, _, h⟩
        · exact FreudenthalCompactification.point.inj h ▸ hw
        · cases h
      have hO : IsOpen (j '' comp k a) :=
        hj.isOpenMap _ k.2.isClosed.isOpen_compl.connectedComponentIn
      refine mem_of_superset (hO.mem_nhds ⟨x, hx, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact Or.inl ⟨w, hw, (gpt w).symm⟩
  exact ⟨⟨⟨f, g, left, right⟩, hf, hg⟩⟩

end OMA.Mo427615

theorem OMA.solution : type_of% @OMA.S_mo_427615.main := by
  intro n hn C hC hTD
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have : LocallyConnectedSpace (Sphere n) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) (Sphere n)
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact OMA.Mo427615.compactification_of_punctured_basis C hC hTD
    (OMA.Mo427615.sphere_punctured_basis n hn C hC hTD)
