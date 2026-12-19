import OMAStatements.S_mo_251600

namespace TriangulationCW

open Set Metric Geometry Topology BigOperators OMA.S_mo_251600

variable {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}

lemma simplex_chart (s : Face K n) :
    ∃ (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin D → ℝ)) (p : s.1 → Fin n → ℝ),
      IsEmbedding f ∧ Set.range f = (affineSpan ℝ (s.1 : Set (Fin D → ℝ)) : Set _) ∧
      AffineIndependent ℝ p ∧ (∀ i, f (p i) = (i : Fin D → ℝ)) := by
  classical
  let A := affineSpan ℝ (s.1 : Set (Fin D → ℝ))
  have hs := K.nonempty_of_mem_faces s.2.1
  obtain ⟨a, ha⟩ := hs
  let a₀ : A := ⟨a, subset_affineSpan ℝ _ ha⟩
  let : Nonempty A := ⟨a₀⟩
  have hi := K.indep s.2.1
  have hd : Module.finrank ℝ A.direction = n := by
    have h := hi.finrank_vectorSpan (n := n) (by simpa using s.2.2)
    change Module.finrank ℝ (affineSpan ℝ (s.1 : Set (Fin D → ℝ))).direction = n
    rw [direction_affineSpan]
    rwa [Subtype.range_coe_subtype] at h
  let L : (Fin n → ℝ) ≃ₗ[ℝ] A.direction :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  let g : (Fin n → ℝ) ≃ᵃ[ℝ] A := L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ a₀)
  let f := A.subtype.comp g.toAffineMap
  let p : s.1 → Fin n → ℝ := fun i => g.symm ⟨i.1, subset_affineSpan ℝ _ i.2⟩
  have hfp (i : s.1) : f (p i) = i.1 := by simp [f, p]
  refine ⟨f, p, ?_, ?_, AffineIndependent.of_comp f ?_, hfp⟩
  · exact IsEmbedding.subtypeVal.comp ((AffineIsometryEquiv.vaddConst ℝ a₀).toHomeomorph.isEmbedding.comp
      L.toContinuousLinearEquiv.toHomeomorph.isEmbedding)
  · change Set.range (Subtype.val ∘ g) = _
    rw [g.surjective.range_comp, Subtype.range_coe_subtype]
    rfl
  · rw [show (f ∘ p) = Subtype.val from funext hfp]
    exact hi

lemma chart_interiors (s : Face K n)
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin D → ℝ)) (p : s.1 → Fin n → ℝ)
    (hf : IsEmbedding f)
    (hr : Set.range f = (affineSpan ℝ (s.1 : Set (Fin D → ℝ)) : Set _))
    (hfp : ∀ i, f (p i) = i.1) :
    f '' interior (convexHull ℝ (Set.range p)) =
      intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin D → ℝ))) := by
  have hverts : f '' Set.range p = (s.1 : Set (Fin D → ℝ)) := by
    rw [← Set.range_comp]
    simp [Function.comp_def, hfp, Subtype.range_coe_subtype]
  have hpre : f ⁻¹' convexHull ℝ (s.1 : Set (Fin D → ℝ)) = convexHull ℝ (Set.range p) := by
    rw [← hverts, ← f.image_convexHull, Set.preimage_image_eq _ hf.injective]
  let A := affineSpan ℝ (s.1 : Set (Fin D → ℝ))
  let g : (Fin n → ℝ) → A := fun x => ⟨f x, by change f x ∈ (A : Set _); rw [← hr]; exact Set.mem_range_self x⟩
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp hf
  have hgs : Function.Surjective g := by
    intro x
    have hx : x.val ∈ (A : Set _) := x.2
    rw [← hr] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy⟩
  let e : (Fin n → ℝ) ≃ₜ A :=
    hg.toHomeomorphOfSurjective hgs
  rw [intrinsicInterior, affineSpan_convexHull]
  change f '' interior (convexHull ℝ (Set.range p)) =
    Subtype.val '' interior (Subtype.val ⁻¹' convexHull ℝ (s.1 : Set (Fin D → ℝ)))
  rw [← hpre]
  change (Subtype.val ∘ e) '' interior (e ⁻¹' (Subtype.val ⁻¹' _)) = _
  rw [Set.image_comp, ← e.preimage_interior, Set.image_preimage_eq _ e.surjective]
  rfl

lemma basis_interior {ι : Type} [Fintype ι] (b : AffineBasis ι ℝ (Fin n → ℝ)) :
    interior (convexHull ℝ (Set.range b)) = {x | ∀ i, 0 < b.coord i x} := by
  classical
  rw [b.convexHull_eq_nonneg_coord]
  apply Set.Subset.antisymm
  · intro x hx i
    have hnon : 0 ≤ b.coord i x := interior_subset hx i
    by_contra! hnot
    have hzero : b.coord i x = 0 := le_antisymm hnot hnon
    let l : ℝ → Fin n → ℝ := AffineMap.lineMap x (b i)
    have hc : Continuous l := by
      dsimp only [l]
      fun_prop
    have hOpen : IsOpen (l ⁻¹' interior {x | ∀ i, 0 ≤ b.coord i x}) :=
      isOpen_interior.preimage hc
    have hmem : (0 : ℝ) ∈ l ⁻¹' interior {x | ∀ i, 0 ≤ b.coord i x} := by simpa [l] using hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen 0 hmem
    have hsmall : -(ε / 2) ∈ ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    have hn := interior_subset (hball hsmall) i
    change 0 ≤ b.coord i (AffineMap.lineMap x (b i) (-(ε / 2))) at hn
    rw [AffineMap.apply_lineMap, hzero, b.coord_apply_eq] at hn
    simp [AffineMap.lineMap_apply] at hn
    linarith
  · have hp : IsOpen {x | ∀ i, 0 < b.coord i x} := by
      rw [show {x | ∀ i, 0 < b.coord i x} = ⋂ i, b.coord i ⁻¹' Ioi 0 by ext; simp]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_Ioi.preimage (AffineMap.continuous_linear_iff.mp
          (b.coord i).linear.continuous_of_finiteDimensional)
    exact hp.subset_interior_iff.mpr fun _ h i => (h i).le

lemma closed_chart (s : Face K n)
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin D → ℝ)) (p : s.1 → Fin n → ℝ)
    (hfp : ∀ i, f (p i) = i.1) (t : Finset (Fin D → ℝ)) (ht : t ⊆ s.1) :
    f '' convexHull ℝ (Set.range (fun i : {i : s.1 // i.1 ∈ t} => p i.1)) =
      convexHull ℝ (t : Set (Fin D → ℝ)) := by
  rw [f.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hfp]
    exact i.2
  · intro hz
    exact ⟨p ⟨z, ht hz⟩, ⟨⟨⟨z, ht hz⟩, hz⟩, rfl⟩, hfp _⟩

lemma face_interiors (s : Face K n) {x : Fin D → ℝ}
    (hx : x ∈ convexHull ℝ (s.1 : Set (Fin D → ℝ))) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin D → ℝ))) ↔
      ∀ t : Finset (Fin D → ℝ), t ⊂ s.1 → x ∉ convexHull ℝ (t : Set (Fin D → ℝ)) := by
  classical
  obtain ⟨f, p, hf, hr, hp, hfp⟩ := simplex_chart s
  let b : AffineBasis s.1 ℝ (Fin n → ℝ) :=
    ⟨p, hp, hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using s.2.2)⟩
  have hall : f '' convexHull ℝ (Set.range b) = convexHull ℝ (s.1 : Set (Fin D → ℝ)) := by
    rw [f.image_convexHull]
    congr 1
    rw [← Set.range_comp]
    exact (congrArg Set.range (funext hfp)).trans Subtype.range_coe_subtype
  rw [← hall] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← chart_interiors s f b hf hr hfp]
  change y ∈ f ⁻¹' (f '' interior (convexHull ℝ (Set.range b))) ↔ _
  rw [Set.preimage_image_eq _ hf.injective, basis_interior b]
  change (∀ i, 0 < b.coord i y) ↔ _
  constructor
  · intro h t ht hyt
    obtain ⟨i, his, hit⟩ : ∃ i, i ∈ s.1 ∧ i ∉ t := by
      by_contra! hn
      exact ht.not_ge hn
    let j : s.1 := ⟨i, his⟩
    rw [← closed_chart s f (b : s.1 → Fin n → ℝ) hfp t ht.le] at hyt
    change y ∈ f ⁻¹' (f '' convexHull ℝ
      (Set.range (fun a : {a : s.1 // a.1 ∈ t} => b a.1))) at hyt
    rw [Set.preimage_image_eq _ hf.injective] at hyt
    have hzero : convexHull ℝ (Set.range (fun a : {a : s.1 // a.1 ∈ t} => b a.1)) ⊆
        b.coord j ⁻¹' ({0} : Set ℝ) := by
      apply convexHull_min _ ((convex_singleton 0).affine_preimage (b.coord j))
      rintro _ ⟨a, rfl⟩
      have hne : a.val ≠ j := fun e => hit (show j.val ∈ t from e ▸ a.2)
      change b.coord j (b a.val) ∈ ({0} : Set ℝ)
      rw [b.coord_apply_ne hne.symm]
      simp
    exact (h j).ne' (Set.mem_singleton_iff.mp (hzero hyt))
  · intro h j
    have hn : 0 ≤ b.coord j y := by
      rw [b.convexHull_eq_nonneg_coord] at hy
      exact hy j
    by_contra! hnot
    have hz : b.coord j y = 0 := le_antisymm hnot hn
    let t := s.1.erase j.1
    apply h t (Finset.erase_ssubset j.2)
    let I := Finset.univ.erase j
    have hv : f '' (b '' (I : Set s.1)) = (t : Set (Fin D → ℝ)) := by
      ext z
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        change f (p i) ∈ (t : Set (Fin D → ℝ))
        rw [hfp]
        exact Finset.mem_erase.mpr
          ⟨fun he => (Finset.ne_of_mem_erase hi) (Subtype.ext he), i.2⟩
      · intro hz'
        have hz'' : z ∈ s.1.erase j.1 := hz'
        let i : s.1 := ⟨z, Finset.mem_of_mem_erase hz''⟩
        refine ⟨b i, ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩, hfp _⟩
        exact fun he => (Finset.ne_of_mem_erase hz'') (congrArg Subtype.val he)
    rw [← hv, ← f.image_convexHull]
    refine ⟨y, ?_, rfl⟩
    have hsum : ∑ a ∈ I, b.coord a y = 1 := by
      dsimp only [I]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), b.sum_coord_apply_eq_one, hz, sub_zero]
    have heq : I.affineCombination ℝ b (fun a => b.coord a y) = y := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      dsimp only [I]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), b.linear_combination_coord_eq_self, hz,
        zero_smul, sub_zero]
    rw [← heq, affineCombination_eq_centerMass hsum]
    apply Finset.centerMass_mem_convexHull
    · intro a _
      rw [b.convexHull_eq_nonneg_coord] at hy
      exact hy a
    · rw [hsum]
      norm_num
    · exact fun a ha => ⟨a, ha, rfl⟩

lemma charMap (s : Face K n) :
    ∃ f : (Fin n → ℝ) → (Fin D → ℝ), IsEmbedding f ∧
      f '' closedBall 0 1 = convexHull ℝ (s.1 : Set (Fin D → ℝ)) ∧
      f '' ball 0 1 = intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin D → ℝ))) := by
  classical
  obtain ⟨f, p, hf, hr, hi, hp⟩ := simplex_chart s
  let t := convexHull ℝ (Set.range p)
  have ht := (Set.finite_range p).isCompact_convexHull ℝ
  have hlo : (interior t).Nonempty := by
    apply (Set.image_nonempty (f := f)).mp
    rw [chart_interiors s f p hf hr hp]
    apply Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
    exact convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces s.2.1))
  obtain ⟨e, ho, hc, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (Set.range p)) hlo ht.isBounded
  have hc' : e.symm '' closedBall 0 1 = t := by
    rw [← hc]
    change e.toEquiv.symm '' (e.toEquiv '' closure t) = t
    rw [e.toEquiv.symm_image_image, ht.isClosed.closure_eq]
  have ho' : e.symm '' ball 0 1 = interior t := by
    rw [← ho]
    exact e.toEquiv.symm_image_image (interior t)
  refine ⟨f ∘ e.symm, hf.comp e.symm.isEmbedding, ?_, ?_⟩
  · rw [Set.image_comp, hc']
    unfold t
    rw [f.image_convexHull]
    congr 1
    rw [← Set.range_comp]
    exact (congrArg Set.range (funext hp)).trans Subtype.range_coe_subtype
  · rw [Set.image_comp, ho', chart_interiors s f p hf hr hp]

lemma partialMap {X : Type*} [TopologicalSpace X]
    (F : (closedBall (0 : Fin n → ℝ) 1) → X) (hF : IsEmbedding F) :
    ∃ g : PartialEquiv (Fin n → ℝ) X, g.source = ball 0 1 ∧
      ContinuousOn g (closedBall 0 1) ∧ ContinuousOn g.symm g.target ∧
      ∀ x (hx : x ∈ closedBall 0 1), g x = F ⟨x, hx⟩ := by
  classical
  let f : (Fin n → ℝ) → X := fun x => if hx : x ∈ closedBall 0 1 then
    F ⟨x, hx⟩ else F ⟨0, mem_closedBall_self zero_le_one⟩
  have hval (x) (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) : f x = F ⟨x, hx⟩ :=
    dif_pos hx
  let G : (ball (0 : Fin n → ℝ) 1) → X :=
    fun x => F ⟨x.1, ball_subset_closedBall x.2⟩
  have hG : IsEmbedding G := hF.comp <|
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  let E := hG.toHomeomorph
  let inv : X → (Fin n → ℝ) := fun z => if hz : z ∈ Set.range G then
    (E.symm ⟨z, hz⟩).1 else 0
  let g : PartialEquiv (Fin n → ℝ) X :=
    { toFun := f
      invFun := inv
      source := ball 0 1
      target := Set.range G
      map_source' := fun x hx => ⟨⟨x, hx⟩, (hval x (ball_subset_closedBall hx)).symm⟩
      map_target' := fun z hz => by
        rw [show inv z = (E.symm ⟨z, hz⟩).1 from dif_pos hz]
        exact (E.symm ⟨z, hz⟩).2
      left_inv' := fun x hx => by
        rw [hval x (ball_subset_closedBall hx)]
        change inv (G ⟨x, hx⟩) = x
        rw [show inv (G ⟨x, hx⟩) = (E.symm ⟨G ⟨x, hx⟩, Set.mem_range_self _⟩).1 from
          dif_pos (Set.mem_range_self _)]
        simp [E]
      right_inv' := fun z hz => by
        rw [show inv z = (E.symm ⟨z, hz⟩).1 from dif_pos hz, hval _ (ball_subset_closedBall (E.symm ⟨z, hz⟩).2)]
        change (E (E.symm ⟨z, hz⟩)).1 = z
        rw [E.apply_symm_apply] }
  refine ⟨g, rfl, ?_, ?_, hval⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hF.continuous.congr (fun x => (hval x.1 x.2).symm)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp E.symm.continuous).congr
      (fun z => by
        change (E.symm z).1 = inv z.1
        have hz : inv z.val = (E.symm ⟨z.val, z.2⟩).val := dif_pos z.2
        exact hz.symm)

lemma transportedMap {X : Type*} [TopologicalSpace X] (e : K.space ≃ₜ X)
    (s : Face K n) :
    ∃ g : PartialEquiv (Fin n → ℝ) X, g.source = ball 0 1 ∧
      ContinuousOn g (closedBall 0 1) ∧ ContinuousOn g.symm g.target ∧
      Set.InjOn g (closedBall 0 1) ∧
      g '' closedBall 0 1 = e '' (Subtype.val ⁻¹' convexHull ℝ (s.1 : Set (Fin D → ℝ))) ∧
      g '' ball 0 1 =
        e '' (Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin D → ℝ)))) := by
  obtain ⟨f, hf, hc, ho⟩ := charMap s
  let F : (closedBall (0 : Fin n → ℝ) 1) → K.space := fun x =>
    ⟨f x.1, K.convexHull_subset_space s.2.1 (hc ▸ Set.mem_image_of_mem f x.2)⟩
  have hF : IsEmbedding F := IsEmbedding.subtypeVal.of_comp_iff.mp
    (hf.comp IsEmbedding.subtypeVal)
  obtain ⟨g, hg, hgc, hgi, hval⟩ := partialMap (e ∘ F) (e.isEmbedding.comp hF)
  refine ⟨g, hg, hgc, hgi, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hval x hx, hval y hy] at hxy
    exact congrArg Subtype.val (hF.injective (e.injective hxy))
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨F ⟨x, hx⟩, hc ▸ Set.mem_image_of_mem f hx, (hval x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x.val ∈ convexHull ℝ (s.1 : Set (Fin D → ℝ)) := hx
      rw [← hc] at hx'
      obtain ⟨y, hy, hey⟩ := hx'
      exact ⟨y, hy, (hval y hy).trans (congrArg e (Subtype.ext hey))⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨F ⟨x, ball_subset_closedBall hx⟩, ho ▸ Set.mem_image_of_mem f hx,
        (hval x (ball_subset_closedBall hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x.val ∈ intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin D → ℝ))) := hx
      rw [← ho] at hx'
      obtain ⟨y, hy, hey⟩ := hx'
      exact ⟨y, hy, (hval y (ball_subset_closedBall hy)).trans (congrArg e (Subtype.ext hey))⟩

end TriangulationCW

open Set Metric Geometry Topology OMA.S_mo_251600 TriangulationCW

theorem OMA.solution : type_of% @OMA.S_mo_251600.main := by
  intro D K hl X _ e
  classical
  let closed (s : Finset (Fin D → ℝ)) := e '' (Subtype.val ⁻¹' convexHull ℝ (s : Set _))
  let opened (s : Finset (Fin D → ℝ)) :=
    e '' (Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (s : Set _)))
  let I (n : ℕ) := ULift (Face K n)
  have hex (n : ℕ) (s : I n) := transportedMap e s.down
  choose g hsource hcont hinv hinj hclosed hopen using hex
  have hcl (n) (s : I n) : g n s '' closedBall 0 1 = closed s.down.1 := hclosed n s
  have hop (n) (s : I n) : g n s '' ball 0 1 = opened s.down.1 := hopen n s
  have hall : ⋃ n, ⋃ s : I n, closed s.down.1 = (univ : Set X) := by
    apply Subset.antisymm (subset_univ _)
    intro x _
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨s, hs, hy⟩ := SimplicialComplex.mem_space_iff.mp y.2
    let m := s.card - 1
    have hm : s.card = m + 1 := by
      have := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
      omega
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨⟨⟨s, hs, hm⟩⟩, y, hy, rfl⟩⟩
  have hpair : (univ : Set (Σ n, I n)).PairwiseDisjoint
      (fun a => g a.1 a.2 '' ball 0 1) := by
    intro a _ b _ hab
    change Disjoint (g a.1 a.2 '' ball 0 1) (g b.1 b.2 '' ball 0 1)
    rw [hop, hop, Set.disjoint_left]
    intro z hza hzb
    obtain ⟨x, hxa, rfl⟩ := hza
    obtain ⟨y, hyb, he⟩ := hzb
    have hxb := e.injective he ▸ hyb
    let s := a.2.down.1
    let t := b.2.down.1
    have hss : s ∈ K.faces := a.2.down.2.1
    have htt : t ∈ K.faces := b.2.down.2.1
    have hxsc : x.val ∈ convexHull ℝ (s : Set (Fin D → ℝ)) := intrinsicInterior_subset hxa
    have hxtc : x.val ∈ convexHull ℝ (t : Set (Fin D → ℝ)) := intrinsicInterior_subset hxb
    have hxinter : x.val ∈ convexHull ℝ ((s ∩ t : Finset (Fin D → ℝ)) : Set (Fin D → ℝ)) := by
      simpa only [Finset.coe_inter] using K.inter_subset_convexHull hss htt ⟨hxsc, hxtc⟩
    have hs' : s ∩ t = s := by
      by_contra hn
      exact (face_interiors a.2.down hxsc).mp hxa _ (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, hn⟩) hxinter
    have ht' : s ∩ t = t := by
      by_contra hn
      exact (face_interiors b.2.down hxtc).mp hxb _ (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_right, hn⟩) hxinter
    have hst : s = t := hs'.symm.trans ht'
    have hdimeq : a.1 = b.1 := by
      have ha : s.card = a.1 + 1 := a.2.down.2.2
      have hb : t.card = b.1 + 1 := b.2.down.2.2
      rw [hst] at ha
      omega
    apply hab
    cases a with
    | mk n as =>
      cases b with
      | mk m bs =>
        dsimp at hdimeq
        subst m
        congr 1
        exact ULift.ext _ _ (Subtype.ext hst)
  let C : CWComplex (univ : Set X) :=
    { cell := I
      map := g
      source_eq := hsource
      continuousOn := hcont
      continuousOn_symm := hinv
      pairwiseDisjoint' := hpair
      mapsTo' := by
        intro n s
        let V := s.down.1
        have hfinite (m : ℕ) : {t : I m | t.down.1 ⊆ V}.Finite := by
          suffices ({t : I m | t.down.1 ∈ V.powerset}).Finite by
            simpa only [Finset.mem_powerset] using this
          exact (V.powerset.finite_toSet).preimage
            (show Function.Injective (fun t : I m => t.down.1) from
              fun _ _ e' => ULift.ext _ _ (Subtype.ext e')).injOn
        refine ⟨fun m => (hfinite m).toFinset, ?_⟩
        intro x hx
        have hxc := sphere_subset_closedBall hx
        have hpt : g n s x ∈ closed V := hcl n s ▸ Set.mem_image_of_mem _ hxc
        have hnpt : g n s x ∉ opened V := by
          rw [← hop n s]
          rintro ⟨y, hy, hey⟩
          cases hinj n s (ball_subset_closedBall hy) hxc hey
          exact Set.disjoint_left.mp sphere_disjoint_ball hx hy
        obtain ⟨y, hy, hy'⟩ := hpt
        have hyn : y.val ∉ intrinsicInterior ℝ (convexHull ℝ (V : Set (Fin D → ℝ))) :=
          fun h => hnpt ⟨y, h, hy'⟩
        have hyc : y.val ∈ convexHull ℝ (V : Set (Fin D → ℝ)) := hy
        obtain ⟨t, ht, hyt⟩ : ∃ t : Finset (Fin D → ℝ),
            t ⊂ V ∧ y.val ∈ convexHull ℝ (t : Set (Fin D → ℝ)) := by
          by_contra! h
          exact hyn ((face_interiors s.down hyc).mpr h)
        have htne : t.Nonempty :=
          Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_, hyt⟩)
        let m := t.card - 1
        have hm : t.card = m + 1 := by
          have := Finset.card_pos.mpr htne
          omega
        have hmn : m < n := by
          have hc := Finset.card_lt_card ht
          have hs : V.card = n + 1 := s.down.2.2
          omega
        let i : I m := ⟨⟨t, K.down_closed s.down.2.1 ht.le htne, hm⟩⟩
        have hi : i ∈ (hfinite m).toFinset := (hfinite m).mem_toFinset.mpr (show t ⊆ V from ht.le)
        have hcell : g n s x ∈ g m i '' closedBall 0 1 := by
          rw [hcl]
          exact ⟨y, hyt, hy'⟩
        exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmn, mem_iUnion.mpr
          ⟨i, mem_iUnion.mpr ⟨hi, hcell⟩⟩⟩⟩
      closed' := by
        intro A _ hA
        have hlf : LocallyFinite (fun j : K.faces => closed j.1) := by
          simp only [closed, e.image_eq_preimage_symm]
          exact (hl.preimage_continuous continuous_subtype_val).preimage_continuous e.symm.continuous
        have hcover : ⋃ j : K.faces, closed j.1 = (univ : Set X) := by
          apply Subset.antisymm (subset_univ _)
          rw [← hall]
          exact iUnion_subset fun n => iUnion_subset fun s =>
            subset_iUnion_of_subset ⟨s.down.1, s.down.2.1⟩ Subset.rfl
        rw [← inter_univ A, ← hcover, inter_iUnion]
        apply (hlf.subset fun _ => Set.inter_subset_right).isClosed_iUnion
        intro j
        let m := j.1.card - 1
        have hm : j.1.card = m + 1 := by
          have := Finset.card_pos.mpr (K.nonempty_of_mem_faces j.2)
          omega
        let i : I m := ⟨⟨j.1, j.2, hm⟩⟩
        simpa only [hcl] using hA m i
      union' := by simpa only [hcl] using hall }
  exact ⟨C, fun _ => Equiv.ulift, fun n i => ⟨hinj n i, hcl n i, hop n i⟩⟩
