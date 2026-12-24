import OMAStatements.S_mo_95911

namespace OMA.P_mo_95911

open OMA.S_mo_95911

private lemma milnorBG_ext {G : Type} [Group G] {x y : MilnorBG G}
    (hw : x.weight = y.weight) (hr : x.ratio = y.ratio) : x = y := by
  cases x; cases y
  simp only [MilnorBG.mk.injEq]
  exact ⟨hw, hr⟩

private lemma weight_eq_of_spaceLimit {I : Type} [Preorder I] {H : I → Type}
    [∀ i, Group (H i)] (directed : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k)
    (bond : BondingMaps H) (y : SpaceLimit bond) (i j : I) :
    (y.val i).weight = (y.val j).weight := by
  rcases directed i j with ⟨k, hik, hjk⟩
  have h1 : (y.val i).weight = (y.val k).weight := by
    have := congrArg MilnorBG.weight (y.property i k hik)
    exact this.symm
  have h2 : (y.val j).weight = (y.val k).weight := by
    have := congrArg MilnorBG.weight (y.property j k hjk)
    exact this.symm
  exact h1.trans h2.symm

private lemma isOpen_weightSet {G : Type} [Group G] [TopologicalSpace G]
    (m : ℕ) {U : Set ℝ} (hU : IsOpen U) : IsOpen (MilnorBG.weightSet (G := G) m U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨m, U, hU, rfl⟩)

private lemma isOpen_ratioSet {G : Type} [Group G] [TopologicalSpace G]
    (m n : ℕ) {U : Set G} (hU : IsOpen U) : IsOpen (MilnorBG.ratioSet (G := G) m n U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨m, n, U, hU, rfl⟩)

private lemma continuous_milnorMap {G K : Type} [Group G] [Group K]
    [TopologicalSpace G] [TopologicalSpace K] {f : G →* K} (hf : Continuous f) :
    Continuous (MilnorBG.map f) := by
  apply continuous_generateFrom_iff.mpr
  rintro V (⟨m, U, hU, rfl⟩ | ⟨m, n, U, hU, rfl⟩)
  · exact isOpen_weightSet m hU
  · exact isOpen_ratioSet m n (hU.preimage hf)

end OMA.P_mo_95911

theorem OMA.solution : type_of% @OMA.S_mo_95911.main := by
  intro I _ hne H _ _ _ _ directed bond _ _
  have i₀ : I := Classical.arbitrary I
  let toFun : OMA.S_mo_95911.MilnorBG (OMA.S_mo_95911.groupLimit bond) →
      OMA.S_mo_95911.SpaceLimit bond := fun x =>
    ⟨fun i => x.map (OMA.S_mo_95911.limitProj bond i), fun i j hij => by
      apply OMA.P_mo_95911.milnorBG_ext
      · rfl
      · ext m n
        exact (x.ratio m n).property i j hij⟩
  let invFun : OMA.S_mo_95911.SpaceLimit bond →
      OMA.S_mo_95911.MilnorBG (OMA.S_mo_95911.groupLimit bond) := fun y =>
    { weight := (y.val i₀).weight
      nonneg := (y.val i₀).nonneg
      finite_support := (y.val i₀).finite_support
      total := (y.val i₀).total
      ratio := fun m n =>
        ⟨fun i => (y.val i).ratio m n, fun i j hij => by
          have := congrArg (fun z => z.ratio m n) (y.property i j hij)
          exact this⟩
      inactive := fun m n h => by
        apply Subtype.ext
        ext i
        have hw := OMA.P_mo_95911.weight_eq_of_spaceLimit directed bond y i₀ i
        rw [hw] at h
        exact (y.val i).inactive m n h
      cocycle := fun m n k hm hn hk => by
        apply Subtype.ext
        ext i
        have hw := OMA.P_mo_95911.weight_eq_of_spaceLimit directed bond y i₀ i
        rw [hw] at hm hn hk
        exact (y.val i).cocycle m n k hm hn hk }
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply OMA.P_mo_95911.milnorBG_ext rfl
    ext m n i
    rfl
  have hright : Function.RightInverse invFun toFun := by
    intro y
    apply Subtype.ext
    ext i
    apply OMA.P_mo_95911.milnorBG_ext
    · exact OMA.P_mo_95911.weight_eq_of_spaceLimit directed bond y i₀ i
    · rfl
  have hcont_to : Continuous toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hproj : Continuous (OMA.S_mo_95911.limitProj bond i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact OMA.P_mo_95911.continuous_milnorMap hproj
  have hcont_inv : Continuous invFun := by
    apply continuous_generateFrom_iff.mpr
    rintro V (⟨m, U, hU, rfl⟩ | ⟨m, n, U, hU, rfl⟩)
    · have heq : invFun ⁻¹' OMA.S_mo_95911.MilnorBG.weightSet m U =
          (fun y : OMA.S_mo_95911.SpaceLimit bond => y.val i₀) ⁻¹'
            OMA.S_mo_95911.MilnorBG.weightSet m U := rfl
      rw [heq]
      exact (OMA.P_mo_95911.isOpen_weightSet m hU).preimage
        ((continuous_apply i₀).comp continuous_subtype_val)
    · rw [isOpen_iff_forall_mem_open]
      intro y hy
      rcases hy with ⟨⟨hm, hn⟩, hrat⟩
      rw [isOpen_induced_iff] at hU
      rcases hU with ⟨W, hW_open, hW_eq⟩
      have hrat_W : ((invFun y).ratio m n).val ∈ W := by
        have : (invFun y).ratio m n ∈ Subtype.val ⁻¹' W := by rw [hW_eq]; exact hrat
        exact this
      rw [isOpen_pi_iff] at hW_open
      rcases hW_open _ hrat_W with ⟨S, u, hu_open, hS_sub⟩
      let O : Set (OMA.S_mo_95911.SpaceLimit bond) :=
        ((fun z : OMA.S_mo_95911.SpaceLimit bond => z.val i₀) ⁻¹'
          OMA.S_mo_95911.MilnorBG.ratioSet m n Set.univ) ∩
        ⋂ i ∈ S, (fun z : OMA.S_mo_95911.SpaceLimit bond => z.val i) ⁻¹'
          OMA.S_mo_95911.MilnorBG.ratioSet m n (u i)
      refine ⟨O, ?_, ?_, ?_⟩
      · intro z hz
        rcases hz with ⟨⟨⟨hzm, hzn⟩, _⟩, hzS⟩
        refine ⟨⟨hzm, hzn⟩, ?_⟩
        rw [← hW_eq]
        apply hS_sub
        intro i hi
        have hzi := Set.mem_iInter₂.mp hzS i hi
        exact hzi.2
      · refine ((OMA.P_mo_95911.isOpen_ratioSet m n isOpen_univ).preimage
            ((continuous_apply i₀).comp continuous_subtype_val)).inter ?_
        exact isOpen_biInter_finset fun i hi =>
          (OMA.P_mo_95911.isOpen_ratioSet m n (hu_open i hi).1).preimage
            ((continuous_apply i).comp continuous_subtype_val)
      · refine ⟨⟨⟨hm, hn⟩, Set.mem_univ _⟩, Set.mem_iInter₂.mpr fun i hi => ?_⟩
        have hw := OMA.P_mo_95911.weight_eq_of_spaceLimit directed bond y i₀ i
        refine ⟨⟨by rw [← hw]; exact hm, by rw [← hw]; exact hn⟩, (hu_open i hi).2⟩
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩, fun x i => rfl⟩
