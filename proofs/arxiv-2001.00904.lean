import OMAStatements.S_arxiv_2001_00904

/-!
The right-continuous positivity set, following El Alaoui, Montanari and
Sellke, Lemma 6.9. Its maximal order-connected components each extend
strictly to the right of every point they contain. Thus each omits its
supremum and contains a rational strictly between its endpoints.
Credit: @Oceanswave
-/

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main := by
  classical
  intro γ hγ
  let S := {x ∈ Ico (0:ℝ) 1 | 0 < γ x}
  let A := ordConnectedSection S
  let J (i : A) := ordConnectedComponent S i.val
  have extend (x : ℝ) (hx : x ∈ S) : ∃ y > x, y ∈ ordConnectedComponent S x := by
    have near : γ ⁻¹' Ioi 0 ∈ 𝓝[≥] x := hγ x hx.1 (Ioi_mem_nhds hx.2)
    obtain ⟨b, hxb, hsub⟩ := (nhdsGE_basis x).mem_iff.mp near
    obtain ⟨y, hxy, hy⟩ := exists_between (lt_min hxb hx.1.2)
    refine ⟨y, hxy, ?_⟩
    rw [mem_ordConnectedComponent, uIcc_of_le hxy.le]
    intro z hz
    exact ⟨⟨hx.1.1.trans hz.1, hz.2.trans_lt (hy.trans_le (min_le_right _ _))⟩,
      hsub ⟨hz.1, hz.2.trans_lt (hy.trans_le (min_le_left _ _))⟩⟩
  have disj : Pairwise fun i j : A => Disjoint (J i) (J j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    apply hij
    apply Subtype.ext
    exact eq_of_mem_ordConnectedSection_of_uIcc_subset i.2 j.2
      (mem_ordConnectedComponent_trans hi (mem_ordConnectedComponent_comm.mp hj))
  have shape (i : A) : ∃ a b : ℝ, a < b ∧ (J i = Ioo a b ∨ J i = Ico a b) := by
    have inside : J i ⊆ S := ordConnectedComponent_subset
    have lo : BddBelow (J i) := ⟨0, fun _ h => (inside h).1.1⟩
    have up : BddAbove (J i) := ⟨1, fun _ h => (inside h).1.2.le⟩
    have hi : i.val ∈ J i := self_mem_ordConnectedComponent.mpr (ordConnectedSection_subset i.2)
    have strict (x : ℝ) (hx : x ∈ J i) : x < sSup (J i) := by
      obtain ⟨y, hxy, hy⟩ := extend x (inside hx)
      exact hxy.trans_le (le_csSup up (mem_ordConnectedComponent_trans hx hy))
    have ord : OrdConnected (J i) := inferInstanceAs (OrdConnected (ordConnectedComponent S i.val))
    have conn : IsConnected (J i) := ⟨⟨_,hi⟩,ord.isPreconnected⟩
    have inner := conn.Ioo_csInf_csSup_subset lo up
    refine ⟨_, _, (csInf_le lo hi).trans_lt (strict _ hi), ?_⟩
    by_cases ha : sInf (J i) ∈ J i
    · right
      refine Subset.antisymm ?_ ?_
      · intro x hx
        exact ⟨csInf_le lo hx, strict x hx⟩
      intro x hx
      rcases hx.1.eq_or_lt with e|h
      · exact e ▸ ha
      · exact inner ⟨h,hx.2⟩
    · left
      apply Subset.antisymm _ inner
      intro x hx
      exact ⟨lt_of_le_of_ne (csInf_le lo hx) (fun e => ha (e.symm ▸ hx)), strict x hx⟩
  have rat (i : A) : ∃ q : ℚ, (q:ℝ) ∈ J i := by
    obtain ⟨a,b,hab,e⟩ := shape i
    obtain ⟨q,hl,hr⟩ := exists_rat_btwn hab
    exact ⟨q,e.elim (fun h => h ▸ ⟨hl,hr⟩) (fun h => h ▸ ⟨hl.le,hr⟩)⟩
  choose pick hp using rat
  have count : Countable A := Function.Injective.countable (f := pick) (by
    intro i j e
    by_contra different
    exact Set.disjoint_left.mp (disj different) (hp i) (e.symm ▸ hp j))
  refine ⟨A,count,J,disj,shape,?_⟩
  apply Subset.antisymm
  · intro x hx
    let i : A := ⟨ordConnectedProj S ⟨x,hx⟩, ⟨⟨x,hx⟩,rfl⟩⟩
    exact mem_iUnion.mpr ⟨i,mem_ordConnectedComponent_ordConnectedProj S ⟨x,hx⟩⟩
  · exact iUnion_subset fun _ => ordConnectedComponent_subset
