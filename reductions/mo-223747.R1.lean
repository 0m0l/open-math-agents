import OMAStatements.S_mo_223747

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_223747_R1

open OMA.S_mo_223747

/-- Retractable amalgams of groups with no proper finite-index subgroups include
all doubles of such groups. The retraction gives a lower bound by the rank of the left factor. -/
def H1 : Prop :=
  ∀ {A B C : Type} [Group A] [Group B] [Group C] [Group.FG A] [Group.FG B]
    (fA : C →* A) (fB : C →* B),
    (∀ U : Subgroup A, U.FiniteIndex → U = ⊤) →
    (∀ V : Subgroup B, V.FiniteIndex → V = ⊤) →
    (∃ r : B →* A, r.comp fB = fA) →
    (Group.rank A : ℝ) - 1 ≤ rankGradient (amalgamatedFreeProduct fA fB)

/-- In the complementary case, it suffices to bound the unnormalized ranks on
normal covers uniformly linearly, and to rule out cyclic finite-index subgroups. -/
def H2 : Prop :=
  ∀ {A B C : Type} [Group A] [Group B] [Group C]
    [Group.FG A] [Group.FG B] [Finite C]
    (fA : C →* A) (fB : C →* B),
    Function.Injective fA → Function.Injective fB →
    (fA.range.index = 0 ∨ 2 < fA.range.index) →
    (fB.range.index = 0 ∨ 1 < fB.range.index) →
    ¬ (1 < Group.rank A ∧
      (∀ U : Subgroup A, U.FiniteIndex → U = ⊤) ∧
      (∀ V : Subgroup B, V.FiniteIndex → V = ⊤) ∧
      (∃ r : B →* A, r.comp fB = fA)) →
    let G := amalgamatedFreeProduct fA fB
    (∀ H : Subgroup G, ∀ [H.FiniteIndex] [Group.FG H], 1 < Group.rank H) ∧
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : Subgroup G, ∀ [N.Normal] [N.FiniteIndex] [Group.FG N],
        δ * (N.index : ℝ) ≤ Group.rank N

section

private theorem amalgam_fg {A B C : Type*} [Group A] [Group B] [Group C]
    [Group.FG A] [Group.FG B] (fA : C →* A) (fB : C →* B) :
    Group.FG (amalgamatedFreeProduct fA fB) := by
  have : Group.FG (Monoid.Coprod A B) := by
    apply Group.fg_def.mpr
    have hA : (Monoid.Coprod.inl : A →* Monoid.Coprod A B).range.FG :=
      (Group.fg_iff_subgroup_fg _).mp inferInstance
    have hB : (Monoid.Coprod.inr : B →* Monoid.Coprod A B).range.FG :=
      (Group.fg_iff_subgroup_fg _).mp inferInstance
    simpa only [Monoid.Coprod.range_inl_sup_range_inr] using hA.sup hB
  exact Group.fg_of_surjective (QuotientGroup.mk'_surjective
    (Subgroup.normalClosure (amalgamationRelations fA fB)))

private theorem amalgam_no_finite_index {A B C : Type*} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B)
    (hA : ∀ U : Subgroup A, U.FiniteIndex → U = ⊤)
    (hB : ∀ V : Subgroup B, V.FiniteIndex → V = ⊤)
    (H : Subgroup (amalgamatedFreeProduct fA fB)) [H.FiniteIndex] : H = ⊤ := by
  let q : Monoid.Coprod A B →* amalgamatedFreeProduct fA fB :=
    QuotientGroup.mk' (Subgroup.normalClosure (amalgamationRelations fA fB))
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hi (i : A →* amalgamatedFreeProduct fA fB) : (H.comap i).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := i.range)).relIndex_ne_zero
  have hj (j : B →* amalgamatedFreeProduct fA fB) : (H.comap j).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := j.range)).relIndex_ne_zero
  have hl := hA (H.comap (q.comp Monoid.Coprod.inl)) (hi _)
  have hr := hB (H.comap (q.comp Monoid.Coprod.inr)) (hj _)
  have htop : H.comap q = ⊤ := by
    apply top_unique
    rw [← Monoid.Coprod.range_inl_sup_range_inr (G := A) (H := B), sup_le_iff]
    constructor
    · rintro _ ⟨a, rfl⟩
      change a ∈ H.comap (q.comp Monoid.Coprod.inl)
      simp [hl]
    · rintro _ ⟨b, rfl⟩
      change b ∈ H.comap (q.comp Monoid.Coprod.inr)
      simp [hr]
  apply top_unique
  intro g _
  obtain ⟨w, rfl⟩ := hq g
  change w ∈ H.comap q
  simp [htop]

private theorem amalgam_surjects_left {A B C : Type*} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) (r : B →* A) (hr : r.comp fB = fA) :
    ∃ p : amalgamatedFreeProduct fA fB →* A, Function.Surjective p := by
  let F := Monoid.Coprod.lift (MonoidHom.id A) r
  have hker : Subgroup.normalClosure (amalgamationRelations fA fB) ≤ F.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨c, rfl⟩
    have hc := DFunLike.congr_fun hr c
    change r (fB c) = fA c at hc
    simp [F, hc]
  have hF : Function.Surjective F := fun a => ⟨Monoid.Coprod.inl a, by simp [F]⟩
  exact ⟨QuotientGroup.lift _ F hker, QuotientGroup.lift_surjective_of_surjective _ F hF hker⟩

/-- The closed special case: all finite-index subgroups are the whole amalgam,
and the compatible retraction bounds its number of generators from below. -/
theorem retractable_case : H1 := by
  intro A B C _ _ _ _ _ fA fB hA hB ⟨r, hr⟩
  let G := amalgamatedFreeProduct fA fB
  letI : Group.FG G := amalgam_fg fA fB
  obtain ⟨p, hp⟩ := amalgam_surjects_left fA fB r hr
  unfold rankGradient
  apply le_csInf
  · exact ⟨_, ⟨⟨⊤, inferInstance, inferInstance⟩, rfl⟩⟩
  · rintro _ ⟨⟨H, hI, hFG⟩, rfl⟩
    letI := hI
    letI := hFG
    have htop := amalgam_no_finite_index fA fB hA hB H
    have hpH : Function.Surjective (p.comp H.subtype) := by
      intro a
      obtain ⟨g, rfl⟩ := hp a
      exact ⟨⟨g, by simp [htop]⟩, rfl⟩
    have hRank : (Group.rank A : ℝ) ≤ Group.rank H := by
      exact_mod_cast Group.rank_le_of_surjective (p.comp H.subtype) hpH
    have hIndex : H.index = 1 := Subgroup.index_eq_one.mpr htop
    simpa [hIndex] using sub_le_sub_right hRank (1 : ℝ)

private theorem positive_of_normal_growth {G : Type*} [Group G] [Group.FG G]
    (hnc : ∀ H : Subgroup G, ∀ [H.FiniteIndex] [Group.FG H], 1 < Group.rank H)
    (δ : ℝ) (hδ : 0 < δ)
    (hN : ∀ N : Subgroup G, ∀ [N.Normal] [N.FiniteIndex] [Group.FG N],
        δ * (N.index : ℝ) ≤ Group.rank N) :
    0 < rankGradient G := by
  have hLower : δ / 2 ≤ rankGradient G := by
    unfold rankGradient
    apply le_csInf
    · exact ⟨_, ⟨⟨⊤, inferInstance, inferInstance⟩, rfl⟩⟩
    · rintro _ ⟨⟨H, hI, hFG⟩, rfl⟩
      letI := hI
      letI := hFG
      let N := H.normalCore
      have hle : N ≤ H := H.normalCore_le
      let K := N.subgroupOf H
      have hidx : K.index * H.index = N.index := Subgroup.relIndex_mul_index hle
      haveI : N.Normal := inferInstanceAs H.normalCore.Normal
      haveI : N.FiniteIndex := inferInstanceAs H.normalCore.FiniteIndex
      haveI : N.IsFiniteRelIndex H := Subgroup.isFiniteRelIndex_of_finiteIndex
      haveI : K.FiniteIndex := inferInstanceAs (N.subgroupOf H).FiniteIndex
      haveI : Group.FG N := Subgroup.fg_of_index_ne_zero N
      haveI : Group.FG K := Subgroup.fg_of_index_ne_zero K
      have he : Group.rank K = Group.rank N := Group.rank_congr (Subgroup.subgroupOfEquivOfLe hle)
      have hSch : Group.rank N ≤ K.index * Group.rank H := by
        rw [← he]
        exact K.rank_le_index_mul_rank
      have hSchR : (Group.rank N : ℝ) ≤ (K.index : ℝ) * (Group.rank H : ℝ) := by
        exact_mod_cast hSch
      have hidxR : (K.index : ℝ) * (H.index : ℝ) = (N.index : ℝ) := by
        exact_mod_cast hidx
      have hKpos : 0 < (K.index : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := K))
      have hHpos : 0 < (H.index : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H))
      have hmul : δ * (H.index : ℝ) ≤ Group.rank H := by
        apply le_of_mul_le_mul_left _ hKpos
        calc
          (K.index : ℝ) * (δ * (H.index : ℝ)) = δ * (N.index : ℝ) := by rw [← hidxR]; ring
          _ ≤ Group.rank N := hN N
          _ ≤ _ := hSchR
      have htwo : (2 : ℝ) ≤ Group.rank H := by
        exact_mod_cast Nat.succ_le_of_lt (hnc H)
      apply (le_div_iff₀ hHpos).mpr
      linarith
  exact lt_of_lt_of_le (half_pos hδ) hLower

set_option maxHeartbeats 1200000 in
private theorem small_cases : H1 → H2 → PositiveRankGradientAmalgamatedFreeProducts.{0, 0, 0} := by
  intro h1 h2
  intro A B C _ _ _ _ _ _ fA fB hfA hfB hiA hiB
  by_cases hc : 1 < Group.rank A ∧
      (∀ U : Subgroup A, U.FiniteIndex → U = ⊤) ∧
      (∀ V : Subgroup B, V.FiniteIndex → V = ⊤) ∧
      (∃ r : B →* A, r.comp fB = fA)
  · obtain ⟨hRank, hA, hB, hr⟩ := hc
    have hRankR : (1 : ℝ) < Group.rank A := by exact_mod_cast hRank
    exact (sub_pos.mpr hRankR).trans_le (h1 fA fB hA hB hr)
  · letI := amalgam_fg fA fB
    obtain ⟨hnc, δ, hδ, hN⟩ := h2 fA fB hfA hfB hiA hiB hc
    exact positive_of_normal_growth hnc δ hδ hN

private theorem countable_of_fg (G : Type*) [Group G] [Group.FG G] : Countable G := by
  obtain ⟨X, hX, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  letI := hX
  exact hf.countable

private theorem range_index_relabel {C D A B : Type*} [Group C] [Group D] [Group A] [Group B]
    (e : A ≃* B) (i : C ≃* D) (f : C →* A) (g : D →* B)
    (h : ∀ c, e (f c) = g (i c)) : g.range.index = f.range.index := by
  have hr : f.range.map e.toMonoidHom = g.range := by
    ext b
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨i c, (h c).symm⟩
    · rintro ⟨d, rfl⟩
      obtain ⟨c, rfl⟩ := i.surjective d
      exact ⟨f c, ⟨c, rfl⟩, h c⟩
  rw [← hr]
  exact Subgroup.index_map_equiv f.range e

private theorem amalgam_relabel {A B C A' B' C' : Type*}
    [Group A] [Group B] [Group C] [Group A'] [Group B'] [Group C']
    (fA : C →* A) (fB : C →* B) (gA : C' →* A') (gB : C' →* B')
    (eA : A ≃* A') (eB : B ≃* B') (eC : C ≃* C')
    (hA : ∀ c, eA (fA c) = gA (eC c)) (hB : ∀ c, eB (fB c) = gB (eC c)) :
    Nonempty (amalgamatedFreeProduct fA fB ≃* amalgamatedFreeProduct gA gB) := by
  let e := eA.coprodCongr eB
  have hword (c : C) :
      e (Monoid.Coprod.inl (fA c) * (Monoid.Coprod.inr (fB c))⁻¹) =
        Monoid.Coprod.inl (gA (eC c)) * (Monoid.Coprod.inr (gB (eC c)))⁻¹ := by
    change Monoid.Coprod.map (eA : A →* A') (eB : B →* B')
      (Monoid.Coprod.inl (fA c) * (Monoid.Coprod.inr (fB c))⁻¹) = _
    have ha : (eA : A →* A') (fA c) = gA (eC c) := hA c
    have hb : (eB : B →* B') (fB c) = gB (eC c) := hB c
    simp only [map_mul, map_inv, Monoid.Coprod.map_apply_inl, Monoid.Coprod.map_apply_inr,
      ha, hb]
  have hrel : e '' amalgamationRelations fA fB = amalgamationRelations gA gB := by
    ext x
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨eC c, (hword c).symm⟩
    · rintro ⟨d, rfl⟩
      obtain ⟨c, rfl⟩ := eC.surjective d
      exact ⟨_, ⟨c, rfl⟩, hword c⟩
  refine ⟨QuotientGroup.congr _ _ e ?_⟩
  exact (Subgroup.map_normalClosure (amalgamationRelations fA fB)
    (e : Monoid.Coprod A B →* Monoid.Coprod A' B') e.surjective).trans
    (congrArg Subgroup.normalClosure hrel)

private theorem positive_relabel {X Y : Type*} [Group X] [Group Y] [Group.FG X]
    (e : X ≃* Y) (h : 0 < rankGradient Y) : 0 < rankGradient X := by
  have hb : BddBelow (Set.range fun H : {H : Subgroup Y // H.FiniteIndex ∧ Group.FG H} =>
      letI := H.2.2
      ((Group.rank H.1 : ℝ) - 1) / (H.1.index : ℝ)) := by
    by_contra hn
    unfold rankGradient at h
    rw [Real.sInf_of_not_bddBelow hn] at h
    exact lt_irrefl _ h
  refine h.trans_le ?_
  unfold rankGradient
  apply le_csInf
  · exact ⟨_, ⟨⟨⊤, inferInstance, inferInstance⟩, rfl⟩⟩
  · rintro _ ⟨⟨H, hi, hf⟩, rfl⟩
    letI := hf
    let K := H.map e.toMonoidHom
    let eH : H ≃* K := H.equivMapOfInjective e.toMonoidHom e.injective
    have hidx : K.index = H.index := Subgroup.index_map_equiv H e
    have hKi : K.FiniteIndex := ⟨hidx.trans_ne hi.index_ne_zero⟩
    letI : Group.FG K := Group.fg_of_surjective (f := eH.toMonoidHom) eH.surjective
    have hRank : Group.rank K = Group.rank H := (Group.rank_congr eH).symm
    apply csInf_le hb
    refine ⟨⟨K, hKi, inferInstance⟩, ?_⟩
    change ((Group.rank K : ℝ) - 1) / K.index = ((Group.rank H : ℝ) - 1) / H.index
    rw [hidx, hRank]

-- Finite generation puts the factors in the lowest universe up to isomorphism.
set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_223747.main := by
  intro h1 h2 A B C _ _ _ _ _ _ fA fB hfA hfB hiA hiB
  letI := countable_of_fg A
  letI := countable_of_fg B
  let A' : Type := Shrink.{0} A
  let B' : Type := Shrink.{0} B
  let C' : Type := Shrink.{0} C
  letI : Group A' := inferInstanceAs (Group (Shrink.{0} A))
  letI : Group B' := inferInstanceAs (Group (Shrink.{0} B))
  letI : Group C' := inferInstanceAs (Group (Shrink.{0} C))
  let eA : A ≃* A' := Shrink.mulEquiv.symm
  let eB : B ≃* B' := Shrink.mulEquiv.symm
  let eC : C ≃* C' := Shrink.mulEquiv.symm
  letI : Group.FG A' := Group.fg_of_surjective (f := eA.toMonoidHom) eA.surjective
  letI : Group.FG B' := Group.fg_of_surjective (f := eB.toMonoidHom) eB.surjective
  letI : Finite C' := Finite.of_injective eC.symm eC.symm.injective
  let gA : C' →* A' := eA.toMonoidHom.comp (fA.comp eC.symm.toMonoidHom)
  let gB : C' →* B' := eB.toMonoidHom.comp (fB.comp eC.symm.toMonoidHom)
  have hA (c : C) : eA (fA c) = gA (eC c) := by simp [gA]
  have hB (c : C) : eB (fB c) = gB (eC c) := by simp [gB]
  have hiA' := range_index_relabel eA eC fA gA hA
  have hiB' := range_index_relabel eB eC fB gB hB
  have hgA : Function.Injective gA := eA.injective.comp (hfA.comp eC.symm.injective)
  have hgB : Function.Injective gB := eB.injective.comp (hfB.comp eC.symm.injective)
  have hp := small_cases h1 h2 gA gB hgA hgB
    (by rwa [hiA']) (by rwa [hiB'])
  obtain ⟨e⟩ := amalgam_relabel fA fB gA gB eA eB eC hA hB
  letI := amalgam_fg fA fB
  exact positive_relabel e hp

end

end OMA.R_mo_223747_R1
