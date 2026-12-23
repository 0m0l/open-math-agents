import OMAStatements.S_mo_508027

open OMA.S_mo_508027

namespace OMA.P_mo_508027

open Set

theorem lc_of_n_zero {X : Type*} (p : Plot X) (h : p.n = 0) : OMA.S_mo_508027.IsLocallyConstant p.f := by
  obtain ⟨n, U, hU, f⟩ := p
  simp only at h
  subst h
  intro x
  refine ⟨univ, isOpen_univ, mem_univ _, fun y _ => ?_⟩
  congr 1
  apply Subtype.ext
  ext i
  exact i.elim0

theorem lc_of_empty {X : Type*} (p : Plot X) (h : ¬ p.U.Nonempty) : OMA.S_mo_508027.IsLocallyConstant p.f := by
  intro x
  exact absurd ⟨x.1, x.2⟩ h

theorem discrete_sub {X : Type*} {D : Set (Plot X)} (hD : IsDiffeology D) :
    discreteDiffeology X ⊆ D := by
  intro p hp
  apply hD.2.2 p
  intro x
  obtain ⟨V, hVo, hxV, hV⟩ := hp x
  have hWo : IsOpen (Subtype.val '' V) := p.isOpen_U.isOpenMap_subtype_val V hVo
  have hWU : Subtype.val '' V ⊆ p.U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  refine ⟨Subtype.val '' V, hWo, hWU, ⟨x, hxV, rfl⟩, ?_⟩
  have e : (⟨p.n, Subtype.val '' V, hWo, fun v => p.f ⟨v.1, hWU v.2⟩⟩ : Plot X)
      = ⟨p.n, Subtype.val '' V, hWo, fun _ => p.f x⟩ := by
    congr 1
    funext v
    obtain ⟨y, hy, hyv⟩ := v.2
    have : (⟨v.1, hWU v.2⟩ : p.U) = y := Subtype.ext hyv.symm
    rw [this]
    exact hV y hy
  rw [e]
  exact hD.1 _ _ _ _

theorem disc_isDiff (X : Type*) : IsDiffeology (discreteDiffeology X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n U hU x y
    exact ⟨univ, isOpen_univ, trivial, fun _ _ => rfl⟩
  · intro p hp m V hV g hg
    unfold SmoothOnOpen at hg
    have hc : Continuous (fun v : V => ((g v) : EuclideanSpace ℝ (Fin p.n))) := by
      refine hg.continuousOn.domRestrict.congr fun v => ?_
      exact dif_pos v.2
    have hgc : Continuous g := hc.subtype_mk (fun v => (g v).2)
    change OMA.S_mo_508027.IsLocallyConstant _
    intro v
    obtain ⟨W, hWo, hgv, hW⟩ := hp (g v)
    exact ⟨g ⁻¹' W, hWo.preimage hgc, hgv, fun y hy => hW _ hy⟩
  · intro p hp
    change OMA.S_mo_508027.IsLocallyConstant _
    intro x
    obtain ⟨V, hVo, hVU, hxV, hloc⟩ := hp x
    obtain ⟨W, hWo, hxW, hW⟩ := hloc ⟨x.1, hxV⟩
    obtain ⟨W0, hW0o, rfl⟩ := isOpen_induced_iff.mp hWo
    refine ⟨Subtype.val ⁻¹' (W0 ∩ V), (hW0o.inter hVo).preimage continuous_subtype_val,
      ⟨hxW, hxV⟩, fun y hy => ?_⟩
    exact hW ⟨y.1, hy.2⟩ hy.1

theorem gen_sub {X : Type*} (F : Set (Plot X)) (hF : F ⊆ discreteDiffeology X) :
    generated F = discreteDiffeology X :=
  subset_antisymm (sInter_subset_of_mem ⟨disc_isDiff X, hF⟩)
    (subset_sInter fun _ hD => discrete_sub hD.1)

theorem plotDim_ge {X : Type*} (p : Plot X) : (((-1 : ℤ)) : WithTop ℤ) ≤ (plotDim p : WithTop ℤ) := by
  unfold plotDim
  split_ifs
  · exact WithTop.coe_le_coe.mpr (by omega)
  · exact le_rfl

theorem plotDim_of_ne {X : Type*} (p : Plot X) (h : p.U.Nonempty) : plotDim p = (p.n : ℤ) := by
  unfold plotDim
  rw [if_pos h]

theorem le_familyDim {X : Type*} {F : Set (Plot X)} {p : Plot X} (hp : p ∈ F) :
    (plotDim p : WithTop ℤ) ≤ familyDim F := by
  unfold familyDim
  rw [dif_pos ⟨p, hp⟩]
  exact le_csSup (OrderTop.bddAbove _) ⟨p, hp, rfl⟩

theorem familyDim_ge {X : Type*} (F : Set (Plot X)) : (((-1 : ℤ)) : WithTop ℤ) ≤ familyDim F := by
  by_cases h : F.Nonempty
  · obtain ⟨p, hp⟩ := h
    exact (plotDim_ge p).trans (le_familyDim hp)
  · unfold familyDim
    rw [dif_neg h]
    exact le_of_eq rfl

theorem familyDim_empty {X : Type*} : familyDim (∅ : Set (Plot X)) = (((-1 : ℤ)) : WithTop ℤ) := by
  unfold familyDim
  rw [dif_neg Set.not_nonempty_empty]
  rfl

theorem familyDim_point {X : Type*} (x : X) : familyDim ({pointPlot x} : Set (Plot X)) = (((0 : ℤ)) : WithTop ℤ) := by
  unfold familyDim
  rw [dif_pos (singleton_nonempty _), image_singleton, csSup_singleton,
    plotDim_of_ne _ (by exact univ_nonempty)]
  rfl

theorem corrected_disc (X : Type*) [Nonempty X] :
    correctedDim (discreteDiffeology X) = (((0 : ℤ)) : WithTop ℤ) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  unfold correctedDim
  apply IsLeast.csInf_eq
  refine ⟨⟨{pointPlot x}, ⟨⟨disc_isDiff X, gen_sub _ ?_⟩, pointPlot x, rfl, univ_nonempty⟩,
    familyDim_point x⟩, ?_⟩
  · intro q hq
    rw [mem_singleton_iff] at hq
    subst hq
    exact lc_of_n_zero (pointPlot x) rfl
  · rintro _ ⟨F, ⟨_, p, hp, hne⟩, rfl⟩
    refine le_trans ?_ (le_familyDim hp)
    rw [plotDim_of_ne _ hne]
    exact WithTop.coe_le_coe.mpr (by omega)

end OMA.P_mo_508027

open OMA.P_mo_508027 in
theorem OMA.solution : type_of% @OMA.S_mo_508027.main := by
  intro X _
  refine ⟨disc_isDiff X, ?_, corrected_disc X, ?_⟩
  · unfold literalDim
    apply IsLeast.csInf_eq
    refine ⟨⟨∅, ⟨disc_isDiff X, gen_sub _ (Set.empty_subset _)⟩, familyDim_empty⟩, ?_⟩
    rintro _ ⟨F, _, rfl⟩
    exact familyDim_ge F
  · intro D hD
    constructor
    · intro h
      by_contra hne
      have key : ∀ F : Set (Plot X), Gen D F → ∃ q ∈ F, q ∉ discreteDiffeology X := by
        intro F hF
        by_contra hc
        simp only [not_exists, not_and, not_not] at hc
        apply hne
        rw [← hF.2, gen_sub F hc]
      unfold correctedDim at h
      set S := familyDim '' {F : Set (Plot X) | Gen D F ∧ (∃ p ∈ F, p.U.Nonempty)} with hS
      rcases S.eq_empty_or_nonempty with he | hne'
      · rw [he, WithTop.sInf_empty] at h
        exact WithTop.top_ne_coe h
      · have : (((1 : ℤ)) : WithTop ℤ) ≤ sInf S := by
          apply le_csInf hne'
          rintro _ ⟨F, ⟨hF, _⟩, rfl⟩
          obtain ⟨q, hq, hqd⟩ := key F hF
          have hqU : q.U.Nonempty := by
            by_contra hh
            exact hqd (lc_of_empty q hh)
          have hqn : q.n ≠ 0 := fun hh => hqd (lc_of_n_zero q hh)
          refine le_trans ?_ (le_familyDim hq)
          rw [plotDim_of_ne _ hqU]
          exact WithTop.coe_le_coe.mpr (by omega)
        rw [h] at this
        exact absurd (WithTop.coe_le_coe.mp this) (by norm_num)
    · rintro rfl
      exact corrected_disc X
