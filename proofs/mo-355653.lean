import OMAStatements.S_mo_355653

open Set Topology
open OMA.S_mo_355653

namespace OMA.X_mo_355653

noncomputable section

private theorem normal_of_quotient {G X Y : Type}
    [Group G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
    {p : X → Y} (hp : IsQuotientCoveringMap p G) : NormalCover p := by
  let := hp.toContinuousConstSMul
  refine ⟨hp.isCoveringMap, hp.surjective, fun x y h => ?_⟩
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp h.symm
  exact ⟨Homeomorph.smul g, fun _ => hp.map_smul g, hg⟩

private theorem principal_of_finite_quotient {G E B : Type}
    [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [MulAction G E]
    {p : E → B} (hp : IsQuotientCoveringMap p G) : Principal (G := G) p := by
  classical
  let := hp.toContinuousConstSMul
  let := hp.isCancelSMul
  refine ⟨hp.continuous, ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩,
    fun g _ => hp.map_smul g, ?_, ?_⟩
  · intro b
    obtain ⟨e, rfl⟩ := hp.surjective b
    obtain ⟨t, he, ht⟩ := hp.isCoveringMap.isLocalHomeomorph e
    refine ⟨t.target, t.open_target, ht ▸ t.map_source he,
      fun x => t.symm x.val, continuousOn_iff_continuous_domRestrict.mp t.symm.continuousOn, ?_⟩
    intro x
    rw [ht]
    exact t.right_inv x.property
  · let T := {z : E × E // p z.1 = p z.2}
    have hD (z : T) : ∃ g : G, g • z.val.2 = z.val.1 :=
      hp.apply_eq_iff_mem_orbit.mp z.property
    choose d hd using hD
    have hd' (z : T) (g : G) : g • z.val.2 = z.val.1 ↔ d z = g := by
      constructor
      · intro hg
        exact IsCancelSMul.right_cancel _ _ _ ((hd z).trans hg.symm)
      · rintro rfl
        exact hd z
    refine ⟨d, ?_, hd'⟩
    rw [continuous_discrete_rng]
    intro g
    have hset : d ⁻¹' {g} =
        ⋂ k : {k : G // k ≠ g}, {z : T | ¬ k.val • z.val.2 = z.val.1} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, hd']
      constructor
      · intro hz k hk
        exact k.property (hk.symm.trans hz)
      · intro hz
        by_contra hne
        exact hz ⟨d z, hne⟩ rfl
    rw [hset]
    apply isOpen_iInter_of_finite
    intro k
    exact (isClosed_eq ((continuous_snd.comp continuous_subtype_val).const_smul k.val)
      (continuous_fst.comp continuous_subtype_val)).isOpen_compl

private abbrev firstFactorAction {G X : Type} [Group G] [MulAction G X] (Y : Type) :
    MulAction G (X × Y) where
  smul g z := (g • z.1, z.2)
  one_smul z := Prod.ext (one_smul G z.1) rfl
  mul_smul g h z := Prod.ext (mul_smul g h z.1) rfl

private theorem product_quotient_cover {G X Y Z : Type} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y}
    (hf : IsQuotientCoveringMap f G) :
    letI := firstFactorAction (G := G) (X := X) Z
    IsQuotientCoveringMap (Prod.map f (id : Z → Z)) G := by
  let := firstFactorAction (G := G) (X := X) Z
  let := hf.toContinuousConstSMul
  refine
    { toIsQuotientMap := (hf.isOpenQuotientMap.prodMap
        ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩).isQuotientMap
      continuous_const_smul := fun g =>
        ((continuous_fst.const_smul g).prodMk continuous_snd)
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro x y
    constructor
    · intro h
      obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp (congrArg Prod.fst h)
      exact ⟨g, Prod.ext hg (congrArg Prod.snd h).symm⟩
    · rintro ⟨g, rfl⟩
      exact Prod.ext (hf.map_smul g) rfl
  · intro x
    obtain ⟨U, hU, hdisj⟩ := hf.disjoint x.1
    refine ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt.preimage_mem_nhds hU, ?_⟩
    rintro g ⟨z, ⟨w, hw, rfl⟩, hz⟩
    exact hdisj g ⟨g • w.1, ⟨w.1, hw, rfl⟩, hz⟩

abbrev PeriodOneCircle := AddCircle (1 : ℝ)
abbrev Torus := PeriodOneCircle × PeriodOneCircle × PeriodOneCircle
abbrev Two := Multiplicative (ZMod 2)

private instance : TopologicalSpace Two := ⊥
private instance : DiscreteTopology Two := ⟨rfl⟩

private def flip : Two := Multiplicative.ofAdd 1

private theorem flip_ne_one : flip ≠ 1 := by decide
private theorem flip_sq : flip * flip = 1 := by decide

private theorem two_cases (g : Two) : g = 1 ∨ g = flip := by
  have h := ZMod.val_lt g.toAdd
  have h' : g.toAdd.val = 0 ∨ g.toAdd.val = 1 := by omega
  rcases h' with h' | h'
  · exact Or.inl (ZMod.val_eq_zero _ |>.mp h')
  · exact Or.inr ((ZMod.val_eq_one (by decide : 1 < 2) g.toAdd).mp h')

private def half : PeriodOneCircle := ((1 / 2 : ℝ) : PeriodOneCircle)

private theorem half_ne_zero : half ≠ 0 := by
  intro h
  exact (by norm_num : (1 / 2 : ℝ) ≠ 0)
    ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp h)

private theorem add_half_half : half + half = 0 := by
  rw [half, ← AddCircle.coe_add]
  convert AddCircle.coe_period (1 : ℝ) using 2
  norm_num

/-- Swap the first two circles and translate the third by a half turn. -/
private def swapShift (x : Torus) : Torus := (x.2.1, x.1, x.2.2 + half)

private theorem swapShift_sq (x : Torus) : swapShift (swapShift x) = x := by
  change (x.1, x.2.1, (x.2.2 + half) + half) = x
  rw [add_assoc, add_half_half, add_zero]

private def twoAction (g : Two) (x : Torus) : Torus :=
  if g = 1 then x else swapShift x

private theorem action_one (x : Torus) : twoAction 1 x = x := if_pos rfl

private theorem action_flip (x : Torus) : twoAction flip x = swapShift x :=
  if_neg flip_ne_one

private instance : MulAction Two Torus where
  smul := twoAction
  one_smul := action_one
  mul_smul g h x := by
    change twoAction (g * h) x = twoAction g (twoAction h x)
    rcases two_cases g with rfl | rfl
    · rw [one_mul, action_one]
    rcases two_cases h with rfl | rfl
    · rw [mul_one, action_one]
    rw [flip_sq, action_one, action_flip, action_flip, swapShift_sq]

private theorem flip_smul (x : Torus) : flip • x = swapShift x := action_flip x

private instance : ContinuousConstSMul Two Torus where
  continuous_const_smul g := by
    rcases two_cases g with rfl | rfl
    · simp only [one_smul]
      exact continuous_id
    simp only [flip_smul, swapShift]
    fun_prop

private instance : IsCancelSMul Two Torus where
  right_cancel' g h x he := by
    rcases two_cases g with rfl | rfl <;> rcases two_cases h with rfl | rfl
    · rfl
    · have hEq := congrArg (fun z : Torus => z.2.2) he
      simp only [one_smul, flip_smul, swapShift] at hEq
      exact (half_ne_zero (add_left_cancel (hEq.symm.trans (add_zero _).symm))).elim
    · have hEq := congrArg (fun z : Torus => z.2.2) he
      simp only [one_smul, flip_smul, swapShift] at hEq
      exact (half_ne_zero (add_left_cancel (hEq.trans (add_zero _).symm))).elim
    · rfl

private abbrev Base := Quotient (MulAction.orbitRel Two Torus)

private def proj : Torus → Base := Quotient.mk _

private theorem proj_principal : Principal (G := Two) proj :=
  principal_of_finite_quotient isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

private def twice : PeriodOneCircle →+ PeriodOneCircle := nsmulAddMonoidHom 2

private theorem twice_cover : IsAddQuotientCoveringMap twice twice.ker :=
  AddCircle.isAddQuotientCoveringMap_nsmul (1 : ℝ) (n := 2) (by norm_num)

private theorem half_in_kernel : twice half = 0 := by
  change 2 • half = 0
  rw [two_nsmul, add_half_half]

private def cover : Torus → Torus := Prod.map twice id

private theorem cover_normal : NormalCover cover := by
  let := firstFactorAction (G := Multiplicative twice.ker) (X := PeriodOneCircle)
    (PeriodOneCircle × PeriodOneCircle)
  exact normal_of_quotient (product_quotient_cover twice_cover.toMultiplicative)

/-- Two lifts of doubling that agree at zero must agree at the half turn. -/
private theorem twice_no_section (s : PeriodOneCircle → PeriodOneCircle) (hs : Continuous s)
    (h : ∀ z, twice (s z) = z) : False := by
  have h₁ : Continuous (s ∘ twice) := hs.comp twice_cover.continuous
  have h₂ : Continuous (fun z : PeriodOneCircle => z + s 0) := continuous_id.add continuous_const
  have he : twice ∘ (s ∘ twice) = twice ∘ (fun z : PeriodOneCircle => z + s 0) := by
    funext z
    simp [Function.comp_def, h]
  have hLift := twice_cover.isCoveringMap.eq_of_comp_eq h₁ h₂ he 0 (by simp)
  have hHalf := congrFun hLift half
  simp only [Function.comp_apply, half_in_kernel] at hHalf
  exact half_ne_zero (add_right_cancel (hHalf.symm.trans (zero_add _).symm))

end

end OMA.X_mo_355653

open OMA.X_mo_355653 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355653.main) := by
  intro h
  obtain ⟨G', B', _, _, _, _, _, p', qG, _, hP, hG, _, _, hEq⟩ :=
    h Two Torus Base Torus proj cover proj_principal cover_normal
  obtain ⟨g', hg'⟩ := hG.2.1 flip
  let s : PeriodOneCircle → PeriodOneCircle := fun z => (g' • ((0, z, 0) : Torus)).1
  have hs : Continuous s := by
    let := hP.2.1
    have hpath : Continuous (fun z : PeriodOneCircle => ((0, z, 0) : Torus)) := by fun_prop
    exact continuous_fst.comp (hpath.const_smul g')
  apply twice_no_section s hs
  intro z
  have he := congrArg Prod.fst (hEq g' ((0, z, 0) : Torus))
  rw [hg', flip_smul] at he
  exact he
