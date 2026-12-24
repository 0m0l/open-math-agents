import OMAStatements.S_mo_351100

open OMA.S_mo_351100

theorem OMA.solution : type_of% @OMA.S_mo_351100.main := by
  classical
  intro S _ _ _
  let U : S × Set.Ico (0 : ℝ) 1 → StoneCech (S × Set.Ico (0 : ℝ) 1) := stoneCechUnit
  have hunit (p : S × Set.Ico (0 : ℝ) 1) : betaProjSnd S (U p) = projSnd S p := by
    unfold betaProjSnd U
    exact stoneCechExtend_stoneCechUnit _ p
  have hcont : Continuous (fun y => (betaProjSnd S y).1) :=
    continuous_subtype_val.comp (continuous_stoneCechExtend _)
  ext y
  change betaProjSnd S y = (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ↔ y ∉ Set.range U
  constructor
  · intro hy h
    obtain ⟨p, rfl⟩ := h
    rw [hunit] at hy
    have he : p.2.val = (1 : ℝ) := congrArg Subtype.val hy
    exact (ne_of_lt p.2.property.2) he
  · intro hy
    by_contra hn
    have hlt : (betaProjSnd S y).val < 1 :=
      lt_of_le_of_ne (betaProjSnd S y).property.2 (fun he => hn (Subtype.ext he))
    obtain ⟨t, hyt, ht⟩ := exists_between hlt
    let V : Set (StoneCech (S × Set.Ico (0 : ℝ) 1)) :=
      {z | (betaProjSnd S z).val < t}
    have hV : IsOpen V := isOpen_lt hcont continuous_const
    let inc : Set.Icc (0 : ℝ) t → Set.Ico (0 : ℝ) 1 :=
      fun r => ⟨r.val, r.property.1, lt_of_le_of_lt r.property.2 ht⟩
    have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
    let k : S × Set.Icc (0 : ℝ) t → StoneCech (S × Set.Ico (0 : ℝ) 1) :=
      fun p => U (p.1, inc p.2)
    have hk : Continuous k :=
      continuous_stoneCechUnit.comp (continuous_fst.prodMk (hinc.comp continuous_snd))
    have hclosed : IsClosed (Set.range k) := (isCompact_range hk).isClosed
    have hsub : U '' (U ⁻¹' V) ⊆ Set.range k := by
      rintro _ ⟨p, hp, rfl⟩
      change (betaProjSnd S (U p)).val < t at hp
      rw [hunit] at hp
      exact ⟨(p.1, ⟨p.2.val, p.2.property.1, le_of_lt hp⟩), rfl⟩
    have hclosure : y ∈ closure (U '' (U ⁻¹' V)) :=
      denseRange_stoneCechUnit.subset_closure_image_preimage_of_isOpen hV hyt
    obtain ⟨p, hp⟩ := closure_minimal hsub hclosed hclosure
    exact hy ⟨(p.1, inc p.2), hp⟩
