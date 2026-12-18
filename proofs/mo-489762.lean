import OMAStatements.S_mo_489762

open OMA.S_mo_489762
open Set
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_489762.main := by
  classical
  intro M P G _ _ _ _ _ _ _ _ π bundle U W hU hW hVW g hg hExt
  obtain ⟨a0, ha0, heq⟩ := hExt 0
  obtain ⟨f, hfS, hfU, hfI⟩ :=
    exists_tsupport_one_of_isOpen_isClosed hW (isClosed_closure.isCompact)
      isClosed_closure hVW
  let T : I × P → I := fun x =>
    ⟨x.1.val * f (π x.2), unitInterval.mul_mem x.1.property (hfI (π x.2))⟩
  have hT : Continuous T :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul
        (f.continuous.comp (bundle.continuous_proj.comp continuous_snd))) _
  let F : I × P → G := fun x =>
    if h : π x.2 ∈ W then
      g (T x, ⟨x.2, h⟩) * (g (0, ⟨x.2, h⟩))⁻¹ * a0 x.2
    else a0 x.2
  let A : Set (I × P) := (fun x => π x.2) ⁻¹' W
  let B : Set (I × P) := (fun x => π x.2) ⁻¹' (tsupport f)ᶜ
  have hA : IsOpen A := hW.preimage (bundle.continuous_proj.comp continuous_snd)
  have hB : IsOpen B := (isClosed_tsupport f).isOpen_compl.preimage
    (bundle.continuous_proj.comp continuous_snd)
  have hFA : ContinuousOn F A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let q : A → (π ⁻¹' W : Set P) := fun x => ⟨x.val.2, x.property⟩
    have hq : Continuous q := Continuous.subtype_mk
      (continuous_snd.comp continuous_subtype_val) _
    have hg1 : Continuous (fun x : A => g (T x.val, q x)) :=
      g.continuous.comp ((hT.comp continuous_subtype_val).prodMk hq)
    have hg0 : Continuous (fun x : A => g (0, q x)) :=
      g.continuous.comp (continuous_const.prodMk hq)
    have ha : Continuous (fun x : A => a0 x.val.2) :=
      a0.continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hh := (hg1.mul hg0.inv).mul ha
    convert hh using 1
    ext x
    exact dif_pos x.property
  have hFB : ContinuousOn F B := by
    apply (a0.continuous.comp continuous_snd).continuousOn.congr
    intro x hx
    have hz : f (π x.2) = 0 := image_eq_zero_of_notMem_tsupport hx
    have ht : T x = 0 := by
      apply Subtype.ext
      change x.1.val * f (π x.2) = 0
      rw [hz, mul_zero]
    by_cases h : π x.2 ∈ W
    · simp [F, h, ht]
    · simp [F, h]
  have hc : A ∪ B = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    by_cases hx : π x.2 ∈ W
    · exact Or.inl hx
    · exact Or.inr (fun h => hx (hfS h))
  have hF : Continuous F :=
    continuousOn_univ.mp (hc ▸ hFA.union_of_isOpen hFB hA hB)
  refine ⟨⟨F, hF⟩, ?_, ?_⟩
  · intro t p k
    change F (t, MulOpposite.op k • p) = k⁻¹ * F (t, p) * k
    have hp := bundle.proj_action p k
    have ht : T (t, MulOpposite.op k • p) = T (t, p) := by
      apply Subtype.ext
      change t.val * f (π (MulOpposite.op k • p)) = t.val * f (π p)
      rw [hp]
    by_cases h : π p ∈ W
    · have h' : π (MulOpposite.op k • p) ∈ W := hp ▸ h
      simp only [F, dif_pos h, dif_pos h', ht]
      rw [hg (T (t, p)) ⟨p, h⟩ k, hg 0 ⟨p, h⟩ k, ha0 p k]
      group
    · have h' : π (MulOpposite.op k • p) ∉ W := hp ▸ h
      simp only [F, dif_neg h, dif_neg h']
      exact ha0 p k
  · intro t p hp
    change F (t, p) = g (t, ⟨p, hVW hp⟩)
    have ht : T (t, p) = t := by
      apply Subtype.ext
      change t.val * f (π p) = t.val
      have hh : f (π p) = 1 := hfU hp
      rw [hh, mul_one]
    simp only [F, dif_pos (hVW hp), ht, heq p hp]
    group
