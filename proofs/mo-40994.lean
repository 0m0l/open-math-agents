import OMAStatements.S_mo_40994

namespace OMA.X_mo_40994

theorem reflect {P : Type} [PartialOrder P] [Finite P] (a : P → P)
    (hb : Function.Bijective a) (ha : Antitone a) (x y : P) (h : a x ≤ a y) : y ≤ x := by
  let C := {p : P × P // p.1 ≤ p.2}
  let g : C → C := fun c => ⟨(a c.1.2, a c.1.1), ha c.2⟩
  have ginj : Function.Injective g := by
    rintro ⟨⟨x1, y1⟩, h1⟩ ⟨⟨x2, y2⟩, h2⟩ hg
    have hv := congrArg Subtype.val hg
    simp only [g, Prod.mk.injEq] at hv
    have e1 := hb.1 hv.1
    have e2 := hb.1 hv.2
    subst e1; subst e2; rfl
  have gsurj := Finite.injective_iff_surjective.mp ginj
  obtain ⟨⟨⟨x', y'⟩, h'⟩, hc⟩ := gsurj ⟨(a x, a y), h⟩
  have hv := congrArg Subtype.val hc
  simp only [g, Prod.mk.injEq] at hv
  have e1 := hb.1 hv.1
  have e2 := hb.1 hv.2
  subst e1; subst e2
  exact h'

end OMA.X_mo_40994

theorem OMA.solution : type_of% @OMA.S_mo_40994.main := by
  intro P _ _ a hb ha
  have hr := OMA.X_mo_40994.reflect a hb ha
  have hlow : ∀ I : LowerSet P, IsLowerSet (a '' (I : Set P))ᶜ := by
    intro I z w hwz hz hw
    apply hz
    obtain ⟨i, hi, rfl⟩ := hw
    obtain ⟨j, rfl⟩ := hb.2 z
    exact ⟨j, I.lower (hr i j hwz) hi, rfl⟩
  refine ⟨fun I => ⟨(a '' (I : Set P))ᶜ, hlow I⟩, fun I => rfl, ⟨?_, ?_⟩, ?_⟩
  · intro I J h
    have h' : (a '' (I : Set P))ᶜ = (a '' (J : Set P))ᶜ := congrArg (fun L : LowerSet P => (L : Set P)) h
    rw [compl_inj_iff] at h'
    exact SetLike.coe_injective (Set.image_injective.mpr hb.1 h')
  · intro J
    have hI : IsLowerSet (a ⁻¹' (J : Set P)ᶜ) := by
      intro x y hyx hx hy
      exact hx (J.lower (ha hyx) hy)
    refine ⟨⟨a ⁻¹' (J : Set P)ᶜ, hI⟩, SetLike.coe_injective ?_⟩
    show (a '' (a ⁻¹' (J : Set P)ᶜ))ᶜ = (J : Set P)
    rw [Set.image_preimage_eq _ hb.2, compl_compl]
  · intro I J hIJ
    show (a '' (J : Set P))ᶜ ⊆ (a '' (I : Set P))ᶜ
    exact Set.compl_subset_compl.mpr (Set.image_mono hIJ)
