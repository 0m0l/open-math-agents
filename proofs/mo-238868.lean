import OMAStatements.S_mo_238868

open OMA.S_mo_238868

private lemma hasBoundedCommutator_algebraMap
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (D : dom →ₗ[ℂ] H) (c : ℂ) :
    HasBoundedCommutator dom D (algebraMap ℂ (H →L[ℂ] H) c) := by
  refine ⟨fun x => ?_, 0, fun x => ?_⟩
  · change c • x.1 ∈ dom
    exact dom.smul_mem c x.2
  · have h1 : (⟨(algebraMap ℂ (H →L[ℂ] H) c) x.1, dom.smul_mem c x.2⟩ : dom) = c • x := by
      ext
      rfl
    rw [h1, map_smul]
    change 0 = c • D x - c • D x
    simp

private lemma hasBoundedCommutator_add
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (D : dom →ₗ[ℂ] H) {a b : H →L[ℂ] H}
    (ha : HasBoundedCommutator dom D a) (hb : HasBoundedCommutator dom D b) :
    HasBoundedCommutator dom D (a + b) := by
  rcases ha with ⟨ha_dom, Ta, hTa⟩
  rcases hb with ⟨hb_dom, Tb, hTb⟩
  refine ⟨fun x => dom.add_mem (ha_dom x) (hb_dom x), Ta + Tb, fun x => ?_⟩
  have h1 : (⟨(a + b) x.1, dom.add_mem (ha_dom x) (hb_dom x)⟩ : dom) =
      ⟨a x.1, ha_dom x⟩ + ⟨b x.1, hb_dom x⟩ := by
    ext
    rfl
  rw [h1, map_add]
  change Ta x.1 + Tb x.1 = D ⟨a x.1, ha_dom x⟩ + D ⟨b x.1, hb_dom x⟩ - (a (D x) + b (D x))
  rw [hTa x, hTb x]
  abel

private lemma hasBoundedCommutator_mul
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (D : dom →ₗ[ℂ] H) {a b : H →L[ℂ] H}
    (ha : HasBoundedCommutator dom D a) (hb : HasBoundedCommutator dom D b) :
    HasBoundedCommutator dom D (a * b) := by
  rcases ha with ⟨ha_dom, Ta, hTa⟩
  rcases hb with ⟨hb_dom, Tb, hTb⟩
  refine ⟨fun x => ha_dom ⟨b x.1, hb_dom x⟩, Ta * b + a * Tb, fun x => ?_⟩
  have hTa' := hTa ⟨b x.1, hb_dom x⟩
  have hTb' := hTb x
  change Ta (b x.1) + a (Tb x.1) = D ⟨a (b x.1), ha_dom ⟨b x.1, hb_dom x⟩⟩ - a (b (D x))
  rw [hTa', hTb', map_sub]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_238868.main := by
  intro H _ _ _ dom D
  let A_max : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {a | HasBoundedCommutator dom D a ∧ HasBoundedCommutator dom D (star a)}
      mul_mem' := fun {a b} ha hb => by
        refine ⟨hasBoundedCommutator_mul dom D ha.1 hb.1, ?_⟩
        rw [star_mul]
        exact hasBoundedCommutator_mul dom D hb.2 ha.2
      add_mem' := fun {a b} ha hb => by
        refine ⟨hasBoundedCommutator_add dom D ha.1 hb.1, ?_⟩
        rw [star_add]
        exact hasBoundedCommutator_add dom D ha.2 hb.2
      algebraMap_mem' := fun c => by
        refine ⟨hasBoundedCommutator_algebraMap dom D c, ?_⟩
        have hst : star (algebraMap ℂ (H →L[ℂ] H) c) = algebraMap ℂ (H →L[ℂ] H) (star c) := by
          simp [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
        rw [hst]
        exact hasBoundedCommutator_algebraMap dom D (star c)
      star_mem' := fun {a} ha => by
        refine ⟨ha.2, ?_⟩
        rw [star_star]
        exact ha.1 }
  refine ⟨A_max, fun a => Iff.rfl, fun A hA => ?_⟩
  refine ⟨fun a ha => ⟨hA a ha, hA (star a) (star_mem ha)⟩, fun B hBA b hb => hA b (hBA hb)⟩
