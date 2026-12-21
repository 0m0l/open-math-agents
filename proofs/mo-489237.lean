import OMAStatements.S_mo_489237

open AlgebraicGeometry CategoryTheory OMA.S_mo_489237

namespace OMA.P_mo_489237

noncomputable section

def reductionMap : CommRingCat.of (ZMod 4) ⟶ CommRingCat.of (ZMod 2) :=
  CommRingCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

abbrev X : Scheme := Spec (CommRingCat.of (ZMod 4))
abbrev Z : Scheme := Spec (CommRingCat.of (ZMod 2))

def closedInclusion : Z ⟶ X := Spec.map reductionMap

lemma reduction_surjective : Function.Surjective reductionMap.hom :=
  ZMod.ringHom_surjective _

lemma closed_inclusion_is_closed : IsClosedImmersion closedInclusion :=
  IsClosedImmersion.spec_of_surjective _ reduction_surjective

lemma closed_inclusion_surjective : Function.Surjective closedInclusion := by
  change Function.Surjective (PrimeSpectrum.comap reductionMap.hom)
  have hker : RingHom.ker reductionMap.hom ≤ nilradical (ZMod 4) := by
    intro a ha
    refine mem_nilradical.mpr ⟨2, ?_⟩
    have hsquare : ∀ b : ZMod 4, reductionMap.hom b = 0 → b ^ 2 = 0 := by
      decide
    exact hsquare a ha
  have hdense := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    (f := reductionMap.hom)).2 hker
  have hclosed := PrimeSpectrum.isClosed_range_comap_of_surjective
    (CommRingCat.of (ZMod 2)) reductionMap.hom reduction_surjective
  exact Set.range_eq_univ.mp (hclosed.closure_eq ▸ hdense.closure_range)

lemma closed_inclusion_not_iso : ¬ IsIso closedInclusion := by
  intro hiso
  let : IsIso (Scheme.Spec.map reductionMap.op) := hiso
  have hop : IsIso reductionMap.op := isIso_of_reflects_iso _ Scheme.Spec
  have : IsIso reductionMap := (isIso_op_iff reductionMap).mp hop
  have hinj : Function.Injective reductionMap.hom :=
    (ConcreteCategory.bijective_of_isIso reductionMap).1
  have heq : reductionMap.hom (2 : ZMod 4) = reductionMap.hom 0 := by decide
  exact (by decide : (2 : ZMod 4) ≠ 0) (hinj heq)

lemma no_refinement : ¬ HasNisnevichRefinement (fun _ : Fin 1 ↦ closedInclusion) := by
  have : Nonempty Z := inferInstanceAs (Nonempty (PrimeSpectrum (ZMod 2)))
  have : Subsingleton Z := inferInstanceAs (Subsingleton (PrimeSpectrum (ZMod 2)))
  have : Subsingleton X := closed_inclusion_surjective.subsingleton
  intro h
  let z : Z := Classical.choice inferInstance
  obtain ⟨_, V, g, v, he, _, _⟩ := h (closedInclusion z)
  let f : V ⟶ X := g ≫ closedInclusion
  have : Etale f := he
  have : Nonempty V := ⟨v⟩
  have : Surjective f := inferInstance
  have : Mono closedInclusion := by
    let := closed_inclusion_is_closed
    infer_instance
  exact closed_inclusion_not_iso (ExtremalEpi.isIso f g closedInclusion rfl)

end

end OMA.P_mo_489237

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489237.main) := by
  open OMA.P_mo_489237 in
  intro h
  apply no_refinement
  exact h X 1 (fun _ ↦ Z) (fun _ ↦ closedInclusion)
    (fun _ ↦ closed_inclusion_is_closed)
    (fun x ↦ let ⟨z, hz⟩ := closed_inclusion_surjective x; ⟨0, z, hz⟩)
