import OMAStatements.S_mo_262337

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped CategoryTheory.MonObj

namespace OMAProof262337

open OMA.S_mo_262337

/-- Tagged copies of the two-element set carry different topologies. -/
private structure BitPoint (discrete : Bool) where
  value : Bool

private instance (discrete : Bool) : TopologicalSpace (BitPoint discrete) :=
  if discrete then ⊥ else ⊤

private abbrev two (discrete : Bool) : Spaces := TopCat.of (BitPoint discrete)

private abbrev binaryOperation (discrete : Bool) : two discrete ⊗ two discrete ⟶ two discrete := by
  cases discrete
  · exact TopCat.ofHom ⟨fun p => ⟨Bool.xor p.1.value p.2.value⟩, continuous_top⟩
  · letI : DiscreteTopology (BitPoint true) := ⟨rfl⟩
    exact TopCat.ofHom ⟨fun p => ⟨Bool.xor p.1.value p.2.value⟩, continuous_of_discreteTopology⟩

private abbrev binaryGroup (discrete : Bool) : CommGrp Spaces := by
  letI : GrpObj (two discrete) := {
    one := TopCat.ofHom ⟨fun _ => ⟨false⟩, continuous_const⟩
    mul := binaryOperation discrete
    inv := 𝟙 _
    one_mul := by
      apply TopCat.ext
      rintro ⟨_, ⟨b⟩⟩
      cases discrete <;> cases b <;> rfl
    mul_one := by
      apply TopCat.ext
      rintro ⟨⟨a⟩, _⟩
      cases discrete <;> cases a <;> rfl
    mul_assoc := by
      apply TopCat.ext
      rintro ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨c⟩⟩
      cases discrete <;> cases a <;> cases b <;> cases c <;> rfl
    left_inv := by
      apply TopCat.ext
      rintro ⟨a⟩
      cases discrete <;> cases a <;> rfl
    right_inv := by
      apply TopCat.ext
      rintro ⟨a⟩
      cases discrete <;> cases a <;> rfl }
  letI : IsCommMonObj (two discrete) := ⟨by
    apply TopCat.ext
    rintro ⟨⟨a⟩, ⟨b⟩⟩
    cases discrete <;> cases a <;> cases b <;> rfl⟩
  exact ⟨two discrete⟩

private abbrev sourceGroup := binaryGroup true
private abbrev targetGroup := binaryGroup false

private abbrev underlying : two true ⟶ two false :=
  TopCat.ofHom ⟨fun x => ⟨x.value⟩, continuous_top⟩

private def transition : sourceGroup ⟶ targetGroup :=
  InducedCategory.homMk (Grp.homMk'' (A := sourceGroup.toGrp) (B := targetGroup.toGrp) underlying (by
    apply TopCat.ext
    intro x
    rfl) (by
    apply TopCat.ext
    intro x
    rfl))

private theorem not_iso_underlying : ¬ IsIso underlying := by
  intro h
  have ho : IsOpen (underlying '' ({⟨true⟩} : Set (BitPoint true))) :=
    ((TopCat.isIso_iff_isHomeomorph underlying).mp h).isOpenMap _ (by trivial)
  have heq : underlying '' ({⟨true⟩} : Set (BitPoint true)) = ({⟨true⟩} : Set (BitPoint false)) := by
    simp [Set.image_singleton, show underlying ⟨true⟩ = ⟨true⟩ from rfl]
  rw [heq] at ho
  rcases (TopologicalSpace.isOpen_top_iff ({⟨true⟩} : Set (BitPoint false))).mp ho with hempty | huniv
  · have : (⟨true⟩ : BitPoint false) ∈ (∅ : Set (BitPoint false)) :=
      hempty ▸ (by simp : (⟨true⟩ : BitPoint false) ∈ ({⟨true⟩} : Set (BitPoint false)))
    simp at this
  · have : (⟨false⟩ : BitPoint false) ∈ ({⟨true⟩} : Set (BitPoint false)) :=
      huniv ▸ (by simp : (⟨false⟩ : BitPoint false) ∈ (Set.univ : Set (BitPoint false)))
    simp at this

private theorem mono_underlying : Mono underlying :=
  ConcreteCategory.mono_of_injective underlying (by
    rintro ⟨x⟩ ⟨y⟩ h
    change (⟨x⟩ : BitPoint false) = ⟨y⟩ at h
    cases h
    rfl)

private theorem mono_transition : Mono transition :=
  (CommGrp.forget Spaces).mono_of_mono_map mono_underlying

private theorem epi_transition : Epi transition :=
  (CommGrp.forget Spaces).epi_of_epi_map
    (ConcreteCategory.epi_of_surjective underlying (fun ⟨x⟩ => ⟨⟨x⟩, rfl⟩))

end OMAProof262337

open OMA.S_mo_262337 OMAProof262337

theorem OMA.solution : type_of% @OMA.S_mo_262337.main := by
  intro J hJ both
  let limits := both.1
  let colimits := both.2
  let sourceMono := mono_transition
  let sourceEpi := epi_transition
  have hm : Mono ((compare J).map transition) :=
    preserves_mono_of_preservesLimit (compare J) transition
  have he : Epi ((compare J).map transition) :=
    preserves_epi_of_preservesColimit (compare J) transition
  have hi : IsIso ((compare J).map transition) := isIso_of_mono_of_epi _
  let f := (compare J).map transition
  let sectionAtTarget : (((compare J).obj targetGroup).obj.obj (op (two false))) := ⟨𝟙 (two false)⟩
  let g : two false ⟶ two true := (((inv f).hom.app (op (two false))) sectionAtTarget).down
  have hgu : g ≫ underlying = 𝟙 (two false) := by
    exact congrArg (fun k : (compare J).obj targetGroup ⟶ (compare J).obj targetGroup =>
      ((k.hom.app (op (two false))) sectionAtTarget).down) (IsIso.inv_hom_id f)
  have hmono := mono_underlying
  have hug : underlying ≫ g = 𝟙 (two true) := by
    apply (cancel_mono underlying).mp
    simp [Category.assoc, hgu]
  exact not_iso_underlying ⟨g, hug, hgu⟩
