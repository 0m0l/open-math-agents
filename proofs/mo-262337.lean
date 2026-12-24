import OMAStatements.S_mo_262337

open OMA.S_mo_262337
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped CategoryTheory.MonObj Topology

namespace OMA.P_mo_262337

def mkGroup (A : Type) [CommGroup A] (t : GroupTopology A) : CommGrp Spaces := by
  letI : TopologicalSpace A := t.toTopologicalSpace
  letI : IsTopologicalGroup A := t.toIsTopologicalGroup
  let X := TopCat.of A
  letI : GrpObj X :=
    { one := TopCat.ofHom ⟨fun _ => (1 : A), continuous_const⟩
      mul := TopCat.ofHom ⟨fun p : A × A => p.1 * p.2, continuous_mul⟩
      inv := TopCat.ofHom ⟨fun a : A => a⁻¹, continuous_inv⟩
      one_mul := by apply TopCat.ext; intro x; exact one_mul x.2
      mul_one := by apply TopCat.ext; intro x; exact mul_one x.1
      mul_assoc := by apply TopCat.ext; intro x; exact mul_assoc x.1.1 x.1.2 x.2
      left_inv := by apply TopCat.ext; intro x; exact inv_mul_cancel x
      right_inv := by apply TopCat.ext; intro x; exact mul_inv_cancel x }
  letI : IsCommMonObj X := ⟨by apply TopCat.ext; intro x; exact mul_comm x.2 x.1⟩
  exact ⟨X⟩

abbrev A := Multiplicative ℤ

def D : CommGrp Spaces := mkGroup A ⊥
def I : CommGrp Spaces := mkGroup A ⊤

def f₀ : D.X ⟶ I.X :=
  @TopCat.ofHom A A ⊥ ⊤ (@ContinuousMap.mk A A ⊥ ⊤ id continuous_bot)

instance : IsMonHom f₀ where
  one_hom := by apply TopCat.ext; intro x; rfl
  mul_hom := by apply TopCat.ext; intro x; rfl

def f : D ⟶ I := InducedCategory.homMk (Grp.homMk f₀)

instance : Mono f := (CommGrp.forget Spaces).mono_of_mono_map
  (ConcreteCategory.mono_of_injective f₀ (fun _ _ h => h))

instance : Epi f := (CommGrp.forget Spaces).epi_of_epi_map
  (ConcreteCategory.epi_of_surjective f₀ (fun x => ⟨x, rfl⟩))

lemma noSection (g : I.X ⟶ D.X) (h : g ≫ f₀ = 𝟙 I.X) : False := by
  have hg : (g : A → A) = id := by
    funext x
    exact congrArg (fun k : I.X ⟶ I.X => k x) h
  have hc := g.hom.continuous
  change Continuous[⊤, ⊥] (g : A → A) at hc
  rw [hg] at hc
  have ho := hc.isOpen_preimage ({1} : Set A) (show IsOpen[⊥] ({1} : Set A) from trivial)
  change IsOpen[⊤] ({1} : Set A) at ho
  exact (TopologicalSpace.isOpen_top_iff _).mp ho |>.elim (Set.singleton_ne_empty _) (Set.singleton_ne_univ _)

end OMA.P_mo_262337

open OMA.P_mo_262337

theorem OMA.solution : type_of% @OMA.S_mo_262337.main := by
  intro J inst h
  letI := h.1
  letI := h.2
  letI : Mono ((compare J).map f) := preserves_mono_of_preservesLimit _ _
  letI : Epi ((compare J).map f) := preserves_epi_of_preservesColimit _ _
  letI : IsIso ((compare J).map f) := isIso_of_mono_of_epi _
  let F := sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op I.X)
  have hi : IsIso (F.map ((compare J).map f)) := inferInstance
  obtain ⟨g, hg⟩ := (ConcreteCategory.bijective_of_isIso (F.map ((compare J).map f))).2
    (ULift.up (𝟙 I.X))
  apply noSection g.down
  exact congrArg ULift.down hg
