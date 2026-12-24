import OMAStatements.S_mo_376066
import Mathlib

namespace OMA.W269c

open CategoryTheory CategoryTheory.Limits Opposite

theorem aux.{u, v} : type_of% @OMA.S_mo_376066.main.{u, v} := by
  intro A _ _ G K n
  dsimp only [OMA.S_mo_376066.Comparison]
  let F := preadditiveCoyoneda.obj (op G)
  let S := K.sc n
  let T := (OMA.S_mo_376066.termwiseHom G K).sc n
  have hF : ∀ {X Y : A} (f : X ⟶ Y) (x : G ⟶ X), (F.map f) x = x ≫ f := fun _ _ => rfl
  have hT : IsLimit ((KernelFork.ofι S.iCycles S.iCycles_g).map F) :=
    KernelFork.mapIsLimit _ S.cyclesIsKernel F
  let e : T.cycles ≅ F.obj S.cycles := IsLimit.conePointUniqueUpToIso T.cyclesIsKernel hT
  have he : e.hom ≫ F.map S.iCycles = T.iCycles :=
    IsLimit.conePointUniqueUpToIso_hom_comp T.cyclesIsKernel hT WalkingParallelPair.zero
  have E0 : ∀ z : ToType T.cycles, (e.hom z : G ⟶ S.cycles) ≫ S.iCycles = T.iCycles z := by
    intro z
    have := ConcreteCategory.congr_hom he z
    erw [CategoryTheory.comp_apply] at this
    exact this
  have E2 : ∀ a : G ⟶ S.X₁, e.hom (T.toCycles a) = a ≫ S.toCycles := by
    intro a
    erw [← cancel_mono S.iCycles, E0, Category.assoc, S.toCycles_i]
    have := ConcreteCategory.congr_hom T.toCycles_i a
    erw [CategoryTheory.comp_apply] at this
    exact this
  have hk : T.toCycles ≫ e.hom ≫ F.map S.homologyπ = 0 := by
    ext a
    revert a
    intro (a : G ⟶ S.X₁)
    erw [CategoryTheory.comp_apply, CategoryTheory.comp_apply]
    change (e.hom (T.toCycles a) : G ⟶ S.cycles) ≫ S.homologyπ = 0
    erw [E2, Category.assoc, S.toCycles_comp_homologyπ, comp_zero]
  let compare := T.descHomology (e.hom ≫ F.map S.homologyπ) hk
  have hc : T.homologyπ ≫ compare = e.hom ≫ F.map S.homologyπ := T.π_descHomology _ _
  have E1 : ∀ z, compare (T.homologyπ z) = (e.hom z : G ⟶ S.cycles) ≫ S.homologyπ := by
    intro z
    have := ConcreteCategory.congr_hom hc z
    erw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at this
    exact this
  have hsurj : Function.Surjective T.homologyπ :=
    (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
  have hex : (ShortComplex.mk T.toCycles T.homologyπ T.toCycles_comp_homologyπ).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ T.homologyIsCokernel
  erw [ShortComplex.ab_exact_iff] at hex
  refine ⟨e, compare, F.map (kernel.ι S.homologyπ) ≫ e.inv ≫ T.homologyπ, he, hc, rfl,
    ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro h0
      obtain ⟨z, rfl⟩ := hsurj x
      erw [E1] at h0
      refine ⟨kernel.lift S.homologyπ (e.hom z) h0, ?_⟩
      erw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, hF, kernel.lift_ι,
        Iso.hom_inv_id_apply]
    · rintro ⟨y, rfl⟩
      revert y
      intro (y : G ⟶ kernel S.homologyπ)
      erw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, E1, Iso.inv_hom_id_apply]
      exact (Category.assoc y (kernel.ι S.homologyπ) S.homologyπ).trans
        ((congrArg (fun t => y ≫ t) (kernel.condition S.homologyπ)).trans comp_zero)
  · intro y
    erw [CategoryTheory.comp_apply, CategoryTheory.comp_apply]
    constructor
    · intro h0
      obtain ⟨a, ha⟩ := hex _ h0
      refine ⟨a, ?_⟩
      have h1 := E2 a
      erw [ha, Iso.inv_hom_id_apply] at h1
      exact h1.symm
    · rintro ⟨a, ha⟩
      have h1 : e.inv (e.hom (T.toCycles a)) = e.inv (F.map (kernel.ι S.homologyπ) y) :=
        congrArg e.inv ((E2 a).trans ha)
      erw [Iso.hom_inv_id_apply] at h1
      erw [← h1]
      have h2 := ConcreteCategory.congr_hom T.toCycles_comp_homologyπ a
      erw [CategoryTheory.comp_apply] at h2
      exact h2.trans rfl
  · intro x
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj h
      exact ⟨e.hom z, (E1 z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨T.homologyπ (e.inv z), by erw [E1, Iso.inv_hom_id_apply]; rfl⟩

end OMA.W269c

theorem OMA.solution : type_of% @OMA.S_mo_376066.main := OMA.W269c.aux
