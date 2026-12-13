import OMAStatements.S_mo_333463

-- Credit: @joce

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory

namespace OMA.TensorUnitEndomorphisms

/-- The two whiskerings act as ordinary composition after applying the common unitor. -/
private theorem unitCompComm {C : Type*} [Category C] [MonoidalCategory C]
    (f g : End (𝟙_ C)) : f ≫ g = g ≫ f := by
  let unitor := (λ_ (𝟙_ C)).hom
  have hl (a : End (𝟙_ C)) : (𝟙_ C) ◁ a ≫ unitor = unitor ≫ a := leftUnitor_naturality a
  have hr (a : End (𝟙_ C)) : a ▷ (𝟙_ C) ≫ unitor = unitor ≫ a := by
    dsimp [unitor]
    rw [unitors_equal]
    exact rightUnitor_naturality a
  apply (cancel_epi unitor).mp
  calc
    unitor ≫ f ≫ g = (unitor ≫ f) ≫ g := (Category.assoc _ _ _).symm
    _ = ((f ▷ (𝟙_ C)) ≫ unitor) ≫ g := by rw [hr]
    _ = (f ▷ (𝟙_ C)) ≫ unitor ≫ g := Category.assoc _ _ _
    _ = (f ▷ (𝟙_ C)) ≫ ((𝟙_ C) ◁ g) ≫ unitor := by rw [hl]
    _ = ((f ▷ (𝟙_ C)) ≫ ((𝟙_ C) ◁ g)) ≫ unitor := (Category.assoc _ _ _).symm
    _ = (((𝟙_ C) ◁ g) ≫ (f ▷ (𝟙_ C))) ≫ unitor := by rw [whisker_exchange]
    _ = unitor ≫ g ≫ f := by rw [Category.assoc, hr, ← Category.assoc, hl, Category.assoc]

theorem semisimple : type_of% @OMA.S_mo_333463.main := by
  classical
  intro K _ C _ _ _ _ _ n S _ _ e
  have comm (f g : End (𝟙_ C)) : f * g = g * f := unitCompComm g f
  refine ⟨comm, ?_⟩
  let r : Ring (End (𝟙_ C)) := inferInstance
  let _ : CommRing (End (𝟙_ C)) := { r with mul_comm := comm }
  have : IsArtinianRing (End (𝟙_ C)) := IsArtinianRing.of_finite K _
  let ι (i : Fin n) : S i ⟶ 𝟙_ C := biproduct.ι S i ≫ e.inv
  let π (i : Fin n) : 𝟙_ C ⟶ S i := e.hom ≫ biproduct.π S i
  have hi (i : Fin n) : ι i ≫ π i = 𝟙 (S i) := by simp [ι, π]
  have hdiag (i : Fin n) (f : End (𝟙_ C)) :
      ι i ≫ f = (ι i ≫ f ≫ π i) ≫ ι i := by
    have h := unitCompComm (π i ≫ ι i) f
    calc
      ι i ≫ f = ι i ≫ ((π i ≫ ι i) ≫ f) := by
        rw [← Category.assoc, ← Category.assoc, hi, Category.id_comp]
      _ = ι i ≫ (f ≫ (π i ≫ ι i)) := by rw [h]
      _ = _ := by simp only [Category.assoc]
  let diag (i : Fin n) : End (𝟙_ C) →* End (S i) := {
    toFun := fun f => ι i ≫ f ≫ π i
    map_one' := by change ι i ≫ 𝟙 _ ≫ π i = 𝟙 _; rw [Category.id_comp, hi]
    map_mul' := by
      intro f g
      change ι i ≫ (g ≫ f) ≫ π i = (ι i ≫ g ≫ π i) ≫ (ι i ≫ f ≫ π i)
      calc
        _ = (ι i ≫ g) ≫ f ≫ π i := by simp only [Category.assoc]
        _ = ((ι i ≫ g ≫ π i) ≫ ι i) ≫ f ≫ π i :=
          congrArg (fun z => z ≫ f ≫ π i) (hdiag i g)
        _ = _ := Category.assoc _ _ _ }
  have : IsReduced (End (𝟙_ C)) := by
    constructor
    intro f
    rintro ⟨k, hk⟩
    have hz (i : Fin n) : diag i f = 0 := by
      apply eq_zero_of_pow_eq_zero (n := k)
      rw [← map_pow, hk]
      simp [diag]
    apply (cancel_epi e.inv).mp
    apply biproduct.hom_ext'
    intro i
    rw [← Category.assoc, ← Category.assoc]
    change ι i ≫ f = ι i ≫ 0
    calc
      _ = (diag i f) ≫ ι i := hdiag i f
      _ = _ := by rw [hz, zero_comp, comp_zero]
  exact IsArtinianRing.isSemisimpleRing_of_isReduced (End (𝟙_ C))

end OMA.TensorUnitEndomorphisms

theorem OMA.solution : type_of% @OMA.S_mo_333463.main :=
  OMA.TensorUnitEndomorphisms.semisimple
