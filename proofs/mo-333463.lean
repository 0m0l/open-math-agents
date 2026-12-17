import OMAStatements.S_mo_333463
import Mathlib

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- Tensor interchange and the unitors make composition on the tensor unit commutative. -/
private theorem tensorUnit_comp_comm {C : Type*} [Category C] [MonoidalCategory C]
    (f g : End (𝟙_ C)) : f ≫ g = g ≫ f := by
  let l := (λ_ (𝟙_ C)).hom
  have left (a : End (𝟙_ C)) : (𝟙_ C) ◁ a ≫ l = l ≫ a :=
    leftUnitor_naturality a
  have right (a : End (𝟙_ C)) : a ▷ (𝟙_ C) ≫ l = l ≫ a := by
    simpa only [l, ← unitors_equal] using rightUnitor_naturality a
  apply (cancel_epi l).mp
  calc
    l ≫ f ≫ g = f ▷ (𝟙_ C) ≫ (𝟙_ C) ◁ g ≫ l := by
      rw [left, ← Category.assoc (f ▷ (𝟙_ C)), right, Category.assoc]
    _ = (𝟙_ C) ◁ g ≫ f ▷ (𝟙_ C) ≫ l := (whisker_exchange_assoc f g l).symm
    _ = l ≫ g ≫ f := by
      rw [right, ← Category.assoc ((𝟙_ C) ◁ g), left, Category.assoc]

theorem OMA.solution : type_of% @OMA.S_mo_333463.main := by
  intro K _ C _ _ _ _ _ n S _ _ e
  classical
  constructor
  · intro f g
    exact tensorUnit_comp_comm g f
  · let incl (i : Fin n) : S i ⟶ 𝟙_ C := biproduct.ι S i ≫ e.inv
    let proj (i : Fin n) : 𝟙_ C ⟶ S i := e.hom ≫ biproduct.π S i
    have retract (i : Fin n) : incl i ≫ proj i = 𝟙 (S i) := by simp [incl, proj]
    -- The summand projectors commute with every endomorphism of the unit.
    have restrict (f : End (𝟙_ C)) (i : Fin n) :
        incl i ≫ f = (incl i ≫ f ≫ proj i) ≫ incl i := by
      have h := congrArg (fun a : End (𝟙_ C) => incl i ≫ a)
        (tensorUnit_comp_comm (proj i ≫ incl i) f)
      simpa [← Category.assoc, retract] using h
    let diagonal : End (𝟙_ C) →+* (∀ i, End (S i)) :=
      { toFun := fun f i => incl i ≫ f ≫ proj i
        map_one' := by
          funext i
          simpa using retract i
        map_zero' := by
          funext i
          simp
        map_add' := by
          intro f g
          funext i
          change incl i ≫ (f.asHom + g.asHom) ≫ proj i =
            (incl i ≫ f ≫ proj i) + (incl i ≫ g ≫ proj i)
          rw [Preadditive.add_comp, Preadditive.comp_add]
        map_mul' := by
          intro f g
          funext i
          change incl i ≫ (g ≫ f) ≫ proj i =
            (incl i ≫ g ≫ proj i) ≫ (incl i ≫ f ≫ proj i)
          calc
            _ = (incl i ≫ g) ≫ f ≫ proj i := by simp only [Category.assoc]
            _ = _ := by rw [restrict g i, Category.assoc] }
    have injective : Function.Injective diagonal := by
      intro f g hfg
      apply (cancel_epi e.inv).mp
      apply biproduct.hom_ext'
      intro i
      simp only [← Category.assoc]
      change incl i ≫ f = incl i ≫ g
      have hi : incl i ≫ f ≫ proj i = incl i ≫ g ≫ proj i := congrFun hfg i
      rw [restrict f i, restrict g i, hi]
    have surjective : Function.Surjective diagonal := by
      intro f
      refine ⟨e.hom ≫ biproduct.map (f := S) (g := S) f ≫ e.inv, ?_⟩
      funext i
      change incl i ≫ (e.hom ≫ biproduct.map (f := S) (g := S) f ≫ e.inv) ≫ proj i = f i
      simp [incl, proj, Category.assoc]
    let decomposition := RingEquiv.ofBijective diagonal ⟨injective, surjective⟩
    exact decomposition.symm.isSemisimpleRing
