import OMAStatements.S_mo_81036
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

namespace OMA.X81036

abbrev Mor (C : Type) [Category.{0} C] := Σ (X Y : C), X ⟶ Y

inductive MorRel (C : Type) [Category.{0} C] : FreeMonoid (Mor C) → FreeMonoid (Mor C) → Prop
  | ident (X : C) : MorRel C (FreeMonoid.of ⟨X, X, 𝟙 X⟩) 1
  | comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
      MorRel C (FreeMonoid.of ⟨X, Z, f ≫ g⟩) (FreeMonoid.of ⟨Y, Z, g⟩ * FreeMonoid.of ⟨X, Y, f⟩)

abbrev cc (C : Type) [Category.{0} C] : Con (FreeMonoid (Mor C)) := conGen (MorRel C)

abbrev MC (C : Type) [Category.{0} C] : Type := (cc C).Quotient

def eta (C : Type) [Category.{0} C] : C ⥤ SingleObj (MC C) where
  obj _ := SingleObj.star _
  map {X Y} f := (cc C).mk' (FreeMonoid.of ⟨X, Y, f⟩)
  map_id X := by
    rw [SingleObj.id_as_one, ← map_one (cc C).mk']
    exact (Con.eq _).2 (ConGen.Rel.of _ _ (MorRel.ident X))
  map_comp {X Y Z} f g := by
    rw [SingleObj.comp_as_mul, ← map_mul (cc C).mk']
    exact (Con.eq _).2 (ConGen.Rel.of _ _ (MorRel.comp f g))

def liftF (C : Type) [Category.{0} C] (M : Type) [Monoid M] (F : C ⥤ SingleObj M) :
    FreeMonoid (Mor C) →* M :=
  FreeMonoid.lift (fun p => F.map p.2.2)

lemma liftF_le (C : Type) [Category.{0} C] (M : Type) [Monoid M] (F : C ⥤ SingleObj M) :
    cc C ≤ Con.ker (liftF C M F) := by
  rw [Con.conGen_le]
  intro a b h
  rw [Con.ker_rel]
  cases h with
  | ident X =>
    simp only [liftF, FreeMonoid.lift_eval_of, map_one]
    rw [F.map_id]; rfl
  | comp f g =>
    simp only [liftF, map_mul, FreeMonoid.lift_eval_of]
    rw [F.map_comp]; rfl

theorem sol : type_of% @OMA.S_mo_81036.main := by
  intro C _
  refine ⟨MC C, inferInstance, eta C, ?_⟩
  intro M _ F
  refine ⟨(cc C).lift (liftF C M F) (liftF_le C M F), ?_, ?_⟩
  · intro X Y f
    show (cc C).lift (liftF C M F) (liftF_le C M F) ((cc C).mk' (FreeMonoid.of ⟨X, Y, f⟩)) = _
    rw [Con.lift_mk']
    simp [liftF]
  · intro ψ hψ
    have h2 : ψ.comp (cc C).mk' =
        ((cc C).lift (liftF C M F) (liftF_le C M F)).comp (cc C).mk' := by
      apply FreeMonoid.hom_eq
      rintro ⟨X, Y, f⟩
      have := hψ f
      simp only [MonoidHom.comp_apply, Con.lift_mk']
      refine this.trans ?_
      simp [liftF]
    refine MonoidHom.ext fun q => ?_
    obtain ⟨w, rfl⟩ := (cc C).mk'_surjective q
    exact DFunLike.congr_fun h2 w

end OMA.X81036

theorem OMA.solution : type_of% @OMA.S_mo_81036.main := OMA.X81036.sol
