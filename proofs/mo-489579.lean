import OMAStatements.S_mo_489579
import Mathlib

open CategoryTheory

namespace OMA.S_mo_489579.Pf

open OMA.S_mo_489579

variable {C : Type} [Category.{0} C] (M : CategoryTheory.Monad C)
  (F : OrthogonalFactorizationSystem C)

theorem map_spec {X Y : C} (f : X ⟶ Y) :
    softenedUnitApp M F X ≫ softenedMap M F f = f ≫ softenedUnitApp M F Y ∧
    softenedMap M F f ≫ softenedRightApp M F Y = softenedRightApp M F X ≫ M.map f :=
  Classical.choose_spec
    (F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F Y)
      (unitFac M F X).hi (unitFac M F Y).hp
      (f ≫ softenedUnitApp M F Y) (softenedRightApp M F X ≫ M.map f) (by
        rw [← Category.assoc, (unitFac M F X).fac, ← M.η.naturality f,
          ← (unitFac M F Y).fac, Category.assoc]; rfl)).exists

theorem fac (X : C) :
    softenedUnitApp M F X ≫ softenedRightApp M F X = M.η.app X :=
  (unitFac M F X).fac

theorem endo_eq_id (X : C) (h : softenedObj M F X ⟶ softenedObj M F X)
    (h1 : softenedUnitApp M F X ≫ h = softenedUnitApp M F X)
    (h2 : h ≫ softenedRightApp M F X = softenedRightApp M F X) : h = 𝟙 _ := by
  have hu := F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F X)
    (unitFac M F X).hi (unitFac M F X).hp (softenedUnitApp M F X)
    (softenedRightApp M F X) rfl
  exact hu.unique ⟨h1, h2⟩ ⟨by simp, by simp⟩

/-- The retraction of `M.map (l X)`. -/
noncomputable def rt (X : C) : M.obj (softenedObj M F X) ⟶ M.obj X :=
  M.map (softenedRightApp M F X) ≫ M.μ.app X

theorem eta_rt (X : C) :
    M.η.app (softenedObj M F X) ≫ rt M F X = softenedRightApp M F X := by
  unfold rt
  have h1 := M.η.naturality (softenedRightApp M F X)
  have h2 := M.left_unit X
  simp only [Functor.id_map] at h1
  rw [← Category.assoc, ← h1, Category.assoc, h2, Category.comp_id]

theorem mapl_rt (X : C) :
    M.map (softenedUnitApp M F X) ≫ rt M F X = 𝟙 _ := by
  unfold rt
  rw [← Category.assoc, ← M.map_comp, fac, M.right_unit]
  rfl

theorem key (X : C)
    (h : IsIso (softenedUnitApp M F (softenedObj M F X)) ∨
      IsIso (softenedMap M F (softenedUnitApp M F X))) :
    softenedUnitApp M F (softenedObj M F X) = softenedMap M F (softenedUnitApp M F X) := by
  set φ := softenedUnitApp M F (softenedObj M F X) with hφ
  set ψ := softenedMap M F (softenedUnitApp M F X) with hψ
  have s1 : softenedUnitApp M F X ≫ ψ = softenedUnitApp M F X ≫ φ :=
    (map_spec M F (softenedUnitApp M F X)).1
  have s2 : ψ ≫ softenedRightApp M F (softenedObj M F X) =
      softenedRightApp M F X ≫ M.map (softenedUnitApp M F X) :=
    (map_spec M F (softenedUnitApp M F X)).2
  have s3 : φ ≫ softenedRightApp M F (softenedObj M F X) = M.η.app (softenedObj M F X) :=
    fac M F (softenedObj M F X)
  have e1 : φ ≫ softenedRightApp M F (softenedObj M F X) ≫ rt M F X =
      softenedRightApp M F X := by
    rw [← Category.assoc, s3, eta_rt]
  have e2 : ψ ≫ softenedRightApp M F (softenedObj M F X) ≫ rt M F X =
      softenedRightApp M F X := by
    rw [← Category.assoc, s2, Category.assoc, mapl_rt, Category.comp_id]
  rcases h with h | h
  · have he := endo_eq_id M F X (ψ ≫ inv φ)
      (by rw [← Category.assoc, s1, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
      (by
        have : inv φ ≫ softenedRightApp M F X =
            softenedRightApp M F (softenedObj M F X) ≫ rt M F X := by
          rw [IsIso.inv_comp_eq, e1]
        rw [Category.assoc, this, e2])
    rw [IsIso.comp_inv_eq, Category.id_comp] at he
    exact he.symm
  · have he := endo_eq_id M F X (φ ≫ inv ψ)
      (by rw [← Category.assoc, ← s1, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
      (by
        have : inv ψ ≫ softenedRightApp M F X =
            softenedRightApp M F (softenedObj M F X) ≫ rt M F X := by
          rw [IsIso.inv_comp_eq, e2]
        rw [Category.assoc, this, e1])
    rw [IsIso.comp_inv_eq, Category.id_comp] at he
    exact he

theorem build {T : C ⥤ C} (l : 𝟭 C ⟶ T)
    (hiso : ∀ X, IsIso (l.app (T.obj X)))
    (heq : ∀ X, l.app (T.obj X) = T.map (l.app X)) :
    Nonempty (IdempotentMonadOn T l) := by
  let μ : T ⋙ T ⟶ T :=
    { app := fun X => inv (l.app (T.obj X))
      naturality := by
        intro X Y f
        show T.map (T.map f) ≫ inv (l.app (T.obj Y)) = inv (l.app (T.obj X)) ≫ T.map f
        rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
        exact (l.naturality (T.map f)).symm }
  refine ⟨{ μ := μ, assoc := ?_, left_unit := ?_, right_unit := ?_, idempotent := ?_ }⟩
  · intro X
    show T.map (inv (l.app (T.obj X))) ≫ inv (l.app (T.obj X)) =
      inv (l.app (T.obj (T.obj X))) ≫ inv (l.app (T.obj X))
    simp only [Functor.map_inv, heq (T.obj X)]
  · intro X
    show l.app (T.obj X) ≫ inv (l.app (T.obj X)) = 𝟙 _
    exact IsIso.hom_inv_id _
  · intro X
    show T.map (l.app X) ≫ inv (l.app (T.obj X)) = 𝟙 _
    rw [← heq X]
    exact IsIso.hom_inv_id _
  · intro X
    show IsIso (inv (l.app (T.obj X)))
    infer_instance

end OMA.S_mo_489579.Pf

open OMA.S_mo_489579 in
theorem OMA.solution : type_of% @OMA.S_mo_489579.main := by
  intro C _ M F _ h
  have hkey : ∀ X : C, (softenedUnit M F).app ((softenedFunctor M F).obj X) =
      (softenedFunctor M F).map ((softenedUnit M F).app X) := by
    intro X
    apply OMA.S_mo_489579.Pf.key M F X
    rcases h with h | h
    · exact Or.inl (h X)
    · exact Or.inr (h X)
  apply OMA.S_mo_489579.Pf.build (softenedUnit M F) _ hkey
  intro X
  rcases h with h | h
  · exact h X
  · rw [hkey X]; exact h X
