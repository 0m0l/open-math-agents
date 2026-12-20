import OMAStatements.S_mo_489579
import Mathlib
open CategoryTheory OMA.S_mo_489579

private lemma compareMaps {C : Type} [Category.{0} C] (F : OrthogonalFactorizationSystem C) {X Y Z W : C} (i : X ⟶ Y) (r : Y ⟶ W) (hi : F.L i) (hr : F.R r) (a b : Y ⟶ Z) (q : Z ⟶ W) (u : i ≫ a = i ≫ b) (v : a ≫ q = r) (w : b ≫ q = r) [IsIso b] : a = b := by
  have E := F.uniqueLift i r hi hr i r rfl
  have e : a ≫ inv b = 𝟙 Y := E.unique (by constructor <;> first | rw [← Category.assoc, u]; simp | rw [Category.assoc, ← w]; simpa using v.trans w.symm) (by simp)
  simpa using congrArg (fun k => k ≫ b) e

private lemma extendPoint {C : Type} [Category.{0} C] (T : C ⥤ C) (l : 𝟭 C ⟶ T) (e : ∀ X, T.map (l.app X) = l.app (T.obj X)) [∀ X, IsIso (l.app (T.obj X))] : Nonempty (IdempotentMonadOn T l) := by
  let μ : T ⋙ T ⟶ T := { app := fun X => inv (l.app (T.obj X)), naturality := by
                            intro X Y f
                            apply (cancel_epi (l.app (T.obj X))).1
                            change l.app _ ≫ T.map (T.map f) ≫ _ = _
                            rw [← Category.assoc, ← l.naturality (T.map f)]
                            simp }
  refine ⟨⟨μ, ?_, ?_, ?_, ?_⟩⟩
  · intro X
    change T.map (inv _) ≫ _ = inv _ ≫ _
    rw [T.map_inv]
    congr 1
    apply (cancel_epi (T.map (l.app (T.obj X)))).1
    rw [IsIso.hom_inv_id, e, IsIso.hom_inv_id]
  · intro X; exact IsIso.hom_inv_id _
  · intro X; rw [e]; exact IsIso.hom_inv_id _
  · intro X; change IsIso (inv _); infer_instance

 theorem OMA.solution : type_of% @OMA.S_mo_489579.main := by
  intro C _ M F _ h
  let T := softenedFunctor M F
  let l : 𝟭 C ⟶ T := softenedUnit M F
  let r : (Y : C) → (T.obj Y ⟶ M.obj Y) := softenedRightApp M F
  have e (X : C) : T.map (l.app X) = l.app (T.obj X) := by
    let f : X ⟶ T.obj X := l.app X
    let q := r (T.obj X) ≫ M.map (r X) ≫ M.μ.app X
    have fac (Y : C) : l.app Y ≫ r Y = M.η.app Y := (unitFac M F Y).fac
    have nat : T.map f ≫ r (T.obj X) = r X ≫ M.map f := by
      have hs : f ≫ T.map f = f ≫ l.app (T.obj X) ∧ T.map f ≫ r (T.obj X) = r X ≫ M.map f := Classical.choose_spec (F.uniqueLift f (r (T.obj X)) (unitFac M F X).hi (unitFac M F (T.obj X)).hp (f ≫ l.app (T.obj X)) (r X ≫ M.map f) (by rw [← Category.assoc, fac X, ← M.η.naturality f, Category.assoc, fac (T.obj X)]; rfl)).exists
      exact hs.2
    have v : T.map f ≫ q = r X := by
      dsimp only [q]; rw [← Category.assoc, nat, Category.assoc, ← Category.assoc (M.map f), ← M.map_comp, fac]; simp
    have w : l.app (T.obj X) ≫ q = r X := by
      dsimp only [q]; rw [← Category.assoc, fac, ← Category.assoc, ← M.η.naturality]; simp
    have u : f ≫ T.map f = f ≫ l.app (T.obj X) := (l.naturality f).symm
    rcases h with h | h
    · haveI : IsIso (l.app (T.obj X)) := h X
      exact compareMaps F f (r X) (unitFac M F X).hi (unitFac M F X).hp (T.map f) (l.app (T.obj X)) q u v w
    · haveI : IsIso (T.map f) := h X
      exact (compareMaps F f (r X) (unitFac M F X).hi (unitFac M F X).hp (l.app (T.obj X)) (T.map f) q u.symm w v).symm
  haveI (X : C) : IsIso (l.app (T.obj X)) := by rcases h with h | h; exact h X; rw [← e]; exact h X
  exact extendPoint T l e
