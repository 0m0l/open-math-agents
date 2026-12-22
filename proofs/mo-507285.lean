import OMAStatements.S_mo_507285
import Mathlib

/-!
Take E = preadditiveYoneda: it is full, faithful, and each E.obj X is additive (Mathlib instances).
For the lifting property, lift h (id X) to f in F(X) through the surjection e, and let
g send a morphism p : Y -> X to F(p) f. This is additive because F is, natural by functoriality,
and g ≫ e = h by naturality of e and h.
-/

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  refine ⟨preadditiveYoneda, inferInstance, inferInstance, fun X => inferInstance, ?_⟩
  intro X F G _ _ e he h
  obtain ⟨f, hf⟩ := he (op X) (h.app (op X) (𝟙 X : X ⟶ X))
  refine ⟨
    { app := fun Y => AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun (p : Y.unop ⟶ X) => F.map p.op f) ?_)
      naturality := ?_ }, ?_⟩
  · intro a b
    have h1 : ∀ a' b' : Y.unop ⟶ X, F.map (a' + b').op = F.map a'.op + F.map b'.op :=
      fun a' b' => by rw [op_add, Functor.map_add]
    exact congrArg (fun (k : F.obj (op X) ⟶ F.obj Y) => k f) (h1 a b)
  · intro Y Y' q
    ext p
    have h2 : ∀ p' : Y.unop ⟶ X, F.map (q.unop ≫ p').op = F.map p'.op ≫ F.map q :=
      fun p' => by rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp]
    exact congrArg (fun (k : F.obj (op X) ⟶ F.obj Y') => k f) (h2 p)
  · ext Y p
    change e.app Y (F.map (p : Y.unop ⟶ X).op f) = h.app Y p
    rw [NatTrans.naturality_apply, hf]
    have h3 := NatTrans.naturality_apply h (p : Y.unop ⟶ X).op (𝟙 X : X ⟶ X)
    exact h3.symm.trans
      (congrArg (fun (x : Y.unop ⟶ X) => h.app Y x) (Category.comp_id (p : Y.unop ⟶ X)))
