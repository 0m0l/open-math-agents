import OMAStatements.S_mo_256392

open CategoryTheory

universe u

namespace OMA.Mo256392

open S_mo_256392

private theorem commutes {X Y : Endo.{u}} (f : X ⟶ Y) (x : X.a) :
    Y.str (f.f x) = f.f (X.str x) :=
  types_congr_hom f.h x

private def free : Type u ⥤ Endo.{u} where
  obj A := ⟨ℕ × A, ↾fun p => (p.1 + 1, p.2)⟩
  map f := { f := ↾fun p => (p.1, f p.2), h := rfl }
  map_id _ := Endofunctor.Algebra.Hom.ext rfl
  map_comp _ _ := Endofunctor.Algebra.Hom.ext rfl

private def extend {A : Type u} {X : Endo.{u}} (g : A ⟶ U.obj X) :
    free.obj A ⟶ X where
  f := ↾fun p => Nat.rec (g p.2) (fun _ x => X.str x) p.1
  h := rfl

private def freeHomEquiv (A : Type u) (X : Endo.{u}) :
    (free.obj A ⟶ X) ≃ (A ⟶ U.obj X) where
  toFun f := ↾fun a => f.f (0, a)
  invFun := extend
  left_inv f := by
    apply Endofunctor.Algebra.Hom.ext
    apply TypeCat.homEquiv.injective
    funext p
    obtain ⟨n, a⟩ := p
    induction n with
    | zero => rfl
    | succ n ih =>
      change X.str ((extend (↾fun b => f.f (0, b))).f (n, a)) = f.f (n + 1, a)
      rw [show (extend (↾fun b => f.f (0, b))).f (n, a) = f.f (n, a) from ih]
      exact commutes f (n, a)
  right_inv _ := rfl

private def freeAdj : free.{u} ⊣ U :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => Endofunctor.Algebra.Hom.ext rfl
      homEquiv_naturality_right := fun _ _ => rfl }

variable {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U)

-- The canonical coordinates on each free algebra are given by uniqueness of left adjoints.
private def term (A : Type u) (n : ℕ) (x : A) : (F.obj A).a :=
  ((freeAdj.leftAdjointUniq adj).hom.app A).f (n, x)

private theorem term_zero (A : Type u) (x : A) :
    term adj A 0 x = adj.unit.app A x :=
  types_congr_hom (freeAdj.unit_leftAdjointUniq_hom_app adj A) x

private theorem term_succ (A : Type u) (n : ℕ) (x : A) :
    term adj A (n + 1) x = (F.obj A).str (term adj A n x) :=
  (commutes ((freeAdj.leftAdjointUniq adj).hom.app A) (n, x)).symm

private theorem term_surjective (A : Type u) :
    Function.Surjective (fun p : ℕ × A => term adj A p.1 p.2) := by
  intro z
  let i := (freeAdj.leftAdjointUniq adj).app A
  refine ⟨i.inv.f z, ?_⟩
  exact types_congr_hom (congrArg (fun f => U.map f) i.inv_hom_id) z

private theorem map_term {A B : Type u} (f : A ⟶ B) (n : ℕ) (x : A) :
    (F.map f).f (term adj A n x) = term adj B n (f x) :=
  (types_congr_hom
    (congrArg (fun g => U.map g) ((freeAdj.leftAdjointUniq adj).hom.naturality f)) (n, x)).symm

private theorem counit_term_zero (X : Endo.{u}) (x : X.a) :
    (adj.counit.app X).f (term adj X.a 0 x) = x := by
  rw [term_zero]
  exact types_congr_hom (adj.right_triangle_components X) x

private theorem counit_term_succ (X : Endo.{u}) (n : ℕ) (x : X.a) :
    (adj.counit.app X).f (term adj X.a (n + 1) x) =
      X.str ((adj.counit.app X).f (term adj X.a n x)) := by
  rw [term_succ]
  exact (commutes (adj.counit.app X) _).symm

private theorem counit_term_one (X : Endo.{u}) (x : X.a) :
    (adj.counit.app X).f (term adj X.a 1 x) = X.str x := by
  rw [counit_term_succ, counit_term_zero]

private def recover (Y : adj.toMonad.Algebra) : Endo.{u} :=
  ⟨Y.A, ↾fun x => Y.a (term adj Y.A 1 x)⟩

private theorem recover_comparison (X : Endo.{u}) :
    recover adj ((Monad.comparison adj).obj X) = X := by
  have h : (recover adj ((Monad.comparison adj).obj X)).str = X.str := by
    apply TypeCat.homEquiv.injective
    funext x
    exact counit_term_one adj X x
  cases X
  exact congrArg (fun s => Endofunctor.Algebra.mk _ s) h

private theorem comparison_recover (Y : adj.toMonad.Algebra) :
    (Monad.comparison adj).obj (recover adj Y) = Y := by
  have h : ((Monad.comparison adj).obj (recover adj Y)).a = Y.a := by
    apply TypeCat.homEquiv.injective
    funext z
    obtain ⟨⟨n, x⟩, rfl⟩ := term_surjective adj Y.A z
    change (adj.counit.app (recover adj Y)).f (term adj Y.A n x) = Y.a (term adj Y.A n x)
    induction n with
    | zero =>
      erw [counit_term_zero, term_zero]
      exact (types_congr_hom Y.unit x).symm
    | succ n ih =>
      erw [counit_term_succ, ih]
      change Y.a (term adj Y.A 1 (Y.a (term adj Y.A n x))) = Y.a (term adj Y.A (n + 1) x)
      have hassoc := types_congr_hom Y.assoc (term adj (F.obj Y.A).a 1 (term adj Y.A n x))
      change
        Y.a ((adj.counit.app (F.obj Y.A)).f (term adj (F.obj Y.A).a 1 (term adj Y.A n x))) =
          Y.a ((F.map Y.a).f (term adj (F.obj Y.A).a 1 (term adj Y.A n x))) at hassoc
      erw [counit_term_one, map_term, ← term_succ] at hassoc
      exact hassoc.symm
  cases Y
  change Monad.Algebra.mk _ _ _ _ = Monad.Algebra.mk _ _ _ _
  erw [@Monad.Algebra.mk.injEq]
  exact ⟨rfl, heq_of_eq h⟩

private theorem comparison_full : (Monad.comparison adj).Full where
  map_surjective {X Y} f := by
    let g : X ⟶ Y :=
      { f := f.f
        h := by
          apply TypeCat.homEquiv.injective
          funext x
          have hf := types_congr_hom f.h (term adj X.a 1 x)
          change
            (adj.counit.app Y).f ((F.map f.f).f (term adj X.a 1 x)) =
              f.f ((adj.counit.app X).f (term adj X.a 1 x)) at hf
          erw [map_term, counit_term_one, counit_term_one] at hf
          exact hf }
    exact ⟨g, Monad.Algebra.Hom.ext rfl⟩

end OMA.Mo256392

theorem OMA.solution : type_of% @OMA.S_mo_256392.main := by
  open OMA.Mo256392 in
  refine ⟨⟨free, ⟨freeAdj⟩⟩, ?_⟩
  intro F adj
  have left : Function.LeftInverse (recover adj) (Monad.comparison adj).obj :=
    recover_comparison adj
  have right : Function.RightInverse (recover adj) (Monad.comparison adj).obj :=
    comparison_recover adj
  exact ⟨⟨left.injective, right.surjective⟩, comparison_full adj, inferInstance⟩
