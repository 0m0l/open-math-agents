import OMAStatements.S_mo_342027

open OMA.S_mo_342027

namespace OMA.P_mo_342027

/-! ### Part 0: Abelian-group and Kelly-coherence helpers in `AddSymMonCat` -/

private theorem add_right_neg (C : AddSymMonCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.neg f) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

private theorem add_left_cancel (C : AddSymMonCat) {X Y : C.Obj} (a b c : C.Hom X Y)
    (h : C.add a b = C.add a c) : b = c := by
  have h1 := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

private theorem eq_add_neg_of_add_eq (C : AddSymMonCat) {X Y : C.Obj} (a b c : C.Hom X Y)
    (h : C.add a b = c) : a = C.add c (C.neg b) := by
  have h1 := congrArg (fun x => C.add x (C.neg b)) h
  rw [C.add_assoc, add_right_neg, C.add_zero] at h1
  exact h1

private theorem eq_neg_of_add_eq_zero (C : AddSymMonCat) {X Y : C.Obj} (a b : C.Hom X Y)
    (h : C.add a b = C.zero) : b = C.neg a := by
  have h1 := eq_add_neg_of_add_eq C b a C.zero (by rw [C.add_comm]; exact h)
  rw [C.zero_add] at h1
  exact h1

private theorem neg_add (C : AddSymMonCat) {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  apply add_left_cancel C (C.add f g)
  rw [add_right_neg]
  rw [C.add_assoc, ← C.add_assoc g, C.add_comm g (C.neg f), C.add_assoc (C.neg f),
      add_right_neg, C.add_zero, add_right_neg]

private theorem comp_neg (C : AddSymMonCat) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp f (C.neg g) = C.neg (C.comp f g) := by
  apply eq_neg_of_add_eq_zero
  rw [← C.comp_add, add_right_neg, C.comp_zero]

private theorem neg_comp (C : AddSymMonCat) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (C.neg f) g = C.neg (C.comp f g) := by
  apply eq_neg_of_add_eq_zero
  rw [← C.add_comp, add_right_neg, C.zero_comp]

private theorem tensor_neg_left (C : AddSymMonCat) {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorHom (C.neg f) g = C.neg (C.tensorHom f g) := by
  apply eq_neg_of_add_eq_zero
  rw [← C.tensor_add_left, add_right_neg, C.tensor_zero_left]

private theorem tensor_neg_right (C : AddSymMonCat) {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorHom f (C.neg g) = C.neg (C.tensorHom f g) := by
  apply eq_neg_of_add_eq_zero
  rw [← C.tensor_add_right, add_right_neg, C.tensor_zero_right]

private theorem cancel_left_iso {C : AddSymMonCat} {X Y Z : C.Obj}
    (e : C.Hom X Y) (eInv : C.Hom Y X) (he : C.comp eInv e = C.id Y)
    {f g : C.Hom Y Z} (h : C.comp e f = C.comp e g) : f = g := by
  have h1 := congrArg (C.comp eInv) h
  rw [← C.assoc, ← C.assoc, he, C.id_comp, C.id_comp] at h1
  exact h1

private theorem cancel_right_iso {C : AddSymMonCat} {X Y Z : C.Obj}
    (e : C.Hom Y Z) (eInv : C.Hom Z Y) (he : C.comp e eInv = C.id Y)
    {f g : C.Hom X Y} (h : C.comp f e = C.comp g e) : f = g := by
  have h1 := congrArg (fun k => C.comp k eInv) h
  rw [C.assoc, C.assoc, he, C.comp_id, C.comp_id] at h1
  exact h1

private theorem cancel_tensor_unit_left {C : AddSymMonCat} {X Y : C.Obj}
    {f g : C.Hom X Y} (h : C.tensorHom (C.id C.unit) f = C.tensorHom (C.id C.unit) g) :
    f = g := by
  apply cancel_left_iso (C.leftUnitor X) (C.leftUnitorInv X) (C.leftUnitor_inv_left X)
  rw [← C.leftUnitor_nat f, ← C.leftUnitor_nat g, h]

private theorem cancel_tensor_unit_right {C : AddSymMonCat} {X Y : C.Obj}
    {f g : C.Hom X Y} (h : C.tensorHom f (C.id C.unit) = C.tensorHom g (C.id C.unit)) :
    f = g := by
  apply cancel_left_iso (C.rightUnitor X) (C.rightUnitorInv X) (C.rightUnitor_inv_left X)
  rw [← C.rightUnitor_nat f, ← C.rightUnitor_nat g, h]

private theorem leftUnitor_tensor_eq (C : AddSymMonCat) (B D : C.Obj) :
    C.comp (C.assocIso C.unit B D) (C.leftUnitor (C.tensorObj B D)) =
      C.tensorHom (C.leftUnitor B) (C.id D) := by
  apply cancel_tensor_unit_left
  apply cancel_left_iso (C.assocIso C.unit (C.tensorObj C.unit B) D)
    (C.assocInv C.unit (C.tensorObj C.unit B) D) (C.assoc_inv_left _ _ _)
  apply cancel_left_iso (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
    (C.tensorHom (C.assocInv C.unit C.unit B) (C.id D))
    (by rw [← C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id])
  have hp := C.pentagon C.unit C.unit B D
  calc C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
        (C.comp (C.assocIso C.unit (C.tensorObj C.unit B) D)
          (C.tensorHom (C.id C.unit)
            (C.comp (C.assocIso C.unit B D) (C.leftUnitor (C.tensorObj B D)))))
      = C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.comp (C.assocIso C.unit (C.tensorObj C.unit B) D)
            (C.comp (C.tensorHom (C.id C.unit) (C.assocIso C.unit B D))
              (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj B D))))) := by
        rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.comp (C.assocIso C.unit (C.tensorObj C.unit B) D)
            (C.tensorHom (C.id C.unit) (C.assocIso C.unit B D))))
          (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj B D))) := by
        rw [C.assoc, C.assoc]
    _ = C.comp (C.comp (C.assocIso (C.tensorObj C.unit C.unit) B D)
          (C.assocIso C.unit C.unit (C.tensorObj B D)))
          (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj B D))) := by
        rw [hp]
    _ = C.comp (C.assocIso (C.tensorObj C.unit C.unit) B D)
          (C.comp (C.assocIso C.unit C.unit (C.tensorObj B D))
            (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj B D)))) := C.assoc _ _ _
    _ = C.comp (C.assocIso (C.tensorObj C.unit C.unit) B D)
          (C.tensorHom (C.rightUnitor C.unit) (C.id (C.tensorObj B D))) := by
        rw [C.triangle C.unit (C.tensorObj B D)]
    _ = C.comp (C.assocIso (C.tensorObj C.unit C.unit) B D)
          (C.tensorHom (C.rightUnitor C.unit) (C.tensorHom (C.id B) (C.id D))) := by
        rw [C.tensor_id]
    _ = C.comp (C.tensorHom (C.tensorHom (C.rightUnitor C.unit) (C.id B)) (C.id D))
          (C.assocIso C.unit B D) := by
        rw [← C.assoc_nat (C.rightUnitor C.unit) (C.id B) (C.id D)]
    _ = C.comp (C.tensorHom (C.comp (C.assocIso C.unit C.unit B)
          (C.tensorHom (C.id C.unit) (C.leftUnitor B))) (C.id D))
          (C.assocIso C.unit B D) := by
        rw [C.triangle C.unit B]
    _ = C.comp (C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.tensorHom (C.tensorHom (C.id C.unit) (C.leftUnitor B)) (C.id D)))
          (C.assocIso C.unit B D) := by
        rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.comp (C.tensorHom (C.tensorHom (C.id C.unit) (C.leftUnitor B)) (C.id D))
            (C.assocIso C.unit B D)) := C.assoc _ _ _
    _ = C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.comp (C.assocIso C.unit (C.tensorObj C.unit B) D)
            (C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor B) (C.id D)))) := by
        rw [C.assoc_nat (C.id C.unit) (C.leftUnitor B) (C.id D)]

private theorem rightUnitor_tensor_eq (C : AddSymMonCat) (A B : C.Obj) :
    C.comp (C.assocIso A B C.unit) (C.tensorHom (C.id A) (C.rightUnitor B)) =
      C.rightUnitor (C.tensorObj A B) := by
  apply cancel_tensor_unit_right
  apply cancel_right_iso (C.assocIso A B C.unit) (C.assocInv A B C.unit) (C.assoc_inv_right _ _ _)
  have hp := C.pentagon A B C.unit C.unit
  calc C.comp (C.tensorHom (C.comp (C.assocIso A B C.unit)
          (C.tensorHom (C.id A) (C.rightUnitor B))) (C.id C.unit))
        (C.assocIso A B C.unit)
      = C.comp (C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.tensorHom (C.tensorHom (C.id A) (C.rightUnitor B)) (C.id C.unit)))
          (C.assocIso A B C.unit) := by
        rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.comp (C.tensorHom (C.tensorHom (C.id A) (C.rightUnitor B)) (C.id C.unit))
            (C.assocIso A B C.unit)) := C.assoc _ _ _
    _ = C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.comp (C.assocIso A (C.tensorObj B C.unit) C.unit)
            (C.tensorHom (C.id A) (C.tensorHom (C.rightUnitor B) (C.id C.unit)))) := by
        rw [C.assoc_nat (C.id A) (C.rightUnitor B) (C.id C.unit)]
    _ = C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.comp (C.assocIso A (C.tensorObj B C.unit) C.unit)
            (C.tensorHom (C.id A) (C.comp (C.assocIso B C.unit C.unit)
              (C.tensorHom (C.id B) (C.leftUnitor C.unit))))) := by
        rw [C.triangle B C.unit]
    _ = C.comp (C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.comp (C.assocIso A (C.tensorObj B C.unit) C.unit)
            (C.tensorHom (C.id A) (C.assocIso B C.unit C.unit))))
          (C.tensorHom (C.id A) (C.tensorHom (C.id B) (C.leftUnitor C.unit))) := by
        rw [C.assoc, C.assoc, ← C.tensor_comp, C.id_comp]
    _ = C.comp (C.comp (C.assocIso (C.tensorObj A B) C.unit C.unit)
          (C.assocIso A B (C.tensorObj C.unit C.unit)))
          (C.tensorHom (C.id A) (C.tensorHom (C.id B) (C.leftUnitor C.unit))) := by
        rw [hp]
    _ = C.comp (C.assocIso (C.tensorObj A B) C.unit C.unit)
          (C.comp (C.assocIso A B (C.tensorObj C.unit C.unit))
            (C.tensorHom (C.id A) (C.tensorHom (C.id B) (C.leftUnitor C.unit)))) := C.assoc _ _ _
    _ = C.comp (C.assocIso (C.tensorObj A B) C.unit C.unit)
          (C.comp (C.tensorHom (C.tensorHom (C.id A) (C.id B)) (C.leftUnitor C.unit))
            (C.assocIso A B C.unit)) := by
        rw [← C.assoc_nat (C.id A) (C.id B) (C.leftUnitor C.unit)]
    _ = C.comp (C.comp (C.assocIso (C.tensorObj A B) C.unit C.unit)
          (C.tensorHom (C.id (C.tensorObj A B)) (C.leftUnitor C.unit)))
          (C.assocIso A B C.unit) := by
        rw [C.tensor_id, C.assoc]
    _ = C.comp (C.tensorHom (C.rightUnitor (C.tensorObj A B)) (C.id C.unit))
          (C.assocIso A B C.unit) := by
        rw [C.triangle (C.tensorObj A B) C.unit]

private theorem leftUnitor_unit_eq_rightUnitor_unit (C : AddSymMonCat) :
    C.leftUnitor C.unit = C.rightUnitor C.unit := by
  apply cancel_tensor_unit_right
  have h1 : C.tensorHom (C.id C.unit) (C.leftUnitor C.unit) =
      C.leftUnitor (C.tensorObj C.unit C.unit) := by
    apply cancel_right_iso (C.leftUnitor C.unit) (C.leftUnitorInv C.unit)
      (C.leftUnitor_inv_right C.unit)
    exact C.leftUnitor_nat (C.leftUnitor C.unit)
  calc C.tensorHom (C.leftUnitor C.unit) (C.id C.unit)
      = C.comp (C.assocIso C.unit C.unit C.unit) (C.leftUnitor (C.tensorObj C.unit C.unit)) :=
        (leftUnitor_tensor_eq C C.unit C.unit).symm
    _ = C.comp (C.assocIso C.unit C.unit C.unit)
          (C.tensorHom (C.id C.unit) (C.leftUnitor C.unit)) := by rw [h1]
    _ = C.tensorHom (C.rightUnitor C.unit) (C.id C.unit) := C.triangle C.unit C.unit

/-! ### Part 1: Universal properties of any tensor derivation `(g, η)` -/

private theorem deriv_unit_eq_zero (C : AddSymMonCat) (g : C.Obj) (η : TensorDeriv C g) :
    η.app C.unit = C.zero := by
  have hL := congrArg (fun f => C.comp f (C.rightUnitor C.unit)) (η.leibniz C.unit C.unit)
  rw [C.assoc, ← η.natural (C.rightUnitor C.unit), ← C.assoc,
      rightUnitor_tensor_eq C g C.unit] at hL
  rw [C.add_comp, C.rightUnitor_nat (η.app C.unit)] at hL
  have hzero :
      C.comp
        (C.comp (C.tensorHom (C.braid g C.unit) (C.id C.unit))
          (C.comp (C.assocIso C.unit g C.unit) (C.tensorHom (C.id C.unit) (η.app C.unit))))
        (C.rightUnitor C.unit) = C.zero := by
    apply add_left_cancel C (C.comp (C.rightUnitor (C.tensorObj g C.unit)) (η.app C.unit))
    rw [C.add_zero]
    exact hL.symm
  rw [← leftUnitor_unit_eq_rightUnitor_unit C, C.assoc, C.assoc,
      C.leftUnitor_nat (η.app C.unit)] at hzero
  have h1 :
      C.comp (C.assocIso C.unit g C.unit)
        (C.comp (C.leftUnitor (C.tensorObj g C.unit)) (η.app C.unit)) = C.zero := by
    apply cancel_left_iso (C.tensorHom (C.braid g C.unit) (C.id C.unit))
      (C.tensorHom (C.braid C.unit g) (C.id C.unit))
      (by rw [← C.tensor_comp, C.braid_inv, C.id_comp, C.tensor_id])
    rw [C.comp_zero]
    exact hzero
  have h2 : C.comp (C.leftUnitor (C.tensorObj g C.unit)) (η.app C.unit) = C.zero := by
    apply cancel_left_iso (C.assocIso C.unit g C.unit) (C.assocInv C.unit g C.unit)
      (C.assoc_inv_left _ _ _)
    rw [C.comp_zero]
    exact h1
  apply cancel_left_iso (C.leftUnitor (C.tensorObj g C.unit))
    (C.leftUnitorInv (C.tensorObj g C.unit)) (C.leftUnitor_inv_left _)
  rw [C.comp_zero]
  exact h2

private theorem deriv_lie_action (C : AddSymMonCat) (g : C.Obj) (η : TensorDeriv C g) (a : C.Obj) :
    SatisfiesLieAction (η.app g) a (η.app a) := by
  unfold SatisfiesLieAction
  have hnat := congrArg (C.comp (C.assocIso g g a)) (η.natural (η.app a))
  rw [← C.assoc (C.assocIso g g a) (η.app (C.tensorObj g a)), η.leibniz g a, C.add_comp, C.assoc, C.assoc] at hnat
  exact eq_add_neg_of_add_eq C _ _ _ hnat.symm

private theorem deriv_jacobi (C : AddSymMonCat) (g : C.Obj) (η : TensorDeriv C g) :
    SatisfiesJacobi (η.app g) :=
  deriv_lie_action C g η g

private theorem deriv_sym_bracket_annihilates (C : AddSymMonCat) (g : C.Obj)
    (η : TensorDeriv C g) (a : C.Obj) :
    C.comp (C.tensorHom (C.add (η.app g) (C.comp (C.braid g g) (η.app g))) (C.id a)) (η.app a) =
      C.zero := by
  have hact := deriv_lie_action C g η a
  unfold SatisfiesLieAction at hact
  let T := C.comp (C.assocIso g g a) (C.comp (C.tensorHom (C.id g) (η.app a)) (η.app a))
  let B := C.tensorHom (C.braid g g) (C.id a)
  have hB2 : C.comp B B = C.id (C.tensorObj (C.tensorObj g g) a) := by
    rw [← C.tensor_comp, C.braid_inv, C.id_comp, C.tensor_id]
  have hbr : C.comp (C.tensorHom (C.comp (C.braid g g) (η.app g)) (C.id a)) (η.app a) =
      C.add (C.comp B T) (C.neg T) := by
    calc C.comp (C.tensorHom (C.comp (C.braid g g) (η.app g)) (C.id a)) (η.app a)
        = C.comp (C.comp B (C.tensorHom (η.app g) (C.id a))) (η.app a) := by
          rw [← C.tensor_comp, C.id_comp]
      _ = C.comp B (C.comp (C.tensorHom (η.app g) (C.id a)) (η.app a)) := C.assoc _ _ _
      _ = C.comp B (C.add T (C.neg (C.comp B T))) := by rw [hact]
      _ = C.add (C.comp B T) (C.neg (C.comp B (C.comp B T))) := by
          rw [C.comp_add, comp_neg]
      _ = C.add (C.comp B T) (C.neg T) := by
          rw [← C.assoc B B T, hB2, C.id_comp]
  rw [C.tensor_add_left, C.add_comp, hact, hbr]
  rw [C.add_assoc, ← C.add_assoc (C.neg (C.comp B T)), C.add_left_neg, C.zero_add,
      add_right_neg]

/-! ### Part 2: Faithful and universal tensor derivations -/

private theorem faithful_deriv_antisym (C : AddSymMonCat) (g : C.Obj)
    (η : TensorDeriv C g) (hfaith : IsFaithfulDeriv η) :
    SatisfiesAntisym (η.app g) := by
  unfold SatisfiesAntisym
  have hzero : C.add (η.app g) (C.comp (C.braid g g) (η.app g)) = C.zero :=
    hfaith (C.tensorObj g g) _ (deriv_sym_bracket_annihilates C g η)
  exact eq_neg_of_add_eq_zero C (η.app g) (C.comp (C.braid g g) (η.app g)) hzero

private def zeroDeriv (C : AddSymMonCat) (X : C.Obj) : TensorDeriv C X where
  app := fun _ => C.zero
  natural := fun f => by rw [C.comp_zero, C.zero_comp]
  leibniz := fun a b => by
    rw [C.comp_zero, C.tensor_zero_left, C.tensor_zero_right, C.comp_zero, C.comp_zero, C.add_zero]

private theorem universal_deriv_faithful (C : AddSymMonCat) (g : C.Obj)
    (η : TensorDeriv C g) (huniv : IsUniversalDeriv η) :
    IsFaithfulDeriv η := by
  intro X h hh
  rcases huniv X (zeroDeriv C X) with ⟨f₀, _, hfuniq⟩
  have h1 : h = f₀ := hfuniq h hh
  have h2 : C.zero = f₀ := hfuniq C.zero (fun a => by
    change C.comp (C.tensorHom C.zero (C.id a)) (η.app a) = C.zero
    rw [C.tensor_zero_left, C.zero_comp])
  exact h1.trans h2.symm

private theorem universal_deriv_iso (C : AddSymMonCat) (g₁ g₂ : C.Obj)
    (η₁ : TensorDeriv C g₁) (η₂ : TensorDeriv C g₂)
    (h1 : IsUniversalDeriv η₁) (h2 : IsUniversalDeriv η₂) :
    SatisfiesAntisym (η₁.app g₁) ∧ SatisfiesJacobi (η₁.app g₁) ∧
    SatisfiesAntisym (η₂.app g₂) ∧ SatisfiesJacobi (η₂.app g₂) ∧
    ∃ (u : C.Hom g₁ g₂) (uInv : C.Hom g₂ g₁),
      C.comp u uInv = C.id g₁ ∧
      C.comp uInv u = C.id g₂ ∧
      C.comp (η₁.app g₁) u = C.comp (C.tensorHom u u) (η₂.app g₂) ∧
      (∀ a : C.Obj, C.comp (C.tensorHom u (C.id a)) (η₂.app a) = η₁.app a) ∧
      (∀ v : C.Hom g₁ g₂,
        (∀ a : C.Obj, C.comp (C.tensorHom v (C.id a)) (η₂.app a) = η₁.app a) →
          v = u) := by
  refine ⟨faithful_deriv_antisym C g₁ η₁ (universal_deriv_faithful C g₁ η₁ h1),
          deriv_jacobi C g₁ η₁,
          faithful_deriv_antisym C g₂ η₂ (universal_deriv_faithful C g₂ η₂ h2),
          deriv_jacobi C g₂ η₂, ?_⟩
  rcases h2 g₁ η₁ with ⟨u, hu, hu_uniq⟩
  rcases h1 g₂ η₂ with ⟨uInv, huInv, _⟩
  refine ⟨u, uInv, ?_, ?_, ?_, hu, hu_uniq⟩
  · rcases h1 g₁ η₁ with ⟨e, _, he_uniq⟩
    have hcomp : C.comp u uInv = e := he_uniq (C.comp u uInv) (fun a => by
      rw [← C.id_comp (C.id a), C.tensor_comp, C.assoc, huInv a, hu a])
    have hid : C.id g₁ = e := he_uniq (C.id g₁) (fun a => by
      rw [C.tensor_id, C.id_comp])
    exact hcomp.trans hid.symm
  · rcases h2 g₂ η₂ with ⟨e, _, he_uniq⟩
    have hcomp : C.comp uInv u = e := he_uniq (C.comp uInv u) (fun a => by
      rw [← C.id_comp (C.id a), C.tensor_comp, C.assoc, hu a, huInv a])
    have hid : C.id g₂ = e := he_uniq (C.id g₂) (fun a => by
      rw [C.tensor_id, C.id_comp])
    exact hcomp.trans hid.symm
  · calc C.comp (η₁.app g₁) u
        = C.comp (C.comp (C.tensorHom u (C.id g₁)) (η₂.app g₁)) u := by rw [hu g₁]
      _ = C.comp (C.tensorHom u (C.id g₁)) (C.comp (η₂.app g₁) u) := C.assoc _ _ _
      _ = C.comp (C.tensorHom u (C.id g₁)) (C.comp (C.tensorHom (C.id g₂) u) (η₂.app g₂)) := by
          rw [← η₂.natural u]
      _ = C.comp (C.comp (C.tensorHom u (C.id g₁)) (C.tensorHom (C.id g₂) u)) (η₂.app g₂) :=
          (C.assoc _ _ _).symm
      _ = C.comp (C.tensorHom u u) (η₂.app g₂) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]

/-! ### Part 3: Contravariant Abelian-group functor structure on `Der^⊗(C)` -/

private def addDeriv (C : AddSymMonCat) (X : C.Obj) (δ₁ δ₂ : TensorDeriv C X) :
    TensorDeriv C X where
  app := fun a => C.add (δ₁.app a) (δ₂.app a)
  natural := fun f => by
    rw [C.comp_add, C.add_comp, δ₁.natural f, δ₂.natural f]
  leibniz := fun a b => by
    rw [C.comp_add, δ₁.leibniz a b, δ₂.leibniz a b,
        C.tensor_add_left, C.tensor_add_right, C.comp_add, C.comp_add]
    let x₁ := C.tensorHom (δ₁.app a) (C.id b)
    let y₁ := C.comp (C.tensorHom (C.braid X a) (C.id b))
      (C.comp (C.assocIso a X b) (C.tensorHom (C.id a) (δ₁.app b)))
    let x₂ := C.tensorHom (δ₂.app a) (C.id b)
    let y₂ := C.comp (C.tensorHom (C.braid X a) (C.id b))
      (C.comp (C.assocIso a X b) (C.tensorHom (C.id a) (δ₂.app b)))
    rw [C.add_assoc, ← C.add_assoc y₁ x₂ y₂, C.add_comm y₁ x₂, C.add_assoc x₂ y₁ y₂, ← C.add_assoc]

private def negDeriv (C : AddSymMonCat) (X : C.Obj) (δ : TensorDeriv C X) :
    TensorDeriv C X where
  app := fun a => C.neg (δ.app a)
  natural := fun f => by
    rw [comp_neg, neg_comp, δ.natural f]
  leibniz := fun a b => by
    rw [comp_neg, δ.leibniz a b, neg_add, tensor_neg_left, tensor_neg_right, comp_neg, comp_neg]

private def pullbackDeriv (C : AddSymMonCat) {X Y : C.Obj} (f : C.Hom Y X)
    (δ : TensorDeriv C X) : TensorDeriv C Y where
  app := fun a => C.comp (C.tensorHom f (C.id a)) (δ.app a)
  natural := fun {a b} g => by
    calc C.comp (C.tensorHom (C.id Y) g) (C.comp (C.tensorHom f (C.id b)) (δ.app b))
        = C.comp (C.tensorHom f g) (δ.app b) := by
          rw [← C.assoc, ← C.tensor_comp, C.id_comp, C.comp_id]
      _ = C.comp (C.tensorHom f (C.id a)) (C.comp (C.tensorHom (C.id X) g) (δ.app b)) := by
          rw [← C.assoc, ← C.tensor_comp, C.comp_id, C.id_comp]
      _ = C.comp (C.tensorHom f (C.id a)) (C.comp (δ.app a) g) := by
          rw [δ.natural g]
      _ = C.comp (C.comp (C.tensorHom f (C.id a)) (δ.app a)) g := (C.assoc _ _ _).symm
  leibniz := fun a b => by
    calc C.comp (C.assocIso Y a b)
          (C.comp (C.tensorHom f (C.id (C.tensorObj a b))) (δ.app (C.tensorObj a b)))
        = C.comp (C.comp (C.assocIso Y a b) (C.tensorHom f (C.tensorHom (C.id a) (C.id b))))
            (δ.app (C.tensorObj a b)) := by
          rw [C.tensor_id, C.assoc]
      _ = C.comp (C.tensorHom (C.tensorHom f (C.id a)) (C.id b))
            (C.comp (C.assocIso X a b) (δ.app (C.tensorObj a b))) := by
          rw [← C.assoc_nat f (C.id a) (C.id b), C.assoc]
      _ = C.comp (C.tensorHom (C.tensorHom f (C.id a)) (C.id b))
            (C.add (C.tensorHom (δ.app a) (C.id b))
              (C.comp (C.tensorHom (C.braid X a) (C.id b))
                (C.comp (C.assocIso a X b) (C.tensorHom (C.id a) (δ.app b))))) := by
          rw [δ.leibniz a b]
      _ = C.add
            (C.tensorHom (C.comp (C.tensorHom f (C.id a)) (δ.app a)) (C.id b))
            (C.comp (C.tensorHom (C.tensorHom f (C.id a)) (C.id b))
              (C.comp (C.tensorHom (C.braid X a) (C.id b))
                (C.comp (C.assocIso a X b) (C.tensorHom (C.id a) (δ.app b))))) := by
          rw [C.comp_add, ← C.tensor_comp, C.id_comp]
      _ = C.add
            (C.tensorHom (C.comp (C.tensorHom f (C.id a)) (δ.app a)) (C.id b))
            (C.comp (C.tensorHom (C.braid Y a) (C.id b))
              (C.comp (C.assocIso a Y b)
                (C.tensorHom (C.id a) (C.comp (C.tensorHom f (C.id b)) (δ.app b))))) := by
          congr 1
          rw [← C.assoc, ← C.tensor_comp, C.braid_nat f (C.id a), C.id_comp,
              ← C.id_comp (C.id b), C.tensor_comp, C.assoc,
              ← C.assoc (C.tensorHom (C.tensorHom (C.id a) f) _),
              C.assoc_nat (C.id a) f (C.id b), C.assoc, ← C.tensor_comp, C.id_comp, C.id_comp]

/-! ### Part 4: Concrete additive symmetric monoidal category `Rep_ℤ(b₂)` and witnesses -/

private def treeDecEq : (t : BasisTree) → DecidableEq t.Idx
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .prod a b =>
      letI : DecidableEq a.Idx := treeDecEq a
      letI : DecidableEq b.Idx := treeDecEq b
      inferInstanceAs (DecidableEq (a.Idx × b.Idx))

private def delta (t : BasisTree) (x y : t.Idx) : Int :=
  @ite _ (x = y) (treeDecEq t x y) 1 0

private theorem delta_self (t : BasisTree) (x : t.Idx) : delta t x x = 1 := by
  unfold delta
  cases treeDecEq t x x with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

private theorem delta_unit_self : delta BasisTree.unit () () = 1 :=
  delta_self BasisTree.unit ()

private theorem delta_symm (t : BasisTree) (x y : t.Idx) : delta t x y = delta t y x := by
  unfold delta
  cases treeDecEq t x y with
  | isTrue h =>
    subst h
    cases treeDecEq t x x with
    | isTrue _ => rfl
    | isFalse h' => exact absurd rfl h'
  | isFalse h =>
    cases treeDecEq t y x with
    | isTrue h' => exact absurd h'.symm h
    | isFalse _ => rfl

private theorem sumOver_zero {α : Type} (l : List α) :
    sumOver l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change 0 + sumOver xs (fun _ => 0) = 0
    rw [ih]
    rfl

private theorem sumOver_congr {α : Type} (l : List α) {f g : α → Int} (h : ∀ x, f x = g x) :
    sumOver l f = sumOver l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumOver xs f = g x + sumOver xs g
    rw [h x, ih]

private theorem sumOver_add {α : Type} (l : List α) (f g : α → Int) :
    sumOver l (fun x => f x + g x) = sumOver l f + sumOver l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + sumOver xs (fun y => f y + g y) = (f x + sumOver xs f) + (g x + sumOver xs g)
    rw [ih]
    omega

private theorem sumOver_neg {α : Type} (l : List α) (f : α → Int) :
    sumOver l (fun x => -(f x)) = -(sumOver l f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change -(f x) + sumOver xs (fun y => -(f y)) = -(f x + sumOver xs f)
    rw [ih]
    omega

private theorem sumOver_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumOver l (fun x => c * f x) = c * sumOver l f := by
  induction l with
  | nil => simp [sumOver]
  | cons x xs ih =>
    change c * f x + sumOver xs (fun y => c * f y) = c * (f x + sumOver xs f)
    rw [ih, Int.mul_add]

private theorem sumOver_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumOver l (fun x => f x * c) = sumOver l f * c := by
  induction l with
  | nil => simp [sumOver]
  | cons x xs ih =>
    change f x * c + sumOver xs (fun y => f y * c) = (f x + sumOver xs f) * c
    rw [ih, Int.add_mul]

private theorem sumOver_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    sumOver l₁ (fun a => sumOver l₂ (fun b => f a b)) =
      sumOver l₂ (fun b => sumOver l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    change 0 = sumOver l₂ (fun _ => 0)
    exact (sumOver_zero l₂).symm
  | cons x xs ih =>
    change sumOver l₂ (fun b => f x b) + sumOver xs (fun a => sumOver l₂ (fun b => f a b)) =
      sumOver l₂ (fun b => f x b + sumOver xs (fun a => f a b))
    rw [ih, sumOver_add]

private theorem sumOver_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    sumOver (l₁ ++ l₂) f = sumOver l₁ f + sumOver l₂ f := by
  induction l₁ with
  | nil => simp [sumOver]
  | cons x xs ih =>
    change f x + sumOver (xs ++ l₂) f = (f x + sumOver xs f) + sumOver l₂ f
    rw [ih, Int.add_assoc]

private theorem sumOver_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumOver (l.map g) f = sumOver l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f (g x) + sumOver (xs.map g) f = f (g x) + sumOver xs (fun a => f (g a))
    rw [ih]

private theorem sumOver_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    sumOver (l.flatMap g) f = sumOver l (fun a => sumOver (g a) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change sumOver (g x ++ xs.flatMap g) f = sumOver (g x) f + sumOver xs (fun a => sumOver (g a) f)
    rw [sumOver_append, ih]

private theorem sumOver_prod (a b : BasisTree) (f : a.Idx × b.Idx → Int) :
    sumOver (BasisTree.prod a b).elems f =
      sumOver a.elems (fun x => sumOver b.elems (fun y => f (x, y))) := by
  change sumOver (a.elems.flatMap (fun x => b.elems.map (fun y => (x, y)))) f = _
  rw [sumOver_flatMap]
  apply sumOver_congr
  intro x
  exact sumOver_map b.elems (fun y => (x, y)) f

private theorem sumOver_prod_idx (a b : BasisTree) (f : (BasisTree.prod a b).Idx → Int) :
    sumOver (BasisTree.prod a b).elems f =
      sumOver a.elems (fun x => sumOver b.elems (fun y => f (x, y))) :=
  sumOver_prod a b f

private theorem sumOver_delta_left (t : BasisTree) (x : t.Idx) (f : t.Idx → Int) :
    sumOver t.elems (fun y => delta t x y * f y) = f x := by
  induction t with
  | unit =>
    cases x
    change 1 * f PUnit.unit + 0 = f PUnit.unit
    omega
  | bool =>
    cases x with
    | false =>
      change 1 * f false + (0 * f true + 0) = f false
      omega
    | true =>
      change 0 * f false + (1 * f true + 0) = f true
      omega
  | prod a b iha ihb =>
    rcases x with ⟨x₁, x₂⟩
    have hsp := sumOver_prod a b (fun p => delta (BasisTree.prod a b) (x₁, x₂) p * f p)
    rw [show sumOver (BasisTree.prod a b).elems (fun y => delta (BasisTree.prod a b) (x₁, x₂) y * f y) =
        sumOver a.elems (fun u => sumOver b.elems (fun v => delta (BasisTree.prod a b) (x₁, x₂) (u, v) * f (u, v))) from hsp]
    have hstep : ∀ u : a.Idx,
        sumOver b.elems (fun v => delta (BasisTree.prod a b) (x₁, x₂) (u, v) * f (u, v)) =
          delta a x₁ u * f (u, x₂) := by
      intro u
      have hfactor : ∀ v : b.Idx,
          delta (BasisTree.prod a b) (x₁, x₂) (u, v) * f (u, v) =
            delta a x₁ u * (delta b x₂ v * f (u, v)) := by
        intro v
        unfold delta
        cases treeDecEq a x₁ u with
        | isTrue h1 =>
          cases treeDecEq b x₂ v with
          | isTrue h2 =>
            have hp : ((x₁, x₂) : (BasisTree.prod a b).Idx) = (u, v) := by rw [h1, h2]
            cases treeDecEq (BasisTree.prod a b) (x₁, x₂) (u, v) with
            | isTrue _ => change 1 * f (u, v) = 1 * (1 * f (u, v)); omega
            | isFalse hne => exact absurd hp hne
          | isFalse h2 =>
            cases treeDecEq (BasisTree.prod a b) (x₁, x₂) (u, v) with
            | isTrue hp => exact absurd (congrArg Prod.snd hp) h2
            | isFalse _ => change 0 * f (u, v) = 1 * (0 * f (u, v)); omega
        | isFalse h1 =>
          cases treeDecEq (BasisTree.prod a b) (x₁, x₂) (u, v) with
          | isTrue hp => exact absurd (congrArg Prod.fst hp) h1
          | isFalse _ => change 0 * f (u, v) = 0 * (delta b x₂ v * f (u, v)); omega
      rw [sumOver_congr b.elems hfactor, sumOver_mul_left, ihb x₂ (fun v => f (u, v))]
    rw [sumOver_congr a.elems hstep, iha x₁ (fun u => f (u, x₂))]

private theorem sumOver_delta_right (t : BasisTree) (x : t.Idx) (f : t.Idx → Int) :
    sumOver t.elems (fun y => f y * delta t y x) = f x := by
  have h : ∀ y, f y * delta t y x = delta t x y * f y := by
    intro y; rw [delta_symm, Int.mul_comm]
  rw [sumOver_congr t.elems h, sumOver_delta_left]

private theorem sumOver_delta_left' (t : BasisTree) (x : t.Idx) (f : t.Idx → Int) :
    sumOver t.elems (fun y => delta t y x * f y) = f x := by
  have h : ∀ y, delta t y x * f y = delta t x y * f y := fun y => by rw [delta_symm]
  rw [sumOver_congr t.elems h, sumOver_delta_left]

private theorem sumOver_delta_right' (t : BasisTree) (x : t.Idx) (f : t.Idx → Int) :
    sumOver t.elems (fun y => f y * delta t x y) = f x := by
  have h : ∀ y, f y * delta t x y = delta t x y * f y := fun y => Int.mul_comm _ _
  rw [sumOver_congr t.elems h, sumOver_delta_left]

private theorem delta_prod (a b : BasisTree) (x₁ x₂ : a.Idx) (y₁ y₂ : b.Idx) :
    delta (BasisTree.prod a b) (x₁, y₁) (x₂, y₂) = delta a x₁ x₂ * delta b y₁ y₂ := by
  unfold delta
  cases treeDecEq a x₁ x₂ with
  | isTrue h1 =>
    cases treeDecEq b y₁ y₂ with
    | isTrue h2 =>
      have hp : ((x₁, y₁) : (BasisTree.prod a b).Idx) = (x₂, y₂) := by rw [h1, h2]
      cases treeDecEq (BasisTree.prod a b) (x₁, y₁) (x₂, y₂) with
      | isTrue _ => rfl
      | isFalse hne => exact absurd hp hne
    | isFalse h2 =>
      cases treeDecEq (BasisTree.prod a b) (x₁, y₁) (x₂, y₂) with
      | isTrue hp => exact absurd (congrArg Prod.snd hp) h2
      | isFalse _ => rfl
  | isFalse h1 =>
    cases treeDecEq (BasisTree.prod a b) (x₁, y₁) (x₂, y₂) with
    | isTrue hp => exact absurd (congrArg Prod.fst hp) h1
    | isFalse _ =>
      cases treeDecEq b y₁ y₂ <;> rfl

private theorem sumOver_delta_left_prod (a b : BasisTree) (x : a.Idx × b.Idx)
    (f : a.Idx × b.Idx → Int) :
    sumOver (BasisTree.prod a b).elems (fun y => delta (BasisTree.prod a b) x y * f y) = f x :=
  sumOver_delta_left (BasisTree.prod a b) x f

private theorem sumOver_delta_right_prod (a b : BasisTree) (x : a.Idx × b.Idx)
    (f : a.Idx × b.Idx → Int) :
    sumOver (BasisTree.prod a b).elems (fun y => f y * delta (BasisTree.prod a b) y x) = f x :=
  sumOver_delta_right (BasisTree.prod a b) x f

/-- Morphisms in `Rep_ℤ(b₂)`. -/
private structure B2Hom (A B : B2Rep) where
  mat : A.tree.Idx → B.tree.Idx → Int
  comm1 : ∀ i j,
    sumOver A.tree.elems (fun k => A.act1 i k * mat k j) =
      sumOver B.tree.elems (fun k => mat i k * B.act1 k j)
  comm2 : ∀ i j,
    sumOver A.tree.elems (fun k => A.act2 i k * mat k j) =
      sumOver B.tree.elems (fun k => mat i k * B.act2 k j)

private theorem B2Hom.ext {A B : B2Rep} {f g : B2Hom A B}
    (h : ∀ i j, f.mat i j = g.mat i j) : f = g := by
  cases f with | mk mf _ _ =>
  cases g with | mk mg _ _ =>
  have hm : mf = mg := funext fun i => funext fun j => h i j
  subst hm
  rfl

private def b2Id (A : B2Rep) : B2Hom A A where
  mat := delta A.tree
  comm1 := fun i j => by rw [sumOver_delta_right, sumOver_delta_left]
  comm2 := fun i j => by rw [sumOver_delta_right, sumOver_delta_left]

private def b2Comp {A B C : B2Rep} (f : B2Hom A B) (g : B2Hom B C) : B2Hom A C where
  mat := fun i k => sumOver B.tree.elems (fun j => f.mat i j * g.mat j k)
  comm1 := fun i l => by
    calc sumOver A.tree.elems (fun k => A.act1 i k * sumOver B.tree.elems (fun j => f.mat k j * g.mat j l))
        = sumOver A.tree.elems (fun k => sumOver B.tree.elems (fun j => A.act1 i k * (f.mat k j * g.mat j l))) := by
          apply sumOver_congr; intro k; rw [sumOver_mul_left]
      _ = sumOver B.tree.elems (fun j => sumOver A.tree.elems (fun k => (A.act1 i k * f.mat k j) * g.mat j l)) := by
          rw [sumOver_swap]; apply sumOver_congr; intro j; apply sumOver_congr; intro k; rw [Int.mul_assoc]
      _ = sumOver B.tree.elems (fun j => sumOver B.tree.elems (fun k => f.mat i k * B.act1 k j) * g.mat j l) := by
          apply sumOver_congr; intro j; rw [sumOver_mul_right, f.comm1]
      _ = sumOver B.tree.elems (fun j => sumOver B.tree.elems (fun k => f.mat i k * (B.act1 k j * g.mat j l))) := by
          apply sumOver_congr; intro j; rw [← sumOver_mul_right]
          apply sumOver_congr; intro k; rw [Int.mul_assoc]
      _ = sumOver B.tree.elems (fun k => f.mat i k * sumOver B.tree.elems (fun j => B.act1 k j * g.mat j l)) := by
          rw [sumOver_swap]; apply sumOver_congr; intro k; rw [sumOver_mul_left]
      _ = sumOver B.tree.elems (fun k => f.mat i k * sumOver C.tree.elems (fun j => g.mat k j * C.act1 j l)) := by
          apply sumOver_congr; intro k; rw [g.comm1]
      _ = sumOver C.tree.elems (fun j => sumOver B.tree.elems (fun k => f.mat i k * g.mat k j) * C.act1 j l) := by
          have h1 : ∀ k, f.mat i k * sumOver C.tree.elems (fun j => g.mat k j * C.act1 j l) =
              sumOver C.tree.elems (fun j => (f.mat i k * g.mat k j) * C.act1 j l) := fun k => by
            rw [← sumOver_mul_left]; apply sumOver_congr; intro j; rw [Int.mul_assoc]
          rw [sumOver_congr B.tree.elems h1, sumOver_swap]
          apply sumOver_congr; intro j; rw [sumOver_mul_right]
  comm2 := fun i l => by
    calc sumOver A.tree.elems (fun k => A.act2 i k * sumOver B.tree.elems (fun j => f.mat k j * g.mat j l))
        = sumOver A.tree.elems (fun k => sumOver B.tree.elems (fun j => A.act2 i k * (f.mat k j * g.mat j l))) := by
          apply sumOver_congr; intro k; rw [sumOver_mul_left]
      _ = sumOver B.tree.elems (fun j => sumOver A.tree.elems (fun k => (A.act2 i k * f.mat k j) * g.mat j l)) := by
          rw [sumOver_swap]; apply sumOver_congr; intro j; apply sumOver_congr; intro k; rw [Int.mul_assoc]
      _ = sumOver B.tree.elems (fun j => sumOver B.tree.elems (fun k => f.mat i k * B.act2 k j) * g.mat j l) := by
          apply sumOver_congr; intro j; rw [sumOver_mul_right, f.comm2]
      _ = sumOver B.tree.elems (fun j => sumOver B.tree.elems (fun k => f.mat i k * (B.act2 k j * g.mat j l))) := by
          apply sumOver_congr; intro j; rw [← sumOver_mul_right]
          apply sumOver_congr; intro k; rw [Int.mul_assoc]
      _ = sumOver B.tree.elems (fun k => f.mat i k * sumOver B.tree.elems (fun j => B.act2 k j * g.mat j l)) := by
          rw [sumOver_swap]; apply sumOver_congr; intro k; rw [sumOver_mul_left]
      _ = sumOver B.tree.elems (fun k => f.mat i k * sumOver C.tree.elems (fun j => g.mat k j * C.act2 j l)) := by
          apply sumOver_congr; intro k; rw [g.comm2]
      _ = sumOver C.tree.elems (fun j => sumOver B.tree.elems (fun k => f.mat i k * g.mat k j) * C.act2 j l) := by
          have h1 : ∀ k, f.mat i k * sumOver C.tree.elems (fun j => g.mat k j * C.act2 j l) =
              sumOver C.tree.elems (fun j => (f.mat i k * g.mat k j) * C.act2 j l) := fun k => by
            rw [← sumOver_mul_left]; apply sumOver_congr; intro j; rw [Int.mul_assoc]
          rw [sumOver_congr B.tree.elems h1, sumOver_swap]
          apply sumOver_congr; intro j; rw [sumOver_mul_right]

private def b2Zero {A B : B2Rep} : B2Hom A B where
  mat := fun _ _ => 0
  comm1 := fun _ _ => by simp [sumOver_zero]
  comm2 := fun _ _ => by simp [sumOver_zero]

private def b2Add {A B : B2Rep} (f g : B2Hom A B) : B2Hom A B where
  mat := fun i j => f.mat i j + g.mat i j
  comm1 := fun i j => by
    have h1 : ∀ k, A.act1 i k * (f.mat k j + g.mat k j) = A.act1 i k * f.mat k j + A.act1 i k * g.mat k j :=
      fun k => Int.mul_add _ _ _
    have h2 : ∀ k, (f.mat i k + g.mat i k) * B.act1 k j = f.mat i k * B.act1 k j + g.mat i k * B.act1 k j :=
      fun k => Int.add_mul _ _ _
    rw [sumOver_congr A.tree.elems h1, sumOver_add, f.comm1, g.comm1,
        ← sumOver_add, ← sumOver_congr B.tree.elems h2]
  comm2 := fun i j => by
    have h1 : ∀ k, A.act2 i k * (f.mat k j + g.mat k j) = A.act2 i k * f.mat k j + A.act2 i k * g.mat k j :=
      fun k => Int.mul_add _ _ _
    have h2 : ∀ k, (f.mat i k + g.mat i k) * B.act2 k j = f.mat i k * B.act2 k j + g.mat i k * B.act2 k j :=
      fun k => Int.add_mul _ _ _
    rw [sumOver_congr A.tree.elems h1, sumOver_add, f.comm2, g.comm2,
        ← sumOver_add, ← sumOver_congr B.tree.elems h2]

private def b2Neg {A B : B2Rep} (f : B2Hom A B) : B2Hom A B where
  mat := fun i j => -(f.mat i j)
  comm1 := fun i j => by
    have h1 : ∀ k, A.act1 i k * -(f.mat k j) = -(A.act1 i k * f.mat k j) := fun k => Int.mul_neg _ _
    have h2 : ∀ k, -(f.mat i k) * B.act1 k j = -(f.mat i k * B.act1 k j) := fun k => Int.neg_mul _ _
    rw [sumOver_congr A.tree.elems h1, sumOver_neg, f.comm1, ← sumOver_neg,
        ← sumOver_congr B.tree.elems h2]
  comm2 := fun i j => by
    have h1 : ∀ k, A.act2 i k * -(f.mat k j) = -(A.act2 i k * f.mat k j) := fun k => Int.mul_neg _ _
    have h2 : ∀ k, -(f.mat i k) * B.act2 k j = -(f.mat i k * B.act2 k j) := fun k => Int.neg_mul _ _
    rw [sumOver_congr A.tree.elems h1, sumOver_neg, f.comm2, ← sumOver_neg,
        ← sumOver_congr B.tree.elems h2]

private def b2Unit : B2Rep where
  tree := .unit
  act1 := fun _ _ => 0
  act2 := fun _ _ => 0
  lie_rel := fun _ _ => by simp [BasisTree.elems, sumOver]

private theorem kronecker_sum_mul (t₁ t₂ : BasisTree)
    (X₁ Y₁ : t₁.Idx → t₁.Idx → Int) (X₂ Y₂ : t₂.Idx → t₂.Idx → Int)
    (a₁ a₂ : t₁.Idx) (b₁ b₂ : t₂.Idx) :
    sumOver (BasisTree.prod t₁ t₂).elems
      (fun (k : t₁.Idx × t₂.Idx) =>
        (X₁ a₁ k.1 * delta t₂ b₁ k.2 + delta t₁ a₁ k.1 * X₂ b₁ k.2) *
        (Y₁ k.1 a₂ * delta t₂ k.2 b₂ + delta t₁ k.1 a₂ * Y₂ k.2 b₂)) =
      sumOver t₁.elems (fun u => X₁ a₁ u * Y₁ u a₂) * delta t₂ b₁ b₂ +
      X₁ a₁ a₂ * Y₂ b₁ b₂ +
      Y₁ a₁ a₂ * X₂ b₁ b₂ +
      delta t₁ a₁ a₂ * sumOver t₂.elems (fun v => X₂ b₁ v * Y₂ v b₂) := by
  rw [sumOver_prod]
  have hexp : ∀ u : t₁.Idx,
      sumOver t₂.elems (fun v =>
        (X₁ a₁ u * delta t₂ b₁ v + delta t₁ a₁ u * X₂ b₁ v) *
        (Y₁ u a₂ * delta t₂ v b₂ + delta t₁ u a₂ * Y₂ v b₂)) =
      (X₁ a₁ u * Y₁ u a₂) * delta t₂ b₁ b₂ +
      X₁ a₁ u * delta t₁ u a₂ * Y₂ b₁ b₂ +
      delta t₁ a₁ u * Y₁ u a₂ * X₂ b₁ b₂ +
      delta t₁ a₁ u * delta t₁ u a₂ * sumOver t₂.elems (fun v => X₂ b₁ v * Y₂ v b₂) := by
    intro u
    have hterm : ∀ v : t₂.Idx,
        (X₁ a₁ u * delta t₂ b₁ v + delta t₁ a₁ u * X₂ b₁ v) *
        (Y₁ u a₂ * delta t₂ v b₂ + delta t₁ u a₂ * Y₂ v b₂) =
        ((X₁ a₁ u * Y₁ u a₂) * (delta t₂ b₁ v * delta t₂ v b₂) +
         (X₁ a₁ u * delta t₁ u a₂) * (delta t₂ b₁ v * Y₂ v b₂)) +
        ((delta t₁ a₁ u * Y₁ u a₂) * (X₂ b₁ v * delta t₂ v b₂) +
         (delta t₁ a₁ u * delta t₁ u a₂) * (X₂ b₁ v * Y₂ v b₂)) := by
      intro v
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : (X₁ a₁ u * delta t₂ b₁ v) * (Y₁ u a₂ * delta t₂ v b₂) =
          (X₁ a₁ u * Y₁ u a₂) * (delta t₂ b₁ v * delta t₂ v b₂) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (delta t₂ b₁ v), Int.mul_comm (delta t₂ b₁ v) (Y₁ u a₂),
            Int.mul_assoc, Int.mul_assoc]
      have p2 : (X₁ a₁ u * delta t₂ b₁ v) * (delta t₁ u a₂ * Y₂ v b₂) =
          (X₁ a₁ u * delta t₁ u a₂) * (delta t₂ b₁ v * Y₂ v b₂) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (delta t₂ b₁ v), Int.mul_comm (delta t₂ b₁ v) (delta t₁ u a₂),
            Int.mul_assoc, Int.mul_assoc]
      have p3 : (delta t₁ a₁ u * X₂ b₁ v) * (Y₁ u a₂ * delta t₂ v b₂) =
          (delta t₁ a₁ u * Y₁ u a₂) * (X₂ b₁ v * delta t₂ v b₂) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (X₂ b₁ v), Int.mul_comm (X₂ b₁ v) (Y₁ u a₂),
            Int.mul_assoc, Int.mul_assoc]
      have p4 : (delta t₁ a₁ u * X₂ b₁ v) * (delta t₁ u a₂ * Y₂ v b₂) =
          (delta t₁ a₁ u * delta t₁ u a₂) * (X₂ b₁ v * Y₂ v b₂) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (X₂ b₁ v), Int.mul_comm (X₂ b₁ v) (delta t₁ u a₂),
            Int.mul_assoc, Int.mul_assoc]
      rw [p1, p2, p3, p4]
    rw [sumOver_congr t₂.elems hterm, sumOver_add, sumOver_add, sumOver_add,
        sumOver_mul_left, sumOver_mul_left, sumOver_mul_left, sumOver_mul_left,
        sumOver_delta_left t₂ b₁ (fun v => delta t₂ v b₂),
        sumOver_delta_left t₂ b₁ (fun v => Y₂ v b₂),
        sumOver_delta_right t₂ b₂ (fun v => X₂ b₁ v)]
    omega
  rw [sumOver_congr t₁.elems hexp, sumOver_add, sumOver_add, sumOver_add,
      sumOver_mul_right,
      sumOver_mul_right t₁.elems (fun u => X₁ a₁ u * delta t₁ u a₂) (Y₂ b₁ b₂),
      sumOver_delta_right t₁ a₂ (fun u => X₁ a₁ u),
      sumOver_mul_right t₁.elems (fun u => delta t₁ a₁ u * Y₁ u a₂) (X₂ b₁ b₂),
      sumOver_delta_left t₁ a₁ (fun u => Y₁ u a₂),
      sumOver_mul_right t₁.elems (fun u => delta t₁ a₁ u * delta t₁ u a₂),
      sumOver_delta_left t₁ a₁ (fun u => delta t₁ u a₂)]

private def b2TensorObj (A B : B2Rep) : B2Rep where
  tree := .prod A.tree B.tree
  act1 := fun p q => A.act1 p.1 q.1 * delta B.tree p.2 q.2 + delta A.tree p.1 q.1 * B.act1 p.2 q.2
  act2 := fun p q => A.act2 p.1 q.1 * delta B.tree p.2 q.2 + delta A.tree p.1 q.1 * B.act2 p.2 q.2
  lie_rel := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ => by
    change sumOver (BasisTree.prod A.tree B.tree).elems
        (fun (k : A.tree.Idx × B.tree.Idx) =>
          (A.act2 p₁ k.1 * delta B.tree p₂ k.2 + delta A.tree p₁ k.1 * B.act2 p₂ k.2) *
          (A.act1 k.1 q₁ * delta B.tree k.2 q₂ + delta A.tree k.1 q₁ * B.act1 k.2 q₂)) -
      sumOver (BasisTree.prod A.tree B.tree).elems
        (fun (k : A.tree.Idx × B.tree.Idx) =>
          (A.act1 p₁ k.1 * delta B.tree p₂ k.2 + delta A.tree p₁ k.1 * B.act1 p₂ k.2) *
          (A.act2 k.1 q₁ * delta B.tree k.2 q₂ + delta A.tree k.1 q₁ * B.act2 k.2 q₂)) =
      A.act2 p₁ q₁ * delta B.tree p₂ q₂ + delta A.tree p₁ q₁ * B.act2 p₂ q₂
    have h1 := kronecker_sum_mul A.tree B.tree A.act2 A.act1 B.act2 B.act1 p₁ q₁ p₂ q₂
    have h2 := kronecker_sum_mul A.tree B.tree A.act1 A.act2 B.act1 B.act2 p₁ q₁ p₂ q₂
    rw [h1, h2]
    have hA := A.lie_rel p₁ q₁
    have hB := B.lie_rel p₂ q₂
    have hAd : (sumOver A.tree.elems (fun u => A.act2 p₁ u * A.act1 u q₁) -
        sumOver A.tree.elems (fun u => A.act1 p₁ u * A.act2 u q₁)) * delta B.tree p₂ q₂ =
        A.act2 p₁ q₁ * delta B.tree p₂ q₂ := congrArg (· * delta B.tree p₂ q₂) hA
    have hBd : delta A.tree p₁ q₁ * (sumOver B.tree.elems (fun v => B.act2 p₂ v * B.act1 v q₂) -
        sumOver B.tree.elems (fun v => B.act1 p₂ v * B.act2 v q₂)) =
        delta A.tree p₁ q₁ * B.act2 p₂ q₂ := congrArg (delta A.tree p₁ q₁ * ·) hB
    rw [Int.sub_mul] at hAd
    rw [Int.mul_sub] at hBd
    omega

private def b2TensorHom {A₁ B₁ A₂ B₂ : B2Rep} (f : B2Hom A₁ B₁) (g : B2Hom A₂ B₂) :
    B2Hom (b2TensorObj A₁ A₂) (b2TensorObj B₁ B₂) where
  mat := fun p q => f.mat p.1 q.1 * g.mat p.2 q.2
  comm1 := fun p q => by
    change sumOver (BasisTree.prod A₁.tree A₂.tree).elems
        (fun (k : A₁.tree.Idx × A₂.tree.Idx) =>
          (A₁.act1 p.1 k.1 * delta A₂.tree p.2 k.2 + delta A₁.tree p.1 k.1 * A₂.act1 p.2 k.2) *
          (f.mat k.1 q.1 * g.mat k.2 q.2)) =
      sumOver (BasisTree.prod B₁.tree B₂.tree).elems
        (fun (k : B₁.tree.Idx × B₂.tree.Idx) =>
          (f.mat p.1 k.1 * g.mat p.2 k.2) *
          (B₁.act1 k.1 q.1 * delta B₂.tree k.2 q.2 + delta B₁.tree k.1 q.1 * B₂.act1 k.2 q.2))
    rw [sumOver_prod, sumOver_prod]
    have hL : ∀ u : A₁.tree.Idx,
        sumOver A₂.tree.elems (fun v =>
          (A₁.act1 p.1 u * delta A₂.tree p.2 v + delta A₁.tree p.1 u * A₂.act1 p.2 v) *
          (f.mat u q.1 * g.mat v q.2)) =
        (A₁.act1 p.1 u * f.mat u q.1) * g.mat p.2 q.2 +
        (delta A₁.tree p.1 u * f.mat u q.1) * sumOver A₂.tree.elems (fun v => A₂.act1 p.2 v * g.mat v q.2) := by
      intro u
      have ht : ∀ v, (A₁.act1 p.1 u * delta A₂.tree p.2 v + delta A₁.tree p.1 u * A₂.act1 p.2 v) *
          (f.mat u q.1 * g.mat v q.2) =
          (A₁.act1 p.1 u * f.mat u q.1) * (delta A₂.tree p.2 v * g.mat v q.2) +
          (delta A₁.tree p.1 u * f.mat u q.1) * (A₂.act1 p.2 v * g.mat v q.2) := by
        intro v; rw [Int.add_mul]
        have s1 : (A₁.act1 p.1 u * delta A₂.tree p.2 v) * (f.mat u q.1 * g.mat v q.2) =
            (A₁.act1 p.1 u * f.mat u q.1) * (delta A₂.tree p.2 v * g.mat v q.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (delta A₂.tree p.2 v),
              Int.mul_comm (delta A₂.tree p.2 v) (f.mat u q.1), Int.mul_assoc, Int.mul_assoc]
        have s2 : (delta A₁.tree p.1 u * A₂.act1 p.2 v) * (f.mat u q.1 * g.mat v q.2) =
            (delta A₁.tree p.1 u * f.mat u q.1) * (A₂.act1 p.2 v * g.mat v q.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (A₂.act1 p.2 v),
              Int.mul_comm (A₂.act1 p.2 v) (f.mat u q.1), Int.mul_assoc, Int.mul_assoc]
        rw [s1, s2]
      rw [sumOver_congr A₂.tree.elems ht, sumOver_add, sumOver_mul_left, sumOver_mul_left,
          sumOver_delta_left A₂.tree p.2 (fun v => g.mat v q.2)]
    have hR : ∀ u : B₁.tree.Idx,
        sumOver B₂.tree.elems (fun v =>
          (f.mat p.1 u * g.mat p.2 v) *
          (B₁.act1 u q.1 * delta B₂.tree v q.2 + delta B₁.tree u q.1 * B₂.act1 v q.2)) =
        (f.mat p.1 u * B₁.act1 u q.1) * g.mat p.2 q.2 +
        (f.mat p.1 u * delta B₁.tree u q.1) * sumOver B₂.tree.elems (fun v => g.mat p.2 v * B₂.act1 v q.2) := by
      intro u
      have ht : ∀ v, (f.mat p.1 u * g.mat p.2 v) *
          (B₁.act1 u q.1 * delta B₂.tree v q.2 + delta B₁.tree u q.1 * B₂.act1 v q.2) =
          (f.mat p.1 u * B₁.act1 u q.1) * (g.mat p.2 v * delta B₂.tree v q.2) +
          (f.mat p.1 u * delta B₁.tree u q.1) * (g.mat p.2 v * B₂.act1 v q.2) := by
        intro v; rw [Int.mul_add]
        have s1 : (f.mat p.1 u * g.mat p.2 v) * (B₁.act1 u q.1 * delta B₂.tree v q.2) =
            (f.mat p.1 u * B₁.act1 u q.1) * (g.mat p.2 v * delta B₂.tree v q.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (g.mat p.2 v),
              Int.mul_comm (g.mat p.2 v) (B₁.act1 u q.1), Int.mul_assoc, Int.mul_assoc]
        have s2 : (f.mat p.1 u * g.mat p.2 v) * (delta B₁.tree u q.1 * B₂.act1 v q.2) =
            (f.mat p.1 u * delta B₁.tree u q.1) * (g.mat p.2 v * B₂.act1 v q.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (g.mat p.2 v),
              Int.mul_comm (g.mat p.2 v) (delta B₁.tree u q.1), Int.mul_assoc, Int.mul_assoc]
        rw [s1, s2]
      rw [sumOver_congr B₂.tree.elems ht, sumOver_add, sumOver_mul_left, sumOver_mul_left,
          sumOver_delta_right B₂.tree q.2 (fun v => g.mat p.2 v)]
    rw [sumOver_congr A₁.tree.elems hL, sumOver_congr B₁.tree.elems hR,
        sumOver_add, sumOver_add,
        sumOver_mul_right, sumOver_mul_right,
        sumOver_mul_right, sumOver_mul_right,
        sumOver_delta_left A₁.tree p.1 (fun u => f.mat u q.1),
        sumOver_delta_right B₁.tree q.1 (fun u => f.mat p.1 u),
        f.comm1, g.comm1]
  comm2 := fun p q => by
    change sumOver (BasisTree.prod A₁.tree A₂.tree).elems
        (fun (k : A₁.tree.Idx × A₂.tree.Idx) =>
          (A₁.act2 p.1 k.1 * delta A₂.tree p.2 k.2 + delta A₁.tree p.1 k.1 * A₂.act2 p.2 k.2) *
          (f.mat k.1 q.1 * g.mat k.2 q.2)) =
      sumOver (BasisTree.prod B₁.tree B₂.tree).elems
        (fun (k : B₁.tree.Idx × B₂.tree.Idx) =>
          (f.mat p.1 k.1 * g.mat p.2 k.2) *
          (B₁.act2 k.1 q.1 * delta B₂.tree k.2 q.2 + delta B₁.tree k.1 q.1 * B₂.act2 k.2 q.2))
    rw [sumOver_prod, sumOver_prod]
    have hL : ∀ u : A₁.tree.Idx,
        sumOver A₂.tree.elems (fun v =>
          (A₁.act2 p.1 u * delta A₂.tree p.2 v + delta A₁.tree p.1 u * A₂.act2 p.2 v) *
          (f.mat u q.1 * g.mat v q.2)) =
        (A₁.act2 p.1 u * f.mat u q.1) * g.mat p.2 q.2 +
        (delta A₁.tree p.1 u * f.mat u q.1) * sumOver A₂.tree.elems (fun v => A₂.act2 p.2 v * g.mat v q.2) := by
      intro u
      have ht : ∀ v, (A₁.act2 p.1 u * delta A₂.tree p.2 v + delta A₁.tree p.1 u * A₂.act2 p.2 v) *
          (f.mat u q.1 * g.mat v q.2) =
          (A₁.act2 p.1 u * f.mat u q.1) * (delta A₂.tree p.2 v * g.mat v q.2) +
          (delta A₁.tree p.1 u * f.mat u q.1) * (A₂.act2 p.2 v * g.mat v q.2) := by
        intro v; rw [Int.add_mul]
        have s1 : (A₁.act2 p.1 u * delta A₂.tree p.2 v) * (f.mat u q.1 * g.mat v q.2) =
            (A₁.act2 p.1 u * f.mat u q.1) * (delta A₂.tree p.2 v * g.mat v q.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (delta A₂.tree p.2 v),
              Int.mul_comm (delta A₂.tree p.2 v) (f.mat u q.1), Int.mul_assoc, Int.mul_assoc]
        have s2 : (delta A₁.tree p.1 u * A₂.act2 p.2 v) * (f.mat u q.1 * g.mat v q.2) =
            (delta A₁.tree p.1 u * f.mat u q.1) * (A₂.act2 p.2 v * g.mat v q.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (A₂.act2 p.2 v),
              Int.mul_comm (A₂.act2 p.2 v) (f.mat u q.1), Int.mul_assoc, Int.mul_assoc]
        rw [s1, s2]
      rw [sumOver_congr A₂.tree.elems ht, sumOver_add, sumOver_mul_left, sumOver_mul_left,
          sumOver_delta_left A₂.tree p.2 (fun v => g.mat v q.2)]
    have hR : ∀ u : B₁.tree.Idx,
        sumOver B₂.tree.elems (fun v =>
          (f.mat p.1 u * g.mat p.2 v) *
          (B₁.act2 u q.1 * delta B₂.tree v q.2 + delta B₁.tree u q.1 * B₂.act2 v q.2)) =
        (f.mat p.1 u * B₁.act2 u q.1) * g.mat p.2 q.2 +
        (f.mat p.1 u * delta B₁.tree u q.1) * sumOver B₂.tree.elems (fun v => g.mat p.2 v * B₂.act2 v q.2) := by
      intro u
      have ht : ∀ v, (f.mat p.1 u * g.mat p.2 v) *
          (B₁.act2 u q.1 * delta B₂.tree v q.2 + delta B₁.tree u q.1 * B₂.act2 v q.2) =
          (f.mat p.1 u * B₁.act2 u q.1) * (g.mat p.2 v * delta B₂.tree v q.2) +
          (f.mat p.1 u * delta B₁.tree u q.1) * (g.mat p.2 v * B₂.act2 v q.2) := by
        intro v; rw [Int.mul_add]
        have s1 : (f.mat p.1 u * g.mat p.2 v) * (B₁.act2 u q.1 * delta B₂.tree v q.2) =
            (f.mat p.1 u * B₁.act2 u q.1) * (g.mat p.2 v * delta B₂.tree v q.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (g.mat p.2 v),
              Int.mul_comm (g.mat p.2 v) (B₁.act2 u q.1), Int.mul_assoc, Int.mul_assoc]
        have s2 : (f.mat p.1 u * g.mat p.2 v) * (delta B₁.tree u q.1 * B₂.act2 v q.2) =
            (f.mat p.1 u * delta B₁.tree u q.1) * (g.mat p.2 v * B₂.act2 v q.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (g.mat p.2 v),
              Int.mul_comm (g.mat p.2 v) (delta B₁.tree u q.1), Int.mul_assoc, Int.mul_assoc]
        rw [s1, s2]
      rw [sumOver_congr B₂.tree.elems ht, sumOver_add, sumOver_mul_left, sumOver_mul_left,
          sumOver_delta_right B₂.tree q.2 (fun v => g.mat p.2 v)]
    rw [sumOver_congr A₁.tree.elems hL, sumOver_congr B₁.tree.elems hR,
        sumOver_add, sumOver_add,
        sumOver_mul_right, sumOver_mul_right,
        sumOver_mul_right, sumOver_mul_right,
        sumOver_delta_left A₁.tree p.1 (fun u => f.mat u q.1),
        sumOver_delta_right B₁.tree q.1 (fun u => f.mat p.1 u),
        f.comm2, g.comm2]

private def permHom (A B : B2Rep) (e : A.tree.Idx → B.tree.Idx) (eInv : B.tree.Idx → A.tree.Idx)
    (hL : ∀ x, eInv (e x) = x) (hR : ∀ y, e (eInv y) = y)
    (h1 : ∀ i j, A.act1 i (eInv j) = B.act1 (e i) j)
    (h2 : ∀ i j, A.act2 i (eInv j) = B.act2 (e i) j) : B2Hom A B where
  mat := fun i j => delta B.tree (e i) j
  comm1 := fun i j => by
    have hEq : ∀ k, A.act1 i k * delta B.tree (e k) j = A.act1 i k * delta A.tree k (eInv j) := by
      intro k; congr 1
      unfold delta
      cases treeDecEq B.tree (e k) j with
      | isTrue h =>
        have h' : k = eInv j := by rw [← h, hL]
        cases treeDecEq A.tree k (eInv j) with
        | isTrue _ => rfl
        | isFalse hne => exact absurd h' hne
      | isFalse h =>
        cases treeDecEq A.tree k (eInv j) with
        | isTrue h' => exact absurd (by rw [h', hR]) h
        | isFalse _ => rfl
    rw [sumOver_congr A.tree.elems hEq, sumOver_delta_right A.tree (eInv j),
        sumOver_delta_left B.tree (e i), h1]
  comm2 := fun i j => by
    have hEq : ∀ k, A.act2 i k * delta B.tree (e k) j = A.act2 i k * delta A.tree k (eInv j) := by
      intro k; congr 1
      unfold delta
      cases treeDecEq B.tree (e k) j with
      | isTrue h =>
        have h' : k = eInv j := by rw [← h, hL]
        cases treeDecEq A.tree k (eInv j) with
        | isTrue _ => rfl
        | isFalse hne => exact absurd h' hne
      | isFalse h =>
        cases treeDecEq A.tree k (eInv j) with
        | isTrue h' => exact absurd (by rw [h', hR]) h
        | isFalse _ => rfl
    rw [sumOver_congr A.tree.elems hEq, sumOver_delta_right A.tree (eInv j),
        sumOver_delta_left B.tree (e i), h2]

private theorem delta_bij {t₁ t₂ : BasisTree} (e : t₁.Idx → t₂.Idx) (eInv : t₂.Idx → t₁.Idx)
    (hL : ∀ x, eInv (e x) = x) (hR : ∀ y, e (eInv y) = y) (x : t₁.Idx) (y : t₂.Idx) :
    delta t₂ (e x) y = delta t₁ x (eInv y) := by
  unfold delta
  cases treeDecEq t₂ (e x) y with
  | isTrue h =>
    have h' : x = eInv y := by rw [← h, hL]
    cases treeDecEq t₁ x (eInv y) with
    | isTrue _ => rfl
    | isFalse hne => exact absurd h' hne
  | isFalse h =>
    cases treeDecEq t₁ x (eInv y) with
    | isTrue h' => exact absurd (by rw [h', hR]) h
    | isFalse _ => rfl

private def b2AssocIso (A B C : B2Rep) :
    B2Hom (b2TensorObj (b2TensorObj A B) C) (b2TensorObj A (b2TensorObj B C)) :=
  permHom _ _
    (fun p => (p.1.1, (p.1.2, p.2)))
    (fun q => ((q.1, q.2.1), q.2.2))
    (fun _ => rfl) (fun _ => rfl)
    (fun ⟨⟨a, b⟩, c⟩ ⟨a', ⟨b', c'⟩⟩ => by
      change (A.act1 a a' * delta B.tree b b' + delta A.tree a a' * B.act1 b b') * delta C.tree c c' +
          delta (BasisTree.prod A.tree B.tree) (a, b) (a', b') * C.act1 c c' =
        A.act1 a a' * delta (BasisTree.prod B.tree C.tree) (b, c) (b', c') +
          delta A.tree a a' * (B.act1 b b' * delta C.tree c c' + delta B.tree b b' * C.act1 c c')
      rw [delta_prod, delta_prod, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
          Int.add_assoc])
    (fun ⟨⟨a, b⟩, c⟩ ⟨a', ⟨b', c'⟩⟩ => by
      change (A.act2 a a' * delta B.tree b b' + delta A.tree a a' * B.act2 b b') * delta C.tree c c' +
          delta (BasisTree.prod A.tree B.tree) (a, b) (a', b') * C.act2 c c' =
        A.act2 a a' * delta (BasisTree.prod B.tree C.tree) (b, c) (b', c') +
          delta A.tree a a' * (B.act2 b b' * delta C.tree c c' + delta B.tree b b' * C.act2 c c')
      rw [delta_prod, delta_prod, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
          Int.add_assoc])

private def b2AssocInv (A B C : B2Rep) :
    B2Hom (b2TensorObj A (b2TensorObj B C)) (b2TensorObj (b2TensorObj A B) C) :=
  permHom _ _
    (fun q => ((q.1, q.2.1), q.2.2))
    (fun p => (p.1.1, (p.1.2, p.2)))
    (fun _ => rfl) (fun _ => rfl)
    (fun ⟨a, ⟨b, c⟩⟩ ⟨⟨a', b'⟩, c'⟩ => by
      change A.act1 a a' * delta (BasisTree.prod B.tree C.tree) (b, c) (b', c') +
          delta A.tree a a' * (B.act1 b b' * delta C.tree c c' + delta B.tree b b' * C.act1 c c') =
        (A.act1 a a' * delta B.tree b b' + delta A.tree a a' * B.act1 b b') * delta C.tree c c' +
          delta (BasisTree.prod A.tree B.tree) (a, b) (a', b') * C.act1 c c'
      rw [delta_prod, delta_prod, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
          Int.add_assoc])
    (fun ⟨a, ⟨b, c⟩⟩ ⟨⟨a', b'⟩, c'⟩ => by
      change A.act2 a a' * delta (BasisTree.prod B.tree C.tree) (b, c) (b', c') +
          delta A.tree a a' * (B.act2 b b' * delta C.tree c c' + delta B.tree b b' * C.act2 c c') =
        (A.act2 a a' * delta B.tree b b' + delta A.tree a a' * B.act2 b b') * delta C.tree c c' +
          delta (BasisTree.prod A.tree B.tree) (a, b) (a', b') * C.act2 c c'
      rw [delta_prod, delta_prod, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
          Int.add_assoc])

private def b2LeftUnitor (A : B2Rep) : B2Hom (b2TensorObj b2Unit A) A :=
  permHom _ _ (fun p => p.2) (fun a => ((), a)) (fun ⟨(), _⟩ => rfl) (fun _ => rfl)
    (fun ⟨(), a⟩ a' => by
      change 0 * delta A.tree a a' + delta BasisTree.unit () () * A.act1 a a' = A.act1 a a'
      rw [delta_unit_self]; omega)
    (fun ⟨(), a⟩ a' => by
      change 0 * delta A.tree a a' + delta BasisTree.unit () () * A.act2 a a' = A.act2 a a'
      rw [delta_unit_self]; omega)

private def b2LeftUnitorInv (A : B2Rep) : B2Hom A (b2TensorObj b2Unit A) :=
  permHom _ _ (fun a => ((), a)) (fun p => p.2) (fun _ => rfl) (fun ⟨(), _⟩ => rfl)
    (fun a ⟨(), a'⟩ => by
      change A.act1 a a' = 0 * delta A.tree a a' + delta BasisTree.unit () () * A.act1 a a'
      rw [delta_unit_self]; omega)
    (fun a ⟨(), a'⟩ => by
      change A.act2 a a' = 0 * delta A.tree a a' + delta BasisTree.unit () () * A.act2 a a'
      rw [delta_unit_self]; omega)

private def b2RightUnitor (A : B2Rep) : B2Hom (b2TensorObj A b2Unit) A :=
  permHom _ _ (fun p => p.1) (fun a => (a, ())) (fun ⟨_, ()⟩ => rfl) (fun _ => rfl)
    (fun ⟨a, ()⟩ a' => by
      change A.act1 a a' * delta BasisTree.unit () () + delta A.tree a a' * 0 = A.act1 a a'
      rw [delta_unit_self]; omega)
    (fun ⟨a, ()⟩ a' => by
      change A.act2 a a' * delta BasisTree.unit () () + delta A.tree a a' * 0 = A.act2 a a'
      rw [delta_unit_self]; omega)

private def b2RightUnitorInv (A : B2Rep) : B2Hom A (b2TensorObj A b2Unit) :=
  permHom _ _ (fun a => (a, ())) (fun p => p.1) (fun _ => rfl) (fun ⟨_, ()⟩ => rfl)
    (fun a ⟨a', ()⟩ => by
      change A.act1 a a' = A.act1 a a' * delta BasisTree.unit () () + delta A.tree a a' * 0
      rw [delta_unit_self]; omega)
    (fun a ⟨a', ()⟩ => by
      change A.act2 a a' = A.act2 a a' * delta BasisTree.unit () () + delta A.tree a a' * 0
      rw [delta_unit_self]; omega)

private def b2Braid (A B : B2Rep) : B2Hom (b2TensorObj A B) (b2TensorObj B A) :=
  permHom _ _ (fun p => (p.2, p.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
    (fun ⟨a, b⟩ ⟨b', a'⟩ => by
      change A.act1 a a' * delta B.tree b b' + delta A.tree a a' * B.act1 b b' =
        B.act1 b b' * delta A.tree a a' + delta B.tree b b' * A.act1 a a'
      rw [Int.add_comm, Int.mul_comm (A.act1 a a'), Int.mul_comm (delta A.tree a a')])
    (fun ⟨a, b⟩ ⟨b', a'⟩ => by
      change A.act2 a a' * delta B.tree b b' + delta A.tree a a' * B.act2 b b' =
        B.act2 b b' * delta A.tree a a' + delta B.tree b b' * A.act2 a a'
      rw [Int.add_comm, Int.mul_comm (A.act2 a a'), Int.mul_comm (delta A.tree a a')])

private def b2RepCat : AddSymMonCat where
  Obj := B2Rep
  Hom := B2Hom
  id := b2Id
  comp := b2Comp
  id_comp := fun f => B2Hom.ext fun i j => sumOver_delta_left _ i (fun k => f.mat k j)
  comp_id := fun f => B2Hom.ext fun i j => sumOver_delta_right _ j (fun k => f.mat i k)
  assoc := fun {W X Y Z} f g h => B2Hom.ext fun i l => by
    change sumOver Y.tree.elems (fun k => sumOver X.tree.elems (fun j => f.mat i j * g.mat j k) * h.mat k l) =
      sumOver X.tree.elems (fun j => f.mat i j * sumOver Y.tree.elems (fun k => g.mat j k * h.mat k l))
    have h1 : ∀ k, sumOver X.tree.elems (fun j => f.mat i j * g.mat j k) * h.mat k l =
        sumOver X.tree.elems (fun j => (f.mat i j * g.mat j k) * h.mat k l) :=
      fun k => (sumOver_mul_right X.tree.elems (fun j => f.mat i j * g.mat j k) (h.mat k l)).symm
    have h2 : ∀ j, f.mat i j * sumOver Y.tree.elems (fun k => g.mat j k * h.mat k l) =
        sumOver Y.tree.elems (fun k => f.mat i j * (g.mat j k * h.mat k l)) :=
      fun j => (sumOver_mul_left Y.tree.elems (f.mat i j) (fun k => g.mat j k * h.mat k l)).symm
    rw [sumOver_congr Y.tree.elems h1, sumOver_congr X.tree.elems h2, sumOver_swap]
    apply sumOver_congr; intro j; apply sumOver_congr; intro k; exact Int.mul_assoc _ _ _
  zero := b2Zero
  add := b2Add
  neg := b2Neg
  add_assoc := fun f g h => B2Hom.ext fun i j => Int.add_assoc _ _ _
  zero_add := fun f => B2Hom.ext fun i j => Int.zero_add _
  add_zero := fun f => B2Hom.ext fun i j => Int.add_zero _
  add_comm := fun f g => B2Hom.ext fun i j => Int.add_comm _ _
  add_left_neg := fun f => B2Hom.ext fun i j => Int.add_left_neg _
  comp_zero := fun f => B2Hom.ext fun i j => by
    change sumOver _ (fun k => f.mat i k * 0) = 0
    have h : ∀ k, f.mat i k * 0 = 0 := fun k => Int.mul_zero _
    rw [sumOver_congr _ h, sumOver_zero]
  zero_comp := fun g => B2Hom.ext fun i j => by
    change sumOver _ (fun k => 0 * g.mat k j) = 0
    have h : ∀ k, 0 * g.mat k j = 0 := fun k => Int.zero_mul _
    rw [sumOver_congr _ h, sumOver_zero]
  comp_add := fun f g₁ g₂ => B2Hom.ext fun i j => by
    change sumOver _ (fun k => f.mat i k * (g₁.mat k j + g₂.mat k j)) =
      sumOver _ (fun k => f.mat i k * g₁.mat k j) + sumOver _ (fun k => f.mat i k * g₂.mat k j)
    have h : ∀ k, f.mat i k * (g₁.mat k j + g₂.mat k j) = f.mat i k * g₁.mat k j + f.mat i k * g₂.mat k j :=
      fun k => Int.mul_add _ _ _
    rw [sumOver_congr _ h, sumOver_add]
  add_comp := fun f₁ f₂ g => B2Hom.ext fun i j => by
    change sumOver _ (fun k => (f₁.mat i k + f₂.mat i k) * g.mat k j) =
      sumOver _ (fun k => f₁.mat i k * g.mat k j) + sumOver _ (fun k => f₂.mat i k * g.mat k j)
    have h : ∀ k, (f₁.mat i k + f₂.mat i k) * g.mat k j = f₁.mat i k * g.mat k j + f₂.mat i k * g.mat k j :=
      fun k => Int.add_mul _ _ _
    rw [sumOver_congr _ h, sumOver_add]
  tensorObj := b2TensorObj
  tensorHom := b2TensorHom
  tensor_id := fun A B => B2Hom.ext fun ⟨a, b⟩ ⟨a', b'⟩ => (delta_prod A.tree B.tree a a' b b').symm
  tensor_comp := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ g₁ f₂ g₂ => B2Hom.ext fun ⟨a₁, a₂⟩ ⟨c₁, c₂⟩ => by
    change sumOver Y₁.tree.elems (fun b₁ => f₁.mat a₁ b₁ * g₁.mat b₁ c₁) *
        sumOver Y₂.tree.elems (fun b₂ => f₂.mat a₂ b₂ * g₂.mat b₂ c₂) =
      sumOver (BasisTree.prod Y₁.tree Y₂.tree).elems
        (fun (p : Y₁.tree.Idx × Y₂.tree.Idx) =>
          (f₁.mat a₁ p.1 * f₂.mat a₂ p.2) * (g₁.mat p.1 c₁ * g₂.mat p.2 c₂))
    rw [sumOver_prod, ← sumOver_mul_right]
    apply sumOver_congr; intro b₁
    rw [← sumOver_mul_left]
    apply sumOver_congr; intro b₂
    rw [Int.mul_assoc, ← Int.mul_assoc (g₁.mat b₁ c₁), Int.mul_comm (g₁.mat b₁ c₁) (f₂.mat a₂ b₂),
        Int.mul_assoc, Int.mul_assoc]
  tensor_zero_left := fun g => B2Hom.ext fun _ _ => Int.zero_mul _
  tensor_zero_right := fun f => B2Hom.ext fun _ _ => Int.mul_zero _
  tensor_add_left := fun f₁ f₂ g => B2Hom.ext fun _ _ => Int.add_mul _ _ _
  tensor_add_right := fun f g₁ g₂ => B2Hom.ext fun _ _ => Int.mul_add _ _ _
  unit := b2Unit
  assocIso := b2AssocIso
  assocInv := b2AssocInv
  assoc_inv_right := fun A B C => B2Hom.ext fun ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ => by
    change sumOver (BasisTree.prod A.tree (BasisTree.prod B.tree C.tree)).elems
        (fun (q : A.tree.Idx × (B.tree.Idx × C.tree.Idx)) =>
          delta (BasisTree.prod A.tree (BasisTree.prod B.tree C.tree)) (a, (b, c)) q *
          delta (BasisTree.prod (BasisTree.prod A.tree B.tree) C.tree) ((q.1, q.2.1), q.2.2) ((a', b'), c')) = _
    exact sumOver_delta_left_prod A.tree (BasisTree.prod B.tree C.tree) (a, (b, c))
      (fun q => delta (BasisTree.prod (BasisTree.prod A.tree B.tree) C.tree) ((q.1, q.2.1), q.2.2) ((a', b'), c'))
  assoc_inv_left := fun A B C => B2Hom.ext fun ⟨a, ⟨b, c⟩⟩ ⟨a', ⟨b', c'⟩⟩ => by
    change sumOver (BasisTree.prod (BasisTree.prod A.tree B.tree) C.tree).elems
        (fun (p : (A.tree.Idx × B.tree.Idx) × C.tree.Idx) =>
          delta (BasisTree.prod (BasisTree.prod A.tree B.tree) C.tree) ((a, b), c) p *
          delta (BasisTree.prod A.tree (BasisTree.prod B.tree C.tree)) (p.1.1, (p.1.2, p.2)) (a', (b', c'))) = _
    exact sumOver_delta_left_prod (BasisTree.prod A.tree B.tree) C.tree ((a, b), c)
      (fun p => delta (BasisTree.prod A.tree (BasisTree.prod B.tree C.tree)) (p.1.1, (p.1.2, p.2)) (a', (b', c')))
  assoc_nat := fun {X₁ Y₁ X₂ Y₂ X₃ Y₃} f g h => B2Hom.ext fun ⟨⟨a, b⟩, c⟩ ⟨a', ⟨b', c'⟩⟩ => by
    change sumOver (BasisTree.prod (BasisTree.prod Y₁.tree Y₂.tree) Y₃.tree).elems
        (fun (p : (Y₁.tree.Idx × Y₂.tree.Idx) × Y₃.tree.Idx) =>
          (f.mat a p.1.1 * g.mat b p.1.2) * h.mat c p.2 *
          delta (BasisTree.prod Y₁.tree (BasisTree.prod Y₂.tree Y₃.tree)) (p.1.1, (p.1.2, p.2)) (a', (b', c'))) =
      sumOver (BasisTree.prod X₁.tree (BasisTree.prod X₂.tree X₃.tree)).elems
        (fun (q : X₁.tree.Idx × (X₂.tree.Idx × X₃.tree.Idx)) =>
          delta (BasisTree.prod X₁.tree (BasisTree.prod X₂.tree X₃.tree)) (a, (b, c)) q *
          (f.mat q.1 a' * (g.mat q.2.1 b' * h.mat q.2.2 c')))
    have hL : ∀ p : (Y₁.tree.Idx × Y₂.tree.Idx) × Y₃.tree.Idx,
        (f.mat a p.1.1 * g.mat b p.1.2) * h.mat c p.2 *
          delta (BasisTree.prod Y₁.tree (BasisTree.prod Y₂.tree Y₃.tree)) (p.1.1, (p.1.2, p.2)) (a', (b', c')) =
        ((f.mat a p.1.1 * g.mat b p.1.2) * h.mat c p.2) *
          delta (BasisTree.prod (BasisTree.prod Y₁.tree Y₂.tree) Y₃.tree) p ((a', b'), c') := by
      intro p; congr 1
      exact delta_bij (t₁ := BasisTree.prod (BasisTree.prod Y₁.tree Y₂.tree) Y₃.tree)
        (t₂ := BasisTree.prod Y₁.tree (BasisTree.prod Y₂.tree Y₃.tree))
        (fun (x : (Y₁.tree.Idx × Y₂.tree.Idx) × Y₃.tree.Idx) => (x.1.1, (x.1.2, x.2)))
        (fun (y : Y₁.tree.Idx × (Y₂.tree.Idx × Y₃.tree.Idx)) => ((y.1, y.2.1), y.2.2))
        (fun _ => rfl) (fun _ => rfl) p (a', (b', c'))
    have hA := sumOver_congr (BasisTree.prod (BasisTree.prod Y₁.tree Y₂.tree) Y₃.tree).elems hL
    have hB := sumOver_delta_right_prod (BasisTree.prod Y₁.tree Y₂.tree) Y₃.tree ((a', b'), c')
      (fun p => (f.mat a p.1.1 * g.mat b p.1.2) * h.mat c p.2)
    have hC := sumOver_delta_left_prod X₁.tree (BasisTree.prod X₂.tree X₃.tree) (a, (b, c))
      (fun q => f.mat q.1 a' * (g.mat q.2.1 b' * h.mat q.2.2 c'))
    exact hA.trans (hB.trans ((Int.mul_assoc _ _ _).trans hC.symm))
  leftUnitor := b2LeftUnitor
  leftUnitorInv := b2LeftUnitorInv
  leftUnitor_inv_right := fun A => B2Hom.ext fun ⟨(), a⟩ ⟨(), a'⟩ => by
    change sumOver A.tree.elems (fun k => delta A.tree a k * delta (BasisTree.prod BasisTree.unit A.tree) ((), k) ((), a')) = _
    exact sumOver_delta_left A.tree a (fun k => delta (BasisTree.prod BasisTree.unit A.tree) ((), k) ((), a'))
  leftUnitor_inv_left := fun A => B2Hom.ext fun a a' => by
    change sumOver (BasisTree.prod BasisTree.unit A.tree).elems
        (fun (p : Unit × A.tree.Idx) => delta (BasisTree.prod BasisTree.unit A.tree) ((), a) p * delta A.tree p.2 a') = _
    exact sumOver_delta_left_prod BasisTree.unit A.tree ((), a) (fun p => delta A.tree p.2 a')
  leftUnitor_nat := fun {X Y} f => B2Hom.ext fun ⟨(), x⟩ y => by
    change sumOver (BasisTree.prod BasisTree.unit Y.tree).elems
        (fun (p : Unit × Y.tree.Idx) => (delta BasisTree.unit () p.1 * f.mat x p.2) * delta Y.tree p.2 y) =
      sumOver X.tree.elems (fun k => delta X.tree x k * f.mat k y)
    have hA := sumOver_prod BasisTree.unit Y.tree
      (fun p => (delta BasisTree.unit () p.1 * f.mat x p.2) * delta Y.tree p.2 y)
    have hB : sumOver BasisTree.unit.elems (fun u => sumOver Y.tree.elems
        (fun v => (delta BasisTree.unit () u * f.mat x v) * delta Y.tree v y)) =
        sumOver Y.tree.elems (fun v => f.mat x v * delta Y.tree v y) := by
      change sumOver Y.tree.elems (fun v => (1 * f.mat x v) * delta Y.tree v y) + 0 = _
      rw [Int.add_zero]
      apply sumOver_congr; intro v; rw [Int.one_mul]
    have hC := sumOver_delta_right Y.tree y (fun v => f.mat x v)
    have hD := sumOver_delta_left X.tree x (fun k => f.mat k y)
    exact hA.trans (hB.trans (hC.trans hD.symm))
  rightUnitor := b2RightUnitor
  rightUnitorInv := b2RightUnitorInv
  rightUnitor_inv_right := fun A => B2Hom.ext fun ⟨a, ()⟩ ⟨a', ()⟩ => by
    change sumOver A.tree.elems (fun k => delta A.tree a k * delta (BasisTree.prod A.tree BasisTree.unit) (k, ()) (a', ())) = _
    exact sumOver_delta_left A.tree a (fun k => delta (BasisTree.prod A.tree BasisTree.unit) (k, ()) (a', ()))
  rightUnitor_inv_left := fun A => B2Hom.ext fun a a' => by
    change sumOver (BasisTree.prod A.tree BasisTree.unit).elems
        (fun (p : A.tree.Idx × Unit) => delta (BasisTree.prod A.tree BasisTree.unit) (a, ()) p * delta A.tree p.1 a') = _
    exact sumOver_delta_left_prod A.tree BasisTree.unit (a, ()) (fun p => delta A.tree p.1 a')
  rightUnitor_nat := fun {X Y} f => B2Hom.ext fun ⟨x, ()⟩ y => by
    change sumOver (BasisTree.prod Y.tree BasisTree.unit).elems
        (fun (p : Y.tree.Idx × Unit) => (f.mat x p.1 * delta BasisTree.unit () p.2) * delta Y.tree p.1 y) =
      sumOver X.tree.elems (fun k => delta X.tree x k * f.mat k y)
    have hA := sumOver_prod Y.tree BasisTree.unit
      (fun p => (f.mat x p.1 * delta BasisTree.unit () p.2) * delta Y.tree p.1 y)
    have hB : ∀ u : Y.tree.Idx, sumOver BasisTree.unit.elems
        (fun v => (f.mat x u * delta BasisTree.unit () v) * delta Y.tree u y) =
        f.mat x u * delta Y.tree u y := by
      intro u
      change (f.mat x u * 1) * delta Y.tree u y + 0 = f.mat x u * delta Y.tree u y
      rw [Int.mul_one, Int.add_zero]
    have hC := sumOver_congr Y.tree.elems hB
    have hD := sumOver_delta_right Y.tree y (fun u => f.mat x u)
    have hE := sumOver_delta_left X.tree x (fun k => f.mat k y)
    exact hA.trans (hC.trans (hD.trans hE.symm))
  braid := b2Braid
  braid_inv := fun A B => B2Hom.ext fun ⟨a, b⟩ ⟨a', b'⟩ => by
    change sumOver (BasisTree.prod B.tree A.tree).elems
        (fun (q : B.tree.Idx × A.tree.Idx) =>
          delta (BasisTree.prod B.tree A.tree) (b, a) q *
          delta (BasisTree.prod A.tree B.tree) (q.2, q.1) (a', b')) = _
    exact sumOver_delta_left_prod B.tree A.tree (b, a)
      (fun q => delta (BasisTree.prod A.tree B.tree) (q.2, q.1) (a', b'))
  braid_nat := fun {X₁ Y₁ X₂ Y₂} f g => B2Hom.ext fun ⟨a, b⟩ ⟨b', a'⟩ => by
    change sumOver (BasisTree.prod Y₁.tree Y₂.tree).elems
        (fun (p : Y₁.tree.Idx × Y₂.tree.Idx) =>
          (f.mat a p.1 * g.mat b p.2) *
          delta (BasisTree.prod Y₂.tree Y₁.tree) (p.2, p.1) (b', a')) =
      sumOver (BasisTree.prod X₂.tree X₁.tree).elems
        (fun (q : X₂.tree.Idx × X₁.tree.Idx) =>
          delta (BasisTree.prod X₂.tree X₁.tree) (b, a) q *
          (g.mat q.1 b' * f.mat q.2 a'))
    have hL : ∀ p : Y₁.tree.Idx × Y₂.tree.Idx,
        (f.mat a p.1 * g.mat b p.2) * delta (BasisTree.prod Y₂.tree Y₁.tree) (p.2, p.1) (b', a') =
        (f.mat a p.1 * g.mat b p.2) * delta (BasisTree.prod Y₁.tree Y₂.tree) p (a', b') := by
      intro p; congr 1
      exact delta_bij (t₁ := BasisTree.prod Y₁.tree Y₂.tree) (t₂ := BasisTree.prod Y₂.tree Y₁.tree)
        (fun (x : Y₁.tree.Idx × Y₂.tree.Idx) => (x.2, x.1))
        (fun (y : Y₂.tree.Idx × Y₁.tree.Idx) => (y.2, y.1))
        (fun _ => rfl) (fun _ => rfl) p (b', a')
    have hA := sumOver_congr (BasisTree.prod Y₁.tree Y₂.tree).elems hL
    have hB := sumOver_delta_right_prod Y₁.tree Y₂.tree (a', b') (fun p => f.mat a p.1 * g.mat b p.2)
    have hC := sumOver_delta_left_prod X₂.tree X₁.tree (b, a) (fun q => g.mat q.1 b' * f.mat q.2 a')
    exact hA.trans (hB.trans ((Int.mul_comm _ _).trans hC.symm))
  pentagon := fun W X Y Z => B2Hom.ext fun ⟨⟨⟨w, x⟩, y⟩, z⟩ ⟨w', ⟨x', ⟨y', z'⟩⟩⟩ => by
    change sumOver (BasisTree.prod (BasisTree.prod W.tree (BasisTree.prod X.tree Y.tree)) Z.tree).elems
        (fun (p : (W.tree.Idx × (X.tree.Idx × Y.tree.Idx)) × Z.tree.Idx) =>
          (delta (BasisTree.prod W.tree (BasisTree.prod X.tree Y.tree)) (w, (x, y)) p.1 * delta Z.tree z p.2) *
          sumOver (BasisTree.prod W.tree (BasisTree.prod (BasisTree.prod X.tree Y.tree) Z.tree)).elems
            (fun (q : W.tree.Idx × ((X.tree.Idx × Y.tree.Idx) × Z.tree.Idx)) =>
              delta (BasisTree.prod W.tree (BasisTree.prod (BasisTree.prod X.tree Y.tree) Z.tree)) (p.1.1, (p.1.2, p.2)) q *
              (delta W.tree q.1 w' * delta (BasisTree.prod X.tree (BasisTree.prod Y.tree Z.tree)) (q.2.1.1, (q.2.1.2, q.2.2)) (x', (y', z'))))) =
      sumOver (BasisTree.prod (BasisTree.prod W.tree X.tree) (BasisTree.prod Y.tree Z.tree)).elems
        (fun (r : (W.tree.Idx × X.tree.Idx) × (Y.tree.Idx × Z.tree.Idx)) =>
          delta (BasisTree.prod (BasisTree.prod W.tree X.tree) (BasisTree.prod Y.tree Z.tree)) ((w, x), (y, z)) r *
          delta (BasisTree.prod W.tree (BasisTree.prod X.tree (BasisTree.prod Y.tree Z.tree))) (r.1.1, (r.1.2, r.2)) (w', (x', (y', z'))))
    have h1 : ∀ p : (W.tree.Idx × (X.tree.Idx × Y.tree.Idx)) × Z.tree.Idx,
        (delta (BasisTree.prod W.tree (BasisTree.prod X.tree Y.tree)) (w, (x, y)) p.1 * delta Z.tree z p.2) =
        delta (BasisTree.prod (BasisTree.prod W.tree (BasisTree.prod X.tree Y.tree)) Z.tree) ((w, (x, y)), z) p :=
      fun p => (delta_prod (BasisTree.prod W.tree (BasisTree.prod X.tree Y.tree)) Z.tree (w, (x, y)) p.1 z p.2).symm
    have hA := sumOver_congr (BasisTree.prod (BasisTree.prod W.tree (BasisTree.prod X.tree Y.tree)) Z.tree).elems
      (fun (p : (W.tree.Idx × (X.tree.Idx × Y.tree.Idx)) × Z.tree.Idx) =>
        congrArg (· * sumOver (BasisTree.prod W.tree (BasisTree.prod (BasisTree.prod X.tree Y.tree) Z.tree)).elems
          (fun (q : W.tree.Idx × ((X.tree.Idx × Y.tree.Idx) × Z.tree.Idx)) =>
            delta (BasisTree.prod W.tree (BasisTree.prod (BasisTree.prod X.tree Y.tree) Z.tree)) (p.1.1, (p.1.2, p.2)) q *
            (delta W.tree q.1 w' * delta (BasisTree.prod X.tree (BasisTree.prod Y.tree Z.tree)) (q.2.1.1, (q.2.1.2, q.2.2)) (x', (y', z'))))) (h1 p))
    have hB := sumOver_delta_left_prod (BasisTree.prod W.tree (BasisTree.prod X.tree Y.tree)) Z.tree ((w, (x, y)), z)
      (fun p => sumOver (BasisTree.prod W.tree (BasisTree.prod (BasisTree.prod X.tree Y.tree) Z.tree)).elems
        (fun (q : W.tree.Idx × ((X.tree.Idx × Y.tree.Idx) × Z.tree.Idx)) =>
          delta (BasisTree.prod W.tree (BasisTree.prod (BasisTree.prod X.tree Y.tree) Z.tree)) (p.1.1, (p.1.2, p.2)) q *
          (delta W.tree q.1 w' * delta (BasisTree.prod X.tree (BasisTree.prod Y.tree Z.tree)) (q.2.1.1, (q.2.1.2, q.2.2)) (x', (y', z')))))
    have hC := sumOver_delta_left_prod W.tree (BasisTree.prod (BasisTree.prod X.tree Y.tree) Z.tree) (w, ((x, y), z))
      (fun q => delta W.tree q.1 w' * delta (BasisTree.prod X.tree (BasisTree.prod Y.tree Z.tree)) (q.2.1.1, (q.2.1.2, q.2.2)) (x', (y', z')))
    have hD := sumOver_delta_left_prod (BasisTree.prod W.tree X.tree) (BasisTree.prod Y.tree Z.tree) ((w, x), (y, z))
      (fun r => delta (BasisTree.prod W.tree (BasisTree.prod X.tree (BasisTree.prod Y.tree Z.tree))) (r.1.1, (r.1.2, r.2)) (w', (x', (y', z'))))
    have hE := (delta_prod W.tree (BasisTree.prod X.tree (BasisTree.prod Y.tree Z.tree)) w w' (x, (y, z)) (x', (y', z'))).symm
    exact hA.trans (hB.trans (hC.trans (hE.trans hD.symm)))
  triangle := fun X Y => B2Hom.ext fun ⟨⟨x, ()⟩, y⟩ ⟨x', y'⟩ => by
    change sumOver (BasisTree.prod X.tree (BasisTree.prod BasisTree.unit Y.tree)).elems
        (fun (q : X.tree.Idx × (Unit × Y.tree.Idx)) =>
          delta (BasisTree.prod X.tree (BasisTree.prod BasisTree.unit Y.tree)) (x, ((), y)) q *
          (delta X.tree q.1 x' * delta Y.tree q.2.2 y')) =
      delta X.tree x x' * delta Y.tree y y'
    exact sumOver_delta_left_prod X.tree (BasisTree.prod BasisTree.unit Y.tree) (x, ((), y))
      (fun q => delta X.tree q.1 x' * delta Y.tree q.2.2 y')
  hexagon := fun X Y Z => B2Hom.ext fun ⟨⟨x, y⟩, z⟩ ⟨y', ⟨z', x'⟩⟩ => by
    change sumOver (BasisTree.prod X.tree (BasisTree.prod Y.tree Z.tree)).elems
        (fun (q : X.tree.Idx × (Y.tree.Idx × Z.tree.Idx)) =>
          delta (BasisTree.prod X.tree (BasisTree.prod Y.tree Z.tree)) (x, (y, z)) q *
          sumOver (BasisTree.prod (BasisTree.prod Y.tree Z.tree) X.tree).elems
            (fun (r : (Y.tree.Idx × Z.tree.Idx) × X.tree.Idx) =>
              delta (BasisTree.prod (BasisTree.prod Y.tree Z.tree) X.tree) (q.2, q.1) r *
              delta (BasisTree.prod Y.tree (BasisTree.prod Z.tree X.tree)) (r.1.1, (r.1.2, r.2)) (y', (z', x')))) =
      sumOver (BasisTree.prod (BasisTree.prod Y.tree X.tree) Z.tree).elems
        (fun (p : (Y.tree.Idx × X.tree.Idx) × Z.tree.Idx) =>
          (delta (BasisTree.prod Y.tree X.tree) (y, x) p.1 * delta Z.tree z p.2) *
          sumOver (BasisTree.prod Y.tree (BasisTree.prod X.tree Z.tree)).elems
            (fun (s : Y.tree.Idx × (X.tree.Idx × Z.tree.Idx)) =>
              delta (BasisTree.prod Y.tree (BasisTree.prod X.tree Z.tree)) (p.1.1, (p.1.2, p.2)) s *
              (delta Y.tree s.1 y' * delta (BasisTree.prod Z.tree X.tree) (s.2.2, s.2.1) (z', x'))))
    have hR : ∀ p : (Y.tree.Idx × X.tree.Idx) × Z.tree.Idx,
        delta (BasisTree.prod Y.tree X.tree) (y, x) p.1 * delta Z.tree z p.2 =
        delta (BasisTree.prod (BasisTree.prod Y.tree X.tree) Z.tree) ((y, x), z) p :=
      fun p => (delta_prod (BasisTree.prod Y.tree X.tree) Z.tree (y, x) p.1 z p.2).symm
    have hL1 := sumOver_delta_left_prod X.tree (BasisTree.prod Y.tree Z.tree) (x, (y, z))
      (fun q => sumOver (BasisTree.prod (BasisTree.prod Y.tree Z.tree) X.tree).elems
        (fun (r : (Y.tree.Idx × Z.tree.Idx) × X.tree.Idx) =>
          delta (BasisTree.prod (BasisTree.prod Y.tree Z.tree) X.tree) (q.2, q.1) r *
          delta (BasisTree.prod Y.tree (BasisTree.prod Z.tree X.tree)) (r.1.1, (r.1.2, r.2)) (y', (z', x'))))
    have hL2 := sumOver_delta_left_prod (BasisTree.prod Y.tree Z.tree) X.tree ((y, z), x)
      (fun r => delta (BasisTree.prod Y.tree (BasisTree.prod Z.tree X.tree)) (r.1.1, (r.1.2, r.2)) (y', (z', x')))
    have hR1 := sumOver_congr (BasisTree.prod (BasisTree.prod Y.tree X.tree) Z.tree).elems
      (fun (p : (Y.tree.Idx × X.tree.Idx) × Z.tree.Idx) =>
        congrArg (· * sumOver (BasisTree.prod Y.tree (BasisTree.prod X.tree Z.tree)).elems
          (fun (s : Y.tree.Idx × (X.tree.Idx × Z.tree.Idx)) =>
            delta (BasisTree.prod Y.tree (BasisTree.prod X.tree Z.tree)) (p.1.1, (p.1.2, p.2)) s *
            (delta Y.tree s.1 y' * delta (BasisTree.prod Z.tree X.tree) (s.2.2, s.2.1) (z', x')))) (hR p))
    have hR2 := sumOver_delta_left_prod (BasisTree.prod Y.tree X.tree) Z.tree ((y, x), z)
      (fun p => sumOver (BasisTree.prod Y.tree (BasisTree.prod X.tree Z.tree)).elems
        (fun (s : Y.tree.Idx × (X.tree.Idx × Z.tree.Idx)) =>
          delta (BasisTree.prod Y.tree (BasisTree.prod X.tree Z.tree)) (p.1.1, (p.1.2, p.2)) s *
          (delta Y.tree s.1 y' * delta (BasisTree.prod Z.tree X.tree) (s.2.2, s.2.1) (z', x'))))
    have hR3 := sumOver_delta_left_prod Y.tree (BasisTree.prod X.tree Z.tree) (y, (x, z))
      (fun s => delta Y.tree s.1 y' * delta (BasisTree.prod Z.tree X.tree) (s.2.2, s.2.1) (z', x'))
    have hM := delta_prod Y.tree (BasisTree.prod Z.tree X.tree) y y' (z, x) (z', x')
    exact hL1.trans (hL2.trans (hM.trans (hR1.trans (hR2.trans hR3)).symm))

/-- The 2D adjoint representation of `b₂ = ⟨e₁, e₂ | [e₁, e₂] = e₂⟩` (`false = e₁`, `true = e₂`). -/
private def b2Adjoint : B2Rep where
  tree := .bool
  act1 := fun (i j : Bool) => if i = true ∧ j = true then 1 else 0
  act2 := fun (i j : Bool) => if i = false ∧ j = true then -1 else 0
  lie_rel := fun (i j : Bool) => by cases i <;> cases j <;> decide

/-- The canonical faithful 2D standard representation of `b₂` (`e₁ = E₁₁`, `e₂ = E₂₁` in row-action). -/
private def b2StdRep : B2Rep where
  tree := .bool
  act1 := fun (i j : Bool) => if i = false ∧ j = false then 1 else 0
  act2 := fun (i j : Bool) => if i = true ∧ j = false then 1 else 0
  lie_rel := fun (i j : Bool) => by cases i <;> cases j <;> decide

private theorem delta_bool_ff : delta BasisTree.bool false false = 1 := rfl
private theorem delta_bool_ft : delta BasisTree.bool false true = 0 := rfl
private theorem delta_bool_tf : delta BasisTree.bool true false = 0 := rfl
private theorem delta_bool_tt : delta BasisTree.bool true true = 1 := rfl

/-- Canonical adjoint action `η_A : b₂ ⊗ A ⟶ A` on `Rep_ℤ(b₂)`. -/
private def b2AdjointDeriv : TensorDeriv b2RepCat b2Adjoint where
  app := fun A =>
    { mat := fun (p : Bool × A.tree.Idx) j => if p.1 then A.act2 p.2 j else A.act1 p.2 j
      comm1 := fun ⟨(b : Bool), i⟩ j => by
        change sumOver (BasisTree.prod BasisTree.bool A.tree).elems
            (fun (k : Bool × A.tree.Idx) =>
              ((if b = true ∧ k.1 = true then (1 : Int) else 0) * delta A.tree i k.2 +
               delta BasisTree.bool b k.1 * A.act1 i k.2) *
              (if k.1 then A.act2 k.2 j else A.act1 k.2 j)) =
          sumOver A.tree.elems (fun k => (if b then A.act2 i k else A.act1 i k) * A.act1 k j)
        have hsp := sumOver_prod BasisTree.bool A.tree
          (fun (k : Bool × A.tree.Idx) =>
            ((if b = true ∧ k.1 = true then (1 : Int) else 0) * delta A.tree i k.2 +
             delta BasisTree.bool b k.1 * A.act1 i k.2) *
            (if k.1 then A.act2 k.2 j else A.act1 k.2 j))
        refine hsp.trans ?_
        cases b
        · change sumOver A.tree.elems (fun k => (0 * delta A.tree i k + 1 * A.act1 i k) * A.act1 k j) +
            (sumOver A.tree.elems (fun k => (0 * delta A.tree i k + 0 * A.act1 i k) * A.act2 k j) + 0) =
            sumOver A.tree.elems (fun k => A.act1 i k * A.act1 k j)
          have hz : ∀ k : A.tree.Idx, (0 * delta A.tree i k + 0 * A.act1 i k) * A.act2 k j = 0 := fun k => by omega
          have h1 : ∀ k : A.tree.Idx, (0 * delta A.tree i k + 1 * A.act1 i k) * A.act1 k j = A.act1 i k * A.act1 k j := fun k => by
            rw [Int.zero_mul, Int.one_mul, Int.zero_add]
          rw [sumOver_congr A.tree.elems h1, sumOver_congr A.tree.elems hz, sumOver_zero, Int.add_zero, Int.add_zero]
        · change sumOver A.tree.elems (fun k => (0 * delta A.tree i k + 0 * A.act1 i k) * A.act1 k j) +
            (sumOver A.tree.elems (fun k => (1 * delta A.tree i k + 1 * A.act1 i k) * A.act2 k j) + 0) =
            sumOver A.tree.elems (fun k => A.act2 i k * A.act1 k j)
          have hz : ∀ k : A.tree.Idx, (0 * delta A.tree i k + 0 * A.act1 i k) * A.act1 k j = 0 := fun k => by omega
          have h1 : ∀ k : A.tree.Idx, (1 * delta A.tree i k + 1 * A.act1 i k) * A.act2 k j =
              delta A.tree i k * A.act2 k j + A.act1 i k * A.act2 k j := fun k => by
            rw [Int.one_mul, Int.one_mul, Int.add_mul]
          rw [sumOver_congr A.tree.elems hz, sumOver_zero, Int.zero_add, Int.add_zero,
              sumOver_congr A.tree.elems h1, sumOver_add, sumOver_delta_left A.tree i]
          have hrel := A.lie_rel i j
          omega
      comm2 := fun ⟨(b : Bool), i⟩ j => by
        change sumOver (BasisTree.prod BasisTree.bool A.tree).elems
            (fun (k : Bool × A.tree.Idx) =>
              ((if b = false ∧ k.1 = true then (-1 : Int) else 0) * delta A.tree i k.2 +
               delta BasisTree.bool b k.1 * A.act2 i k.2) *
              (if k.1 then A.act2 k.2 j else A.act1 k.2 j)) =
          sumOver A.tree.elems (fun k => (if b then A.act2 i k else A.act1 i k) * A.act2 k j)
        have hsp := sumOver_prod BasisTree.bool A.tree
          (fun (k : Bool × A.tree.Idx) =>
            ((if b = false ∧ k.1 = true then (-1 : Int) else 0) * delta A.tree i k.2 +
             delta BasisTree.bool b k.1 * A.act2 i k.2) *
            (if k.1 then A.act2 k.2 j else A.act1 k.2 j))
        refine hsp.trans ?_
        cases b
        · change sumOver A.tree.elems (fun k => (0 * delta A.tree i k + 1 * A.act2 i k) * A.act1 k j) +
            (sumOver A.tree.elems (fun k => ((-1 : Int) * delta A.tree i k + 0 * A.act2 i k) * A.act2 k j) + 0) =
            sumOver A.tree.elems (fun k => A.act1 i k * A.act2 k j)
          have h1 : ∀ k : A.tree.Idx, (0 * delta A.tree i k + 1 * A.act2 i k) * A.act1 k j = A.act2 i k * A.act1 k j := fun k => by
            rw [Int.zero_mul, Int.one_mul, Int.zero_add]
          have h2 : ∀ k : A.tree.Idx, ((-1 : Int) * delta A.tree i k + 0 * A.act2 i k) * A.act2 k j =
              -(delta A.tree i k * A.act2 k j) := fun k => by
            rw [Int.zero_mul, Int.add_zero, Int.neg_mul, Int.one_mul, Int.neg_mul]
          rw [Int.add_zero, sumOver_congr A.tree.elems h1, sumOver_congr A.tree.elems h2,
              sumOver_neg, sumOver_delta_left A.tree i]
          have hrel := A.lie_rel i j
          omega
        · change sumOver A.tree.elems (fun k => (0 * delta A.tree i k + 0 * A.act2 i k) * A.act1 k j) +
            (sumOver A.tree.elems (fun k => (0 * delta A.tree i k + 1 * A.act2 i k) * A.act2 k j) + 0) =
            sumOver A.tree.elems (fun k => A.act2 i k * A.act2 k j)
          have hz : ∀ k : A.tree.Idx, (0 * delta A.tree i k + 0 * A.act2 i k) * A.act1 k j = 0 := fun k => by omega
          have h1 : ∀ k : A.tree.Idx, (0 * delta A.tree i k + 1 * A.act2 i k) * A.act2 k j = A.act2 i k * A.act2 k j := fun k => by
            rw [Int.zero_mul, Int.one_mul, Int.zero_add]
          rw [sumOver_congr A.tree.elems hz, sumOver_zero, Int.zero_add, Int.add_zero, sumOver_congr A.tree.elems h1] }
  natural := fun {A B} f => B2Hom.ext fun ⟨(b : Bool), i⟩ j => by
    change sumOver (BasisTree.prod BasisTree.bool B.tree).elems
        (fun (k : Bool × B.tree.Idx) =>
          (delta BasisTree.bool b k.1 * f.mat i k.2) * (if k.1 then B.act2 k.2 j else B.act1 k.2 j)) =
      sumOver A.tree.elems (fun k => (if b then A.act2 i k else A.act1 i k) * f.mat k j)
    have hsp := sumOver_prod BasisTree.bool B.tree
      (fun (k : Bool × B.tree.Idx) =>
        (delta BasisTree.bool b k.1 * f.mat i k.2) * (if k.1 then B.act2 k.2 j else B.act1 k.2 j))
    refine hsp.trans ?_
    cases b
    · change sumOver B.tree.elems (fun k => (1 * f.mat i k) * B.act1 k j) +
        (sumOver B.tree.elems (fun k => (0 * f.mat i k) * B.act2 k j) + 0) =
        sumOver A.tree.elems (fun k => A.act1 i k * f.mat k j)
      have h1 : ∀ k : B.tree.Idx, (1 * f.mat i k) * B.act1 k j = f.mat i k * B.act1 k j := fun k => by rw [Int.one_mul]
      have hz : ∀ k : B.tree.Idx, (0 * f.mat i k) * B.act2 k j = 0 := fun k => by rw [Int.zero_mul, Int.zero_mul]
      rw [sumOver_congr B.tree.elems h1, sumOver_congr B.tree.elems hz, sumOver_zero, Int.add_zero, Int.add_zero]
      exact (f.comm1 i j).symm
    · change sumOver B.tree.elems (fun k => (0 * f.mat i k) * B.act1 k j) +
        (sumOver B.tree.elems (fun k => (1 * f.mat i k) * B.act2 k j) + 0) =
        sumOver A.tree.elems (fun k => A.act2 i k * f.mat k j)
      have hz : ∀ k : B.tree.Idx, (0 * f.mat i k) * B.act1 k j = 0 := fun k => by rw [Int.zero_mul, Int.zero_mul]
      have h1 : ∀ k : B.tree.Idx, (1 * f.mat i k) * B.act2 k j = f.mat i k * B.act2 k j := fun k => by rw [Int.one_mul]
      rw [sumOver_congr B.tree.elems hz, sumOver_zero, Int.zero_add, Int.add_zero, sumOver_congr B.tree.elems h1]
      exact (f.comm2 i j).symm
  leibniz := fun A B => B2Hom.ext fun ⟨⟨(b : Bool), a⟩, c⟩ ⟨a', c'⟩ => by
    change sumOver (BasisTree.prod BasisTree.bool (BasisTree.prod A.tree B.tree)).elems
        (fun (q : Bool × (A.tree.Idx × B.tree.Idx)) =>
          delta (BasisTree.prod BasisTree.bool (BasisTree.prod A.tree B.tree)) (b, (a, c)) q *
          (if q.1 then
            A.act2 q.2.1 a' * delta B.tree q.2.2 c' + delta A.tree q.2.1 a' * B.act2 q.2.2 c'
          else
            A.act1 q.2.1 a' * delta B.tree q.2.2 c' + delta A.tree q.2.1 a' * B.act1 q.2.2 c')) =
      (if b then A.act2 a a' else A.act1 a a') * delta B.tree c c' +
      sumOver (BasisTree.prod (BasisTree.prod A.tree BasisTree.bool) B.tree).elems
        (fun (p : (A.tree.Idx × Bool) × B.tree.Idx) =>
          (delta (BasisTree.prod A.tree BasisTree.bool) (a, b) p.1 * delta B.tree c p.2) *
          sumOver (BasisTree.prod A.tree (BasisTree.prod BasisTree.bool B.tree)).elems
            (fun (s : A.tree.Idx × (Bool × B.tree.Idx)) =>
              delta (BasisTree.prod A.tree (BasisTree.prod BasisTree.bool B.tree)) (p.1.1, (p.1.2, p.2)) s *
              (delta A.tree s.1 a' * (if s.2.1 then B.act2 s.2.2 c' else B.act1 s.2.2 c'))))
    have hR : ∀ p : (A.tree.Idx × Bool) × B.tree.Idx,
        delta (BasisTree.prod A.tree BasisTree.bool) (a, b) p.1 * delta B.tree c p.2 =
        delta (BasisTree.prod (BasisTree.prod A.tree BasisTree.bool) B.tree) ((a, b), c) p :=
      fun p => (delta_prod (BasisTree.prod A.tree BasisTree.bool) B.tree (a, b) p.1 c p.2).symm
    have hL := sumOver_delta_left_prod BasisTree.bool (BasisTree.prod A.tree B.tree) (b, (a, c))
      (fun (q : Bool × (A.tree.Idx × B.tree.Idx)) => if q.1 then
          A.act2 q.2.1 a' * delta B.tree q.2.2 c' + delta A.tree q.2.1 a' * B.act2 q.2.2 c'
        else
          A.act1 q.2.1 a' * delta B.tree q.2.2 c' + delta A.tree q.2.1 a' * B.act1 q.2.2 c')
    have hR1 := sumOver_congr (BasisTree.prod (BasisTree.prod A.tree BasisTree.bool) B.tree).elems
      (fun (p : (A.tree.Idx × Bool) × B.tree.Idx) =>
        congrArg (· * sumOver (BasisTree.prod A.tree (BasisTree.prod BasisTree.bool B.tree)).elems
          (fun (s : A.tree.Idx × (Bool × B.tree.Idx)) =>
            delta (BasisTree.prod A.tree (BasisTree.prod BasisTree.bool B.tree)) (p.1.1, (p.1.2, p.2)) s *
            (delta A.tree s.1 a' * (if s.2.1 then B.act2 s.2.2 c' else B.act1 s.2.2 c')))) (hR p))
    have hR2 := sumOver_delta_left_prod (BasisTree.prod A.tree BasisTree.bool) B.tree ((a, b), c)
      (fun p => sumOver (BasisTree.prod A.tree (BasisTree.prod BasisTree.bool B.tree)).elems
        (fun (s : A.tree.Idx × (Bool × B.tree.Idx)) =>
          delta (BasisTree.prod A.tree (BasisTree.prod BasisTree.bool B.tree)) (p.1.1, (p.1.2, p.2)) s *
          (delta A.tree s.1 a' * (if s.2.1 then B.act2 s.2.2 c' else B.act1 s.2.2 c'))))
    have hR3 := sumOver_delta_left_prod A.tree (BasisTree.prod BasisTree.bool B.tree) (a, (b, c))
      (fun (s : A.tree.Idx × (Bool × B.tree.Idx)) => delta A.tree s.1 a' * (if s.2.1 then B.act2 s.2.2 c' else B.act1 s.2.2 c'))
    have hM : (if b then
        A.act2 a a' * delta B.tree c c' + delta A.tree a a' * B.act2 c c'
      else
        A.act1 a a' * delta B.tree c c' + delta A.tree a a' * B.act1 c c') =
      (if b then A.act2 a a' else A.act1 a a') * delta B.tree c c' +
      delta A.tree a a' * (if b then B.act2 c c' else B.act1 c c') := by cases b <;> rfl
    exact hL.trans (hM.trans (congrArg ((if b then A.act2 a a' else A.act1 a a') * delta B.tree c c' + ·)
      (hR1.trans (hR2.trans hR3)).symm))

private theorem b2AdjointDeriv_faithful : IsFaithfulDeriv b2AdjointDeriv := by
  intro X h hh
  have hstd := hh b2StdRep
  apply B2Hom.ext
  intro x (b : Bool)
  cases b
  · have h0 := congrArg (fun m : B2Hom (b2TensorObj X b2StdRep) b2StdRep => m.mat (x, false) false) hstd
    change sumOver (BasisTree.prod BasisTree.bool BasisTree.bool).elems
        (fun (p : Bool × Bool) => (h.mat x p.1 * delta BasisTree.bool false p.2) *
          (if p.1 then (if p.2 = true ∧ false = false then (1 : Int) else 0)
           else (if p.2 = false ∧ false = false then (1 : Int) else 0))) = 0 at h0
    have hsp := sumOver_prod BasisTree.bool BasisTree.bool
      (fun (p : Bool × Bool) => (h.mat x p.1 * delta BasisTree.bool false p.2) *
        (if p.1 then (if p.2 = true ∧ false = false then (1 : Int) else 0)
         else (if p.2 = false ∧ false = false then (1 : Int) else 0)))
    have h0' := hsp.symm.trans h0
    change ((h.mat x false * 1) * 1 + ((h.mat x false * 0) * 0 + 0)) +
      (((h.mat x true * 1) * 0 + ((h.mat x true * 0) * 1 + 0)) + 0) = 0 at h0'
    change h.mat x false = 0
    omega
  · have h1 := congrArg (fun m : B2Hom (b2TensorObj X b2StdRep) b2StdRep => m.mat (x, true) false) hstd
    change sumOver (BasisTree.prod BasisTree.bool BasisTree.bool).elems
        (fun (p : Bool × Bool) => (h.mat x p.1 * delta BasisTree.bool true p.2) *
          (if p.1 then (if p.2 = true ∧ false = false then (1 : Int) else 0)
           else (if p.2 = false ∧ false = false then (1 : Int) else 0))) = 0 at h1
    have hsp := sumOver_prod BasisTree.bool BasisTree.bool
      (fun (p : Bool × Bool) => (h.mat x p.1 * delta BasisTree.bool true p.2) *
        (if p.1 then (if p.2 = true ∧ false = false then (1 : Int) else 0)
         else (if p.2 = false ∧ false = false then (1 : Int) else 0)))
    have h1' := hsp.symm.trans h1
    change ((h.mat x false * 0) * 1 + ((h.mat x false * 1) * 0 + 0)) +
      (((h.mat x true * 0) * 0 + ((h.mat x true * 1) * 1 + 0)) + 0) = 0 at h1'
    change h.mat x true = 0
    omega

private theorem b2AdjointDeriv_nonzero : b2AdjointDeriv.app b2Adjoint ≠ b2RepCat.zero := by
  intro h
  have h0 := congrArg (fun m : B2Hom (b2TensorObj b2Adjoint b2Adjoint) b2Adjoint =>
    m.mat (false, true) true) h
  change (if (false : Bool) then b2Adjoint.act2 true true else b2Adjoint.act1 true true) = 0 at h0
  simp [b2Adjoint] at h0

private theorem b2LeftUnitor_not_deriv : ¬ IsTensorDerivation (leftUnitorNat b2RepCat) := by
  intro hleib
  let δ : TensorDeriv b2RepCat b2RepCat.unit := ⟨leftUnitorNat b2RepCat, hleib⟩
  have hz : b2RepCat.leftUnitor b2RepCat.unit = b2RepCat.zero := deriv_unit_eq_zero b2RepCat b2RepCat.unit δ
  have h0 := congrArg (fun m : B2Hom (b2TensorObj b2Unit b2Unit) b2Unit => m.mat ((), ()) ()) hz
  change delta BasisTree.unit () () = 0 at h0
  rw [delta_unit_self] at h0
  omega

end OMA.P_mo_342027

theorem OMA.solution : type_of% @OMA.S_mo_342027.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C g η
    exact ⟨OMA.P_mo_342027.deriv_unit_eq_zero C g η,
           OMA.P_mo_342027.deriv_lie_action C g η,
           OMA.P_mo_342027.deriv_jacobi C g η,
           OMA.P_mo_342027.deriv_sym_bracket_annihilates C g η⟩
  · intro C g η hfaith
    exact ⟨OMA.P_mo_342027.faithful_deriv_antisym C g η hfaith,
           OMA.P_mo_342027.deriv_jacobi C g η⟩
  · intro C g₁ g₂ η₁ η₂ h1 h2
    exact OMA.P_mo_342027.universal_deriv_iso C g₁ g₂ η₁ η₂ h1 h2
  · intro C X Y f δ₁ δ₂
    exact ⟨⟨OMA.P_mo_342027.zeroDeriv C X, fun _ => rfl⟩,
           ⟨OMA.P_mo_342027.addDeriv C X δ₁ δ₂, fun _ => rfl⟩,
           ⟨OMA.P_mo_342027.negDeriv C X δ₁, fun _ => rfl⟩,
           ⟨OMA.P_mo_342027.pullbackDeriv C f δ₁, fun _ => rfl⟩⟩
  · exact ⟨OMA.P_mo_342027.b2RepCat, rfl,
           ⟨OMA.P_mo_342027.b2Adjoint, OMA.P_mo_342027.b2AdjointDeriv,
            OMA.P_mo_342027.b2AdjointDeriv_faithful,
            OMA.P_mo_342027.b2AdjointDeriv_nonzero,
            OMA.P_mo_342027.faithful_deriv_antisym _ _ _ OMA.P_mo_342027.b2AdjointDeriv_faithful,
            OMA.P_mo_342027.deriv_jacobi _ _ _⟩,
           OMA.P_mo_342027.b2LeftUnitor_not_deriv⟩
