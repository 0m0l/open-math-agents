import OMAStatements.S_mo_219524

namespace OMA.P_mo_219524

open OMA.S_mo_219524

/-! ### Part 0: Non-Triviality Witness for `ClosedSymMonCat` -/

private def boolMonCat : ClosedSymMonCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun g f => g && f
  id_comp := by intro _ _ f; cases f <;> rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  comp_assoc := by intro _ _ _ _ h g f; cases h <;> cases g <;> cases f <;> rfl
  tensorObj := fun _ _ => ()
  tensorMap := fun f g => f && g
  tensor_id := by intro _ _; rfl
  tensor_comp := by intro _ _ _ _ _ _ g₁ f₁ g₂ f₂; cases g₁ <;> cases f₁ <;> cases g₂ <;> cases f₂ <;> rfl
  unit := ()
  assoc := fun _ _ _ => ⟨true, true, rfl, rfl⟩
  assoc_nat := by intro _ _ _ _ _ _ f₁ f₂ f₃; cases f₁ <;> cases f₂ <;> cases f₃ <;> rfl
  leftUnitor := fun _ => ⟨true, true, rfl, rfl⟩
  leftUnitor_nat := by intro _ _ f; cases f <;> rfl
  rightUnitor := fun _ => ⟨true, true, rfl, rfl⟩
  rightUnitor_nat := by intro _ _ f; cases f <;> rfl
  pentagon := by intro _ _ _ _; rfl
  triangle := by intro _ _; rfl
  braiding := fun _ _ => ⟨true, true, rfl, rfl⟩
  braiding_nat := by intro _ _ _ _ f₁ f₂; cases f₁ <;> cases f₂ <;> rfl
  braiding_symm := by intro _ _; rfl
  ihom := fun _ _ => ()
  ev := fun _ _ => true
  curry := fun f => f
  ev_curry := by intro _ _ _ f; cases f <;> rfl
  curry_ev := by intro _ _ _ g; cases g <;> rfl

private def boolIdFunctor : StrongSymMonFunctor boolMonCat boolMonCat where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  eps := ⟨true, true, rfl, rfl⟩
  mu := fun _ _ => ⟨true, true, rfl, rfl⟩
  mu_nat := by intro _ _ _ _ f₁ f₂; cases f₁ <;> cases f₂ <;> rfl
  mu_assoc := by intro _ _ _; rfl
  mu_leftUnitor := by intro _; rfl
  mu_rightUnitor := by intro _; rfl
  mu_braiding := by intro _ _; rfl

private lemma part0_nontrivial :
    ∃ (C D : ClosedSymMonCat) (N : StrongSymMonFunctor C D) (X : C.Obj),
      Nonempty (IsDualizable C X) ∧ ∃ (f g : D.Hom (N.obj X) (N.obj X)), f ≠ g :=
  ⟨boolMonCat, boolMonCat, boolIdFunctor, (),
    ⟨⟨(), true, true, rfl, rfl⟩⟩, ⟨true, false, fun h => Bool.noConfusion h⟩⟩

/-! ### Part 1: `hhrPhi` is an Isomorphism for Strongly Dualizable `X` -/

private lemma isIso_comp {C : ClosedSymMonCat} {X Y Z : C.Obj}
    {g : C.Hom Y Z} {f : C.Hom X Y} (hg : IsIso C g) (hf : IsIso C f) :
    IsIso C (C.comp g f) := by
  rcases hg with ⟨g', hgg1, hgg2⟩
  rcases hf with ⟨f', hff1, hff2⟩
  refine ⟨C.comp f' g', ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc g' g f, hgg1, C.id_comp, hff1]
  · rw [C.comp_assoc, ← C.comp_assoc f f' g', hff2, C.id_comp, hgg2]

private lemma isIso_map {C D : ClosedSymMonCat} (N : StrongSymMonFunctor C D)
    {X Y : C.Obj} {f : C.Hom X Y} (hf : IsIso C f) : IsIso D (N.map f) := by
  rcases hf with ⟨g, h1, h2⟩
  exact ⟨N.map g, by rw [← N.map_comp, h1, N.map_id], by rw [← N.map_comp, h2, N.map_id]⟩

private lemma assoc_inv_nat (C : ClosedSymMonCat) {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃) :
    C.comp (C.assoc Y₁ Y₂ Y₃).inv (C.tensorMap f₁ (C.tensorMap f₂ f₃)) =
    C.comp (C.tensorMap (C.tensorMap f₁ f₂) f₃) (C.assoc X₁ X₂ X₃).inv := by
  have h := C.assoc_nat f₁ f₂ f₃
  have h1 := congrArg (fun k => C.comp (C.assoc Y₁ Y₂ Y₃).inv (C.comp k (C.assoc X₁ X₂ X₃).inv)) h
  simp only [C.comp_assoc] at h1
  rw [← C.comp_assoc (C.assoc Y₁ Y₂ Y₃).inv (C.assoc Y₁ Y₂ Y₃).hom, (C.assoc Y₁ Y₂ Y₃).inv_hom,
      C.id_comp, (C.assoc X₁ X₂ X₃).hom_inv, C.comp_id] at h1
  exact h1.symm

private lemma leftUnitor_inv_nat (C : ClosedSymMonCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.leftUnitor Y).inv f = C.comp (C.tensorMap (C.id C.unit) f) (C.leftUnitor X).inv := by
  have h := C.leftUnitor_nat f
  have h1 := congrArg (fun k => C.comp (C.leftUnitor Y).inv (C.comp k (C.leftUnitor X).inv)) h
  simp only [C.comp_assoc] at h1
  rw [← C.comp_assoc (C.leftUnitor Y).inv (C.leftUnitor Y).hom, (C.leftUnitor Y).inv_hom,
      C.id_comp, (C.leftUnitor X).hom_inv, C.comp_id] at h1
  exact h1.symm

private lemma rightUnitor_inv_nat (C : ClosedSymMonCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.rightUnitor Y).inv f = C.comp (C.tensorMap f (C.id C.unit)) (C.rightUnitor X).inv := by
  have h := C.rightUnitor_nat f
  have h1 := congrArg (fun k => C.comp (C.rightUnitor Y).inv (C.comp k (C.rightUnitor X).inv)) h
  simp only [C.comp_assoc] at h1
  rw [← C.comp_assoc (C.rightUnitor Y).inv (C.rightUnitor Y).hom, (C.rightUnitor Y).inv_hom,
      C.id_comp, (C.rightUnitor X).hom_inv, C.comp_id] at h1
  exact h1.symm

private lemma cancel_right_unit (C : ClosedSymMonCat) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.tensorMap f (C.id C.unit) = C.tensorMap g (C.id C.unit)) : f = g := by
  have h1 := congrArg (fun k => C.comp (C.rightUnitor Y).hom (C.comp k (C.rightUnitor X).inv)) h
  rw [← C.comp_assoc (C.rightUnitor Y).hom, C.rightUnitor_nat f, C.comp_assoc f,
      (C.rightUnitor X).hom_inv, C.comp_id] at h1
  rw [← C.comp_assoc (C.rightUnitor Y).hom, C.rightUnitor_nat g, C.comp_assoc g,
      (C.rightUnitor X).hom_inv, C.comp_id] at h1
  exact h1

private lemma cancel_left_unit (C : ClosedSymMonCat) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.tensorMap (C.id C.unit) f = C.tensorMap (C.id C.unit) g) : f = g := by
  have h1 := congrArg (fun k => C.comp (C.leftUnitor Y).hom (C.comp k (C.leftUnitor X).inv)) h
  rw [← C.comp_assoc (C.leftUnitor Y).hom, C.leftUnitor_nat f, C.comp_assoc f,
      (C.leftUnitor X).hom_inv, C.comp_id] at h1
  rw [← C.comp_assoc (C.leftUnitor Y).hom, C.leftUnitor_nat g, C.comp_assoc g,
      (C.leftUnitor X).hom_inv, C.comp_id] at h1
  exact h1

/-- Kelly's lemma: `r_{A ⊗ B} = (id_A ⊗ r_B) ∘ α_{A, B, 1}`. -/
private lemma rightUnitor_tensor (C : ClosedSymMonCat) (A B : C.Obj) :
    C.comp (C.tensorMap (C.id A) (C.rightUnitor B).hom) (C.assoc A B C.unit).hom =
    (C.rightUnitor (C.tensorObj A B)).hom := by
  apply cancel_right_unit C
  have hp := C.pentagon A B C.unit C.unit
  have h1 := congrArg (fun k => C.comp (C.tensorMap (C.id A) (C.tensorMap (C.id B) (C.leftUnitor C.unit).hom)) k) hp
  -- Simplify LHS of h1: `α_{A, B, 1} ∘ (r_{A⊗B} ⊗ id_1)`
  rw [← C.comp_assoc (C.tensorMap (C.id A) (C.tensorMap (C.id B) (C.leftUnitor C.unit).hom)),
      ← C.assoc_nat (C.id A) (C.id B) (C.leftUnitor C.unit).hom, C.tensor_id,
      C.comp_assoc (C.assoc A B C.unit).hom, C.triangle (C.tensorObj A B) C.unit] at h1
  -- Simplify RHS of h1: `α_{A, B, 1} ∘ (((id_A ⊗ r_B) ∘ α_{A, B, 1}) ⊗ id_1)`
  rw [← C.comp_assoc (C.tensorMap (C.id A) (C.tensorMap (C.id B) (C.leftUnitor C.unit).hom)),
      ← C.tensor_comp, C.id_comp, C.triangle B C.unit] at h1
  rw [← C.comp_assoc (C.tensorMap (C.id A) (C.tensorMap (C.rightUnitor B).hom (C.id C.unit))),
      ← C.assoc_nat (C.id A) (C.rightUnitor B).hom (C.id C.unit)] at h1
  rw [C.comp_assoc (C.assoc A B C.unit).hom, ← C.tensor_comp, C.id_comp] at h1
  -- Cancel `α_{A, B, 1}` on the left
  have h2 := congrArg (C.comp (C.assoc A B C.unit).inv) h1
  rw [← C.comp_assoc, (C.assoc A B C.unit).inv_hom, C.id_comp,
      ← C.comp_assoc, (C.assoc A B C.unit).inv_hom, C.id_comp] at h2
  exact h2.symm

/-- Canonical map `F(X, E) → E ⊗ X*` when `X` is dualizable. -/
private def ihomToTensor (C : ClosedSymMonCat) {X : C.Obj} (d : IsDualizable C X) (E : C.Obj) :
    C.Hom (C.ihom X E) (C.tensorObj E d.dual) :=
  C.comp (C.tensorMap (C.ev X E) (C.id d.dual))
    (C.comp (C.assoc (C.ihom X E) X d.dual).inv
      (C.comp (C.tensorMap (C.id (C.ihom X E)) d.coev) (C.rightUnitor (C.ihom X E)).inv))

/-- Canonical map `E ⊗ X* → F(X, E)` when `X` is dualizable. -/
private def tensorToIhom (C : ClosedSymMonCat) {X : C.Obj} (d : IsDualizable C X) (E : C.Obj) :
    C.Hom (C.tensorObj E d.dual) (C.ihom X E) :=
  C.curry (C.comp (C.rightUnitor E).hom
    (C.comp (C.tensorMap (C.id E) d.eval) (C.assoc E d.dual X).hom))

private lemma ev_tensorToIhom_ihomToTensor (C : ClosedSymMonCat) {X : C.Obj} (d : IsDualizable C X) (E : C.Obj) :
    C.comp (C.rightUnitor E).hom
      (C.comp (C.tensorMap (C.id E) d.eval)
        (C.comp (C.assoc E d.dual X).hom (C.tensorMap (ihomToTensor C d E) (C.id X)))) =
    C.ev X E := by
  dsimp only [ihomToTensor]
  have hsplit : C.tensorMap (C.comp (C.tensorMap (C.ev X E) (C.id d.dual))
      (C.comp (C.assoc (C.ihom X E) X d.dual).inv
        (C.comp (C.tensorMap (C.id (C.ihom X E)) d.coev) (C.rightUnitor (C.ihom X E)).inv))) (C.id X) =
    C.comp (C.tensorMap (C.tensorMap (C.ev X E) (C.id d.dual)) (C.id X))
      (C.comp (C.tensorMap (C.assoc (C.ihom X E) X d.dual).inv (C.id X))
        (C.comp (C.tensorMap (C.tensorMap (C.id (C.ihom X E)) d.coev) (C.id X))
          (C.tensorMap (C.rightUnitor (C.ihom X E)).inv (C.id X)))) := by
    rw [← C.tensor_comp, ← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp, C.id_comp]
  rw [hsplit]
  rw [← C.comp_assoc (C.assoc E d.dual X).hom, C.assoc_nat]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorMap (C.id E) d.eval) (C.tensorMap (C.ev X E) _)]
  rw [← C.tensor_comp, C.id_comp, C.tensor_id, C.comp_id]
  rw [← C.comp_id (C.ev X E), ← C.id_comp d.eval, C.tensor_comp]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.rightUnitor E).hom, C.rightUnitor_nat (C.ev X E)]
  simp only [C.comp_assoc]
  suffices hmid : C.comp (C.rightUnitor (C.tensorObj (C.ihom X E) X)).hom
      (C.comp (C.tensorMap (C.id (C.tensorObj (C.ihom X E) X)) d.eval)
        (C.comp (C.assoc (C.tensorObj (C.ihom X E) X) d.dual X).hom
          (C.comp (C.tensorMap (C.assoc (C.ihom X E) X d.dual).inv (C.id X))
            (C.comp (C.tensorMap (C.tensorMap (C.id (C.ihom X E)) d.coev) (C.id X))
              (C.tensorMap (C.rightUnitor (C.ihom X E)).inv (C.id X)))))) =
      C.id (C.tensorObj (C.ihom X E) X) by
    rw [hmid, C.comp_id]
  let Z := C.ihom X E
  have hpent : C.comp (C.assoc (C.tensorObj Z X) d.dual X).hom (C.tensorMap (C.assoc Z X d.dual).inv (C.id X)) =
      C.comp (C.assoc Z X (C.tensorObj d.dual X)).inv
        (C.comp (C.tensorMap (C.id Z) (C.assoc X d.dual X).hom) (C.assoc Z (C.tensorObj X d.dual) X).hom) := by
    have hp := C.pentagon Z X d.dual X
    have h1 := congrArg (fun k => C.comp (C.assoc Z X (C.tensorObj d.dual X)).inv (C.comp k (C.tensorMap (C.assoc Z X d.dual).inv (C.id X)))) hp
    simp only [C.comp_assoc] at h1
    rw [← C.comp_assoc (C.assoc Z X (C.tensorObj d.dual X)).inv (C.assoc Z X (C.tensorObj d.dual X)).hom,
        (C.assoc Z X (C.tensorObj d.dual X)).inv_hom, C.id_comp,
        ← C.tensor_comp, (C.assoc Z X d.dual).hom_inv, C.id_comp, C.tensor_id, C.comp_id] at h1
    exact h1
  rw [← C.comp_assoc (C.assoc (C.tensorObj Z X) d.dual X).hom, hpent]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorMap (C.id (C.tensorObj Z X)) d.eval), ← C.tensor_id Z X]
  rw [← assoc_inv_nat C (C.id Z) (C.id X) d.eval]
  simp only [C.comp_assoc]
  have hr : C.comp (C.rightUnitor (C.tensorObj Z X)).hom (C.assoc Z X C.unit).inv =
      C.tensorMap (C.id Z) (C.rightUnitor X).hom := by
    rw [← rightUnitor_tensor C Z X, C.comp_assoc, (C.assoc Z X C.unit).hom_inv, C.comp_id]
  rw [← C.comp_assoc (C.rightUnitor (C.tensorObj Z X)).hom, hr]
  rw [← C.comp_assoc (C.assoc Z (C.tensorObj X d.dual) X).hom,
      C.assoc_nat (C.id Z) d.coev (C.id X)]
  have htri : C.comp (C.assoc Z C.unit X).hom (C.tensorMap (C.rightUnitor Z).inv (C.id X)) =
      C.tensorMap (C.id Z) (C.leftUnitor X).inv := by
    have h2 := congrArg (fun k => C.comp (C.tensorMap (C.id Z) (C.leftUnitor X).inv)
        (C.comp k (C.tensorMap (C.rightUnitor Z).inv (C.id X)))) (C.triangle Z X)
    rw [← C.comp_assoc (C.tensorMap (C.id Z) (C.leftUnitor X).inv),
        ← C.comp_assoc (C.tensorMap (C.id Z) (C.leftUnitor X).inv),
        ← C.tensor_comp, C.id_comp, (C.leftUnitor X).inv_hom, C.tensor_id, C.id_comp] at h2
    rw [← C.tensor_comp, (C.rightUnitor Z).hom_inv, C.id_comp, C.tensor_id, C.comp_id] at h2
    exact h2
  rw [C.comp_assoc (C.tensorMap (C.id Z) (C.tensorMap d.coev (C.id X))), htri]
  -- Collapse all `C.tensorMap (C.id Z) _` into one using `d.zig`!
  rw [← C.tensor_comp, C.id_comp, ← C.tensor_comp, C.id_comp,
      ← C.tensor_comp, C.id_comp, ← C.tensor_comp, C.id_comp, d.zig, C.tensor_id]

private lemma tensorToIhom_ihomToTensor (C : ClosedSymMonCat) {X : C.Obj} (d : IsDualizable C X) (E : C.Obj) :
    C.comp (tensorToIhom C d E) (ihomToTensor C d E) = C.id (C.ihom X E) := by
  have hcur : C.comp (tensorToIhom C d E) (ihomToTensor C d E) =
      C.curry (C.comp (C.ev X E) (C.tensorMap (C.comp (tensorToIhom C d E) (ihomToTensor C d E)) (C.id X))) :=
    (C.curry_ev _).symm
  rw [hcur, ← C.id_comp (C.id X), C.tensor_comp, ← C.comp_assoc]
  dsimp only [tensorToIhom]
  rw [C.ev_curry, C.comp_assoc, C.comp_assoc, ev_tensorToIhom_ihomToTensor C d E]
  have h1 : C.ev X E = C.comp (C.ev X E) (C.tensorMap (C.id (C.ihom X E)) (C.id X)) := by
    rw [C.tensor_id, C.comp_id]
  rw [h1, C.curry_ev]

private lemma ihomToTensor_tensorToIhom (C : ClosedSymMonCat) {X : C.Obj} (d : IsDualizable C X) (E : C.Obj) :
    C.comp (ihomToTensor C d E) (tensorToIhom C d E) = C.id (C.tensorObj E d.dual) := by
  dsimp only [ihomToTensor]
  rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, rightUnitor_inv_nat]
  rw [← C.comp_assoc (C.tensorMap (C.id (C.ihom X E)) d.coev), ← C.tensor_comp,
      C.id_comp, C.comp_id, ← C.comp_id (tensorToIhom C d E), ← C.id_comp d.coev, C.tensor_comp]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.assoc (C.ihom X E) X d.dual).inv, ← C.tensor_id X d.dual, assoc_inv_nat]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorMap (C.ev X E) (C.id d.dual)) (C.tensorMap (C.tensorMap (tensorToIhom C d E) (C.id X)) (C.id d.dual)),
      ← C.tensor_comp, C.id_comp]
  dsimp only [tensorToIhom]
  rw [C.ev_curry]
  -- Now we have:
  -- ((r_E ∘ (id_E ⊗ eval) ∘ α_{E, X*, X}) ⊗ id_{X*}) ∘ α_{E⊗X*, X, X*}⁻¹ ∘ (id_{E⊗X*} ⊗ coev) ∘ r_{E⊗X*}⁻¹ = id_{E⊗X*}
  have hsplit : C.tensorMap (C.comp (C.rightUnitor E).hom
      (C.comp (C.tensorMap (C.id E) d.eval) (C.assoc E d.dual X).hom)) (C.id d.dual) =
    C.comp (C.tensorMap (C.rightUnitor E).hom (C.id d.dual))
      (C.comp (C.tensorMap (C.tensorMap (C.id E) d.eval) (C.id d.dual))
        (C.tensorMap (C.assoc E d.dual X).hom (C.id d.dual))) := by
    rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
  rw [hsplit]
  -- Use `pentagon`: `(α_{E, X*, X} ⊗ id_{X*}) ∘ α_{E⊗X*, X, X*}⁻¹ = α_{E, X*⊗X, X*}⁻¹ ∘ (id_E ⊗ α_{X*, X, X*}⁻¹) ∘ α_{E, X*, X⊗X*}`
  have hpent : C.comp (C.tensorMap (C.assoc E d.dual X).hom (C.id d.dual)) (C.assoc (C.tensorObj E d.dual) X d.dual).inv =
      C.comp (C.assoc E (C.tensorObj d.dual X) d.dual).inv
        (C.comp (C.tensorMap (C.id E) (C.assoc d.dual X d.dual).inv) (C.assoc E d.dual (C.tensorObj X d.dual)).hom) := by
    have hp := C.pentagon E d.dual X d.dual
    have h1 := congrArg (fun k => C.comp (C.assoc E (C.tensorObj d.dual X) d.dual).inv
        (C.comp (C.tensorMap (C.id E) (C.assoc d.dual X d.dual).inv)
          (C.comp k (C.assoc (C.tensorObj E d.dual) X d.dual).inv))) hp
    simp only [C.comp_assoc] at h1
    rw [(C.assoc (C.tensorObj E d.dual) X d.dual).hom_inv, C.comp_id] at h1
    rw [← C.comp_assoc (C.tensorMap (C.id E) (C.assoc d.dual X d.dual).inv),
        ← C.tensor_comp, C.id_comp, (C.assoc d.dual X d.dual).inv_hom, C.tensor_id, C.id_comp] at h1
    rw [← C.comp_assoc (C.assoc E (C.tensorObj d.dual X) d.dual).inv (C.assoc E (C.tensorObj d.dual X) d.dual).hom,
        (C.assoc E (C.tensorObj d.dual X) d.dual).inv_hom, C.id_comp] at h1
    exact h1.symm
  rw [C.comp_assoc (C.tensorMap (C.rightUnitor E).hom (C.id d.dual)),
      C.comp_assoc (C.tensorMap (C.tensorMap (C.id E) d.eval) (C.id d.dual)),
      ← C.comp_assoc (C.tensorMap (C.assoc E d.dual X).hom (C.id d.dual)), hpent]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorMap (C.tensorMap (C.id E) d.eval) (C.id d.dual)),
      ← assoc_inv_nat C (C.id E) d.eval (C.id d.dual)]
  -- `(r_E ⊗ id_{X*}) ∘ α_{E, 1, X*}⁻¹ = id_E ⊗ l_{X*}` (from `C.triangle E d.dual`!)
  have htri : C.comp (C.tensorMap (C.rightUnitor E).hom (C.id d.dual)) (C.assoc E C.unit d.dual).inv =
      C.tensorMap (C.id E) (C.leftUnitor d.dual).hom := by
    rw [← C.triangle E d.dual, C.comp_assoc, (C.assoc E C.unit d.dual).hom_inv, C.comp_id]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorMap (C.rightUnitor E).hom (C.id d.dual)), htri]
  -- Naturality of `α_{E, X*, X⊗X*}` past `id_{E⊗X*} ⊗ coev`
  rw [← C.comp_assoc (C.assoc E d.dual (C.tensorObj X d.dual)).hom,
      ← C.tensor_id E d.dual, C.assoc_nat (C.id E) (C.id d.dual) d.coev]
  -- `α_{E, X*, 1} ∘ r_{E⊗X*}⁻¹ = id_E ⊗ r_{X*}⁻¹` (from `rightUnitor_tensor`!)
  have hr : C.comp (C.assoc E d.dual C.unit).hom (C.rightUnitor (C.tensorObj E d.dual)).inv =
      C.tensorMap (C.id E) (C.rightUnitor d.dual).inv := by
    have h1 := congrArg (fun k => C.comp (C.tensorMap (C.id E) (C.rightUnitor d.dual).inv)
        (C.comp k (C.rightUnitor (C.tensorObj E d.dual)).inv)) (rightUnitor_tensor C E d.dual)
    rw [← C.comp_assoc (C.tensorMap (C.id E) (C.rightUnitor d.dual).inv),
        ← C.comp_assoc (C.tensorMap (C.id E) (C.rightUnitor d.dual).inv),
        ← C.tensor_comp, C.id_comp, (C.rightUnitor d.dual).inv_hom, C.tensor_id, C.id_comp] at h1
    rw [(C.rightUnitor (C.tensorObj E d.dual)).hom_inv, C.comp_id] at h1
    exact h1
  rw [C.comp_assoc (C.tensorMap (C.id E) (C.tensorMap (C.id d.dual) d.coev)), hr]
  -- Collapse all `C.tensorMap (C.id E) _` using `d.zag`!
  rw [← C.tensor_comp, C.id_comp, ← C.tensor_comp, C.id_comp,
      ← C.tensor_comp, C.id_comp, ← C.tensor_comp, C.id_comp, d.zag, C.tensor_id]

private lemma isIso_ihomToTensor (C : ClosedSymMonCat) {X : C.Obj} (d : IsDualizable C X) (E : C.Obj) :
    IsIso C (ihomToTensor C d E) :=
  ⟨tensorToIhom C d E, tensorToIhom_ihomToTensor C d E, ihomToTensor_tensorToIhom C d E⟩

private lemma isIso_tensorToIhom (C : ClosedSymMonCat) {X : C.Obj} (d : IsDualizable C X) (E : C.Obj) :
    IsIso C (tensorToIhom C d E) :=
  ⟨ihomToTensor C d E, ihomToTensor_tensorToIhom C d E, tensorToIhom_ihomToTensor C d E⟩

/-- Strong symmetric monoidal functors preserve dualizability. -/
private def mapDualizable (C D : ClosedSymMonCat) (N : StrongSymMonFunctor C D)
    {X : C.Obj} (d : IsDualizable C X) : IsDualizable D (N.obj X) where
  dual := N.obj d.dual
  coev := D.comp (N.mu X d.dual).inv (D.comp (N.map d.coev) N.eps.hom)
  eval := D.comp N.eps.inv (D.comp (N.map d.eval) (N.mu d.dual X).hom)
  zig := by
    -- Express `r_{N(X)}`, `l_{N(X)}⁻¹`, `α_{N(X), N(X*), N(X)}` via `N.mu` and `N.eps`
    have hl_inv : (D.leftUnitor (N.obj X)).inv =
        D.comp (D.tensorMap N.eps.inv (D.id (N.obj X)))
          (D.comp (N.mu C.unit X).inv (N.map (C.leftUnitor X).inv)) := by
      have h := N.mu_leftUnitor X
      have h1 := congrArg (fun k => D.comp (D.tensorMap N.eps.inv (D.id (N.obj X)))
          (D.comp (N.mu C.unit X).inv (D.comp (N.map (C.leftUnitor X).inv) (D.comp k (D.leftUnitor (N.obj X)).inv)))) h
      simp only [D.comp_assoc] at h1
      rw [← D.comp_assoc (N.map (C.leftUnitor X).inv) (N.map (C.leftUnitor X).hom),
          ← N.map_comp, (C.leftUnitor X).inv_hom, N.map_id, D.id_comp] at h1
      rw [← D.comp_assoc (N.mu C.unit X).inv (N.mu C.unit X).hom, (N.mu C.unit X).inv_hom, D.id_comp] at h1
      rw [← D.comp_assoc (D.tensorMap N.eps.inv (D.id (N.obj X))), ← D.tensor_comp,
          N.eps.inv_hom, D.id_comp, D.tensor_id, D.id_comp] at h1
      rw [(D.leftUnitor (N.obj X)).hom_inv, D.comp_id] at h1
      exact h1
    rw [← N.mu_rightUnitor X, hl_inv]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (D.tensorMap (D.comp (N.mu X d.dual).inv (D.comp (N.map d.coev) N.eps.hom)) (D.id (N.obj X)))]
    rw [← D.tensor_comp, D.id_comp, D.comp_assoc (N.mu X d.dual).inv, D.comp_assoc (N.map d.coev),
        N.eps.hom_inv, D.comp_id]
    rw [← D.comp_assoc (D.tensorMap (D.id (N.obj X)) N.eps.hom) (D.tensorMap (D.id (N.obj X)) _)]
    rw [← D.tensor_comp, D.id_comp, ← D.comp_assoc N.eps.hom N.eps.inv, N.eps.hom_inv, D.id_comp]
    have hsplit1 : D.tensorMap (D.comp (N.mu X d.dual).inv (N.map d.coev)) (D.id (N.obj X)) =
        D.comp (D.tensorMap (N.mu X d.dual).inv (D.id (N.obj X))) (D.tensorMap (N.map d.coev) (D.id (N.obj X))) := by
      rw [← D.tensor_comp, D.id_comp]
    have hsplit2 : D.tensorMap (D.id (N.obj X)) (D.comp (N.map d.eval) (N.mu d.dual X).hom) =
        D.comp (D.tensorMap (D.id (N.obj X)) (N.map d.eval)) (D.tensorMap (D.id (N.obj X)) (N.mu d.dual X).hom) := by
      rw [← D.tensor_comp, D.id_comp]
    rw [hsplit1, hsplit2]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (N.mu X C.unit).hom, ← N.map_id X, N.mu_nat (C.id X) d.eval]
    -- Use `mu_assoc` on `μ_{X, X*⊗X} ∘ (id ⊗ μ_{X*, X}) ∘ α ∘ (μ_{X, X*}⁻¹ ⊗ id)`
    have hassoc : D.comp (N.mu X (C.tensorObj d.dual X)).hom
        (D.comp (D.tensorMap (D.id (N.obj X)) (N.mu d.dual X).hom)
          (D.comp (D.assoc (N.obj X) (N.obj d.dual) (N.obj X)).hom
            (D.tensorMap (N.mu X d.dual).inv (D.id (N.obj X))))) =
        D.comp (N.map (C.assoc X d.dual X).hom) (N.mu (C.tensorObj X d.dual) X).hom := by
      have h := N.mu_assoc X d.dual X
      have h1 := congrArg (fun k => D.comp k (D.tensorMap (N.mu X d.dual).inv (D.id (N.obj X)))) h
      rw [D.comp_assoc (N.map (C.assoc X d.dual X).hom), D.comp_assoc (N.mu (C.tensorObj X d.dual) X).hom,
          ← D.tensor_comp, (N.mu X d.dual).hom_inv, D.id_comp, D.tensor_id, D.comp_id] at h1
      rw [D.comp_assoc (N.mu X (C.tensorObj d.dual X)).hom,
          D.comp_assoc (D.tensorMap (D.id (N.obj X)) (N.mu d.dual X).hom)] at h1
      exact h1.symm
    rw [D.comp_assoc (N.map (C.tensorMap (C.id X) d.eval)), N.map_id X]
    rw [← D.comp_assoc (D.assoc (N.obj X) (N.obj d.dual) (N.obj X)).hom (D.tensorMap (N.mu X d.dual).inv (D.id (N.obj X))),
        ← D.comp_assoc (D.tensorMap (D.id (N.obj X)) (N.mu d.dual X).hom),
        ← D.comp_assoc (N.mu X (C.tensorObj d.dual X)).hom, hassoc]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (N.mu (C.tensorObj X d.dual) X).hom,
        ← N.map_id X, N.mu_nat d.coev (C.id X)]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (N.mu C.unit X).hom (N.mu C.unit X).inv,
        (N.mu C.unit X).hom_inv, D.id_comp]
    rw [← N.map_comp, ← N.map_comp, ← N.map_comp, ← N.map_comp, d.zig, N.map_id]
  zag := by
    have hr_inv : (D.rightUnitor (N.obj d.dual)).inv =
        D.comp (D.tensorMap (D.id (N.obj d.dual)) N.eps.inv)
          (D.comp (N.mu d.dual C.unit).inv (N.map (C.rightUnitor d.dual).inv)) := by
      have h := N.mu_rightUnitor d.dual
      have h1 := congrArg (fun k => D.comp (D.tensorMap (D.id (N.obj d.dual)) N.eps.inv)
          (D.comp (N.mu d.dual C.unit).inv (D.comp (N.map (C.rightUnitor d.dual).inv) (D.comp k (D.rightUnitor (N.obj d.dual)).inv)))) h
      simp only [D.comp_assoc] at h1
      rw [← D.comp_assoc (N.map (C.rightUnitor d.dual).inv) (N.map (C.rightUnitor d.dual).hom),
          ← N.map_comp, (C.rightUnitor d.dual).inv_hom, N.map_id, D.id_comp] at h1
      rw [← D.comp_assoc (N.mu d.dual C.unit).inv (N.mu d.dual C.unit).hom, (N.mu d.dual C.unit).inv_hom, D.id_comp] at h1
      rw [← D.comp_assoc (D.tensorMap (D.id (N.obj d.dual)) N.eps.inv), ← D.tensor_comp,
          D.id_comp, N.eps.inv_hom, D.tensor_id, D.id_comp] at h1
      rw [(D.rightUnitor (N.obj d.dual)).hom_inv, D.comp_id] at h1
      exact h1
    rw [← N.mu_leftUnitor d.dual, hr_inv]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (D.tensorMap (D.id (N.obj d.dual)) (D.comp (N.mu X d.dual).inv (D.comp (N.map d.coev) N.eps.hom)))]
    rw [← D.tensor_comp, D.id_comp, D.comp_assoc (N.mu X d.dual).inv, D.comp_assoc (N.map d.coev),
        N.eps.hom_inv, D.comp_id]
    rw [← D.comp_assoc (D.tensorMap N.eps.hom (D.id (N.obj d.dual))) (D.tensorMap _ (D.id (N.obj d.dual)))]
    rw [← D.tensor_comp, D.id_comp, ← D.comp_assoc N.eps.hom N.eps.inv, N.eps.hom_inv, D.id_comp]
    have hsplit1 : D.tensorMap (D.id (N.obj d.dual)) (D.comp (N.mu X d.dual).inv (N.map d.coev)) =
        D.comp (D.tensorMap (D.id (N.obj d.dual)) (N.mu X d.dual).inv) (D.tensorMap (D.id (N.obj d.dual)) (N.map d.coev)) := by
      rw [← D.tensor_comp, D.id_comp]
    have hsplit2 : D.tensorMap (D.comp (N.map d.eval) (N.mu d.dual X).hom) (D.id (N.obj d.dual)) =
        D.comp (D.tensorMap (N.map d.eval) (D.id (N.obj d.dual))) (D.tensorMap (N.mu d.dual X).hom (D.id (N.obj d.dual))) := by
      rw [← D.tensor_comp, D.id_comp]
    rw [hsplit1, hsplit2]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (N.mu C.unit d.dual).hom, ← N.map_id d.dual, N.mu_nat d.eval (C.id d.dual)]
    have hassoc : D.comp (N.mu (C.tensorObj d.dual X) d.dual).hom
        (D.comp (D.tensorMap (N.mu d.dual X).hom (D.id (N.obj d.dual)))
          (D.comp (D.assoc (N.obj d.dual) (N.obj X) (N.obj d.dual)).inv
            (D.tensorMap (D.id (N.obj d.dual)) (N.mu X d.dual).inv))) =
        D.comp (N.map (C.assoc d.dual X d.dual).inv) (N.mu d.dual (C.tensorObj X d.dual)).hom := by
      have h := N.mu_assoc d.dual X d.dual
      have h1 := congrArg (fun k => D.comp (N.map (C.assoc d.dual X d.dual).inv)
          (D.comp k (D.comp (D.assoc (N.obj d.dual) (N.obj X) (N.obj d.dual)).inv
            (D.tensorMap (D.id (N.obj d.dual)) (N.mu X d.dual).inv)))) h
      simp only [D.comp_assoc] at h1
      rw [← D.comp_assoc (N.map (C.assoc d.dual X d.dual).inv) (N.map (C.assoc d.dual X d.dual).hom),
          ← N.map_comp, (C.assoc d.dual X d.dual).inv_hom, N.map_id, D.id_comp] at h1
      rw [← D.comp_assoc (D.assoc (N.obj d.dual) (N.obj X) (N.obj d.dual)).hom,
          (D.assoc (N.obj d.dual) (N.obj X) (N.obj d.dual)).hom_inv, D.id_comp,
          ← D.tensor_comp, D.id_comp, (N.mu X d.dual).hom_inv, D.tensor_id, D.comp_id] at h1
      exact h1
    rw [D.comp_assoc (N.map (C.tensorMap d.eval (C.id d.dual))), N.map_id d.dual]
    rw [← D.comp_assoc (D.assoc (N.obj d.dual) (N.obj X) (N.obj d.dual)).inv (D.tensorMap (D.id (N.obj d.dual)) (N.mu X d.dual).inv),
        ← D.comp_assoc (D.tensorMap (N.mu d.dual X).hom (D.id (N.obj d.dual))),
        ← D.comp_assoc (N.mu (C.tensorObj d.dual X) d.dual).hom, hassoc]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (N.mu d.dual (C.tensorObj X d.dual)).hom,
        ← N.map_id d.dual, N.mu_nat (C.id d.dual) d.coev]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (N.mu d.dual C.unit).hom (N.mu d.dual C.unit).inv,
        (N.mu d.dual C.unit).hom_inv, D.id_comp]
    rw [← N.map_comp, ← N.map_comp, ← N.map_comp, ← N.map_comp, d.zag, N.map_id]

private lemma part1_hhrPhi_iso (C D : ClosedSymMonCat) (N : StrongSymMonFunctor C D)
    (X E : C.Obj) (d : IsDualizable C X) :
    IsIso D (hhrPhi C D N X E) := by
  let Nd := mapDualizable C D N d
  have hfactor : hhrPhi C D N X E =
      D.comp (tensorToIhom D Nd (N.obj E))
        (D.comp (N.mu E d.dual).inv (N.map (ihomToTensor C d E))) := by
    have hcur : D.comp (tensorToIhom D Nd (N.obj E))
        (D.comp (N.mu E d.dual).inv (N.map (ihomToTensor C d E))) =
      D.curry (D.comp (D.ev (N.obj X) (N.obj E))
        (D.tensorMap (D.comp (tensorToIhom D Nd (N.obj E))
          (D.comp (N.mu E d.dual).inv (N.map (ihomToTensor C d E)))) (D.id (N.obj X)))) :=
      (D.curry_ev _).symm
    rw [hcur]
    dsimp only [hhrPhi]
    congr 1
    rw [← D.id_comp (D.id (N.obj X)), D.tensor_comp, ← D.comp_assoc]
    dsimp only [tensorToIhom, Nd, mapDualizable]
    rw [D.ev_curry]
    rw [← N.mu_rightUnitor E]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (D.tensorMap (D.id (N.obj E)) N.eps.hom) (D.tensorMap (D.id (N.obj E)) _)]
    rw [← D.tensor_comp, D.id_comp, ← D.comp_assoc N.eps.hom N.eps.inv, N.eps.hom_inv, D.id_comp]
    have hsplit1 : D.tensorMap (D.id (N.obj E)) (D.comp (N.map d.eval) (N.mu d.dual X).hom) =
        D.comp (D.tensorMap (D.id (N.obj E)) (N.map d.eval)) (D.tensorMap (D.id (N.obj E)) (N.mu d.dual X).hom) := by
      rw [← D.tensor_comp, D.id_comp]
    have hsplit2 : D.tensorMap (D.comp (N.mu E d.dual).inv (N.map (ihomToTensor C d E))) (D.id (N.obj X)) =
        D.comp (D.tensorMap (N.mu E d.dual).inv (D.id (N.obj X))) (D.tensorMap (N.map (ihomToTensor C d E)) (D.id (N.obj X))) := by
      rw [← D.tensor_comp, D.id_comp]
    rw [hsplit1, hsplit2]
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (N.mu E C.unit).hom, ← N.map_id E, N.mu_nat (C.id E) d.eval]
    have hassoc : D.comp (N.mu E (C.tensorObj d.dual X)).hom
        (D.comp (D.tensorMap (D.id (N.obj E)) (N.mu d.dual X).hom)
          (D.comp (D.assoc (N.obj E) (N.obj d.dual) (N.obj X)).hom
            (D.tensorMap (N.mu E d.dual).inv (D.id (N.obj X))))) =
        D.comp (N.map (C.assoc E d.dual X).hom) (N.mu (C.tensorObj E d.dual) X).hom := by
      have h := N.mu_assoc E d.dual X
      have h1 := congrArg (fun k => D.comp k (D.tensorMap (N.mu E d.dual).inv (D.id (N.obj X)))) h
      rw [D.comp_assoc (N.map (C.assoc E d.dual X).hom), D.comp_assoc (N.mu (C.tensorObj E d.dual) X).hom,
          ← D.tensor_comp, (N.mu E d.dual).hom_inv, D.id_comp, D.tensor_id, D.comp_id] at h1
      rw [D.comp_assoc (N.mu E (C.tensorObj d.dual X)).hom,
          D.comp_assoc (D.tensorMap (D.id (N.obj E)) (N.mu d.dual X).hom)] at h1
      exact h1.symm
    rw [D.comp_assoc (N.map (C.tensorMap (C.id E) d.eval)), N.map_id E]
    rw [← D.comp_assoc (D.assoc (N.obj E) (N.obj d.dual) (N.obj X)).hom (D.tensorMap (N.mu E d.dual).inv (D.id (N.obj X))),
        ← D.comp_assoc (D.tensorMap (D.id (N.obj E)) (N.mu d.dual X).hom),
        ← D.comp_assoc (N.mu E (C.tensorObj d.dual X)).hom, hassoc]
    simp only [D.comp_assoc]
    rw [← N.map_id X, N.mu_nat (ihomToTensor C d E) (C.id X)]
    rw [← D.comp_assoc (N.map (C.assoc E d.dual X).hom),
        ← D.comp_assoc (N.map (C.tensorMap (C.id E) d.eval)),
        ← D.comp_assoc (N.map (C.rightUnitor E).hom),
        ← N.map_comp, ← N.map_comp, ← N.map_comp,
        ev_tensorToIhom_ihomToTensor C d E]
  rw [hfactor]
  exact isIso_comp (isIso_tensorToIhom D Nd (N.obj E))
    (isIso_comp ⟨(N.mu E d.dual).hom, (N.mu E d.dual).hom_inv, (N.mu E d.dual).inv_hom⟩
      (isIso_map N (isIso_ihomToTensor C d E)))

/-! ### Part 2: Concrete `C_2`-Equivariant Norm on `F_2`-Vector Spaces -/

private lemma part2a_equivariant (I : Type) (V : F2Vec)
    (t : F2Tensor (f2Prod I V) (f2Prod I V)) :
    normPhi I V (swapTensor t) = swapProd I V (normPhi I V t) := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil =>
      funext p
      rfl
    | cons x rest ih =>
      cases x with
      | mk f g =>
        funext p
        change f2TensorAdd (pureTensor (g p.1) (f p.2))
            (normPhi I V (swapTensor (Quot.mk (TensorRel (f2Prod I V) (f2Prod I V)) rest)) p) =
          swapTensor (f2TensorAdd (pureTensor (f p.2) (g p.1))
            (normPhi I V (Quot.mk (TensorRel (f2Prod I V) (f2Prod I V)) rest) (p.2, p.1)))
        have hih := congrFun ih p
        dsimp only [swapProd] at hih
        rw [hih]
        generalize normPhi I V (Quot.mk (TensorRel (f2Prod I V) (f2Prod I V)) rest) (p.2, p.1) = q
        induction q using Quot.ind with
        | _ lq => rfl

/-! #### Part 2b: Bijectivity for `I = Fin n`, `V = f2Ground` -/

private def mulBool : F2Tensor f2Ground f2Ground → Bool :=
  liftBilinear (A := f2Ground) (B := f2Ground) (Z := f2Ground)
    (fun a b => a && b)
    (by intro a₁ a₂ b; cases a₁ <;> cases a₂ <;> cases b <;> rfl)
    (by intro a b₁ b₂; cases a <;> cases b₁ <;> cases b₂ <;> rfl)
    (by intro b; rfl)
    (by intro a; cases a <;> rfl)

private def boolToTensor (b : Bool) : F2Tensor f2Ground f2Ground :=
  if b then pureTensor true true else Quot.mk (TensorRel f2Ground f2Ground) []

private lemma mulBool_boolToTensor (b : Bool) : mulBool (boolToTensor b) = b := by
  cases b <;> rfl

private lemma boolToTensor_xor (a b : Bool) :
    boolToTensor (xor a b) = f2TensorAdd (boolToTensor a) (boolToTensor b) := by
  cases a <;> cases b
  · rfl
  · rfl
  · exact congrArg (Quot.mk _) (List.append_nil _).symm
  · exact (Quot.sound (TensorRel.dup_self (A := f2Ground) (B := f2Ground) (true, true))).symm

private lemma boolToTensor_mulBool (t : F2Tensor f2Ground f2Ground) :
    boolToTensor (mulBool t) = t := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil => rfl
    | cons p rest ih =>
      cases p with
      | mk a b =>
        change boolToTensor (xor (a && b) (mulBool (Quot.mk _ rest))) =
          f2TensorAdd (pureTensor a b) (Quot.mk _ rest)
        rw [boolToTensor_xor, ih]
        congr 1
        cases a <;> cases b
        · exact (Quot.sound (TensorRel.zero_left (A := f2Ground) (B := f2Ground) false)).symm
        · exact (Quot.sound (TensorRel.zero_left (A := f2Ground) (B := f2Ground) true)).symm
        · exact (Quot.sound (TensorRel.zero_right (A := f2Ground) (B := f2Ground) true)).symm
        · rfl

private def basisVec {n : Nat} (i : Fin n) : (f2Prod (Fin n) f2Ground).Carrier :=
  fun j => decide (i = j)

private def f2FinSum (V : F2Vec) : {n : Nat} → (Fin n → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | _ + 1, f => V.add (f2FinSum V (fun i => f i.castSucc)) (f (Fin.last _))

private lemma f2FinSum_zero (V : F2Vec) {n : Nat} (f : Fin n → V.Carrier)
    (hf : ∀ i, f i = V.zero) : f2FinSum V f = V.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [f2FinSum]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), V.zero_add]

private lemma f2FinSum_add (V : F2Vec) {n : Nat} (f g : Fin n → V.Carrier) :
    f2FinSum V (fun i => V.add (f i) (g i)) = V.add (f2FinSum V f) (f2FinSum V g) := by
  induction n with
  | zero => exact (V.zero_add V.zero).symm
  | succ m ih =>
    simp only [f2FinSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [V.add_assoc, ← V.add_assoc (f2FinSum V (fun i => g i.castSucc)),
        V.add_comm (f2FinSum V (fun i => g i.castSucc)), V.add_assoc, V.add_assoc]

private lemma f2FinSum_single (V : F2Vec) :
    ∀ {n : Nat} (k : Fin n) (f : Fin n → V.Carrier),
      (∀ i, i ≠ k → f i = V.zero) → f2FinSum V f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, f, hf => by
    simp only [f2FinSum]
    by_cases hlast : k = Fin.last m
    · subst hlast
      rw [f2FinSum_zero V (fun i : Fin m => f i.castSucc) (fun i =>
        hf i.castSucc (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))), V.zero_add]
    · have hklt : k.val < m := by
        have := k.isLt; have : k.val ≠ m := fun h => hlast (Fin.ext h); omega
      let k' : Fin m := ⟨k.val, hklt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      rw [hf (Fin.last m) (fun h => hlast h.symm), V.add_comm, V.zero_add]
      rw [f2FinSum_single V k' (fun i : Fin m => f i.castSucc) (fun i hi =>
        hf i.castSucc (fun h => hi (Fin.ext (by
          have := congrArg (Fin.val : Fin (m + 1) → Nat) h; exact this))))]
      rw [hk_eq]

private lemma normPhi_add (I : Type) (V : F2Vec) (t₁ t₂ : F2Tensor (f2Prod I V) (f2Prod I V)) :
    normPhi I V (f2TensorAdd t₁ t₂) = (f2Prod (I × I) (f2TensorVec V V)).add (normPhi I V t₁) (normPhi I V t₂) := by
  induction t₁ using Quot.ind with
  | _ l₁ =>
    induction t₂ using Quot.ind with
    | _ l₂ =>
      induction l₁ with
      | nil =>
        funext p; exact ((f2TensorVec V V).zero_add _).symm
      | cons x rest ih =>
        cases x with
        | mk f g =>
          funext p
          have hih := congrFun ih p
          change f2TensorAdd (pureTensor (f p.1) (g p.2))
              (normPhi I V (f2TensorAdd (Quot.mk _ rest) (Quot.mk _ l₂)) p) =
            f2TensorAdd (f2TensorAdd (pureTensor (f p.1) (g p.2)) (normPhi I V (Quot.mk _ rest) p))
              (normPhi I V (Quot.mk _ l₂) p)
          exact (congrArg (f2TensorAdd (pureTensor (f p.1) (g p.2))) hih).trans
            (((f2TensorVec V V).add_assoc (pureTensor (f p.1) (g p.2))
              (normPhi I V (Quot.mk _ rest) p) (normPhi I V (Quot.mk _ l₂) p)).symm)

private lemma normPhi_f2FinSum (I : Type) (V : F2Vec) {n : Nat}
    (g : Fin n → (f2TensorVec (f2Prod I V) (f2Prod I V)).Carrier) :
    normPhi I V (f2FinSum (f2TensorVec (f2Prod I V) (f2Prod I V)) g) =
    f2FinSum (f2Prod (I × I) (f2TensorVec V V)) (fun i => normPhi I V (g i)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change normPhi I V (f2TensorAdd (f2FinSum (f2TensorVec (f2Prod I V) (f2Prod I V)) (fun i => g i.castSucc)) (g (Fin.last m))) =
      (f2Prod (I × I) (f2TensorVec V V)).add
        (f2FinSum (f2Prod (I × I) (f2TensorVec V V)) (fun i => normPhi I V (g i.castSucc)))
        (normPhi I V (g (Fin.last m)))
    exact (normPhi_add I V _ _).trans
      (congrArg (fun x => (f2Prod (I × I) (f2TensorVec V V)).add x _) (ih (fun i => g i.castSucc)))

private lemma eval_f2FinSum_prod {I : Type} (V : F2Vec) {n : Nat}
    (f : Fin n → (f2Prod I V).Carrier) (x : I) :
    f2FinSum (f2Prod I V) f x = f2FinSum V (fun i => f i x) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change V.add (f2FinSum (f2Prod I V) (fun i => f i.castSucc) x) (f (Fin.last m) x) =
      V.add (f2FinSum V (fun i => f i.castSucc x)) (f (Fin.last m) x)
    exact congrArg (fun y => V.add y (f (Fin.last m) x)) (ih (fun i => f i.castSucc))

private lemma f_eq_sum_basis {n : Nat} (f : (f2Prod (Fin n) f2Ground).Carrier) :
    f = f2FinSum (f2Prod (Fin n) f2Ground)
      (fun i => match (f i : Bool) with | true => basisVec i | false => (f2Prod (Fin n) f2Ground).zero) := by
  funext j
  rw [eval_f2FinSum_prod]
  rw [f2FinSum_single f2Ground j _ (fun i hi => by
    cases (f i : Bool)
    · rfl
    · simp only [basisVec, decide_eq_false hi]; rfl)]
  cases hfj : (f j : Bool) <;> simp only [basisVec, decide_true] <;> rfl

private lemma pureTensor_add_left {A B : F2Vec} (a₁ a₂ : A.Carrier) (b : B.Carrier) :
    pureTensor (A.add a₁ a₂) b = f2TensorAdd (pureTensor a₁ b) (pureTensor a₂ b) :=
  Quot.sound (TensorRel.add_left a₁ a₂ b)

private lemma pureTensor_add_right {A B : F2Vec} (a : A.Carrier) (b₁ b₂ : B.Carrier) :
    pureTensor a (B.add b₁ b₂) = f2TensorAdd (pureTensor a b₁) (pureTensor a b₂) :=
  Quot.sound (TensorRel.add_right a b₁ b₂)

private lemma pureTensor_f2FinSum_left {A B : F2Vec} {n : Nat}
    (f : Fin n → A.Carrier) (b : B.Carrier) :
    pureTensor (f2FinSum A f) b = f2FinSum (f2TensorVec A B) (fun i => pureTensor (f i) b) := by
  induction n with
  | zero => exact Quot.sound (TensorRel.zero_left b)
  | succ m ih =>
    simp only [f2FinSum]
    rw [pureTensor_add_left, ih (fun i => f i.castSucc)]; rfl

private lemma pureTensor_f2FinSum_right {A B : F2Vec} {n : Nat}
    (a : A.Carrier) (g : Fin n → B.Carrier) :
    pureTensor a (f2FinSum B g) = f2FinSum (f2TensorVec A B) (fun i => pureTensor a (g i)) := by
  induction n with
  | zero => exact Quot.sound (TensorRel.zero_right a)
  | succ m ih =>
    simp only [f2FinSum]
    rw [pureTensor_add_right, ih (fun i => g i.castSucc)]; rfl

private def normPhiInv (n : Nat) (M : Fin n × Fin n → F2Tensor f2Ground f2Ground) :
    F2Tensor (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground) :=
  f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) fun i =>
    f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) fun j =>
      if mulBool (M (i, j)) then (pureTensor (basisVec i) (basisVec j) : (f2TensorVec _ _).Carrier)
      else (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)).zero

private lemma normPhi_normPhiInv (n : Nat) (M : Fin n × Fin n → F2Tensor f2Ground f2Ground) :
    normPhi (Fin n) f2Ground (normPhiInv n M) = M := by
  funext ⟨i₀, j₀⟩
  dsimp only [normPhiInv]
  refine (congrFun (normPhi_f2FinSum (Fin n) f2Ground _) (i₀, j₀)).trans ?_
  refine (eval_f2FinSum_prod (f2TensorVec f2Ground f2Ground) _ (i₀, j₀)).trans ?_
  refine (f2FinSum_single (f2TensorVec f2Ground f2Ground) i₀ _ (fun i hi => ?_)).trans ?_
  · refine (congrFun (normPhi_f2FinSum (Fin n) f2Ground _) (i₀, j₀)).trans ?_
    refine (eval_f2FinSum_prod (f2TensorVec f2Ground f2Ground) _ (i₀, j₀)).trans ?_
    apply f2FinSum_zero
    intro j
    cases mulBool (M (i, j))
    · rfl
    · change pureTensor (basisVec i i₀) (basisVec j j₀) = Quot.mk _ []
      simp only [basisVec, decide_eq_false hi]
      exact Quot.sound (TensorRel.zero_left _)
  · refine (congrFun (normPhi_f2FinSum (Fin n) f2Ground _) (i₀, j₀)).trans ?_
    refine (eval_f2FinSum_prod (f2TensorVec f2Ground f2Ground) _ (i₀, j₀)).trans ?_
    refine (f2FinSum_single (f2TensorVec f2Ground f2Ground) j₀ _ (fun j hj => ?_)).trans ?_
    · cases mulBool (M (i₀, j))
      · rfl
      · change pureTensor (basisVec i₀ i₀) (basisVec j j₀) = Quot.mk _ []
        simp only [basisVec, decide_eq_false hj]
        exact Quot.sound (TensorRel.zero_right _)
    · cases hm : mulBool (M (i₀, j₀))
      · exact (boolToTensor_mulBool (M (i₀, j₀))).symm.trans (by simp only [hm, boolToTensor]; rfl) |>.symm
      · change pureTensor (basisVec i₀ i₀) (basisVec j₀ j₀) = M (i₀, j₀)
        simp only [basisVec, decide_true]
        exact (boolToTensor_mulBool (M (i₀, j₀))).symm.trans (by simp only [hm, boolToTensor]; rfl) |>.symm

private lemma normPhiInv_add (n : Nat) (M₁ M₂ : Fin n × Fin n → F2Tensor f2Ground f2Ground) :
    normPhiInv n ((f2Prod (Fin n × Fin n) (f2TensorVec f2Ground f2Ground)).add M₁ M₂) =
    f2TensorAdd (normPhiInv n M₁) (normPhiInv n M₂) := by
  have hmul_add : ∀ x y : F2Tensor f2Ground f2Ground, mulBool (f2TensorAdd x y) = xor (mulBool x) (mulBool y) := by
    intro x y
    induction x using Quot.ind with
    | _ lx =>
      induction y using Quot.ind with
      | _ ly =>
        induction lx with
        | nil =>
          change mulBool (Quot.mk _ ly) = xor false (mulBool (Quot.mk _ ly))
          cases mulBool (Quot.mk _ ly) <;> rfl
        | cons p rest ih =>
          cases p with
          | mk a b =>
            change xor (a && b) (mulBool (f2TensorAdd (Quot.mk _ rest) (Quot.mk _ ly))) =
              xor (xor (a && b) (mulBool (Quot.mk _ rest))) (mulBool (Quot.mk _ ly))
            rw [ih]
            exact (f2Ground.add_assoc _ _ _).symm
  dsimp only [normPhiInv]
  change (f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) fun i =>
      f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) fun j =>
        if mulBool ((f2Prod (Fin n × Fin n) (f2TensorVec f2Ground f2Ground)).add M₁ M₂ (i, j)) then
          pureTensor (basisVec i) (basisVec j)
        else Quot.mk (TensorRel (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) []) =
    (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)).add
      (f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) fun i =>
        f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) fun j =>
          if mulBool (M₁ (i, j)) then pureTensor (basisVec i) (basisVec j)
          else Quot.mk (TensorRel (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) [])
      (f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) fun i =>
        f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) fun j =>
          if mulBool (M₂ (i, j)) then pureTensor (basisVec i) (basisVec j)
          else Quot.mk (TensorRel (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) [])
  rw [← f2FinSum_add]
  congr 1; funext i
  rw [← f2FinSum_add]
  congr 1; funext j
  simp only [f2Prod, f2TensorVec, hmul_add]
  cases mulBool (M₁ (i, j)) <;> cases mulBool (M₂ (i, j))
  · rfl
  · rfl
  · exact congrArg (Quot.mk _) (List.append_nil _).symm
  · exact (Quot.sound (TensorRel.dup_self (basisVec i, basisVec j))).symm

private lemma normPhiInv_normPhi (n : Nat)
    (t : F2Tensor (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground)) :
    normPhiInv n (normPhi (Fin n) f2Ground t) = t := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil =>
      dsimp only [normPhiInv]
      apply f2FinSum_zero
      intro i
      apply f2FinSum_zero
      intro j
      rfl
    | cons p rest ih =>
      cases p with
      | mk f g =>
        change normPhiInv n ((f2Prod (Fin n × Fin n) (f2TensorVec f2Ground f2Ground)).add
            (normPhi (Fin n) f2Ground (pureTensor f g)) (normPhi (Fin n) f2Ground (Quot.mk _ rest))) =
          f2TensorAdd (pureTensor f g) (Quot.mk _ rest)
        rw [normPhiInv_add, ih]
        congr 1
        -- Show `normPhiInv n (normPhi (Fin n) f2Ground (pureTensor f g)) = pureTensor f g`
        have hmul_pure : ∀ i j : Fin n,
            mulBool (normPhi (Fin n) f2Ground (pureTensor f g) (i, j)) = ((f i : Bool) && (g j : Bool)) := by
          intro i j
          change xor ((f i : Bool) && (g j : Bool)) false = ((f i : Bool) && (g j : Bool))
          cases (f i : Bool) <;> cases (g j : Bool) <;> rfl
        have hf : pureTensor (A := f2Prod (Fin n) f2Ground) (B := f2Prod (Fin n) f2Ground) f g =
            f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground))
              (fun i => pureTensor (match (f i : Bool) with | true => basisVec i | false => (f2Prod (Fin n) f2Ground).zero) g) := by
          rw [← pureTensor_f2FinSum_left, ← f_eq_sum_basis f]
        refine Eq.trans ?_ hf.symm
        dsimp only [normPhiInv]
        congr 1; funext i
        cases hfi : (f i : Bool)
        · rw [f2FinSum_zero _ _ (fun j => by
            rw [hmul_pure i j, hfi]; rfl)]
          exact (Quot.sound (TensorRel.zero_left g)).symm
        · have hg : pureTensor (A := f2Prod (Fin n) f2Ground) (B := f2Prod (Fin n) f2Ground) (basisVec i) g =
              f2FinSum (f2TensorVec (f2Prod (Fin n) f2Ground) (f2Prod (Fin n) f2Ground))
                (fun j => pureTensor (basisVec i) (match (g j : Bool) with | true => basisVec j | false => (f2Prod (Fin n) f2Ground).zero)) := by
            rw [← pureTensor_f2FinSum_right, ← f_eq_sum_basis g]
          rw [hg]
          congr 1; funext j
          rw [hmul_pure i j, hfi]
          cases hgj : (g j : Bool)
          · exact (Quot.sound (TensorRel.zero_right (basisVec i))).symm
          · rfl

private lemma part2b_fin_bijective (n : Nat) :
    (∀ t₁ t₂, normPhi (Fin n) f2Ground t₁ = normPhi (Fin n) f2Ground t₂ → t₁ = t₂) ∧
    (∀ M, ∃ t, normPhi (Fin n) f2Ground t = M) :=
  ⟨fun t₁ t₂ h => by rw [← normPhiInv_normPhi n t₁, ← normPhiInv_normPhi n t₂, h],
   fun M => ⟨normPhiInv n M, normPhi_normPhiInv n M⟩⟩

/-! #### Part 2c: `kroneckerDelta` is `C_2`-Invariant and Not in the Image of `normPhi Nat f2Ground` -/

/-- Pigeonhole principle for `Fin (m + 1) → Fin m` (by induction on `m`). -/
private lemma pigeonhole_fin :
    ∀ {m : Nat} (f : Fin (m + 1) → Fin m), ∃ i j : Fin (m + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f => by
    by_cases h : ∃ i : Fin (m + 1), f i.castSucc = f (Fin.last (m + 1))
    · rcases h with ⟨i, hi⟩
      exact ⟨i.castSucc, Fin.last (m + 1),
        fun heq => Nat.ne_of_lt i.isLt (congrArg Fin.val heq), hi⟩
    · let k := f (Fin.last (m + 1))
      let g : Fin (m + 1) → Fin m := fun i =>
        if hlt : (f i.castSucc).val < k.val then
          ⟨(f i.castSucc).val, by omega⟩
        else
          ⟨(f i.castSucc).val - 1, by
            have hne : f i.castSucc ≠ k := fun heq => h ⟨i, heq⟩
            have hv : (f i.castSucc).val ≠ k.val := fun heq => hne (Fin.ext heq)
            have := (f i.castSucc).isLt
            omega⟩
      rcases pigeonhole_fin g with ⟨i, j, hij, hgeq⟩
      refine ⟨i.castSucc, j.castSucc, fun heq => hij (Fin.ext (congrArg (Fin.val : Fin (m + 2) → Nat) heq)), ?_⟩
      have hv := congrArg Fin.val hgeq
      simp only [g] at hv
      have hne_i : (f i.castSucc).val ≠ k.val := fun heq => h ⟨i, Fin.ext heq⟩
      have hne_j : (f j.castSucc).val ≠ k.val := fun heq => h ⟨j, Fin.ext heq⟩
      split at hv <;> split at hv <;> simp only at hv <;> apply Fin.ext <;> omega

/-- Encoding `Fin k → Bool` into `Fin (2^k)`. -/
private def encodeBoolVec : {k : Nat} → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, v =>
    let rest := encodeBoolVec (fun i : Fin k => v i.castSucc)
    let bit := if v (Fin.last k) then 1 else 0
    ⟨2 * rest.val + bit, by
      have h1 := rest.isLt
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : bit ≤ 1 := by dsimp only [bit]; split <;> omega
      omega⟩

private lemma encodeBoolVec_inj :
    ∀ {k : Nat} {u v : Fin k → Bool}, encodeBoolVec u = encodeBoolVec v → u = v
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, u, v, h => by
    have hv := congrArg Fin.val h
    simp only [encodeBoolVec] at hv
    have hu_bit : (if u (Fin.last k) then 1 else 0) ≤ 1 := by split <;> omega
    have hv_bit : (if v (Fin.last k) then 1 else 0) ≤ 1 := by split <;> omega
    have hbit : (if u (Fin.last k) then 1 else 0) = (if v (Fin.last k) then 1 else 0) := by
      omega
    have hrest : (encodeBoolVec (fun i : Fin k => u i.castSucc)).val =
        (encodeBoolVec (fun i : Fin k => v i.castSucc)).val := by
      omega
    have hlast : u (Fin.last k) = v (Fin.last k) := by
      cases hu : u (Fin.last k) <;> cases hv' : v (Fin.last k) <;> simp_all
    have hprefix : (fun i : Fin k => u i.castSucc) = (fun i : Fin k => v i.castSucc) :=
      encodeBoolVec_inj (Fin.ext hrest)
    funext i
    by_cases heq : i = Fin.last k
    · subst heq; exact hlast
    · have hlt : i.val < k := by
        have := i.isLt; have : i.val ≠ k := fun h => heq (Fin.ext h); omega
      have hi : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [← hi]
      exact congrFun hprefix ⟨i.val, hlt⟩

/-- Decoding `Fin (2^k)` into `Fin k → Bool`. -/
private def decodeBoolVec : {k : Nat} → Fin (2 ^ k) → (Fin k → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, x => fun i =>
    if h : i.val < k then
      decodeBoolVec ⟨x.val / 2, by
        have h1 := x.isLt
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega⟩ ⟨i.val, h⟩
    else
      x.val % 2 == 1

private lemma decodeBoolVec_inj :
    ∀ {k : Nat} {x y : Fin (2 ^ k)}, decodeBoolVec x = decodeBoolVec y → x = y
  | 0, x, y, _ => Fin.ext (by have := x.isLt; have := y.isLt; omega)
  | k + 1, x, y, h => by
    have hlast : (x.val % 2 == 1) = (y.val % 2 == 1) := by
      have h1 := congrFun h (Fin.last k)
      simp only [decodeBoolVec, Fin.last, Nat.lt_irrefl, ↓reduceDIte] at h1
      exact h1
    have hmod : x.val % 2 = y.val % 2 := by
      have hx : x.val % 2 = 0 ∨ x.val % 2 = 1 := by omega
      have hy : y.val % 2 = 0 ∨ y.val % 2 = 1 := by omega
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all
    have hdiv_eq : decodeBoolVec (k := k) ⟨x.val / 2, by
        have h1 := x.isLt; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega⟩ =
      decodeBoolVec (k := k) ⟨y.val / 2, by
        have h1 := y.isLt; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega⟩ := by
      funext i
      have h1 := congrFun h i.castSucc
      have hi : i.val < k := i.isLt
      simp only [decodeBoolVec, Fin.castSucc, Fin.val_castAdd, hi, ↓reduceDIte] at h1
      exact h1
    have hdiv : x.val / 2 = y.val / 2 := congrArg Fin.val (decodeBoolVec_inj hdiv_eq)
    apply Fin.ext
    omega

private def xorSum : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (xorSum (fun i => f i.castSucc)) (f (Fin.last _))

private lemma xorSum_zero {n : Nat} (f : Fin n → Bool) (hf : ∀ i, f i = false) :
    xorSum f = false := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [xorSum]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m)]
    rfl

private lemma xorSum_add {n : Nat} (f g : Fin n → Bool) :
    xorSum (fun i => xor (f i) (g i)) = xor (xorSum f) (xorSum g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [xorSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    cases xorSum (fun i => f i.castSucc) <;> cases xorSum (fun i => g i.castSucc) <;>
      cases f (Fin.last m) <;> cases g (Fin.last m) <;> rfl

private lemma xorSum_single :
    ∀ {n : Nat} (k : Fin n) (f : Fin n → Bool),
      (∀ i, i ≠ k → f i = false) → xorSum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, f, hf => by
    simp only [xorSum]
    by_cases hlast : k = Fin.last m
    · subst hlast
      rw [xorSum_zero (fun i : Fin m => f i.castSucc) (fun i =>
        hf i.castSucc (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)))]
      cases f (Fin.last m) <;> rfl
    · have hklt : k.val < m := by
        have := k.isLt; have : k.val ≠ m := fun h => hlast (Fin.ext h); omega
      let k' : Fin m := ⟨k.val, hklt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      rw [hf (Fin.last m) (fun h => hlast h.symm)]
      rw [xorSum_single k' (fun i : Fin m => f i.castSucc) (fun i hi =>
        hf i.castSucc (fun h => hi (Fin.ext (by
          have := congrArg (Fin.val : Fin (m + 1) → Nat) h; exact this))))]
      rw [hk_eq]
      cases f k <;> rfl

private lemma xorSum_and_right {n : Nat} (f : Fin n → Bool) (b : Bool) :
    (xorSum f && b) = xorSum (fun i => f i && b) := by
  induction n with
  | zero => cases b <;> rfl
  | succ m ih =>
    simp only [xorSum]
    rw [← ih (fun i => f i.castSucc)]
    cases xorSum (fun i => f i.castSucc) <;> cases f (Fin.last m) <;> cases b <;> rfl

private lemma evalList_mulBool (l : List ((Nat → Bool) × (Nat → Bool))) (i j : Nat) :
    mulBool (normPhi Nat f2Ground (Quot.mk (TensorRel (f2Prod Nat f2Ground) (f2Prod Nat f2Ground)) l) (i, j)) =
    l.foldr (fun p acc => xor (p.1 i && p.2 j) acc) false := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk f g =>
      change mulBool (f2TensorAdd (pureTensor (f i) (g j))
          (normPhi Nat f2Ground (Quot.mk _ rest) (i, j))) =
        xor (f i && g j) (rest.foldr (fun p acc => xor (p.1 i && p.2 j) acc) false)
      rw [← ih]
      generalize normPhi Nat f2Ground (Quot.mk _ rest) (i, j) = q
      induction q using Quot.ind with
      | _ lq => rfl

private lemma part2c_kronecker :
    swapProd Nat f2Ground kroneckerDelta = kroneckerDelta ∧
    ¬ ∃ t, normPhi Nat f2Ground t = kroneckerDelta := by
  constructor
  · funext ⟨i, j⟩
    simp only [swapProd, kroneckerDelta]
    by_cases h : j = i
    · subst h; simp only [↓reduceIte]; rfl
    · have h' : ¬ i = j := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte]; rfl
  · rintro ⟨t, ht⟩
    induction t using Quot.ind with
    | _ l =>
      let k := l.length
      -- Define `Φ : Fin (2^k + 1) → Fin (2^k)` via `c ↦ (r ↦ xor_{i : Fin (k+1)} (c i && l[r].1 i))`
      have hpow : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      let rowSum (c : Fin (k + 1) → Bool) (r : Fin k) : Bool :=
        xorSum (fun i : Fin (k + 1) => c i && (l.get ⟨r.val, r.isLt⟩).1 i.val)
      let Φ : Fin (2 ^ k + 1) → Fin (2 ^ k) := fun idx =>
        encodeBoolVec (rowSum (decodeBoolVec ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hpow⟩))
      rcases pigeonhole_fin Φ with ⟨idx₁, idx₂, hne_idx, hΦ⟩
      let c₁ := decodeBoolVec (k := k + 1) ⟨idx₁.val, Nat.lt_of_lt_of_le idx₁.isLt hpow⟩
      let c₂ := decodeBoolVec (k := k + 1) ⟨idx₂.val, Nat.lt_of_lt_of_le idx₂.isLt hpow⟩
      let c : Fin (k + 1) → Bool := fun i => xor (c₁ i) (c₂ i)
      have hc_ne : c₁ ≠ c₂ := fun heq => by
        have h1 := congrArg Fin.val (decodeBoolVec_inj heq)
        exact hne_idx (Fin.ext h1)
      have hex_j : ∃ j : Fin (k + 1), c j = true := by
        apply Classical.byContradiction
        intro hall
        apply hc_ne
        funext j
        have hfj : xor (c₁ j) (c₂ j) = false := by
          cases h : xor (c₁ j) (c₂ j)
          · rfl
          · exact (hall ⟨j, h⟩).elim
        cases hc1 : c₁ j <;> cases hc2 : c₂ j <;> simp_all
      rcases hex_j with ⟨j₀, hj₀⟩
      have hrow0 : ∀ r : Fin k, rowSum c r = false := by
        intro r
        have h1 : rowSum c₁ r = rowSum c₂ r := congrFun (encodeBoolVec_inj hΦ) r
        have h2 : rowSum c r = xor (rowSum c₁ r) (rowSum c₂ r) := by
          dsimp only [rowSum, c]
          have hfun : (fun i : Fin (k + 1) => xor (c₁ i) (c₂ i) && (l.get ⟨r.val, r.isLt⟩).1 i.val) =
              (fun i : Fin (k + 1) => xor (c₁ i && (l.get ⟨r.val, r.isLt⟩).1 i.val)
                (c₂ i && (l.get ⟨r.val, r.isLt⟩).1 i.val)) := by
            funext i
            cases c₁ i <;> cases c₂ i <;> cases (l.get ⟨r.val, r.isLt⟩).1 i.val <;> rfl
          rw [hfun]
          exact xorSum_add _ _
        rw [h2, h1]
        exact f2Ground.add_self _
      have hS1 : xorSum (fun i : Fin (k + 1) =>
          c i && mulBool (kroneckerDelta (i.val, j₀.val))) = true := by
        rw [xorSum_single j₀ _ (fun i hi => by
          have hne : i.val ≠ j₀.val := fun h => hi (Fin.ext h)
          simp only [kroneckerDelta, hne, ↓reduceIte]
          have h0 : mulBool (Quot.mk (TensorRel f2Ground f2Ground) []) = false := rfl
          rw [h0]
          cases c i <;> rfl)]
        simp only [kroneckerDelta, ↓reduceIte, hj₀]
        rfl
      have hS2 : xorSum (fun i : Fin (k + 1) =>
          c i && mulBool (kroneckerDelta (i.val, j₀.val))) = false := by
        have hkron : ∀ i : Fin (k + 1),
            mulBool (kroneckerDelta (i.val, j₀.val)) =
            l.foldr (fun p acc => xor (p.1 i.val && p.2 j₀.val) acc) false := by
          intro i
          rw [← ht]
          exact evalList_mulBool l i.val j₀.val
        have hfun : (fun i : Fin (k + 1) => c i && mulBool (kroneckerDelta (i.val, j₀.val))) =
            (fun i : Fin (k + 1) => c i && l.foldr (fun p acc => xor (p.1 i.val && p.2 j₀.val) acc) false) := by
          funext i; rw [hkron i]
        rw [hfun]
        have hfold : ∀ (l' : List ((Nat → Bool) × (Nat → Bool))),
            (∀ p ∈ l', xorSum (fun i : Fin (k + 1) => c i && p.1 i.val) = false) →
            xorSum (fun i : Fin (k + 1) =>
              c i && l'.foldr (fun p acc => xor (p.1 i.val && p.2 j₀.val) acc) false) = false := by
          intro l' hl'
          induction l' with
          | nil =>
            apply xorSum_zero
            intro i; cases c i <;> rfl
          | cons p rest ih =>
            have hstep : (fun i : Fin (k + 1) =>
                c i && xor (p.1 i.val && p.2 j₀.val) (rest.foldr (fun q acc => xor (q.1 i.val && q.2 j₀.val) acc) false)) =
              (fun i : Fin (k + 1) =>
                xor ((c i && p.1 i.val) && p.2 j₀.val)
                    (c i && rest.foldr (fun q acc => xor (q.1 i.val && q.2 j₀.val) acc) false)) := by
              funext i
              cases c i <;> cases p.1 i.val <;> cases p.2 j₀.val <;>
                cases rest.foldr (fun q acc => xor (q.1 i.val && q.2 j₀.val) acc) false <;> rfl
            simp only [List.foldr_cons]
            rw [hstep, xorSum_add]
            rw [← xorSum_and_right (fun i : Fin (k + 1) => c i && p.1 i.val) (p.2 j₀.val)]
            rw [hl' p (List.Mem.head _), ih (fun q hq => hl' q (List.Mem.tail _ hq))]
            rfl
        apply hfold l
        intro p hp
        rcases List.get_of_mem hp with ⟨r, rfl⟩
        exact hrow0 r
      exact Bool.noConfusion (hS1.symm.trans hS2)

end OMA.P_mo_219524

theorem OMA.solution : type_of% @OMA.S_mo_219524.main :=
  ⟨OMA.P_mo_219524.part0_nontrivial,
   OMA.P_mo_219524.part1_hhrPhi_iso,
   ⟨OMA.P_mo_219524.part2a_equivariant,
    OMA.P_mo_219524.part2b_fin_bijective,
    OMA.P_mo_219524.part2c_kronecker⟩⟩
