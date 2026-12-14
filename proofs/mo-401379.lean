import OMAStatements.S_mo_401379

namespace OMA.P_mo_401379

open OMA.S_mo_401379

/-! ## Part 0: General Categorical & Monoidal Helpers -/

private def isoRefl {C : SmallCat} (X : C.Obj) : Iso (C := C) X X where
  hom := C.id X
  inv := C.id X
  hom_inv_id := C.id_comp (C.id X)
  inv_hom_id := C.id_comp (C.id X)

private def isoSymm {C : SmallCat} {X Y : C.Obj} (e : Iso (C := C) X Y) : Iso (C := C) Y X where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

private def isoComp {C : SmallCat} {X Y Z : C.Obj}
    (e₁ : Iso (C := C) X Y) (e₂ : Iso (C := C) Y Z) : Iso (C := C) X Z where
  hom := C.comp e₁.hom e₂.hom
  inv := C.comp e₂.inv e₁.inv
  hom_inv_id := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.hom, e₂.hom_inv_id, C.id_comp, e₁.hom_inv_id]
  inv_hom_id := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.inv, e₁.inv_hom_id, C.id_comp, e₂.inv_hom_id]

private def isoTensor {C : MonoidalCat} {X₁ Y₁ X₂ Y₂ : C.Obj}
    (e₁ : Iso (C := C.toSmallCat) X₁ Y₁) (e₂ : Iso (C := C.toSmallCat) X₂ Y₂) :
    Iso (C := C.toSmallCat) (C.tensorObj X₁ X₂) (C.tensorObj Y₁ Y₂) where
  hom := C.tensorHom e₁.hom e₂.hom
  inv := C.tensorHom e₁.inv e₂.inv
  hom_inv_id := by rw [← C.tensor_comp, e₁.hom_inv_id, e₂.hom_inv_id, C.tensor_id]
  inv_hom_id := by rw [← C.tensor_comp, e₁.inv_hom_id, e₂.inv_hom_id, C.tensor_id]

private theorem iso_cancel_left {C : SmallCat} {X Y Z : C.Obj}
    (e : Iso (C := C) X Y) {f g : C.Hom Y Z} (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  have h1 := congrArg (C.comp e.inv) h
  rw [← C.comp_assoc, ← C.comp_assoc, e.inv_hom_id, C.id_comp, C.id_comp] at h1
  exact h1

private theorem iso_cancel_right {C : SmallCat} {X Y Z : C.Obj}
    (e : Iso (C := C) Y Z) {f g : C.Hom X Y} (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  have h1 := congrArg (fun t => C.comp t e.inv) h
  rw [C.comp_assoc, C.comp_assoc, e.hom_inv_id, C.comp_id, C.comp_id] at h1
  exact h1

private theorem iso_cancel_left_inv {C : SmallCat} {X Y Z : C.Obj}
    (e : Iso (C := C) Y X) {f g : C.Hom Y Z} (h : C.comp e.inv f = C.comp e.inv g) : f = g :=
  iso_cancel_left (isoSymm e) h

private theorem iso_cancel_right_inv {C : SmallCat} {X Y Z : C.Obj}
    (e : Iso (C := C) Z Y) {f g : C.Hom X Y} (h : C.comp f e.inv = C.comp g e.inv) : f = g :=
  iso_cancel_right (isoSymm e) h

private theorem tensor_comp_id_right {C : MonoidalCat} {X Y Z W : C.Obj}
    (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.tensorHom (C.comp f g) (C.id W) = C.comp (C.tensorHom f (C.id W)) (C.tensorHom g (C.id W)) := by
  rw [← C.tensor_comp, C.id_comp]

private theorem tensor_comp_id_left {C : MonoidalCat} {W X Y Z : C.Obj}
    (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.tensorHom (C.id W) (C.comp f g) = C.comp (C.tensorHom (C.id W) f) (C.tensorHom (C.id W) g) := by
  rw [← C.tensor_comp, C.id_comp]

private theorem assoc_inv_nat {C : MonoidalCat} {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (h : C.Hom X₃ Y₃) :
    C.comp (C.tensorHom f (C.tensorHom g h)) (C.assoc Y₁ Y₂ Y₃).inv =
    C.comp (C.assoc X₁ X₂ X₃).inv (C.tensorHom (C.tensorHom f g) h) := by
  apply iso_cancel_left (C.assoc X₁ X₂ X₃)
  apply iso_cancel_right (C.assoc Y₁ Y₂ Y₃)
  rw [C.comp_assoc, C.comp_assoc, (C.assoc Y₁ Y₂ Y₃).inv_hom_id, C.comp_id,
    ← C.comp_assoc (C.assoc X₁ X₂ X₃).hom, (C.assoc X₁ X₂ X₃).hom_inv_id, C.id_comp,
    ]
  exact (C.assoc_nat f g h).symm

private theorem leftUnitor_inv_nat {C : MonoidalCat} {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.leftUnitor Y).inv = C.comp (C.leftUnitor X).inv (C.tensorHom (C.id C.unit) f) := by
  apply iso_cancel_left (C.leftUnitor X)
  apply iso_cancel_right (C.leftUnitor Y)
  rw [C.comp_assoc, C.comp_assoc, (C.leftUnitor Y).inv_hom_id, C.comp_id,
    ← C.comp_assoc (C.leftUnitor X).hom, (C.leftUnitor X).hom_inv_id, C.id_comp,
    ]
  exact (C.leftUnitor_nat f).symm

private theorem rightUnitor_inv_nat {C : MonoidalCat} {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.rightUnitor Y).inv = C.comp (C.rightUnitor X).inv (C.tensorHom f (C.id C.unit)) := by
  apply iso_cancel_left (C.rightUnitor X)
  apply iso_cancel_right (C.rightUnitor Y)
  rw [C.comp_assoc, C.comp_assoc, (C.rightUnitor Y).inv_hom_id, C.comp_id,
    ← C.comp_assoc (C.rightUnitor X).hom, (C.rightUnitor X).hom_inv_id, C.id_comp,
    ]
  exact (C.rightUnitor_nat f).symm

private theorem mu_inv_nat {C D : MonoidalCat} (F : StrongMonoidalFunctor C D)
    {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    D.comp (F.map (C.tensorHom f g)) (F.mu Y₁ Y₂).inv =
    D.comp (F.mu X₁ X₂).inv (D.tensorHom (F.map f) (F.map g)) := by
  apply iso_cancel_left (F.mu X₁ X₂)
  apply iso_cancel_right (F.mu Y₁ Y₂)
  rw [D.comp_assoc, D.comp_assoc, (F.mu Y₁ Y₂).inv_hom_id, D.comp_id,
    ← D.comp_assoc (F.mu X₁ X₂).hom, (F.mu X₁ X₂).hom_inv_id, D.id_comp,
    ]
  exact (F.mu_nat f g).symm

/-- Kelly's lemma 1: `λ_{X ⊗ Y} = α_{I, X, Y}⁻¹ ≫ (λ_X ⊗ id_Y)`. -/
private theorem leftUnitor_tensor {C : MonoidalCat} (X Y : C.Obj) :
    C.comp (C.assoc C.unit X Y).hom (C.leftUnitor (C.tensorObj X Y)).hom =
    C.tensorHom (C.leftUnitor X).hom (C.id Y) := by
  -- Prove after tensoring on the left with `I` and precomposing with `λ⁻¹`, using pentagon + triangle
  have h1 : C.comp (C.tensorHom (C.id C.unit) (C.comp (C.assoc C.unit X Y).hom (C.leftUnitor (C.tensorObj X Y)).hom))
      (C.leftUnitor (C.tensorObj X Y)).hom =
      C.comp (C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor X).hom (C.id Y)))
      (C.leftUnitor (C.tensorObj X Y)).hom := by
    have hpent := C.pentagon C.unit C.unit X Y
    have htri1 := C.triangle C.unit (C.tensorObj X Y)
    have htri2 := C.triangle C.unit X
    have hnat1 := C.leftUnitor_nat (C.assoc C.unit X Y).hom
    have hnat2 := C.leftUnitor_nat (C.tensorHom (C.leftUnitor X).hom (C.id Y))
    -- Use `C.tensorHom (C.id C.unit) (C.leftUnitor Z).hom` = `C.comp (C.assoc C.unit C.unit Z).inv (C.tensorHom (C.rightUnitor C.unit).hom (C.id Z))`
    -- Even simpler: compose pentagon(I, I, X, Y) with (id_I ⊗ λ_{X ⊗ Y}) on the right!
    have hA : C.comp (C.assoc (C.tensorObj C.unit C.unit) X Y).hom
        (C.comp (C.assoc C.unit C.unit (C.tensorObj X Y)).hom
          (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj X Y)).hom)) =
        C.comp (C.tensorHom (C.tensorHom (C.rightUnitor C.unit).hom (C.id X)) (C.id Y))
          (C.assoc C.unit X Y).hom := by
      rw [htri1, ← C.tensor_id X Y, ← C.assoc_nat (C.rightUnitor C.unit).hom (C.id X) (C.id Y)]
    have hB : C.comp (C.tensorHom (C.assoc C.unit C.unit X).hom (C.id Y))
        (C.comp (C.assoc C.unit (C.tensorObj C.unit X) Y).hom
          (C.comp (C.tensorHom (C.id C.unit) (C.assoc C.unit X Y).hom)
            (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj X Y)).hom))) =
        C.comp (C.tensorHom (C.tensorHom (C.rightUnitor C.unit).hom (C.id X)) (C.id Y))
          (C.assoc C.unit X Y).hom := by
      rw [← C.comp_assoc (C.assoc C.unit (C.tensorObj C.unit X) Y).hom,
        ← C.comp_assoc (C.tensorHom (C.assoc C.unit C.unit X).hom (C.id Y)),
        hpent, C.comp_assoc, hA]
    -- Also expand RHS using triangle(I, X) and naturality of `λ`!
    have hC : C.comp (C.tensorHom (C.assoc C.unit C.unit X).hom (C.id Y))
        (C.comp (C.assoc C.unit (C.tensorObj C.unit X) Y).hom
          (C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor X).hom (C.id Y)))) =
        C.comp (C.tensorHom (C.tensorHom (C.rightUnitor C.unit).hom (C.id X)) (C.id Y))
          (C.assoc C.unit X Y).hom := by
      rw [← C.assoc_nat (C.id C.unit) (C.leftUnitor X).hom (C.id Y)]
      rw [← C.comp_assoc (C.tensorHom (C.assoc C.unit C.unit X).hom (C.id Y))]
      rw [← tensor_comp_id_right, htri2]
    have hD : C.comp (C.tensorHom (C.id C.unit) (C.assoc C.unit X Y).hom)
        (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj X Y)).hom) =
        C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor X).hom (C.id Y)) := by
      apply iso_cancel_left (C.assoc C.unit (C.tensorObj C.unit X) Y)
      apply iso_cancel_left (isoTensor (C.assoc C.unit C.unit X) (isoRefl Y))
      exact hB.trans hC.symm
    rw [tensor_comp_id_left, hD]
  have hnatL := C.leftUnitor_nat (C.comp (C.assoc C.unit X Y).hom (C.leftUnitor (C.tensorObj X Y)).hom)
  have hnatR := C.leftUnitor_nat (C.tensorHom (C.leftUnitor X).hom (C.id Y))
  rw [hnatL, hnatR] at h1
  exact iso_cancel_left (C.leftUnitor (C.tensorObj (C.tensorObj C.unit X) Y)) h1

/-- Kelly's lemma 2: `ρ_{X ⊗ Y} = α_{X, Y, I} ≫ (id_X ⊗ ρ_Y)`. -/
private theorem rightUnitor_tensor {C : MonoidalCat} (X Y : C.Obj) :
    C.comp (C.assoc X Y C.unit).hom (C.tensorHom (C.id X) (C.rightUnitor Y).hom) =
    (C.rightUnitor (C.tensorObj X Y)).hom := by
  have h1 : C.comp (C.tensorHom (C.comp (C.assoc X Y C.unit).hom (C.tensorHom (C.id X) (C.rightUnitor Y).hom)) (C.id C.unit))
      (C.rightUnitor (C.tensorObj X Y)).hom =
      C.comp (C.tensorHom (C.rightUnitor (C.tensorObj X Y)).hom (C.id C.unit))
      (C.rightUnitor (C.tensorObj X Y)).hom := by
    have hpent := C.pentagon X Y C.unit C.unit
    have htri1 := C.triangle (C.tensorObj X Y) C.unit
    have htri2 := C.triangle Y C.unit
    have hC : C.comp (C.tensorHom (C.assoc X Y C.unit).hom (C.id C.unit))
        (C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit).hom
          (C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).hom)
            (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.leftUnitor C.unit).hom)))) =
        C.comp (C.tensorHom (C.assoc X Y C.unit).hom (C.id C.unit))
          (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.rightUnitor Y).hom) (C.id C.unit))
            (C.assoc X Y C.unit).hom) := by
      congr 1
      rw [← tensor_comp_id_left, htri2, ← C.assoc_nat (C.id X) (C.rightUnitor Y).hom (C.id C.unit)]
    have hA' : C.comp (C.assoc (C.tensorObj X Y) C.unit C.unit).hom
        (C.comp (C.assoc X Y (C.tensorObj C.unit C.unit)).hom
          (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.leftUnitor C.unit).hom))) =
        C.comp (C.tensorHom (C.rightUnitor (C.tensorObj X Y)).hom (C.id C.unit))
          (C.assoc X Y C.unit).hom := by
      rw [← C.assoc_nat (C.id X) (C.id Y) (C.leftUnitor C.unit).hom,
        C.tensor_id, ← C.comp_assoc, htri1]
    have hB' : C.comp (C.tensorHom (C.assoc X Y C.unit).hom (C.id C.unit))
        (C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit).hom
          (C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).hom)
            (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.leftUnitor C.unit).hom)))) =
        C.comp (C.tensorHom (C.rightUnitor (C.tensorObj X Y)).hom (C.id C.unit))
          (C.assoc X Y C.unit).hom := by
      rw [← C.comp_assoc (C.assoc X (C.tensorObj Y C.unit) C.unit).hom,
        ← C.comp_assoc (C.tensorHom (C.assoc X Y C.unit).hom (C.id C.unit)),
        hpent, C.comp_assoc, hA']
    have hE : C.tensorHom (C.comp (C.assoc X Y C.unit).hom (C.tensorHom (C.id X) (C.rightUnitor Y).hom)) (C.id C.unit) =
        C.tensorHom (C.rightUnitor (C.tensorObj X Y)).hom (C.id C.unit) := by
      apply iso_cancel_right (C.assoc X Y C.unit)
      rw [tensor_comp_id_right, C.comp_assoc]
      exact hC.symm.trans hB'
    rw [hE]
  have hnatL := C.rightUnitor_nat (C.comp (C.assoc X Y C.unit).hom (C.tensorHom (C.id X) (C.rightUnitor Y).hom))
  have hnatR := C.rightUnitor_nat (C.rightUnitor (C.tensorObj X Y)).hom
  rw [hnatL, hnatR] at h1
  exact iso_cancel_left (C.rightUnitor (C.tensorObj (C.tensorObj X Y) C.unit)) h1

/-- Kelly's lemma 3: `λ_I = ρ_I`. -/
private theorem leftUnitor_unit_eq_rightUnitor_unit {C : MonoidalCat} :
    (C.leftUnitor C.unit).hom = (C.rightUnitor C.unit).hom := by
  have h1 := C.triangle C.unit C.unit
  have h2 := rightUnitor_tensor C.unit C.unit
  have h3 := leftUnitor_tensor C.unit C.unit
  -- From `leftUnitor_tensor I I`: `α_{I,I,I} ≫ λ_{I⊗I} = λ_I ⊗ id_I`
  -- From `triangle I I`: `α_{I,I,I} ≫ (id_I ⊗ λ_I) = ρ_I ⊗ id_I`
  -- From `leftUnitor_nat λ_I`: `(id_I ⊗ λ_I) ≫ λ_I = λ_{I⊗I} ≫ λ_I`, so `id_I ⊗ λ_I = λ_{I⊗I}`!
  have h4 : C.tensorHom (C.id C.unit) (C.leftUnitor C.unit).hom =
      (C.leftUnitor (C.tensorObj C.unit C.unit)).hom := by
    apply iso_cancel_right (C.leftUnitor C.unit)
    exact C.leftUnitor_nat (C.leftUnitor C.unit).hom
  have h5 : C.tensorHom (C.leftUnitor C.unit).hom (C.id C.unit) =
      C.tensorHom (C.rightUnitor C.unit).hom (C.id C.unit) := by
    rw [← h3, ← h4, h1]
  have h6 := congrArg (fun t => C.comp t (C.rightUnitor C.unit).hom) h5
  rw [C.rightUnitor_nat (C.leftUnitor C.unit).hom, C.rightUnitor_nat (C.rightUnitor C.unit).hom] at h6
  exact iso_cancel_left (C.rightUnitor (C.tensorObj C.unit C.unit)) h6

/-! ## Part 1: Strong Monoidal Functors & Equivalences vs. Frobenius Law -/

private theorem assoc_coh_inv {C D : MonoidalCat} (F : StrongMonoidalFunctor C D) (X Y Z : C.Obj) :
    D.comp (D.assoc (F.obj X) (F.obj Y) (F.obj Z)).inv
      (D.comp (D.tensorHom (F.mu X Y).hom (D.id (F.obj Z))) (F.mu (C.tensorObj X Y) Z).hom) =
    D.comp (D.tensorHom (D.id (F.obj X)) (F.mu Y Z).hom)
      (D.comp (F.mu X (C.tensorObj Y Z)).hom (F.map (C.assoc X Y Z).inv)) := by
  apply iso_cancel_left (D.assoc (F.obj X) (F.obj Y) (F.obj Z))
  have hcoh := F.assoc_coh X Y Z
  have h := congrArg (fun t => D.comp t (F.map (C.assoc X Y Z).inv)) hcoh
  rw [D.comp_assoc, D.comp_assoc, ← F.map_comp, (C.assoc X Y Z).hom_inv_id, F.map_id, D.comp_id] at h
  rw [← D.comp_assoc (D.assoc _ _ _).hom, (D.assoc _ _ _).hom_inv_id, D.id_comp]
  rw [h, D.comp_assoc, D.comp_assoc]

private theorem mapMonComon_frob_lhs_right {C D : MonoidalCat} (F : StrongMonoidalFunctor C D)
    (A : MonComonObj C) :
    D.comp (D.tensorHom (mapMonComon F A).comul (D.id (F.obj A.carrier)))
      (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).hom
        (D.tensorHom (D.id (F.obj A.carrier)) (mapMonComon F A).mul)) =
    D.comp (F.mu A.carrier A.carrier).hom
      (D.comp (F.map (C.comp (C.tensorHom A.comul (C.id A.carrier))
        (C.comp (C.assoc A.carrier A.carrier A.carrier).hom (C.tensorHom (C.id A.carrier) A.mul))))
        (F.mu A.carrier A.carrier).inv) := by
  dsimp only [mapMonComon]
  rw [tensor_comp_id_right, tensor_comp_id_left]
  rw [F.map_comp, F.map_comp]
  have hmid : D.comp (D.tensorHom (F.mu A.carrier A.carrier).inv (D.id (F.obj A.carrier)))
      (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).hom
        (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).hom)) =
      D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier).hom
        (D.comp (F.map (C.assoc A.carrier A.carrier A.carrier).hom)
          (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).inv) := by
    apply iso_cancel_left (isoTensor (F.mu A.carrier A.carrier) (isoRefl (F.obj A.carrier)))
    apply iso_cancel_right (F.mu A.carrier (C.tensorObj A.carrier A.carrier))
    dsimp only [isoTensor, isoRefl]
    rw [← D.comp_assoc (D.tensorHom (F.mu _ _).hom _), ← D.tensor_comp,
      (F.mu _ _).hom_inv_id, D.id_comp, D.tensor_id, D.id_comp]
    simp only [D.comp_assoc]
    rw [(F.mu _ _).inv_hom_id, D.comp_id]
    exact (F.assoc_coh A.carrier A.carrier A.carrier).symm
  have hnatL := F.mu_nat A.comul (C.id A.carrier)
  rw [F.map_id] at hnatL
  have hnatR := mu_inv_nat F (C.id A.carrier) A.mul
  rw [F.map_id] at hnatR
  have hstep : D.comp (D.tensorHom (F.map A.comul) (D.id (F.obj A.carrier)))
      (D.comp (D.tensorHom (F.mu A.carrier A.carrier).inv (D.id (F.obj A.carrier)))
        (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).hom
          (D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).hom)
            (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.mul))))) =
      D.comp (D.tensorHom (F.map A.comul) (D.id (F.obj A.carrier)))
        (D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier).hom
          (D.comp (F.map (C.assoc A.carrier A.carrier A.carrier).hom)
            (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).inv
              (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.mul))))) := by
    have h := congrArg (fun t => D.comp (D.tensorHom (F.map A.comul) (D.id (F.obj A.carrier)))
      (D.comp t (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.mul)))) hmid
    simp only [D.comp_assoc] at h ⊢
    exact h
  simp only [D.comp_assoc]
  rw [hstep]
  rw [← D.comp_assoc (D.tensorHom (F.map A.comul) _) (F.mu _ _).hom, hnatL]
  simp only [D.comp_assoc]
  rw [← hnatR]

private theorem mapMonComon_frob_lhs_left {C D : MonoidalCat} (F : StrongMonoidalFunctor C D)
    (A : MonComonObj C) :
    D.comp (D.tensorHom (D.id (F.obj A.carrier)) (mapMonComon F A).comul)
      (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).inv
        (D.tensorHom (mapMonComon F A).mul (D.id (F.obj A.carrier)))) =
    D.comp (F.mu A.carrier A.carrier).hom
      (D.comp (F.map (C.comp (C.tensorHom (C.id A.carrier) A.comul)
        (C.comp (C.assoc A.carrier A.carrier A.carrier).inv (C.tensorHom A.mul (C.id A.carrier)))))
        (F.mu A.carrier A.carrier).inv) := by
  dsimp only [mapMonComon]
  rw [tensor_comp_id_left, tensor_comp_id_right]
  rw [F.map_comp, F.map_comp]
  have hmid : D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv)
      (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).inv
        (D.tensorHom (F.mu A.carrier A.carrier).hom (D.id (F.obj A.carrier)))) =
      D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).hom
        (D.comp (F.map (C.assoc A.carrier A.carrier A.carrier).inv)
          (F.mu (C.tensorObj A.carrier A.carrier) A.carrier).inv) := by
    apply iso_cancel_left (isoTensor (isoRefl (F.obj A.carrier)) (F.mu A.carrier A.carrier))
    apply iso_cancel_right (F.mu (C.tensorObj A.carrier A.carrier) A.carrier)
    dsimp only [isoTensor, isoRefl]
    rw [← D.comp_assoc (D.tensorHom _ (F.mu _ _).hom), ← D.tensor_comp,
      D.id_comp, (F.mu _ _).hom_inv_id, D.tensor_id, D.id_comp]
    simp only [D.comp_assoc]
    rw [(F.mu _ _).inv_hom_id, D.comp_id]
    exact assoc_coh_inv F A.carrier A.carrier A.carrier
  have hnatL := F.mu_nat (C.id A.carrier) A.comul
  rw [F.map_id] at hnatL
  have hnatR := mu_inv_nat F A.mul (C.id A.carrier)
  rw [F.map_id] at hnatR
  have hstep : D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.comul))
      (D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv)
        (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).inv
          (D.comp (D.tensorHom (F.mu A.carrier A.carrier).hom (D.id (F.obj A.carrier)))
            (D.tensorHom (F.map A.mul) (D.id (F.obj A.carrier)))))) =
      D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.comul))
        (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).hom
          (D.comp (F.map (C.assoc A.carrier A.carrier A.carrier).inv)
            (D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier).inv
              (D.tensorHom (F.map A.mul) (D.id (F.obj A.carrier)))))) := by
    have h := congrArg (fun t => D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.comul))
      (D.comp t (D.tensorHom (F.map A.mul) (D.id (F.obj A.carrier))))) hmid
    simp only [D.comp_assoc] at h ⊢
    exact h
  simp only [D.comp_assoc]
  rw [hstep]
  rw [← D.comp_assoc (D.tensorHom _ (F.map A.comul)) (F.mu _ _).hom, hnatL]
  simp only [D.comp_assoc]
  rw [← hnatR]

private theorem mapMonComon_frob_rhs {C D : MonoidalCat} (F : StrongMonoidalFunctor C D)
    (A : MonComonObj C) :
    D.comp (mapMonComon F A).mul (mapMonComon F A).comul =
    D.comp (F.mu A.carrier A.carrier).hom
      (D.comp (F.map (C.comp A.mul A.comul)) (F.mu A.carrier A.carrier).inv) := by
  dsimp only [mapMonComon]
  rw [F.map_comp]
  simp only [D.comp_assoc]

private theorem strongMonoidalEquiv_faithful {C D : MonoidalCat} (E : StrongMonoidalEquiv C D)
    {X Y : C.Obj} {f g : C.Hom X Y} (h : E.toFun.map f = E.toFun.map g) : f = g := by
  have h1 := congrArg E.invFun.map h
  have hn1 := E.unitIso.naturality f
  have hn2 := E.unitIso.naturality g
  dsimp only [idFunctor, compFunctor] at hn1 hn2
  apply iso_cancel_right (E.unitIso.app Y)
  dsimp only [idFunctor, compFunctor]
  rw [hn1, hn2, h1]

private theorem strongMonoidalEquiv_frobenius_iff {C D : MonoidalCat}
    (E : StrongMonoidalEquiv C D) (A : MonComonObj C) :
    SatisfiesFrobeniusLaw A ↔ SatisfiesFrobeniusLaw (mapMonComon E.toFun A) := by
  have hL_eq := mapMonComon_frob_lhs_left E.toFun A
  have hR_eq := mapMonComon_frob_lhs_right E.toFun A
  have hRHS_eq := mapMonComon_frob_rhs E.toFun A
  constructor
  · intro ⟨hL, hR⟩
    constructor
    · exact hL_eq.trans ((congrArg (fun t => D.comp (E.toFun.mu A.carrier A.carrier).hom
        (D.comp (E.toFun.map t) (E.toFun.mu A.carrier A.carrier).inv)) hL).trans hRHS_eq.symm)
    · exact hR_eq.trans ((congrArg (fun t => D.comp (E.toFun.mu A.carrier A.carrier).hom
        (D.comp (E.toFun.map t) (E.toFun.mu A.carrier A.carrier).inv)) hR).trans hRHS_eq.symm)
  · intro ⟨hL, hR⟩
    have hL' := iso_cancel_right_inv (E.toFun.mu A.carrier A.carrier)
      (iso_cancel_left (E.toFun.mu A.carrier A.carrier) (hL_eq.symm.trans (hL.trans hRHS_eq)))
    have hR' := iso_cancel_right_inv (E.toFun.mu A.carrier A.carrier)
      (iso_cancel_left (E.toFun.mu A.carrier A.carrier) (hR_eq.symm.trans (hR.trans hRHS_eq)))
    exact ⟨strongMonoidalEquiv_faithful E hL', strongMonoidalEquiv_faithful E hR'⟩

private theorem strict_frobenius_iff {S : StrictMonoidalCat} (A : MonComonObj S.toMonoidalCat) :
    SatisfiesFrobeniusLaw A ↔ SatisfiesStrictFrobeniusLaw A := by
  have hgen : ∀ {X Y Z : S.Obj} (h : X = Y) (f : S.Hom Y Z),
      S.comp (castHom (C := S.toSmallCat) rfl h (S.id X)) f =
      castHom (C := S.toSmallCat) h.symm rfl f := by
    intro X Y Z h f; subst h; exact S.id_comp f
  have hgen' : ∀ {X Y Z : S.Obj} (h : Y = X) (f : S.Hom Y Z),
      S.comp (castHom (C := S.toSmallCat) h rfl (S.id Y)) f =
      castHom (C := S.toSmallCat) h rfl f := by
    intro X Y Z h f; subst h; exact S.id_comp f
  unfold SatisfiesFrobeniusLaw SatisfiesStrictFrobeniusLaw
  dsimp only [StrictMonoidalCat.toMonoidalCat]
  rw [hgen' (S.tensorObj_assoc A.carrier A.carrier A.carrier),
    hgen (S.tensorObj_assoc A.carrier A.carrier A.carrier)]

/-! ## Part 2: Mac Lane's List-of-Objects Strictification -/

private def evalList (C : MonoidalCat) : List C.Obj → C.Obj
  | [] => C.unit
  | X :: L => C.tensorObj X (evalList C L)

private def evalAppend (C : MonoidalCat) : ∀ (L₁ L₂ : List C.Obj),
    Iso (C := C.toSmallCat) (evalList C (L₁ ++ L₂)) (C.tensorObj (evalList C L₁) (evalList C L₂))
  | [], L₂ => isoSymm (C.leftUnitor (evalList C L₂))
  | X :: L₁, L₂ =>
      isoComp (isoTensor (isoRefl X) (evalAppend C L₁ L₂))
        (isoSymm (C.assoc X (evalList C L₁) (evalList C L₂)))

private theorem castHom_id_comp {C : SmallCat} {X Y Z : C.Obj} (h : X = Y) (f : C.Hom Y Z) :
    C.comp (castHom (C := C) rfl h (C.id X)) f = castHom (C := C) h.symm rfl f := by
  subst h; exact C.id_comp f

private theorem castHom_comp_id {C : SmallCat} {X Y Z : C.Obj} (h : Y = Z) (f : C.Hom X Y) :
    C.comp f (castHom (C := C) rfl h (C.id Y)) = castHom (C := C) rfl h f := by
  subst h; exact C.comp_id f

private theorem castHom_comp {C : SmallCat} {X X' Y Y' Z Z' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (f : C.Hom X Y) (g : C.Hom Y Z) :
    castHom (C := C) hX hZ (C.comp f g) =
    C.comp (castHom (C := C) hX hY f) (castHom (C := C) hY hZ g) := by
  subst hX; subst hY; subst hZ; rfl

private theorem castHom_castHom {C : SmallCat} {X X' X'' Y Y' Y'' : C.Obj}
    (hX₁ : X = X') (hY₁ : Y = Y') (hX₂ : X' = X'') (hY₂ : Y' = Y'') (f : C.Hom X Y) :
    castHom (C := C) hX₂ hY₂ (castHom (C := C) hX₁ hY₁ f) =
    castHom (C := C) (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  subst hX₁; subst hY₁; subst hX₂; subst hY₂; rfl

private theorem castHom_rfl {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) :
    castHom (C := C) rfl rfl f = f := rfl

private theorem tensorHom_castHom {C : MonoidalCat} {X₁ X₁' Y₁ Y₁' X₂ X₂' Y₂ Y₂' : C.Obj}
    (hX₁ : X₁ = X₁') (hY₁ : Y₁ = Y₁') (hX₂ : X₂ = X₂') (hY₂ : Y₂ = Y₂')
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorHom (castHom (C := C.toSmallCat) hX₁ hY₁ f) (castHom (C := C.toSmallCat) hX₂ hY₂ g) =
    castHom (C := C.toSmallCat) (congrArg₂ C.tensorObj hX₁ hX₂) (congrArg₂ C.tensorObj hY₁ hY₂)
      (C.tensorHom f g) := by
  subst hX₁; subst hY₁; subst hX₂; subst hY₂; rfl

private theorem evalAppend_nil_right (C : MonoidalCat) : ∀ L : List C.Obj,
    C.comp (evalAppend C L []).hom (C.rightUnitor (evalList C L)).hom =
    castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_nil L)) (C.id (evalList C (L ++ [])))
  | [] => by
      dsimp only [evalAppend, isoSymm, evalList, castHom]
      rw [← leftUnitor_unit_eq_rightUnitor_unit]
      exact (C.leftUnitor C.unit).inv_hom_id
  | X :: L => by
      dsimp only [List.cons_append, evalAppend, isoComp, isoTensor, isoRefl, isoSymm]
      refine (C.comp_assoc _ _ _).trans ?_
      have hru : C.comp (C.assoc X (evalList C L) C.unit).inv (C.rightUnitor (C.tensorObj X (evalList C L))).hom =
          C.tensorHom (C.id X) (C.rightUnitor (evalList C L)).hom := by
        apply iso_cancel_left (C.assoc X (evalList C L) C.unit)
        rw [← C.comp_assoc, (C.assoc X (evalList C L) C.unit).hom_inv_id, C.id_comp]
        exact (rightUnitor_tensor X (evalList C L)).symm
      erw [hru, ← tensor_comp_id_left, evalAppend_nil_right C L]
      have h1 := tensorHom_castHom (C := C) rfl rfl rfl (congrArg (evalList C) (List.append_nil L))
        (C.id X) (C.id (evalList C (L ++ [])))
      rw [castHom_rfl, C.tensor_id] at h1
      exact h1

private theorem evalAppend_assoc (C : MonoidalCat) : ∀ (L₁ L₂ L₃ : List C.Obj),
    C.comp (evalAppend C (L₁ ++ L₂) L₃).hom
      (C.comp (C.tensorHom (evalAppend C L₁ L₂).hom (C.id (evalList C L₃)))
        (C.assoc (evalList C L₁) (evalList C L₂) (evalList C L₃)).hom) =
    C.comp (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_assoc L₁ L₂ L₃)) (C.id _))
      (C.comp (evalAppend C L₁ (L₂ ++ L₃)).hom
        (C.tensorHom (C.id (evalList C L₁)) (evalAppend C L₂ L₃).hom))
  | [], L₂, L₃ => by
      dsimp only [evalAppend, isoSymm, evalList, castHom]
      rw [C.id_comp]
      have hlt : C.comp (C.tensorHom (C.leftUnitor (evalList C L₂)).inv (C.id (evalList C L₃)))
          (C.assoc C.unit (evalList C L₂) (evalList C L₃)).hom =
          (C.leftUnitor (C.tensorObj (evalList C L₂) (evalList C L₃))).inv := by
        apply iso_cancel_left (isoTensor (C.leftUnitor (evalList C L₂)) (isoRefl (evalList C L₃)))
        apply iso_cancel_right (C.leftUnitor (C.tensorObj (evalList C L₂) (evalList C L₃)))
        dsimp only [isoTensor, isoRefl]
        rw [← C.comp_assoc, ← tensor_comp_id_right, (C.leftUnitor _).hom_inv_id, C.tensor_id, C.id_comp]
        rw [C.comp_assoc, (C.leftUnitor _).inv_hom_id, C.comp_id]
        exact leftUnitor_tensor (evalList C L₂) (evalList C L₃)
      rw [hlt]
      exact leftUnitor_inv_nat (evalAppend C L₂ L₃).hom
  | X :: L₁, L₂, L₃ => by
      dsimp only [List.cons_append, evalAppend, isoComp, isoTensor, isoRefl, isoSymm, evalList]
      have ih := evalAppend_assoc C L₁ L₂ L₃
      -- Lift `ih` by `C.tensorHom (C.id X) _` and combine with `C.pentagon`!
      have hih := congrArg (C.tensorHom (C.id X)) ih
      rw [tensor_comp_id_left, tensor_comp_id_left, tensor_comp_id_left, tensor_comp_id_left] at hih
      -- On the LHS, pull `(C.assoc X (evalList (L₁ ++ L₂)) (evalList L₃)).inv` past `((id X ⊗ evalAppend L₁ L₂) ≫ α⁻¹) ⊗ id`
      have h1 : C.comp (C.assoc X (evalList C (L₁ ++ L₂)) (evalList C L₃)).inv
          (C.comp (C.tensorHom (C.comp (C.tensorHom (C.id X) (evalAppend C L₁ L₂).hom)
              (C.assoc X (evalList C L₁) (evalList C L₂)).inv) (C.id (evalList C L₃)))
            (C.assoc (C.tensorObj X (evalList C L₁)) (evalList C L₂) (evalList C L₃)).hom) =
          C.comp (C.tensorHom (C.id X) (C.tensorHom (evalAppend C L₁ L₂).hom (C.id (evalList C L₃))))
            (C.comp (C.tensorHom (C.id X) (C.assoc (evalList C L₁) (evalList C L₂) (evalList C L₃)).hom)
              (C.assoc X (evalList C L₁) (C.tensorObj (evalList C L₂) (evalList C L₃))).inv) := by
        rw [tensor_comp_id_right, ← C.comp_assoc (C.assoc _ _ _).inv,
          ← C.comp_assoc (C.assoc _ _ _).inv,
          ← assoc_inv_nat (C.id X) (evalAppend C L₁ L₂).hom (C.id (evalList C L₃)),
          C.comp_assoc, C.comp_assoc]
        congr 1
        -- Now prove `α_{X, L₁⊗L₂, L₃}⁻¹ ≫ (α_{X, L₁, L₂}⁻¹ ⊗ id) ≫ α_{X⊗L₁, L₂, L₃} = (id ⊗ α_{L₁, L₂, L₃}) ≫ α_{X, L₁, L₂⊗L₃}⁻¹`
        -- This is literally `pentagon X (evalList L₁) (evalList L₂) (evalList L₃)`!
        apply iso_cancel_left (C.assoc X (C.tensorObj (evalList C L₁) (evalList C L₂)) (evalList C L₃))
        apply iso_cancel_left (isoTensor (C.assoc X (evalList C L₁) (evalList C L₂)) (isoRefl (evalList C L₃)))
        apply iso_cancel_right (C.assoc X (evalList C L₁) (C.tensorObj (evalList C L₂) (evalList C L₃)))
        dsimp only [isoTensor, isoRefl]
        simp only [C.comp_assoc]
        rw [← C.comp_assoc (C.assoc X (C.tensorObj _ _) _).hom (C.assoc _ _ _).inv,
          (C.assoc _ _ _).hom_inv_id, C.id_comp,
          ← C.comp_assoc (C.tensorHom (C.assoc _ _ _).hom _) (C.tensorHom (C.assoc _ _ _).inv _),
          ← tensor_comp_id_right, (C.assoc _ _ _).hom_inv_id, C.tensor_id, C.id_comp]
        rw [(C.assoc X (evalList C L₁) (C.tensorObj _ _)).inv_hom_id, C.comp_id]
        exact (C.pentagon X (evalList C L₁) (evalList C L₂) (evalList C L₃)).symm
      have hih' := congrArg (fun t => C.comp t (C.assoc X (evalList C L₁) (C.tensorObj (evalList C L₂) (evalList C L₃))).inv) hih
      simp only [C.comp_assoc] at hih'
      rw [C.comp_assoc, h1, hih']
      have hcast : C.tensorHom (C.id X)
          (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_assoc L₁ L₂ L₃)) (C.id _)) =
          castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_assoc (X :: L₁) L₂ L₃)) (C.id _) := by
        have h := tensorHom_castHom (C := C) rfl rfl rfl (congrArg (evalList C) (List.append_assoc L₁ L₂ L₃))
          (C.id X) (C.id _)
        rw [castHom_rfl, C.tensor_id] at h
        exact h
      rw [hcast]
      refine congrArg (C.comp (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_assoc (X :: L₁) L₂ L₃)) (C.id _))) ?_
      rw [C.comp_assoc]
      refine congrArg (C.comp (C.tensorHom (C.id X) (evalAppend C L₁ (L₂ ++ L₃)).hom)) ?_
      rw [← C.tensor_id X (evalList C L₁)]
      exact assoc_inv_nat (C.id X) (C.id (evalList C L₁)) (evalAppend C L₂ L₃).hom

private def strictifySmallCat (C : MonoidalCat) : SmallCat where
  Obj := List C.Obj
  Hom := fun X Y => C.Hom (evalList C X) (evalList C Y)
  id := fun X => C.id (evalList C X)
  comp := fun f g => C.comp f g
  id_comp := fun f => C.id_comp f
  comp_id := fun f => C.comp_id f
  comp_assoc := fun f g h => C.comp_assoc f g h

private def strictify (C : MonoidalCat) : StrictMonoidalCat where
  Obj := List C.Obj
  Hom := fun L₁ L₂ => C.Hom (evalList C L₁) (evalList C L₂)
  id := fun L => C.id (evalList C L)
  comp := fun f g => C.comp f g
  id_comp := fun f => C.id_comp f
  comp_id := fun f => C.comp_id f
  comp_assoc := fun f g h => C.comp_assoc f g h
  tensorObj := fun L₁ L₂ => L₁ ++ L₂
  tensorHom := fun {L₁ L₁' L₂ L₂'} f g =>
    C.comp (evalAppend C L₁ L₂).hom (C.comp (C.tensorHom f g) (evalAppend C L₁' L₂').inv)
  tensor_id := fun L₁ L₂ => by
    rw [C.tensor_id, C.id_comp, (evalAppend C L₁ L₂).hom_inv_id]
  tensor_comp := fun f₁ g₁ f₂ g₂ => by
    rw [C.tensor_comp]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (evalAppend C _ _).inv, (evalAppend C _ _).inv_hom_id, C.id_comp]
  unit := []
  tensorObj_assoc := List.append_assoc
  tensorObj_unit_left := List.nil_append
  tensorObj_unit_right := List.append_nil
  tensorHom_assoc := fun {L₁ L₁' L₂ L₂' L₃ L₃'} f g h => by
    -- Express both sides via `evalAppend_assoc`!
    have hL := evalAppend_assoc C L₁ L₂ L₃
    have hR := evalAppend_assoc C L₁' L₂' L₃'
    have h1 : C.comp (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_assoc L₁ L₂ L₃)) (C.id _))
        (C.comp (evalAppend C L₁ (L₂ ++ L₃)).hom
          (C.comp (C.tensorHom f (C.comp (evalAppend C L₂ L₃).hom (C.comp (C.tensorHom g h) (evalAppend C L₂' L₃').inv)))
            (evalAppend C L₁' (L₂' ++ L₃')).inv)) =
        C.comp (C.comp (evalAppend C (L₁ ++ L₂) L₃).hom
          (C.comp (C.tensorHom (C.comp (evalAppend C L₁ L₂).hom (C.comp (C.tensorHom f g) (evalAppend C L₁' L₂').inv)) h)
            (evalAppend C (L₁' ++ L₂') L₃').inv))
          (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_assoc L₁' L₂' L₃')) (C.id _)) := by
      -- Expand tensor_comp on both sides and apply `hL`, `hR`, `assoc_nat`!
      have htL : C.tensorHom f (C.comp (evalAppend C L₂ L₃).hom (C.comp (C.tensorHom g h) (evalAppend C L₂' L₃').inv)) =
          C.comp (C.tensorHom (C.id (evalList C L₁)) (evalAppend C L₂ L₃).hom)
            (C.comp (C.tensorHom f (C.tensorHom g h)) (C.tensorHom (C.id (evalList C L₁')) (evalAppend C L₂' L₃').inv)) := by
        rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id]
      have htR : C.tensorHom (C.comp (evalAppend C L₁ L₂).hom (C.comp (C.tensorHom f g) (evalAppend C L₁' L₂').inv)) h =
          C.comp (C.tensorHom (evalAppend C L₁ L₂).hom (C.id (evalList C L₃)))
            (C.comp (C.tensorHom (C.tensorHom f g) h) (C.tensorHom (evalAppend C L₁' L₂').inv (C.id (evalList C L₃')))) := by
        rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id]
      rw [htL, htR]
      -- Simplify LHS using `← hL`
      have hLHS : C.comp (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_assoc L₁ L₂ L₃)) (C.id _))
          (C.comp (evalAppend C L₁ (L₂ ++ L₃)).hom
            (C.comp (C.tensorHom (C.id (evalList C L₁)) (evalAppend C L₂ L₃).hom)
              (C.comp (C.tensorHom f (C.tensorHom g h))
                (C.comp (C.tensorHom (C.id (evalList C L₁')) (evalAppend C L₂' L₃').inv)
                  (evalAppend C L₁' (L₂' ++ L₃')).inv)))) =
          C.comp (evalAppend C (L₁ ++ L₂) L₃).hom
            (C.comp (C.tensorHom (evalAppend C L₁ L₂).hom (C.id (evalList C L₃)))
              (C.comp (C.assoc (evalList C L₁) (evalList C L₂) (evalList C L₃)).hom
                (C.comp (C.tensorHom f (C.tensorHom g h))
                  (C.comp (C.tensorHom (C.id (evalList C L₁')) (evalAppend C L₂' L₃').inv)
                    (evalAppend C L₁' (L₂' ++ L₃')).inv)))) := by
        rw [← C.comp_assoc (evalAppend C L₁ (L₂ ++ L₃)).hom,
          ← C.comp_assoc (castHom (C := C.toSmallCat) rfl _ _), ← hL]
        simp only [C.comp_assoc]
      simp only [C.comp_assoc] at hLHS ⊢
      rw [hLHS]
      -- Pull `C.assoc_nat f g h` across!
      rw [← C.comp_assoc (C.assoc _ _ _).hom (C.tensorHom f (C.tensorHom g h)), ← C.assoc_nat f g h]
      simp only [C.comp_assoc]
      congr 1; congr 1; congr 1
      -- Remaining goal: `α ≫ (id ⊗ evalAppend⁻¹) ≫ evalAppend⁻¹ = (evalAppend⁻¹ ⊗ id) ≫ evalAppend⁻¹ ≫ castHom`
      apply iso_cancel_left (isoTensor (evalAppend C L₁' L₂') (isoRefl (evalList C L₃')))
      apply iso_cancel_left (evalAppend C (L₁' ++ L₂') L₃')
      apply iso_cancel_right (evalAppend C L₁' (L₂' ++ L₃'))
      apply iso_cancel_right (isoTensor (isoRefl (evalList C L₁')) (evalAppend C L₂' L₃'))
      dsimp only [isoTensor, isoRefl]
      simp only [C.comp_assoc]
      rw [← C.comp_assoc (evalAppend C L₁' (L₂' ++ L₃')).inv (evalAppend C L₁' (L₂' ++ L₃')).hom,
        (evalAppend C L₁' (L₂' ++ L₃')).inv_hom_id, C.id_comp,
        ← tensor_comp_id_left, (evalAppend C L₂' L₃').inv_hom_id, C.tensor_id, C.comp_id]
      rw [← C.comp_assoc (C.tensorHom (evalAppend C L₁' L₂').hom _) (C.tensorHom (evalAppend C L₁' L₂').inv _),
        ← tensor_comp_id_right, (evalAppend C L₁' L₂').hom_inv_id, C.tensor_id, C.id_comp,
        ← C.comp_assoc (evalAppend C (L₁' ++ L₂') L₃').hom (evalAppend C (L₁' ++ L₂') L₃').inv,
        (evalAppend C (L₁' ++ L₂') L₃').hom_inv_id, C.id_comp]
      exact hR
    -- Convert `castHom` equality from `h1`!
    have hgen : ∀ {A A' B B' : List C.Obj} (hA : A = A') (hB : B = B')
        (u : C.Hom (evalList C A) (evalList C B)) (v : C.Hom (evalList C A') (evalList C B')),
        C.comp (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) hA) (C.id _)) v =
        C.comp u (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) hB) (C.id _)) →
        castHom (C := strictifySmallCat C) hA hB u = v := by
      intro A A' B B' hA hB u v huv
      subst hA; subst hB
      dsimp only [castHom] at huv ⊢
      rw [C.id_comp, C.comp_id] at huv
      exact huv.symm
    exact hgen (List.append_assoc L₁ L₂ L₃) (List.append_assoc L₁' L₂' L₃') _ _ h1
  tensorHom_unit_left := fun {L₁ L₂} f => by
    change C.comp (C.leftUnitor (evalList C L₁)).inv
        (C.comp (C.tensorHom (C.id C.unit) f) (C.leftUnitor (evalList C L₂)).hom) = f
    rw [C.leftUnitor_nat f, ← C.comp_assoc, (C.leftUnitor _).inv_hom_id, C.id_comp]
  tensorHom_unit_right := fun {L₁ L₂} f => by
    have h1 : C.comp (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_nil L₁)) (C.id _)) f =
        C.comp (C.comp (evalAppend C L₁ []).hom (C.comp (C.tensorHom f (C.id C.unit)) (evalAppend C L₂ []).inv))
          (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_nil L₂)) (C.id _)) := by
      rw [← evalAppend_nil_right C L₁, ← evalAppend_nil_right C L₂]
      erw [C.comp_assoc, C.comp_assoc, C.comp_assoc,
        ← C.comp_assoc (evalAppend C L₂ []).inv (evalAppend C L₂ []).hom,
        (evalAppend C L₂ []).inv_hom_id, C.id_comp, C.rightUnitor_nat f]
      rfl
    have hgen : ∀ {A A' B B' : List C.Obj} (hA : A = A') (hB : B = B')
        (u : C.Hom (evalList C A) (evalList C B)) (v : C.Hom (evalList C A') (evalList C B')),
        C.comp (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) hA) (C.id _)) v =
        C.comp u (castHom (C := C.toSmallCat) rfl (congrArg (evalList C) hB) (C.id _)) →
        castHom (C := strictifySmallCat C) hA hB u = v := by
      intro A A' B B' hA hB u v huv
      subst hA; subst hB
      dsimp only [castHom] at huv ⊢
      rw [C.id_comp, C.comp_id] at huv
      exact huv.symm
    exact hgen (List.append_nil L₁) (List.append_nil L₂) _ _ h1

private def strictifyToFun (C : MonoidalCat) :
    StrongMonoidalFunctor (strictify C).toMonoidalCat C where
  obj := evalList C
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  eps := isoRefl C.unit
  mu := fun L₁ L₂ => isoSymm (evalAppend C L₁ L₂)
  mu_nat := fun f g => by
    dsimp only [strictify, StrictMonoidalCat.toMonoidalCat, isoSymm]
    erw [← C.comp_assoc, (evalAppend C _ _).inv_hom_id, C.id_comp]
  assoc_coh := fun (L₁ L₂ L₃ : List C.Obj) => by
    dsimp only [strictify, StrictMonoidalCat.toMonoidalCat, isoSymm]
    have h := evalAppend_assoc C L₁ L₂ L₃
    have hcast : castHom (C := strictifySmallCat C) rfl (List.append_assoc L₁ L₂ L₃) (C.id _) =
        castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_assoc L₁ L₂ L₃)) (C.id _) := by
      have hgen : ∀ {A B : List C.Obj} (heq : A = B),
          castHom (C := strictifySmallCat C) rfl heq (C.id (evalList C A)) =
          castHom (C := C.toSmallCat) rfl (congrArg (evalList C) heq) (C.id (evalList C A)) := by
        intro A B heq; subst heq; rfl
      exact hgen (List.append_assoc L₁ L₂ L₃)
    erw [hcast]
    apply iso_cancel_left (isoTensor (evalAppend C L₁ L₂) (isoRefl (evalList C L₃)))
    apply iso_cancel_left (evalAppend C (L₁ ++ L₂) L₃)
    apply iso_cancel_right (evalAppend C L₁ (L₂ ++ L₃))
    apply iso_cancel_right (isoTensor (isoRefl (evalList C L₁)) (evalAppend C L₂ L₃))
    dsimp only [isoTensor, isoRefl]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.tensorHom (evalAppend C L₁ L₂).hom _) (C.tensorHom (evalAppend C L₁ L₂).inv _),
      ← tensor_comp_id_right, (evalAppend C L₁ L₂).hom_inv_id, C.tensor_id, C.id_comp,
      ← C.comp_assoc (evalAppend C (L₁ ++ L₂) L₃).hom (evalAppend C (L₁ ++ L₂) L₃).inv,
      (evalAppend C (L₁ ++ L₂) L₃).hom_inv_id, C.id_comp]
    rw [← C.comp_assoc (evalAppend C L₁ (L₂ ++ L₃)).inv (evalAppend C L₁ (L₂ ++ L₃)).hom,
      (evalAppend C L₁ (L₂ ++ L₃)).inv_hom_id, C.id_comp,
      ← tensor_comp_id_left, (evalAppend C L₂ L₃).inv_hom_id, C.tensor_id, C.comp_id]
    exact h.symm
  leftUnitor_coh := fun L => by
    change C.comp (C.tensorHom (C.id C.unit) (C.id (evalList C L)))
        (C.comp (C.leftUnitor (evalList C L)).hom (C.id (evalList C L))) =
        (C.leftUnitor (evalList C L)).hom
    rw [C.tensor_id, C.id_comp, C.comp_id]
  rightUnitor_coh := fun (L : List C.Obj) => by
    dsimp only [strictify, StrictMonoidalCat.toMonoidalCat, isoRefl, isoSymm]
    have hcast : castHom (C := strictifySmallCat C) rfl (List.append_nil L) (C.id _) =
        castHom (C := C.toSmallCat) rfl (congrArg (evalList C) (List.append_nil L)) (C.id _) := by
      have hgen : ∀ {A B : List C.Obj} (heq : A = B),
          castHom (C := strictifySmallCat C) rfl heq (C.id (evalList C A)) =
          castHom (C := C.toSmallCat) rfl (congrArg (evalList C) heq) (C.id (evalList C A)) := by
        intro A B heq; subst heq; rfl
      exact hgen (List.append_nil L)
    erw [C.tensor_id, C.id_comp, hcast]
    apply iso_cancel_left (evalAppend C L [])
    rw [← C.comp_assoc, (evalAppend C L []).hom_inv_id, C.id_comp]
    exact (evalAppend_nil_right C L).symm


private theorem evalAppend_singleton (C : MonoidalCat) (A : C.Obj) (L : List C.Obj) :
    (evalAppend C [A] L).hom =
      C.tensorHom (C.rightUnitor A).inv (C.id (evalList C L)) := by
  change C.comp (C.tensorHom (C.id A) (C.leftUnitor (evalList C L)).inv)
      (C.assoc A C.unit (evalList C L)).inv =
      C.tensorHom (C.rightUnitor A).inv (C.id (evalList C L))
  apply iso_cancel_right (C.assoc A C.unit (evalList C L))
  apply iso_cancel_right (isoTensor (isoRefl A) (C.leftUnitor (evalList C L)))
  apply iso_cancel_left (isoTensor (C.rightUnitor A) (isoRefl (evalList C L)))
  dsimp only [isoTensor, isoRefl]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.assoc A C.unit _).inv, (C.assoc A C.unit _).inv_hom_id, C.id_comp,
    ← tensor_comp_id_left, (C.leftUnitor _).inv_hom_id, C.tensor_id, C.comp_id]
  rw [← C.comp_assoc (C.tensorHom (C.rightUnitor A).hom _) (C.tensorHom (C.rightUnitor A).inv _),
    ← tensor_comp_id_right, (C.rightUnitor A).hom_inv_id, C.tensor_id, C.id_comp]
  exact (C.triangle A (evalList C L)).symm

private theorem evalAppend_singleton_inv (C : MonoidalCat) (A : C.Obj) (L : List C.Obj) :
    (evalAppend C [A] L).inv =
      C.tensorHom (C.rightUnitor A).hom (C.id (evalList C L)) := by
  dsimp only [evalAppend, isoComp, isoTensor, isoRefl, isoSymm, evalList]
  exact C.triangle A (evalList C L)

private def strictifyInvFun (C : MonoidalCat) :
    StrongMonoidalFunctor C (strictify C).toMonoidalCat where
  obj := fun X => [X]
  map := fun f => C.tensorHom f (C.id C.unit)
  map_id := fun X => C.tensor_id X C.unit
  map_comp := fun f g => tensor_comp_id_right f g
  eps := {
    hom := (C.rightUnitor C.unit).inv
    inv := (C.rightUnitor C.unit).hom
    hom_inv_id := (C.rightUnitor C.unit).inv_hom_id
    inv_hom_id := (C.rightUnitor C.unit).hom_inv_id
  }
  mu := fun X Y => {
    hom := (C.assoc X Y C.unit).inv
    inv := (C.assoc X Y C.unit).hom
    hom_inv_id := (C.assoc X Y C.unit).inv_hom_id
    inv_hom_id := (C.assoc X Y C.unit).hom_inv_id
  }
  mu_nat := fun {X₁ Y₁ X₂ Y₂} f g => by
    dsimp only [strictify, StrictMonoidalCat.toMonoidalCat, isoSymm]
    rw [evalAppend_singleton C X₁ [X₂], evalAppend_singleton_inv C Y₁ [Y₂]]
    dsimp only [evalList]
    have hmid : C.comp (C.tensorHom (C.rightUnitor X₁).inv (C.id (C.tensorObj X₂ C.unit)))
        (C.comp (C.tensorHom (C.tensorHom f (C.id C.unit)) (C.tensorHom g (C.id C.unit)))
          (C.tensorHom (C.rightUnitor Y₁).hom (C.id (C.tensorObj Y₂ C.unit)))) =
        C.tensorHom f (C.tensorHom g (C.id C.unit)) := by
      rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id,
        C.rightUnitor_nat f, ← C.comp_assoc, (C.rightUnitor X₁).inv_hom_id, C.id_comp]
    erw [hmid]
    exact assoc_inv_nat f g (C.id C.unit)
  assoc_coh := fun X Y Z => by
    dsimp only [strictify, StrictMonoidalCat.toMonoidalCat, isoSymm, castHom]
    rw [C.id_comp]
    -- Simplify RHS tensorHom: `evalAppend [X] [Y, Z]` and `(evalAppend [X] [Y ⊗ Z])⁻¹`
    have hR : C.comp (evalAppend C [X] [Y, Z]).hom
        (C.comp (C.tensorHom (C.id (evalList C [X])) (C.assoc Y Z C.unit).inv)
          (evalAppend C [X] [C.tensorObj Y Z]).inv) =
        C.tensorHom (C.id X) (C.assoc Y Z C.unit).inv := by
      rw [evalAppend_singleton C X [Y, Z], evalAppend_singleton_inv C X [C.tensorObj Y Z]]
      dsimp only [evalList]
      erw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id, C.id_comp,
        (C.rightUnitor X).inv_hom_id]
    -- Simplify LHS tensorHom: `evalAppend [X, Y] [Z]` and `(evalAppend [X ⊗ Y] [Z])⁻¹`
    have hL : C.comp (evalAppend C [X, Y] [Z]).hom
        (C.comp (C.tensorHom (C.assoc X Y C.unit).inv (C.id (evalList C [Z])))
          (evalAppend C [C.tensorObj X Y] [Z]).inv) =
        (C.assoc X Y (C.tensorObj Z C.unit)).inv := by
      rw [evalAppend_singleton_inv C (C.tensorObj X Y) [Z]]
      change C.comp (C.comp (C.tensorHom (C.id X) (evalAppend C [Y] [Z]).hom)
          (C.assoc X (C.tensorObj Y C.unit) (C.tensorObj Z C.unit)).inv)
        (C.comp (C.tensorHom (C.assoc X Y C.unit).inv (C.id (C.tensorObj Z C.unit)))
          (C.tensorHom (C.rightUnitor (C.tensorObj X Y)).hom (C.id (C.tensorObj Z C.unit)))) = _
      rw [evalAppend_singleton C Y [Z]]
      dsimp only [evalList]
      have hru : C.comp (C.assoc X Y C.unit).inv (C.rightUnitor (C.tensorObj X Y)).hom =
          C.tensorHom (C.id X) (C.rightUnitor Y).hom := by
        apply iso_cancel_left (C.assoc X Y C.unit)
        rw [← C.comp_assoc, (C.assoc X Y C.unit).hom_inv_id, C.id_comp]
        exact (rightUnitor_tensor X Y).symm
      rw [← tensor_comp_id_right, hru, C.comp_assoc,
        ← assoc_inv_nat (C.id X) (C.rightUnitor Y).hom (C.id (C.tensorObj Z C.unit)),
        ← C.comp_assoc]
      erw [← C.tensor_comp, C.id_comp, ← tensor_comp_id_right,
        (C.rightUnitor Y).inv_hom_id, C.tensor_id, C.tensor_id, C.id_comp]
    erw [hL, hR]
    change C.comp (C.assoc X Y (C.tensorObj Z C.unit)).inv
        (C.comp (C.assoc (C.tensorObj X Y) Z C.unit).inv (C.tensorHom (C.assoc X Y Z).hom (C.id C.unit))) =
      C.comp (C.tensorHom (C.id X) (C.assoc Y Z C.unit).inv) (C.assoc X (C.tensorObj Y Z) C.unit).inv
    -- Remaining goal: `α_{X, Y, Z⊗I}⁻¹ ≫ α_{X⊗Y, Z, I}⁻¹ ≫ (α_{X, Y, Z} ⊗ id_I) = (id_X ⊗ α_{Y, Z, I}⁻¹) ≫ α_{X, Y⊗Z, I}⁻¹`
    apply iso_cancel_left (C.assoc X Y (C.tensorObj Z C.unit))
    apply iso_cancel_left (C.assoc (C.tensorObj X Y) Z C.unit)
    apply iso_cancel_right (C.assoc X (C.tensorObj Y Z) C.unit)
    apply iso_cancel_right (isoTensor (isoRefl X) (C.assoc Y Z C.unit))
    dsimp only [isoTensor, isoRefl]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.assoc X Y (C.tensorObj Z C.unit)).hom (C.assoc _ _ _).inv,
      (C.assoc _ _ _).hom_inv_id, C.id_comp,
      ← C.comp_assoc (C.assoc (C.tensorObj X Y) Z C.unit).hom (C.assoc _ _ _).inv,
      (C.assoc _ _ _).hom_inv_id, C.id_comp]
    rw [← C.comp_assoc (C.assoc X (C.tensorObj Y Z) C.unit).inv (C.assoc _ _ _).hom,
      (C.assoc _ _ _).inv_hom_id, C.id_comp,
      ← tensor_comp_id_left, (C.assoc Y Z C.unit).inv_hom_id, C.tensor_id, C.comp_id]
    exact C.pentagon X Y Z C.unit
  leftUnitor_coh := fun X => by
    dsimp only [strictify, StrictMonoidalCat.toMonoidalCat, isoSymm, castHom]
    rw [evalAppend_singleton_inv C C.unit [X]]
    change C.comp (C.comp (C.leftUnitor (C.tensorObj X C.unit)).inv
        (C.comp (C.tensorHom (C.rightUnitor C.unit).inv (C.id (C.tensorObj X C.unit)))
          (C.tensorHom (C.rightUnitor C.unit).hom (C.id (C.tensorObj X C.unit)))))
      (C.comp (C.assoc C.unit X C.unit).inv (C.tensorHom (C.leftUnitor X).hom (C.id C.unit))) =
      C.id (C.tensorObj X C.unit)
    rw [← tensor_comp_id_right, (C.rightUnitor C.unit).inv_hom_id, C.tensor_id, C.comp_id]
    apply iso_cancel_left (C.leftUnitor (C.tensorObj X C.unit))
    apply iso_cancel_left (C.assoc C.unit X C.unit)
    rw [C.comp_id, ← C.comp_assoc (C.leftUnitor _).hom (C.leftUnitor _).inv,
      (C.leftUnitor _).hom_inv_id, C.id_comp,
      ← C.comp_assoc (C.assoc _ _ _).hom (C.assoc _ _ _).inv,
      (C.assoc _ _ _).hom_inv_id, C.id_comp]
    exact (leftUnitor_tensor X C.unit).symm
  rightUnitor_coh := fun X => by
    dsimp only [strictify, StrictMonoidalCat.toMonoidalCat, isoSymm, castHom]
    rw [evalAppend_singleton C X [], evalAppend_singleton_inv C X [C.unit]]
    dsimp only [evalList]
    have hmid : C.comp (C.tensorHom (C.rightUnitor X).inv (C.id C.unit))
        (C.comp (C.tensorHom (C.id (C.tensorObj X C.unit)) (C.rightUnitor C.unit).inv)
          (C.tensorHom (C.rightUnitor X).hom (C.id (C.tensorObj C.unit C.unit)))) =
        C.tensorHom (C.id X) (C.rightUnitor C.unit).inv := by
      rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id, C.id_comp,
        (C.rightUnitor X).inv_hom_id]
    erw [hmid]
    change C.comp (C.tensorHom (C.id X) (C.rightUnitor C.unit).inv)
        (C.comp (C.assoc X C.unit C.unit).inv (C.tensorHom (C.rightUnitor X).hom (C.id C.unit))) =
      C.id (C.tensorObj X C.unit)
    apply iso_cancel_left (isoTensor (isoRefl X) (C.rightUnitor C.unit))
    apply iso_cancel_left (C.assoc X C.unit C.unit)
    dsimp only [isoTensor, isoRefl]
    rw [C.comp_id,
      ← C.comp_assoc (C.tensorHom (C.id X) (C.rightUnitor C.unit).hom) (C.tensorHom (C.id X) (C.rightUnitor C.unit).inv),
      ← tensor_comp_id_left, (C.rightUnitor C.unit).hom_inv_id, C.tensor_id, C.id_comp,
      ← C.comp_assoc (C.assoc X C.unit C.unit).hom (C.assoc X C.unit C.unit).inv,
      (C.assoc X C.unit C.unit).hom_inv_id, C.id_comp]
    rw [← leftUnitor_unit_eq_rightUnitor_unit]
    exact (C.triangle X C.unit).symm

private def strictifyEquiv (C : MonoidalCat) :
    StrongMonoidalEquiv (strictify C).toMonoidalCat C where
  toFun := strictifyToFun C
  invFun := strictifyInvFun C
  unitIso := {
    app := fun L => {
      hom := (C.rightUnitor (evalList C L)).inv
      inv := (C.rightUnitor (evalList C L)).hom
      hom_inv_id := (C.rightUnitor (evalList C L)).inv_hom_id
      inv_hom_id := (C.rightUnitor (evalList C L)).hom_inv_id
    }
    naturality := fun f => by
      dsimp only [idFunctor, compFunctor, strictify, strictifyToFun, strictifyInvFun,
        StrictMonoidalCat.toMonoidalCat, isoSymm]
      exact rightUnitor_inv_nat (C := C) f
  }
  counitIso := {
    app := fun X => C.rightUnitor X
    naturality := fun f => by
      dsimp only [idFunctor, compFunctor, strictify, strictifyToFun, strictifyInvFun,
        StrictMonoidalCat.toMonoidalCat]
      exact C.rightUnitor_nat f
  }

private def equivSymm {C D : MonoidalCat} (E : StrongMonoidalEquiv C D) :
    StrongMonoidalEquiv D C where
  toFun := E.invFun
  invFun := E.toFun
  unitIso := {
    app := fun X => isoSymm (E.counitIso.app X)
    naturality := fun {X Y} f => by
      apply iso_cancel_left (E.counitIso.app X)
      apply iso_cancel_right (E.counitIso.app Y)
      dsimp only [isoSymm, idFunctor, compFunctor]
      erw [D.comp_assoc, D.comp_assoc, (E.counitIso.app Y).inv_hom_id, D.comp_id,
        ← D.comp_assoc (E.counitIso.app X).hom, (E.counitIso.app X).hom_inv_id, D.id_comp]
      exact (E.counitIso.naturality f).symm
  }
  counitIso := {
    app := fun X => isoSymm (E.unitIso.app X)
    naturality := fun {X Y} f => by
      apply iso_cancel_left (E.unitIso.app X)
      apply iso_cancel_right (E.unitIso.app Y)
      dsimp only [isoSymm, idFunctor, compFunctor]
      erw [C.comp_assoc, C.comp_assoc, (E.unitIso.app Y).inv_hom_id, C.comp_id,
        ← C.comp_assoc (E.unitIso.app X).hom, (E.unitIso.app X).hom_inv_id, C.id_comp]
      exact (E.unitIso.naturality f).symm
  }

private theorem part1_strictification (C : MonoidalCat) :
    ∃ (S : StrictMonoidalCat) (E : StrongMonoidalEquiv S.toMonoidalCat C),
      ∀ A : MonComonObj C,
        SatisfiesFrobeniusLaw A ↔ SatisfiesStrictFrobeniusLaw (mapMonComon E.invFun A) := by
  refine ⟨strictify C, strictifyEquiv C, fun A => ?_⟩
  exact (strongMonoidalEquiv_frobenius_iff (equivSymm (strictifyEquiv C)) A).trans
    (strict_frobenius_iff (mapMonComon (strictifyEquiv C).invFun A))

/-! ### Part 3: Concrete non-strict monoidal category (finite relations) and Frobenius witness -/

private inductive RelObj : Type where
  | two : RelObj
  | unit : RelObj
  | prod : RelObj → RelObj → RelObj

private def RelObj.decode : RelObj → Type
  | .two => Bool
  | .unit => Unit
  | .prod X Y => X.decode × Y.decode

private def smallRelMonCat : MonoidalCat where
  Obj := RelObj
  Hom := fun X Y => X.decode → Y.decode → Prop
  id := fun _ x y => x = y
  comp := fun R S x z => ∃ y, R x y ∧ S y z
  id_comp := fun R => by
    funext x y
    exact propext ⟨fun ⟨w, hw, hR⟩ => hw ▸ hR, fun hR => ⟨x, rfl, hR⟩⟩
  comp_id := fun R => by
    funext x y
    exact propext ⟨fun ⟨w, hR, hw⟩ => hw ▸ hR, fun hR => ⟨y, hR, rfl⟩⟩
  comp_assoc := fun R S T => by
    funext x w
    exact propext ⟨fun ⟨z, ⟨y, hR, hS⟩, hT⟩ => ⟨y, hR, z, hS, hT⟩,
      fun ⟨y, hR, z, hS, hT⟩ => ⟨z, ⟨y, hR, hS⟩, hT⟩⟩
  tensorObj := RelObj.prod
  tensorHom := fun R S p q => R p.1 q.1 ∧ S p.2 q.2
  tensor_id := fun X Y => by
    funext p q
    exact propext ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  tensor_comp := fun f₁ g₁ f₂ g₂ => by
    funext p r
    exact propext ⟨fun ⟨⟨y₁, hf₁, hg₁⟩, ⟨y₂, hf₂, hg₂⟩⟩ => ⟨(y₁, y₂), ⟨hf₁, hf₂⟩, ⟨hg₁, hg₂⟩⟩,
      fun ⟨⟨y₁, y₂⟩, ⟨hf₁, hf₂⟩, ⟨hg₁, hg₂⟩⟩ => ⟨⟨y₁, hf₁, hg₁⟩, ⟨y₂, hf₂, hg₂⟩⟩⟩
  unit := RelObj.unit
  assoc := fun X Y Z => {
    hom := fun p q => p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2
    inv := fun p q => p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2
    hom_inv_id := by
      funext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
      exact propext ⟨fun ⟨⟨a, b, c⟩, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ => by
        subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl,
        fun h => by cases h; exact ⟨(x, (y, z)), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
    inv_hom_id := by
      funext ⟨x, ⟨y, z⟩⟩ ⟨x', ⟨y', z'⟩⟩
      exact propext ⟨fun ⟨⟨⟨a, b⟩, c⟩, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ => by
        subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl,
        fun h => by cases h; exact ⟨((x, y), z), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
  }
  assoc_nat := fun f g h => by
    funext ⟨⟨x₁, x₂⟩, x₃⟩ ⟨y₁, ⟨y₂, y₃⟩⟩
    exact propext ⟨fun ⟨⟨⟨a, b⟩, c⟩, ⟨⟨hf, hg⟩, hh⟩, ⟨h1, h2, h3⟩⟩ => by
      subst h1; subst h2; subst h3; exact ⟨(x₁, (x₂, x₃)), ⟨rfl, rfl, rfl⟩, ⟨hf, ⟨hg, hh⟩⟩⟩,
      fun ⟨⟨a, ⟨b, c⟩⟩, ⟨h1, h2, h3⟩, ⟨hf, ⟨hg, hh⟩⟩⟩ => by
      subst h1; subst h2; subst h3; exact ⟨((y₁, y₂), y₃), ⟨⟨hf, hg⟩, hh⟩, ⟨rfl, rfl, rfl⟩⟩⟩
  leftUnitor := fun X => {
    hom := fun p q => p.2 = q
    inv := fun p q => p = q.2
    hom_inv_id := by
      funext ⟨⟨⟩, x⟩ ⟨⟨⟩, x'⟩
      exact propext ⟨fun ⟨y, h1, h2⟩ => by dsimp only at *; subst h1; subst h2; rfl,
        fun h => by cases h; exact ⟨x, rfl, rfl⟩⟩
    inv_hom_id := by
      funext x x'
      exact propext ⟨fun ⟨⟨⟨⟩, y⟩, h1, h2⟩ => by dsimp only at *; subst h1; subst h2; rfl,
        fun h => by cases h; exact ⟨((), x), rfl, rfl⟩⟩
  }
  leftUnitor_nat := fun f => by
    funext ⟨⟨⟩, x⟩ y
    exact propext ⟨fun ⟨⟨⟨⟩, z⟩, ⟨_, hf⟩, h⟩ => by dsimp only at *; subst h; exact ⟨x, rfl, hf⟩,
      fun ⟨z, h, hf⟩ => by dsimp only at *; subst h; exact ⟨((), y), ⟨rfl, hf⟩, rfl⟩⟩
  rightUnitor := fun X => {
    hom := fun p q => p.1 = q
    inv := fun p q => p = q.1
    hom_inv_id := by
      funext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
      exact propext ⟨fun ⟨y, h1, h2⟩ => by dsimp only at *; subst h1; subst h2; rfl,
        fun h => by cases h; exact ⟨x, rfl, rfl⟩⟩
    inv_hom_id := by
      funext x x'
      exact propext ⟨fun ⟨⟨y, ⟨⟩⟩, h1, h2⟩ => by dsimp only at *; subst h1; subst h2; rfl,
        fun h => by cases h; exact ⟨(x, ()), rfl, rfl⟩⟩
  }
  rightUnitor_nat := fun f => by
    funext ⟨x, ⟨⟩⟩ y
    exact propext ⟨fun ⟨⟨z, ⟨⟩⟩, ⟨hf, _⟩, h⟩ => by dsimp only at *; subst h; exact ⟨x, rfl, hf⟩,
      fun ⟨z, h, hf⟩ => by dsimp only at *; subst h; exact ⟨(y, ()), ⟨hf, rfl⟩, rfl⟩⟩
  pentagon := fun W X Y Z => by
    funext ⟨⟨⟨w, x⟩, y⟩, z⟩ ⟨w', ⟨x', ⟨y', z'⟩⟩⟩
    exact propext ⟨
      fun ⟨⟨⟨a, ⟨b, c⟩⟩, d⟩, ⟨⟨h1, h2, h3⟩, h4⟩, ⟨a', ⟨b', c'⟩⟩, ⟨h5, h6, h7⟩, ⟨h8, ⟨h9, h10, h11⟩⟩⟩ => by
        dsimp only at *
        subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
        subst h8; subst h9; subst h10; subst h11
        exact ⟨((w, x), (y, z)), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩,
      fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ => by
        dsimp only at *
        cases h1; subst h2; subst h3; subst h4; subst h5; cases h6
        exact ⟨((w, (x, y)), z), ⟨⟨rfl, rfl, rfl⟩, rfl⟩,
          ⟨(w, ((x, y), z)), ⟨rfl, rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl, rfl⟩⟩⟩⟩⟩
  triangle := fun X Y => by
    funext ⟨⟨x, ⟨⟩⟩, y⟩ ⟨x', y'⟩
    exact propext ⟨fun ⟨⟨a, ⟨⟨⟩, b⟩⟩, ⟨h1, _, h2⟩, ⟨h3, h4⟩⟩ => by
      dsimp only at *; subst h1; subst h2; subst h3; subst h4; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ => by dsimp only at *; subst h1; subst h2; exact ⟨(x, ((), y)), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

private def spiderFrob : MonComonObj smallRelMonCat where
  carrier := RelObj.two
  mul := fun p c => p.1 = c ∧ p.2 = c
  one := fun _ _ => True
  mul_assoc := by
    funext ⟨⟨a, b⟩, c⟩ d
    exact propext ⟨fun ⟨⟨e, f⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩⟩ => by
      dsimp only [smallRelMonCat] at *
      subst h1; subst h2; subst h3; subst h4; subst h5
      exact ⟨(_, (_, _)), ⟨rfl, rfl, rfl⟩, ⟨(_, _), ⟨rfl, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩⟩,
      fun ⟨⟨a', ⟨b', c'⟩⟩, ⟨h1, h2, h3⟩, ⟨e, f⟩, ⟨h4, ⟨h5, h6⟩⟩, ⟨h7, h8⟩⟩ => by
      dsimp only [smallRelMonCat] at *
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8
      exact ⟨(_, _), ⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  one_mul := by
    funext ⟨⟨⟩, a⟩ b
    exact propext ⟨fun ⟨⟨c, d⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩ => by
      dsimp only [smallRelMonCat] at *; exact h1.trans h2,
      fun h => by dsimp only [smallRelMonCat] at *; subst h; exact ⟨(a, a), ⟨trivial, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  mul_one := by
    funext ⟨a, ⟨⟩⟩ b
    exact propext ⟨fun ⟨⟨c, d⟩, ⟨h1, _⟩, ⟨h2, _⟩⟩ => by
      dsimp only [smallRelMonCat] at *; exact h1.trans h2,
      fun h => by dsimp only [smallRelMonCat] at *; subst h; exact ⟨(a, a), ⟨rfl, trivial⟩, ⟨rfl, rfl⟩⟩⟩
  comul := fun a p => a = p.1 ∧ a = p.2
  counit := fun _ _ => True
  comul_coassoc := by
    funext a ⟨b, ⟨c, d⟩⟩
    exact propext ⟨fun ⟨⟨e, f⟩, ⟨h1, h2⟩, ⟨⟨g, h⟩, i⟩, ⟨⟨h3, h4⟩, h5⟩, ⟨h6, h7, h8⟩⟩ => by
      dsimp only [smallRelMonCat] at *
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8
      exact ⟨(a, a), ⟨rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩⟩⟩,
      fun ⟨⟨e, f⟩, ⟨h1, h2⟩, ⟨h3, ⟨h4, h5⟩⟩⟩ => by
      dsimp only [smallRelMonCat] at *
      subst h1; subst h2; subst h3; subst h4; subst h5
      exact ⟨(a, a), ⟨rfl, rfl⟩, ⟨((a, a), a), ⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩⟩
  counit_comul := by
    funext a b
    exact propext ⟨fun ⟨⟨c, d⟩, ⟨_, h1⟩, ⟨⟨⟩, e⟩, ⟨_, h2⟩, h3⟩ => by
      dsimp only [smallRelMonCat] at *; subst h1; subst h2; subst h3; rfl,
      fun h => by dsimp only [smallRelMonCat] at *; subst h; exact ⟨(a, a), ⟨rfl, rfl⟩, ⟨((), a), ⟨trivial, rfl⟩, rfl⟩⟩⟩
  comul_counit := by
    funext a b
    exact propext ⟨fun ⟨⟨c, d⟩, ⟨h1, _⟩, ⟨e, ⟨⟩⟩, ⟨h2, _⟩, h3⟩ => by
      dsimp only [smallRelMonCat] at *; subst h1; subst h2; subst h3; rfl,
      fun h => by dsimp only [smallRelMonCat] at *; subst h; exact ⟨(a, a), ⟨rfl, rfl⟩, ⟨(a, ()), ⟨rfl, trivial⟩, rfl⟩⟩⟩

private theorem spiderFrob_satisfies : SatisfiesFrobeniusLaw spiderFrob := by
  constructor
  · funext ⟨a, b⟩ ⟨c, d⟩
    exact propext ⟨fun ⟨⟨e, ⟨f, g⟩⟩, ⟨h1, ⟨h2, h3⟩⟩, ⟨⟨h, i⟩, j⟩, ⟨h4, h5, h6⟩, ⟨⟨h7, h8⟩, h9⟩⟩ => by
      dsimp only [smallRelMonCat, spiderFrob] at *
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9
      exact ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
      fun ⟨e, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ => by
      dsimp only [smallRelMonCat, spiderFrob] at *
      subst h1; subst h2; subst h3; subst h4
      exact ⟨(_, (_, _)), ⟨rfl, ⟨rfl, rfl⟩⟩, ⟨((_, _), _), ⟨rfl, rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩⟩⟩
  · funext ⟨a, b⟩ ⟨c, d⟩
    exact propext ⟨fun ⟨⟨⟨e, f⟩, g⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨h, ⟨i, j⟩⟩, ⟨h4, h5, h6⟩, ⟨h7, ⟨h8, h9⟩⟩⟩ => by
      dsimp only [smallRelMonCat, spiderFrob] at *
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9
      exact ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
      fun ⟨e, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ => by
      dsimp only [smallRelMonCat, spiderFrob] at *
      subst h1; subst h2; subst h3; subst h4
      exact ⟨((_, _), _), ⟨⟨rfl, rfl⟩, rfl⟩, ⟨(_, (_, _)), ⟨rfl, rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩⟩

private theorem part3_non_strict_witness :
    ∃ (C : MonoidalCat) (A : MonComonObj C),
      C.tensorObj (C.tensorObj A.carrier A.carrier) A.carrier ≠
        C.tensorObj A.carrier (C.tensorObj A.carrier A.carrier) ∧
      (∃ f g : C.Hom A.carrier A.carrier, f ≠ g) ∧
      SatisfiesFrobeniusLaw A := by
  refine ⟨smallRelMonCat, spiderFrob, ?_, ?_, spiderFrob_satisfies⟩
  · intro h
    cases h
  · refine ⟨smallRelMonCat.id RelObj.two, fun _ _ => False, ?_⟩
    intro h
    have htf : (smallRelMonCat.id RelObj.two) true true = False :=
      congrFun (congrFun h true) true
    exact htf ▸ rfl

/-! ### Part 4: Left skew (lax) monoidal category obstruction (`¬ IsIso α`) -/

private inductive SkewObj : Type where
  | unit : SkewObj
  | prod : SkewObj → SkewObj → SkewObj

private def SkewObj.decode : SkewObj → Type
  | .unit => Unit
  | .prod X Y => (X.decode × Bool) × Y.decode

private def skewBoolCat : LaxMonoidalCat where
  Obj := SkewObj
  Hom := fun X Y => X.decode → Y.decode
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  tensorObj := SkewObj.prod
  tensorHom := fun f g p => ((f p.1.1, p.1.2), g p.2)
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  unit := SkewObj.unit
  assoc := fun _ _ _ p => ((p.1.1.1.1, p.1.1.1.2 && p.1.2), ((p.1.1.2, p.1.2), p.2))
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun _ p => p.2
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun _ x => ((x, true), ())
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => by
    funext ⟨⟨⟨⟨⟨⟨w, b1⟩, x⟩, b2⟩, y⟩, b3⟩, z⟩
    exact congrArg (fun b => ((w, b), ((x, b2 && b3), ((y, b3), z)))) (Bool.and_assoc b1 b2 b3)
  unit_left_assoc := fun _ _ => rfl
  unit_mid_assoc := fun _ _ => rfl
  unit_right_assoc := fun _ _ => by
    funext ⟨⟨x, b⟩, y⟩
    simp [Bool.and_true]
  unit_coh := rfl

private def skewUnitObj : LaxMonComonObj skewBoolCat where
  carrier := SkewObj.unit
  mul := fun _ => ()
  one := fun _ => ()
  mul_assoc := rfl
  one_mul := rfl
  mul_one := rfl
  comul := fun _ => (((), true), ())
  counit := fun _ => ()
  comul_coassoc := rfl
  counit_comul := rfl
  comul_counit := rfl

private theorem part4_lax_obstruction :
    ∃ (L : LaxMonoidalCat) (A : LaxMonComonObj L),
      ¬ IsIso (C := L.toSmallCat) (L.assoc A.carrier A.carrier A.carrier) := by
  refine ⟨skewBoolCat, skewUnitObj, ?_⟩
  intro ⟨g, hfg, _⟩
  let p₁ : (SkewObj.prod (SkewObj.prod .unit .unit) .unit).decode :=
    (((((), true), ()), false), ())
  let p₂ : (SkewObj.prod (SkewObj.prod .unit .unit) .unit).decode :=
    (((((), false), ()), false), ())
  have h1 : g (skewBoolCat.assoc .unit .unit .unit p₁) = p₁ := congrFun hfg p₁
  have h2 : g (skewBoolCat.assoc .unit .unit .unit p₂) = p₂ := congrFun hfg p₂
  have heq : skewBoolCat.assoc .unit .unit .unit p₁ = skewBoolCat.assoc .unit .unit .unit p₂ := rfl
  have hp : p₁ = p₂ := h1.symm.trans ((congrArg g heq).trans h2)
  have hbf : true = false := congrArg (fun p => p.1.1.1.2) hp
  cases hbf

end OMA.P_mo_401379

theorem OMA.solution : type_of% @OMA.S_mo_401379.main := by
  refine ⟨OMA.P_mo_401379.part1_strictification, ?_,
    OMA.P_mo_401379.part3_non_strict_witness,
    OMA.P_mo_401379.part4_lax_obstruction⟩
  intro C D E A
  exact OMA.P_mo_401379.strongMonoidalEquiv_frobenius_iff E A
