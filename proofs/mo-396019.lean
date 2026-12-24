import OMAStatements.S_mo_396019

namespace OMA.P_mo_396019

open OMA.S_mo_396019

/-! ### Part 1: Strict 2-Category & `eqToCell` Calculus -/

private theorem eqToCell_rfl (C : StrictTwoCat) {A B : C.Obj} (f : C.Hom A B) :
    C.eqToCell (rfl : f = f) = C.id₂ f := rfl

private theorem eqToCell_trans (C : StrictTwoCat) {A B : C.Obj} {f g h : C.Hom A B}
    (h₁ : f = g) (h₂ : g = h) :
    C.vcomp (C.eqToCell h₁) (C.eqToCell h₂) = C.eqToCell (h₁.trans h₂) := by
  cases h₁; cases h₂; exact C.id₂_vcomp _

private theorem eqToCell_symm_left (C : StrictTwoCat) {A B : C.Obj} {f g : C.Hom A B}
    (h : f = g) : C.vcomp (C.eqToCell h) (C.eqToCell h.symm) = C.id₂ f := by
  cases h; exact C.id₂_vcomp _

private theorem eqToCell_symm_right (C : StrictTwoCat) {A B : C.Obj} {f g : C.Hom A B}
    (h : f = g) : C.vcomp (C.eqToCell h.symm) (C.eqToCell h) = C.id₂ g := by
  cases h; exact C.id₂_vcomp _

private theorem eqToCell_hcomp (C : StrictTwoCat) {A B E : C.Obj}
    {g₁ g₂ : C.Hom B E} {f₁ f₂ : C.Hom A B} (hg : g₁ = g₂) (hf : f₁ = f₂) :
    C.hcomp (C.eqToCell hg) (C.eqToCell hf) = C.eqToCell (congrArg₂ C.comp hg hf) := by
  cases hg; cases hf; exact C.hcomp_id₂ _ _

private theorem eqToCell_hcomp_left (C : StrictTwoCat) {A B E : C.Obj}
    {g₁ g₂ : C.Hom B E} (hg : g₁ = g₂) (f : C.Hom A B) :
    C.hcomp (C.eqToCell hg) (C.id₂ f) = C.eqToCell (congrArg (fun x => C.comp x f) hg) := by
  cases hg; exact C.hcomp_id₂ _ _

private theorem eqToCell_hcomp_right (C : StrictTwoCat) {A B E : C.Obj}
    (g : C.Hom B E) {f₁ f₂ : C.Hom A B} (hf : f₁ = f₂) :
    C.hcomp (C.id₂ g) (C.eqToCell hf) = C.eqToCell (congrArg (C.comp g) hf) := by
  cases hf; exact C.hcomp_id₂ _ _

private theorem map2_eqToCell {C D : StrictTwoCat} (F : StrictTwoFunctor C D)
    {A B : C.Obj} {f g : C.Hom A B} (h : f = g) :
    F.map2 (C.eqToCell h) = D.eqToCell (congrArg F.map1 h) := by
  cases h; exact F.map2_id₂ _

private theorem vcomp_hcomp_left (C : StrictTwoCat) {A B E : C.Obj}
    (g : C.Hom B E) {f₁ f₂ f₃ : C.Hom A B} (α : C.Cell f₁ f₂) (β : C.Cell f₂ f₃) :
    C.hcomp (C.id₂ g) (C.vcomp α β) =
      C.vcomp (C.hcomp (C.id₂ g) α) (C.hcomp (C.id₂ g) β) := by
  rw [← C.interchange, C.id₂_vcomp]

private theorem vcomp_hcomp_right (C : StrictTwoCat) {A B E : C.Obj}
    {g₁ g₂ g₃ : C.Hom B E} (α : C.Cell g₁ g₂) (β : C.Cell g₂ g₃) (f : C.Hom A B) :
    C.hcomp (C.vcomp α β) (C.id₂ f) =
      C.vcomp (C.hcomp α (C.id₂ f)) (C.hcomp β (C.id₂ f)) := by
  rw [← C.interchange, C.id₂_vcomp]

private theorem hcomp_swap (C : StrictTwoCat) {A B E : C.Obj}
    {g₁ g₂ : C.Hom B E} {f₁ f₂ : C.Hom A B}
    (β : C.Cell g₁ g₂) (α : C.Cell f₁ f₂) :
    C.vcomp (C.hcomp β (C.id₂ f₁)) (C.hcomp (C.id₂ g₂) α) =
      C.vcomp (C.hcomp (C.id₂ g₁) α) (C.hcomp β (C.id₂ f₂)) := by
  rw [← C.interchange, ← C.interchange, C.vcomp_id₂, C.id₂_vcomp, C.id₂_vcomp, C.vcomp_id₂]

private theorem hcomp_id_left' (C : StrictTwoCat) {A B : C.Obj} {f g : C.Hom A B}
    (α : C.Cell f g) :
    C.vcomp (C.hcomp (C.id₂ (C.id B)) α) (C.eqToCell (C.id_comp g)) =
      C.vcomp (C.eqToCell (C.id_comp f)) α :=
  C.hcomp_id_left α

private theorem hcomp_id_right' (C : StrictTwoCat) {A B : C.Obj} {f g : C.Hom A B}
    (α : C.Cell f g) :
    C.vcomp (C.hcomp α (C.id₂ (C.id A))) (C.eqToCell (C.comp_id g)) =
      C.vcomp (C.eqToCell (C.comp_id f)) α :=
  C.hcomp_id_right α

private theorem hcomp_assoc' (C : StrictTwoCat) {A B E K : C.Obj}
    {h₁ h₂ : C.Hom E K} {g₁ g₂ : C.Hom B E} {f₁ f₂ : C.Hom A B}
    (γ : C.Cell h₁ h₂) (β : C.Cell g₁ g₂) (α : C.Cell f₁ f₂) :
    C.vcomp (C.hcomp (C.hcomp γ β) α) (C.eqToCell (C.assoc h₂ g₂ f₂)) =
      C.vcomp (C.eqToCell (C.assoc h₁ g₁ f₁)) (C.hcomp γ (C.hcomp β α)) :=
  C.hcomp_assoc γ β α

private theorem hcomp_assoc_symm (C : StrictTwoCat) {A B E K : C.Obj}
    {h₁ h₂ : C.Hom E K} {g₁ g₂ : C.Hom B E} {f₁ f₂ : C.Hom A B}
    (γ : C.Cell h₁ h₂) (β : C.Cell g₁ g₂) (α : C.Cell f₁ f₂) :
    C.vcomp (C.eqToCell (C.assoc h₁ g₁ f₁).symm) (C.hcomp (C.hcomp γ β) α) =
      C.vcomp (C.hcomp γ (C.hcomp β α)) (C.eqToCell (C.assoc h₂ g₂ f₂).symm) := by
  calc C.vcomp (C.eqToCell (C.assoc h₁ g₁ f₁).symm) (C.hcomp (C.hcomp γ β) α)
      = C.vcomp (C.eqToCell (C.assoc h₁ g₁ f₁).symm)
          (C.vcomp (C.hcomp (C.hcomp γ β) α) (C.id₂ _)) := by rw [C.vcomp_id₂]
    _ = C.vcomp (C.eqToCell (C.assoc h₁ g₁ f₁).symm)
          (C.vcomp (C.hcomp (C.hcomp γ β) α)
            (C.vcomp (C.eqToCell (C.assoc h₂ g₂ f₂)) (C.eqToCell (C.assoc h₂ g₂ f₂).symm))) := by
          rw [eqToCell_symm_left]
    _ = C.vcomp (C.eqToCell (C.assoc h₁ g₁ f₁).symm)
          (C.vcomp (C.vcomp (C.hcomp (C.hcomp γ β) α) (C.eqToCell (C.assoc h₂ g₂ f₂)))
            (C.eqToCell (C.assoc h₂ g₂ f₂).symm)) := by rw [C.vcomp_assoc]
    _ = C.vcomp (C.eqToCell (C.assoc h₁ g₁ f₁).symm)
          (C.vcomp (C.vcomp (C.eqToCell (C.assoc h₁ g₁ f₁)) (C.hcomp γ (C.hcomp β α)))
            (C.eqToCell (C.assoc h₂ g₂ f₂).symm)) := by rw [hcomp_assoc']
    _ = C.vcomp (C.vcomp (C.eqToCell (C.assoc h₁ g₁ f₁).symm) (C.eqToCell (C.assoc h₁ g₁ f₁)))
          (C.vcomp (C.hcomp γ (C.hcomp β α)) (C.eqToCell (C.assoc h₂ g₂ f₂).symm)) := by
          simp only [C.vcomp_assoc]
    _ = C.vcomp (C.hcomp γ (C.hcomp β α)) (C.eqToCell (C.assoc h₂ g₂ f₂).symm) := by
          rw [eqToCell_symm_right, C.id₂_vcomp]

private theorem vcomp_cancel_left (C : StrictTwoCat) {A B : C.Obj} {f g h : C.Hom A B}
    (u : C.Cell f g) (uInv : C.Cell g f) (hu : C.vcomp uInv u = C.id₂ g)
    {x y : C.Cell g h} (heq : C.vcomp u x = C.vcomp u y) : x = y := by
  calc x = C.vcomp (C.id₂ g) x := (C.id₂_vcomp x).symm
    _ = C.vcomp (C.vcomp uInv u) x := by rw [hu]
    _ = C.vcomp uInv (C.vcomp u x) := C.vcomp_assoc _ _ _
    _ = C.vcomp uInv (C.vcomp u y) := by rw [heq]
    _ = C.vcomp (C.vcomp uInv u) y := (C.vcomp_assoc _ _ _).symm
    _ = C.vcomp (C.id₂ g) y := by rw [hu]
    _ = y := C.id₂_vcomp y

private theorem vcomp_cancel_right (C : StrictTwoCat) {A B : C.Obj} {f g h : C.Hom A B}
    (u : C.Cell g h) (uInv : C.Cell h g) (hu : C.vcomp u uInv = C.id₂ g)
    {x y : C.Cell f g} (heq : C.vcomp x u = C.vcomp y u) : x = y := by
  calc x = C.vcomp x (C.id₂ g) := (C.vcomp_id₂ x).symm
    _ = C.vcomp x (C.vcomp u uInv) := by rw [hu]
    _ = C.vcomp (C.vcomp x u) uInv := (C.vcomp_assoc _ _ _).symm
    _ = C.vcomp (C.vcomp y u) uInv := by rw [heq]
    _ = C.vcomp y (C.vcomp u uInv) := C.vcomp_assoc _ _ _
    _ = C.vcomp y (C.id₂ g) := by rw [hu]
    _ = y := C.vcomp_id₂ y

private theorem vcomp_eqToCell_cancel_left (C : StrictTwoCat) {A B : C.Obj} {f g h : C.Hom A B}
    (he : f = g) {x y : C.Cell g h}
    (hxy : C.vcomp (C.eqToCell he) x = C.vcomp (C.eqToCell he) y) : x = y :=
  vcomp_cancel_left C (C.eqToCell he) (C.eqToCell he.symm) (eqToCell_symm_right C he) hxy

private theorem vcomp_eqToCell_cancel_right (C : StrictTwoCat) {A B : C.Obj} {f g h : C.Hom A B}
    (he : g = h) {x y : C.Cell f g}
    (hxy : C.vcomp x (C.eqToCell he) = C.vcomp y (C.eqToCell he)) : x = y :=
  vcomp_cancel_right C (C.eqToCell he) (C.eqToCell he.symm) (eqToCell_symm_left C he) hxy

/-- Eckmann-Hilton lemma for any invertible 2-cell `α : e ⇒ id_A`. -/
private theorem eckmann_hilton_endo (C : StrictTwoCat) {A : C.Obj} {e : C.Hom A A}
    (α : C.Cell e (C.id A)) (αInv : C.Cell (C.id A) e)
    (hα : C.vcomp α αInv = C.id₂ e) :
    C.vcomp (C.hcomp α (C.id₂ e)) (C.eqToCell (C.id_comp e)) =
      C.vcomp (C.hcomp (C.id₂ e) α) (C.eqToCell (C.comp_id e)) := by
  apply vcomp_cancel_right C α αInv hα
  calc C.vcomp (C.vcomp (C.hcomp α (C.id₂ e)) (C.eqToCell (C.id_comp e))) α
      = C.vcomp (C.hcomp α (C.id₂ e)) (C.vcomp (C.eqToCell (C.id_comp e)) α) := C.vcomp_assoc _ _ _
    _ = C.vcomp (C.hcomp α (C.id₂ e))
          (C.vcomp (C.hcomp (C.id₂ (C.id A)) α) (C.eqToCell (C.id_comp (C.id A)))) := by
        rw [← hcomp_id_left']
    _ = C.vcomp (C.vcomp (C.hcomp α (C.id₂ e)) (C.hcomp (C.id₂ (C.id A)) α))
          (C.eqToCell (C.id_comp (C.id A))) := (C.vcomp_assoc _ _ _).symm
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ e) α) (C.hcomp α (C.id₂ (C.id A))))
          (C.eqToCell (C.comp_id (C.id A))) := by rw [hcomp_swap]
    _ = C.vcomp (C.hcomp (C.id₂ e) α)
          (C.vcomp (C.hcomp α (C.id₂ (C.id A))) (C.eqToCell (C.comp_id (C.id A)))) := C.vcomp_assoc _ _ _
    _ = C.vcomp (C.hcomp (C.id₂ e) α) (C.vcomp (C.eqToCell (C.comp_id e)) α) := by
        rw [hcomp_id_right']
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ e) α) (C.eqToCell (C.comp_id e))) α := (C.vcomp_assoc _ _ _).symm

/-- Naturality of `natInv` on 2-cells for a pseudonatural transformation. -/
private theorem PseudoNatTrans.natInv_cell {C D : StrictTwoCat}
    {F G : StrictTwoFunctor C D} (τ : PseudoNatTrans F G)
    {X Y : C.Obj} {u₁ u₂ : C.Hom X Y} (γ : C.Cell u₁ u₂) :
    D.vcomp (D.hcomp (D.id₂ (τ.comp1 Y)) (F.map2 γ)) (τ.natInv u₂) =
      D.vcomp (τ.natInv u₁) (D.hcomp (G.map2 γ) (D.id₂ (τ.comp1 X))) := by
  apply vcomp_cancel_left D (τ.nat u₁) (τ.natInv u₁) (τ.nat_inv_right u₁)
  apply vcomp_cancel_right D (τ.nat u₂) (τ.natInv u₂) (τ.nat_inv_left u₂)
  calc D.vcomp (D.vcomp (τ.nat u₁) (D.vcomp (D.hcomp (D.id₂ (τ.comp1 Y)) (F.map2 γ)) (τ.natInv u₂))) (τ.nat u₂)
      = D.vcomp (D.vcomp (τ.nat u₁) (D.hcomp (D.id₂ (τ.comp1 Y)) (F.map2 γ)))
          (D.vcomp (τ.natInv u₂) (τ.nat u₂)) := by rw [D.vcomp_assoc, D.vcomp_assoc, D.vcomp_assoc]
    _ = D.vcomp (τ.nat u₁) (D.hcomp (D.id₂ (τ.comp1 Y)) (F.map2 γ)) := by
        rw [τ.nat_inv_right, D.vcomp_id₂]
    _ = D.vcomp (D.hcomp (G.map2 γ) (D.id₂ (τ.comp1 X))) (τ.nat u₂) := (τ.nat_cell γ).symm
    _ = D.vcomp (D.vcomp (D.id₂ _) (D.hcomp (G.map2 γ) (D.id₂ (τ.comp1 X)))) (τ.nat u₂) := by
        rw [D.id₂_vcomp]
    _ = D.vcomp (D.vcomp (D.vcomp (τ.nat u₁) (τ.natInv u₁)) (D.hcomp (G.map2 γ) (D.id₂ (τ.comp1 X)))) (τ.nat u₂) := by
        rw [τ.nat_inv_left]
    _ = D.vcomp (D.vcomp (τ.nat u₁) (D.vcomp (τ.natInv u₁) (D.hcomp (G.map2 γ) (D.id₂ (τ.comp1 X))))) (τ.nat u₂) := by
        simp only [D.vcomp_assoc]

/-! ### Part 2: Hom-Category Equivalence `(Φ, Ψ)` and 2-Cell Bijection -/

private abbrev phiObj {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (u : D.Hom (F.obj X) Y) : C.Hom X (G.obj Y) :=
  C.comp (G.map1 u) (B.η.comp1 X)

private def phiMap {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {u u' : D.Hom (F.obj X) Y}
    (γ : D.Cell u u') : C.Cell (phiObj B u) (phiObj B u') :=
  C.hcomp (G.map2 γ) (C.id₂ (B.η.comp1 X))

private abbrev psiObj {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (v : C.Hom X (G.obj Y)) : D.Hom (F.obj X) Y :=
  D.comp (B.ε.comp1 Y) (F.map1 v)

private def psiMap {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {v v' : C.Hom X (G.obj Y)}
    (δ : C.Cell v v') : D.Cell (psiObj B v) (psiObj B v') :=
  D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 δ)

private theorem phiMap_id₂ {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (u : D.Hom (F.obj X) Y) :
    phiMap B (D.id₂ u) = C.id₂ (phiObj B u) := by
  unfold phiMap phiObj
  rw [G.map2_id₂, C.hcomp_id₂]

private theorem phiMap_vcomp {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {u₁ u₂ u₃ : D.Hom (F.obj X) Y}
    (γ₁ : D.Cell u₁ u₂) (γ₂ : D.Cell u₂ u₃) :
    phiMap B (D.vcomp γ₁ γ₂) = C.vcomp (phiMap B γ₁) (phiMap B γ₂) := by
  unfold phiMap
  rw [G.map2_vcomp, vcomp_hcomp_right]

private theorem psiMap_id₂ {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (v : C.Hom X (G.obj Y)) :
    psiMap B (C.id₂ v) = D.id₂ (psiObj B v) := by
  unfold psiMap psiObj
  rw [F.map2_id₂, D.hcomp_id₂]

private theorem psiMap_vcomp {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {v₁ v₂ v₃ : C.Hom X (G.obj Y)}
    (δ₁ : C.Cell v₁ v₂) (δ₂ : C.Cell v₂ v₃) :
    psiMap B (C.vcomp δ₁ δ₂) = D.vcomp (psiMap B δ₁) (psiMap B δ₂) := by
  unfold psiMap
  rw [F.map2_vcomp, vcomp_hcomp_left]

/-- Natural isomorphism `σ_u : Ψ(Φ(u)) ⇒ u`. -/
private def sigmaCell {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (u : D.Hom (F.obj X) Y) :
    D.Cell (psiObj B (phiObj B u)) u :=
  D.vcomp
    (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) =
      D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X)) by
        rw [F.map1_comp, D.assoc]))
    (D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X))))
      (D.vcomp (D.eqToCell (D.assoc _ _ _))
        (D.vcomp (D.hcomp (D.id₂ u) (B.α.cell X))
          (D.eqToCell (D.comp_id u)))))

private def sigmaInvCell {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (u : D.Hom (F.obj X) Y) :
    D.Cell u (psiObj B (phiObj B u)) :=
  D.vcomp (D.eqToCell (D.comp_id u).symm)
    (D.vcomp (D.hcomp (D.id₂ u) (B.α.inv X))
      (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
        (D.vcomp (D.hcomp (B.ε.nat u) (D.id₂ (F.map1 (B.η.comp1 X))))
          (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X)) =
            D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) by
              rw [F.map1_comp, D.assoc])))))

private theorem sigma_inv_left {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (u : D.Hom (F.obj X) Y) :
    D.vcomp (sigmaCell B u) (sigmaInvCell B u) = D.id₂ _ := by
  unfold sigmaCell sigmaInvCell
  simp only [D.vcomp_assoc]
  rw [← D.vcomp_assoc (D.eqToCell (D.comp_id u)), eqToCell_symm_left, D.id₂_vcomp]
  rw [← D.vcomp_assoc (D.hcomp (D.id₂ u) (B.α.cell X)), ← vcomp_hcomp_left,
      B.α.inv_left, D.hcomp_id₂, D.id₂_vcomp]
  rw [← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _)), eqToCell_symm_left, D.id₂_vcomp]
  rw [← D.vcomp_assoc (D.hcomp (B.ε.natInv u) _), ← vcomp_hcomp_right,
      B.ε.nat_inv_right, D.hcomp_id₂, D.id₂_vcomp]
  exact eqToCell_symm_left D _

private theorem sigma_inv_right {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (u : D.Hom (F.obj X) Y) :
    D.vcomp (sigmaInvCell B u) (sigmaCell B u) = D.id₂ _ := by
  unfold sigmaCell sigmaInvCell
  simp only [D.vcomp_assoc]
  rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _),
      eqToCell_symm_right, D.id₂_vcomp]
  rw [← D.vcomp_assoc (D.hcomp (B.ε.nat u) _), ← vcomp_hcomp_right,
      B.ε.nat_inv_left, D.hcomp_id₂, D.id₂_vcomp]
  rw [← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _).symm), eqToCell_symm_right, D.id₂_vcomp]
  rw [← D.vcomp_assoc (D.hcomp (D.id₂ u) (B.α.inv X)), ← vcomp_hcomp_left,
      B.α.inv_right, D.hcomp_id₂, D.id₂_vcomp]
  exact eqToCell_symm_right D _

private theorem sigma_nat {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {u u' : D.Hom (F.obj X) Y}
    (γ : D.Cell u u') :
    D.vcomp (psiMap B (phiMap B γ)) (sigmaCell B u') = D.vcomp (sigmaCell B u) γ := by
  unfold psiMap phiMap sigmaCell
  have hF := F.map2_hcomp (G.map2 γ) (C.id₂ (B.η.comp1 X))
  rw [F.map2_id₂] at hF
  have h1 : D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (G.map2 γ) (C.id₂ (B.η.comp1 X)))))
      (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u') (B.η.comp1 X))) =
        D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u'))) (F.map1 (B.η.comp1 X)) by rw [F.map1_comp, D.assoc])) =
      D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) =
        D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X)) by rw [F.map1_comp, D.assoc]))
        (D.hcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (G.map2 γ))) (D.id₂ (F.map1 (B.η.comp1 X)))) := by
    calc D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (G.map2 γ) (C.id₂ (B.η.comp1 X)))))
            (D.eqToCell _)
        = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (G.map2 γ) (C.id₂ (B.η.comp1 X)))))
            (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.eqToCell (F.map1_comp (G.map1 u') (B.η.comp1 X))))
              (D.eqToCell (D.assoc _ _ _).symm)) := by
            rw [eqToCell_hcomp_right, eqToCell_trans]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y))
            (D.vcomp (F.map2 (C.hcomp (G.map2 γ) (C.id₂ (B.η.comp1 X))))
              (D.eqToCell (F.map1_comp (G.map1 u') (B.η.comp1 X)))))
            (D.eqToCell (D.assoc _ _ _).symm) := by rw [← D.vcomp_assoc, ← vcomp_hcomp_left]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y))
            (D.vcomp (D.eqToCell (F.map1_comp (G.map1 u) (B.η.comp1 X)))
              (D.hcomp (F.map2 (G.map2 γ)) (D.id₂ (F.map1 (B.η.comp1 X))))))
            (D.eqToCell (D.assoc _ _ _).symm) := by rw [hF]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.eqToCell (F.map1_comp (G.map1 u) (B.η.comp1 X))))
            (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.hcomp (F.map2 (G.map2 γ)) (D.id₂ (F.map1 (B.η.comp1 X)))))
              (D.eqToCell (D.assoc _ _ _).symm)) := by rw [vcomp_hcomp_left, D.vcomp_assoc]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.eqToCell (F.map1_comp (G.map1 u) (B.η.comp1 X))))
            (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
              (D.hcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (G.map2 γ))) (D.id₂ (F.map1 (B.η.comp1 X))))) := by
            rw [← hcomp_assoc_symm]
      _ = _ := by rw [← D.vcomp_assoc, eqToCell_hcomp_right, eqToCell_trans]
  have h2 : D.vcomp (D.hcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (G.map2 γ))) (D.id₂ (F.map1 (B.η.comp1 X))))
      (D.hcomp (B.ε.natInv u') (D.id₂ (F.map1 (B.η.comp1 X)))) =
      D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X))))
        (D.hcomp (D.hcomp γ (D.id₂ (B.ε.comp1 (F.obj X)))) (D.id₂ (F.map1 (B.η.comp1 X)))) := by
    rw [← vcomp_hcomp_right, ← vcomp_hcomp_right, PseudoNatTrans.natInv_cell B.ε γ]
  have h3 : D.vcomp (D.hcomp (D.hcomp γ (D.id₂ (B.ε.comp1 (F.obj X)))) (D.id₂ (F.map1 (B.η.comp1 X))))
      (D.eqToCell (D.assoc _ _ _)) =
      D.vcomp (D.eqToCell (D.assoc _ _ _))
        (D.hcomp γ (D.id₂ (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X))))) := by
    rw [hcomp_assoc', D.hcomp_id₂]
  have h4 : D.vcomp (D.hcomp γ (D.id₂ (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))))
      (D.hcomp (D.id₂ u') (B.α.cell X)) =
      D.vcomp (D.hcomp (D.id₂ u) (B.α.cell X)) (D.hcomp γ (D.id₂ (D.id (F.obj X)))) :=
    hcomp_swap D γ (B.α.cell X)
  calc D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (G.map2 γ) (C.id₂ (B.η.comp1 X)))))
        (D.vcomp (D.eqToCell _) (D.vcomp (D.hcomp (B.ε.natInv u') _) (D.vcomp (D.eqToCell (D.assoc _ _ _)) (D.vcomp (D.hcomp (D.id₂ u') (B.α.cell X)) (D.eqToCell (D.comp_id u'))))))
      = D.vcomp (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (G.map2 γ) (C.id₂ (B.η.comp1 X))))) (D.eqToCell _))
          (D.vcomp (D.hcomp (B.ε.natInv u') _) (D.vcomp (D.eqToCell (D.assoc _ _ _)) (D.vcomp (D.hcomp (D.id₂ u') (B.α.cell X)) (D.eqToCell (D.comp_id u'))))) := by rw [D.vcomp_assoc]
    _ = D.vcomp (D.eqToCell _)
          (D.vcomp (D.vcomp (D.hcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (G.map2 γ))) (D.id₂ (F.map1 (B.η.comp1 X))))
            (D.hcomp (B.ε.natInv u') _))
            (D.vcomp (D.eqToCell (D.assoc _ _ _)) (D.vcomp (D.hcomp (D.id₂ u') (B.α.cell X)) (D.eqToCell (D.comp_id u'))))) := by
          rw [h1, D.vcomp_assoc, D.vcomp_assoc]
    _ = D.vcomp (D.eqToCell _)
          (D.vcomp (D.hcomp (B.ε.natInv u) _)
            (D.vcomp (D.vcomp (D.hcomp (D.hcomp γ (D.id₂ (B.ε.comp1 (F.obj X)))) (D.id₂ (F.map1 (B.η.comp1 X)))) (D.eqToCell (D.assoc _ _ _)))
              (D.vcomp (D.hcomp (D.id₂ u') (B.α.cell X)) (D.eqToCell (D.comp_id u'))))) := by
          rw [h2, D.vcomp_assoc, D.vcomp_assoc]
    _ = D.vcomp (D.eqToCell _)
          (D.vcomp (D.hcomp (B.ε.natInv u) _)
            (D.vcomp (D.eqToCell (D.assoc _ _ _))
              (D.vcomp (D.vcomp (D.hcomp γ (D.id₂ _)) (D.hcomp (D.id₂ u') (B.α.cell X)))
                (D.eqToCell (D.comp_id u'))))) := by
          rw [h3, D.vcomp_assoc, D.vcomp_assoc]
    _ = D.vcomp (D.eqToCell _)
          (D.vcomp (D.hcomp (B.ε.natInv u) _)
            (D.vcomp (D.eqToCell (D.assoc _ _ _))
              (D.vcomp (D.hcomp (D.id₂ u) (B.α.cell X))
                (D.vcomp (D.hcomp γ (D.id₂ (D.id (F.obj X)))) (D.eqToCell (D.comp_id u')))))) := by
          rw [h4, D.vcomp_assoc]
    _ = D.vcomp (D.eqToCell _)
          (D.vcomp (D.hcomp (B.ε.natInv u) _)
            (D.vcomp (D.eqToCell (D.assoc _ _ _))
              (D.vcomp (D.hcomp (D.id₂ u) (B.α.cell X))
                (D.vcomp (D.eqToCell (D.comp_id u)) γ)))) := by
          rw [hcomp_id_right']
    _ = _ := by simp only [D.vcomp_assoc]

/-- Natural isomorphism `τ_v : Φ(Ψ(v)) ⇒ v`. -/
private def tauCell {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (v : C.Hom X (G.obj Y)) :
    C.Cell (phiObj B (psiObj B v)) v :=
  C.vcomp
    (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (B.η.comp1 X) =
      C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) by
        rw [G.map1_comp, C.assoc]))
    (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v))
      (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
        (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v))
          (C.eqToCell (C.id_comp v)))))

private def tauInvCell {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (v : C.Hom X (G.obj Y)) :
    C.Cell v (phiObj B (psiObj B v)) :=
  C.vcomp (C.eqToCell (C.id_comp v).symm)
    (C.vcomp (C.hcomp (B.β.inv Y) (C.id₂ v))
      (C.vcomp (C.eqToCell (C.assoc _ _ _))
        (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.natInv v))
          (C.eqToCell (show C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) =
            C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (B.η.comp1 X) by
              rw [G.map1_comp, C.assoc])))))

private theorem tau_inv_left {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (v : C.Hom X (G.obj Y)) :
    C.vcomp (tauCell B v) (tauInvCell B v) = C.id₂ _ := by
  unfold tauCell tauInvCell
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToCell (C.id_comp v)), eqToCell_symm_left, C.id₂_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (B.β.cell Y) (C.id₂ v)), ← vcomp_hcomp_right,
      B.β.inv_left, C.hcomp_id₂, C.id₂_vcomp]
  rw [← C.vcomp_assoc (C.eqToCell (C.assoc _ _ _).symm), eqToCell_symm_right, C.id₂_vcomp]
  rw [← C.vcomp_assoc (C.hcomp _ (B.η.nat v)), ← vcomp_hcomp_left,
      B.η.nat_inv_left, C.hcomp_id₂, C.id₂_vcomp]
  exact eqToCell_symm_left C _

private theorem tau_inv_right {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} (v : C.Hom X (G.obj Y)) :
    C.vcomp (tauInvCell B v) (tauCell B v) = C.id₂ _ := by
  unfold tauCell tauInvCell
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _),
      eqToCell_symm_right, C.id₂_vcomp]
  rw [← C.vcomp_assoc (C.hcomp _ (B.η.natInv v)), ← vcomp_hcomp_left,
      B.η.nat_inv_right, C.hcomp_id₂, C.id₂_vcomp]
  rw [← C.vcomp_assoc (C.eqToCell (C.assoc _ _ _)), eqToCell_symm_left, C.id₂_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (B.β.inv Y) (C.id₂ v)), ← vcomp_hcomp_right,
      B.β.inv_right, C.hcomp_id₂, C.id₂_vcomp]
  exact eqToCell_symm_right C _

private theorem tau_nat {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {v v' : C.Hom X (G.obj Y)}
    (δ : C.Cell v v') :
    C.vcomp (phiMap B (psiMap B δ)) (tauCell B v') = C.vcomp (tauCell B v) δ := by
  unfold phiMap psiMap tauCell
  have hG := G.map2_hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 δ)
  rw [G.map2_id₂] at hG
  have h1 : C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 δ))) (C.id₂ (B.η.comp1 X)))
      (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v'))) (B.η.comp1 X) =
        C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v')) (B.η.comp1 X)) by rw [G.map1_comp, C.assoc])) =
      C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (B.η.comp1 X) =
        C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) by rw [G.map1_comp, C.assoc]))
        (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (G.map2 (F.map2 δ)) (C.id₂ (B.η.comp1 X)))) := by
    calc C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 δ))) (C.id₂ (B.η.comp1 X))) (C.eqToCell _)
        = C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 δ))) (C.id₂ (B.η.comp1 X)))
            (C.vcomp (C.hcomp (C.eqToCell (G.map1_comp (B.ε.comp1 Y) (F.map1 v'))) (C.id₂ (B.η.comp1 X)))
              (C.eqToCell (C.assoc _ _ _))) := by
            rw [eqToCell_hcomp_left, eqToCell_trans]
      _ = C.vcomp (C.hcomp (C.vcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 δ)))
              (C.eqToCell (G.map1_comp (B.ε.comp1 Y) (F.map1 v')))) (C.id₂ (B.η.comp1 X)))
            (C.eqToCell (C.assoc _ _ _)) := by rw [← C.vcomp_assoc, ← vcomp_hcomp_right]
      _ = C.vcomp (C.hcomp (C.vcomp (C.eqToCell (G.map1_comp (B.ε.comp1 Y) (F.map1 v)))
              (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (G.map2 (F.map2 δ)))) (C.id₂ (B.η.comp1 X)))
            (C.eqToCell (C.assoc _ _ _)) := by rw [hG]
      _ = C.vcomp (C.hcomp (C.eqToCell (G.map1_comp (B.ε.comp1 Y) (F.map1 v))) (C.id₂ (B.η.comp1 X)))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (G.map2 (F.map2 δ))) (C.id₂ (B.η.comp1 X)))
              (C.eqToCell (C.assoc _ _ _))) := by rw [vcomp_hcomp_right, C.vcomp_assoc]
      _ = C.vcomp (C.hcomp (C.eqToCell (G.map1_comp (B.ε.comp1 Y) (F.map1 v))) (C.id₂ (B.η.comp1 X)))
            (C.vcomp (C.eqToCell (C.assoc _ _ _))
              (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (G.map2 (F.map2 δ)) (C.id₂ (B.η.comp1 X))))) := by
            rw [hcomp_assoc']
      _ = _ := by rw [← C.vcomp_assoc, eqToCell_hcomp_left, eqToCell_trans]
  have h2 : C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (G.map2 (F.map2 δ)) (C.id₂ (B.η.comp1 X))))
      (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v')) =
      C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v))
        (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (C.id₂ (B.η.comp1 (G.obj Y))) δ)) := by
    rw [← vcomp_hcomp_left, ← vcomp_hcomp_left, B.η.nat_cell δ]
  have h3 : C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (C.id₂ (B.η.comp1 (G.obj Y))) δ))
      (C.eqToCell (C.assoc _ _ _).symm) =
      C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
        (C.hcomp (C.id₂ (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y)))) δ) := by
    rw [← hcomp_assoc_symm, C.hcomp_id₂]
  have h4 : C.vcomp (C.hcomp (C.id₂ (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y)))) δ)
      (C.hcomp (B.β.cell Y) (C.id₂ v')) =
      C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v)) (C.hcomp (C.id₂ (C.id (G.obj Y))) δ) :=
    (hcomp_swap C (B.β.cell Y) δ).symm
  calc C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 δ))) (C.id₂ (B.η.comp1 X)))
        (C.vcomp (C.eqToCell _) (C.vcomp (C.hcomp _ (B.η.nat v')) (C.vcomp (C.eqToCell (C.assoc _ _ _).symm) (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v')) (C.eqToCell (C.id_comp v'))))))
      = C.vcomp (C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 δ))) (C.id₂ (B.η.comp1 X))) (C.eqToCell _))
          (C.vcomp (C.hcomp _ (B.η.nat v')) (C.vcomp (C.eqToCell (C.assoc _ _ _).symm) (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v')) (C.eqToCell (C.id_comp v'))))) := by rw [C.vcomp_assoc]
    _ = C.vcomp (C.eqToCell _)
          (C.vcomp (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (G.map2 (F.map2 δ)) (C.id₂ (B.η.comp1 X))))
            (C.hcomp _ (B.η.nat v')))
            (C.vcomp (C.eqToCell (C.assoc _ _ _).symm) (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v')) (C.eqToCell (C.id_comp v'))))) := by
          rw [h1, C.vcomp_assoc, C.vcomp_assoc]
    _ = C.vcomp (C.eqToCell _)
          (C.vcomp (C.hcomp _ (B.η.nat v))
            (C.vcomp (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (C.id₂ (B.η.comp1 (G.obj Y))) δ)) (C.eqToCell (C.assoc _ _ _).symm))
              (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v')) (C.eqToCell (C.id_comp v'))))) := by
          rw [h2, C.vcomp_assoc, C.vcomp_assoc]
    _ = C.vcomp (C.eqToCell _)
          (C.vcomp (C.hcomp _ (B.η.nat v))
            (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
              (C.vcomp (C.vcomp (C.hcomp (C.id₂ _) δ) (C.hcomp (B.β.cell Y) (C.id₂ v')))
                (C.eqToCell (C.id_comp v'))))) := by
          rw [h3, C.vcomp_assoc, C.vcomp_assoc]
    _ = C.vcomp (C.eqToCell _)
          (C.vcomp (C.hcomp _ (B.η.nat v))
            (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
              (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v))
                (C.vcomp (C.hcomp (C.id₂ (C.id (G.obj Y))) δ) (C.eqToCell (C.id_comp v')))))) := by
          rw [h4, C.vcomp_assoc]
    _ = C.vcomp (C.eqToCell _)
          (C.vcomp (C.hcomp _ (B.η.nat v))
            (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
              (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v))
                (C.vcomp (C.eqToCell (C.id_comp v)) δ)))) := by
          rw [hcomp_id_left']
    _ = _ := by simp only [C.vcomp_assoc]

private theorem phiMap_faithful {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {u u' : D.Hom (F.obj X) Y}
    {γ₁ γ₂ : D.Cell u u'} (h : phiMap B γ₁ = phiMap B γ₂) : γ₁ = γ₂ := by
  have h1 : D.vcomp (sigmaCell B u) γ₁ = D.vcomp (sigmaCell B u) γ₂ := by
    rw [← sigma_nat B γ₁, ← sigma_nat B γ₂, h]
  exact vcomp_cancel_left D (sigmaCell B u) (sigmaInvCell B u) (sigma_inv_right B u) h1

private theorem psiMap_faithful {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {v v' : C.Hom X (G.obj Y)}
    {δ₁ δ₂ : C.Cell v v'} (h : psiMap B δ₁ = psiMap B δ₂) : δ₁ = δ₂ := by
  have h1 : C.vcomp (tauCell B v) δ₁ = C.vcomp (tauCell B v) δ₂ := by
    rw [← tau_nat B δ₁, ← tau_nat B δ₂, h]
  exact vcomp_cancel_left C (tauCell B v) (tauInvCell B v) (tau_inv_right B v) h1

private def phiInv {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {u u' : D.Hom (F.obj X) Y}
    (θ : C.Cell (phiObj B u) (phiObj B u')) : D.Cell u u' :=
  D.vcomp (sigmaInvCell B u) (D.vcomp (psiMap B θ) (sigmaCell B u'))

private theorem phiInv_phiMap {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {u u' : D.Hom (F.obj X) Y}
    (γ : D.Cell u u') : phiInv B (phiMap B γ) = γ := by
  unfold phiInv
  rw [sigma_nat, ← D.vcomp_assoc, sigma_inv_right, D.id₂_vcomp]

private theorem phiMap_phiInv {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {u u' : D.Hom (F.obj X) Y}
    (θ : C.Cell (phiObj B u) (phiObj B u')) : phiMap B (phiInv B θ) = θ := by
  apply psiMap_faithful B
  apply vcomp_cancel_right D (sigmaCell B u') (sigmaInvCell B u') (sigma_inv_left B u')
  rw [sigma_nat]
  unfold phiInv
  rw [← D.vcomp_assoc, sigma_inv_left, D.id₂_vcomp]

private def psiInv {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {v v' : C.Hom X (G.obj Y)}
    (θ : D.Cell (psiObj B v) (psiObj B v')) : C.Cell v v' :=
  C.vcomp (tauInvCell B v) (C.vcomp (phiMap B θ) (tauCell B v'))

private theorem psiInv_psiMap {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {v v' : C.Hom X (G.obj Y)}
    (δ : C.Cell v v') : psiInv B (psiMap B δ) = δ := by
  unfold psiInv
  rw [tau_nat, ← C.vcomp_assoc, tau_inv_right, C.id₂_vcomp]

private theorem psiMap_psiInv {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y : D.Obj} {v v' : C.Hom X (G.obj Y)}
    (θ : D.Cell (psiObj B v) (psiObj B v')) : psiMap B (psiInv B θ) = θ := by
  apply phiMap_faithful B
  apply vcomp_cancel_right C (tauCell B v') (tauInvCell B v') (tau_inv_left B v')
  rw [tau_nat]
  unfold psiInv
  rw [← C.vcomp_assoc, tau_inv_left, C.id₂_vcomp]

private def phiEquiv {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (X : C.Obj) (Y : D.Obj) (u u' : D.Hom (F.obj X) Y) :
    D.Cell u u' ≃ C.Cell (C.comp (G.map1 u) (B.η.comp1 X)) (C.comp (G.map1 u') (B.η.comp1 X)) where
  toFun := phiMap B
  invFun := phiInv B
  left_inv := phiInv_phiMap B
  right_inv := phiMap_phiInv B

/-! ### Part 5 (Preview): Concrete Positive & Negative Witnesses in `z2Delooping` -/

private def z2IdPseudo : PseudoNatTrans (StrictTwoFunctor.id z2Delooping) (StrictTwoFunctor.id z2Delooping) where
  comp1 := fun _ => PUnit.unit
  nat := fun _ => false
  natInv := fun _ => false
  nat_inv_left := fun _ => rfl
  nat_inv_right := fun _ => rfl
  nat_id := fun _ => rfl
  nat_comp := fun _ _ => rfl
  nat_cell := fun γ => by cases γ <;> rfl

private def z2Biadj (a b : Bool) :
    Biadjunction (StrictTwoFunctor.id z2Delooping) (StrictTwoFunctor.id z2Delooping) where
  η := z2IdPseudo
  ε := z2IdPseudo
  α := {
    cell := fun _ => a
    inv := fun _ => a
    inv_left := fun _ => by cases a <;> rfl
    inv_right := fun _ => by cases a <;> rfl
    mod_ax := fun _ => by cases a <;> rfl
  }
  β := {
    cell := fun _ => b
    inv := fun _ => b
    inv_left := fun _ => by cases b <;> rfl
    inv_right := fun _ => by cases b <;> rfl
    mod_ax := fun _ => by cases b <;> rfl
  }

private theorem z2Biadj_incoherent :
    ¬ SatisfiesFirstSwallowtail (z2Biadj false true) ∧
      ¬ SatisfiesSecondSwallowtail (z2Biadj false true) := by
  constructor
  · intro h
    have h0 := h PUnit.unit
    change false = true at h0
    exact Bool.false_ne_true h0
  · intro h
    have h0 := h PUnit.unit
    change true = false at h0
    exact Bool.noConfusion h0

private theorem z2Biadj_coherent :
    IsCoherentBiadjunction (z2Biadj true true) ∧
      (z2Biadj true true).α.cell PUnit.unit ≠ z2Delooping.id₂ PUnit.unit ∧
      (z2Biadj true true).β.cell PUnit.unit ≠ z2Delooping.id₂ PUnit.unit := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · exact Bool.noConfusion
  · exact Bool.noConfusion


/-! ### Part 3: Composition Laws for `σ` and `τ` & Equivalence of Swallowtail Equations -/

private theorem natInv_id {C D : StrictTwoCat} {F G : StrictTwoFunctor C D}
    (τ : PseudoNatTrans F G) (X : C.Obj) :
    τ.natInv (C.id X) =
      D.eqToCell (show D.comp (τ.comp1 X) (F.map1 (C.id X)) = D.comp (G.map1 (C.id X)) (τ.comp1 X) by
        rw [G.map1_id, F.map1_id, D.id_comp, D.comp_id]) := by
  apply vcomp_cancel_left D (τ.nat (C.id X)) (τ.natInv (C.id X)) (τ.nat_inv_right (C.id X))
  rw [τ.nat_inv_left, τ.nat_id, eqToCell_symm_left]

private theorem natInv_comp {C D : StrictTwoCat} {F G : StrictTwoFunctor C D}
    (τ : PseudoNatTrans F G) {X Y Z : C.Obj} (v : C.Hom Y Z) (u : C.Hom X Y) :
    D.vcomp (D.eqToCell (show D.comp (D.comp (τ.comp1 Z) (F.map1 v)) (F.map1 u) =
        D.comp (τ.comp1 Z) (F.map1 (C.comp v u)) by rw [F.map1_comp, D.assoc]))
      (D.vcomp (τ.natInv (C.comp v u))
        (D.eqToCell (show D.comp (G.map1 (C.comp v u)) (τ.comp1 X) =
          D.comp (G.map1 v) (D.comp (G.map1 u) (τ.comp1 X)) by rw [G.map1_comp, D.assoc]))) =
      D.vcomp (D.hcomp (τ.natInv v) (D.id₂ (F.map1 u)))
        (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.hcomp (D.id₂ (G.map1 v)) (τ.natInv u))) := by
  have hnc := τ.nat_comp v u
  have hL : D.vcomp
      (D.vcomp (D.hcomp (D.id₂ (G.map1 v)) (τ.nat u))
        (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
          (D.hcomp (τ.nat v) (D.id₂ (F.map1 u)))))
      (D.vcomp (D.hcomp (τ.natInv v) (D.id₂ (F.map1 u)))
        (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.hcomp (D.id₂ (G.map1 v)) (τ.natInv u)))) = D.id₂ _ := by
    simp only [D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.hcomp (τ.nat v) _), ← vcomp_hcomp_right,
        τ.nat_inv_left, D.hcomp_id₂, D.id₂_vcomp]
    rw [← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _).symm), eqToCell_symm_right, D.id₂_vcomp]
    rw [← vcomp_hcomp_left, τ.nat_inv_left, D.hcomp_id₂]
  have hR : D.vcomp
      (D.vcomp (D.eqToCell (show D.comp (G.map1 v) (D.comp (G.map1 u) (τ.comp1 X)) =
          D.comp (G.map1 (C.comp v u)) (τ.comp1 X) by rw [G.map1_comp, D.assoc]))
        (D.vcomp (τ.nat (C.comp v u))
          (D.eqToCell (show D.comp (τ.comp1 Z) (F.map1 (C.comp v u)) =
            D.comp (D.comp (τ.comp1 Z) (F.map1 v)) (F.map1 u) by rw [F.map1_comp, D.assoc]))))
      (D.vcomp (D.eqToCell (show D.comp (D.comp (τ.comp1 Z) (F.map1 v)) (F.map1 u) =
          D.comp (τ.comp1 Z) (F.map1 (C.comp v u)) by rw [F.map1_comp, D.assoc]))
        (D.vcomp (τ.natInv (C.comp v u))
          (D.eqToCell (show D.comp (G.map1 (C.comp v u)) (τ.comp1 X) =
            D.comp (G.map1 v) (D.comp (G.map1 u) (τ.comp1 X)) by rw [G.map1_comp, D.assoc])))) = D.id₂ _ := by
    simp only [D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.eqToCell (show D.comp (τ.comp1 Z) (F.map1 (C.comp v u)) = _ by rw [F.map1_comp, D.assoc])),
        eqToCell_symm_left, D.id₂_vcomp]
    rw [← D.vcomp_assoc (τ.nat (C.comp v u)), τ.nat_inv_left, D.id₂_vcomp]
    exact eqToCell_symm_left D _
  have hInv : D.vcomp
      (D.vcomp (D.hcomp (τ.natInv v) (D.id₂ (F.map1 u)))
        (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.hcomp (D.id₂ (G.map1 v)) (τ.natInv u))))
      (D.vcomp (D.hcomp (D.id₂ (G.map1 v)) (τ.nat u))
        (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
          (D.hcomp (τ.nat v) (D.id₂ (F.map1 u))))) = D.id₂ _ := by
    simp only [D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.hcomp (D.id₂ (G.map1 v)) (τ.natInv u)), ← vcomp_hcomp_left,
        τ.nat_inv_right, D.hcomp_id₂, D.id₂_vcomp]
    rw [← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _)), eqToCell_symm_left, D.id₂_vcomp]
    rw [← vcomp_hcomp_right, τ.nat_inv_right, D.hcomp_id₂]
  apply vcomp_cancel_left D _ _ hInv
  rw [hL, ← hnc, hR]

private theorem sigma_id {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (X : C.Obj) :
    sigmaCell B (D.id (F.obj X)) =
      D.vcomp
        (D.eqToCell (show D.comp (B.ε.comp1 (F.obj X)) (F.map1 (C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X))) =
          D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)) by
            rw [G.map1_id, C.id_comp]))
        (B.α.cell X) := by
  unfold sigmaCell
  have hid := natInv_id B.ε (F.obj X)
  rw [hid, eqToCell_hcomp_left]
  calc D.vcomp (D.eqToCell _) (D.vcomp (D.eqToCell _) (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.vcomp (D.hcomp (D.id₂ (D.id (F.obj X))) (B.α.cell X)) (D.eqToCell (D.comp_id (D.id (F.obj X)))))))
      = D.vcomp (D.eqToCell _) (D.vcomp (D.hcomp (D.id₂ (D.id (F.obj X))) (B.α.cell X))
          (D.eqToCell (D.id_comp (D.id (F.obj X))))) := by
        rw [← D.vcomp_assoc, eqToCell_trans, ← D.vcomp_assoc, eqToCell_trans]
    _ = D.vcomp (D.eqToCell _) (D.vcomp (D.eqToCell (D.id_comp _)) (B.α.cell X)) := by
        rw [hcomp_id_left']
    _ = _ := by rw [← D.vcomp_assoc, eqToCell_trans]

/-- Left composition law for `σ`: `σ_{v ∘ u}` factors through `ε_v⁻¹` and `v * σ_u`. -/
private theorem sigma_comp_left {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y Y' : D.Obj}
    (v : D.Hom Y Y') (u : D.Hom (F.obj X) Y) :
    sigmaCell B (D.comp v u) =
      D.vcomp
        (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 (D.comp v u)) (B.η.comp1 X))) =
          D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) by
            rw [G.map1_comp, C.assoc, F.map1_comp, D.assoc]))
        (D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (C.comp (G.map1 u) (B.η.comp1 X)))))
          (D.vcomp (D.eqToCell (D.assoc _ _ _))
            (D.hcomp (D.id₂ v) (sigmaCell B u)))) := by
  unfold sigmaCell
  have hnc := natInv_comp B.ε v u
  have hnc' : D.hcomp (B.ε.natInv (D.comp v u)) (D.id₂ (F.map1 (B.η.comp1 X))) =
      D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 (D.comp v u)))) (F.map1 (B.η.comp1 X)) =
          D.comp (D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X)) by
            simp only [G.map1_comp, F.map1_comp, D.assoc]))
        (D.vcomp (D.hcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (G.map1 u)))) (D.id₂ (F.map1 (B.η.comp1 X))))
          (D.vcomp (D.eqToCell (congrArg (fun x => D.comp x (F.map1 (B.η.comp1 X))) (D.assoc _ _ _)))
            (D.vcomp (D.hcomp (D.hcomp (D.id₂ v) (B.ε.natInv u)) (D.id₂ (F.map1 (B.η.comp1 X))))
              (D.eqToCell (show D.comp (D.comp v (D.comp u (B.ε.comp1 (F.obj X)))) (F.map1 (B.η.comp1 X)) =
                D.comp (D.comp (D.comp v u) (B.ε.comp1 (F.obj X))) (F.map1 (B.η.comp1 X)) by
                  simp only [D.assoc]))))) := by
    have h0 := congrArg (fun c => D.hcomp c (D.id₂ (F.map1 (B.η.comp1 X)))) hnc
    simp only [vcomp_hcomp_right, eqToCell_hcomp_left] at h0
    apply vcomp_eqToCell_cancel_left D (show D.comp (D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X)) =
        D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 (D.comp v u)))) (F.map1 (B.η.comp1 X)) by simp only [G.map1_comp, F.map1_comp, D.assoc])
    apply vcomp_eqToCell_cancel_right D (show D.comp (D.comp (D.comp v u) (B.ε.comp1 (F.obj X))) (F.map1 (B.η.comp1 X)) =
        D.comp (D.comp v (D.comp u (B.ε.comp1 (F.obj X)))) (F.map1 (B.η.comp1 X)) by simp only [D.assoc])
    calc D.vcomp (D.vcomp (D.eqToCell _) (D.hcomp (B.ε.natInv (D.comp v u)) (D.id₂ (F.map1 (B.η.comp1 X))))) (D.eqToCell _)
        = D.vcomp (D.eqToCell _) (D.vcomp (D.hcomp (B.ε.natInv (D.comp v u)) (D.id₂ (F.map1 (B.η.comp1 X)))) (D.eqToCell _)) := D.vcomp_assoc _ _ _
      _ = D.vcomp (D.hcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (G.map1 u)))) (D.id₂ (F.map1 (B.η.comp1 X))))
            (D.vcomp (D.eqToCell _) (D.hcomp (D.hcomp (D.id₂ v) (B.ε.natInv u)) (D.id₂ (F.map1 (B.η.comp1 X))))) := h0
      _ = _ := by
        simp only [D.vcomp_assoc]
        rw [← D.vcomp_assoc (D.eqToCell _), eqToCell_symm_right, D.id₂_vcomp]
        rw [eqToCell_symm_left, D.vcomp_id₂]
  have hS1 : D.vcomp (D.hcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (G.map1 u)))) (D.id₂ (F.map1 (B.η.comp1 X))))
      (D.eqToCell (D.assoc _ _ _)) =
      D.vcomp (D.eqToCell (D.assoc _ _ _))
        (D.hcomp (B.ε.natInv v) (D.id₂ (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X))))) := by
    rw [hcomp_assoc', D.hcomp_id₂]
  have hS2 : D.vcomp (D.hcomp (D.hcomp (D.id₂ v) (B.ε.natInv u)) (D.id₂ (F.map1 (B.η.comp1 X))))
      (D.eqToCell (D.assoc _ _ _)) =
      D.vcomp (D.eqToCell (D.assoc _ _ _))
        (D.hcomp (D.id₂ v) (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X))))) :=
    hcomp_assoc' D (D.id₂ v) (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X)))
  have hS3 : D.vcomp (D.hcomp (D.id₂ (D.comp v u)) (B.α.cell X)) (D.eqToCell (D.comp_id (D.comp v u))) =
      D.vcomp (D.eqToCell (D.assoc _ _ _))
        (D.vcomp (D.hcomp (D.id₂ v) (D.hcomp (D.id₂ u) (B.α.cell X)))
          (D.eqToCell (congrArg (D.comp v) (D.comp_id u)))) := by
    have ha := hcomp_assoc' D (D.id₂ v) (D.id₂ u) (B.α.cell X)
    rw [D.hcomp_id₂] at ha
    rw [← D.vcomp_assoc, ← ha, D.vcomp_assoc, eqToCell_trans]
  have hStep : D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (C.comp (G.map1 u) (B.η.comp1 X)))))
      (D.eqToCell (show D.comp (D.comp v (B.ε.comp1 Y)) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) =
        D.comp (D.comp v (B.ε.comp1 Y)) (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X))) by rw [F.map1_comp])) =
      D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) =
        D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X))) by rw [F.map1_comp]))
        (D.hcomp (B.ε.natInv v) (D.id₂ (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X))))) := by
    rw [← eqToCell_hcomp_right D (D.comp v (B.ε.comp1 Y)) (F.map1_comp (G.map1 u) (B.η.comp1 X)),
        ← eqToCell_hcomp_right D (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1_comp (G.map1 u) (B.η.comp1 X)),
        hcomp_swap]
  -- Reduce both LHS and RHS to the same canonical normal form!
  let nf := D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 (D.comp v u)) (B.η.comp1 X))) =
      D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X))) by
        rw [G.map1_comp, C.assoc, F.map1_comp, F.map1_comp, D.assoc]))
    (D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X)))))
      (D.vcomp (D.eqToCell (show D.comp (D.comp v (B.ε.comp1 Y)) (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X))) =
          D.comp v (D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X))) by
            rw [D.assoc, D.assoc]))
        (D.vcomp (D.hcomp (D.id₂ v) (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X)))))
          (D.vcomp (D.eqToCell (show D.comp v (D.comp (D.comp u (B.ε.comp1 (F.obj X))) (F.map1 (B.η.comp1 X))) =
              D.comp v (D.comp u (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))) by rw [D.assoc]))
            (D.vcomp (D.hcomp (D.id₂ v) (D.hcomp (D.id₂ u) (B.α.cell X)))
              (D.eqToCell (congrArg (D.comp v) (D.comp_id u))))))))
  have hLHS : D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 (D.comp v u)) (B.η.comp1 X))) =
        D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 (D.comp v u)))) (F.map1 (B.η.comp1 X)) by rw [F.map1_comp, D.assoc]))
      (D.vcomp (D.hcomp (B.ε.natInv (D.comp v u)) (D.id₂ (F.map1 (B.η.comp1 X))))
        (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.vcomp (D.hcomp (D.id₂ (D.comp v u)) (B.α.cell X)) (D.eqToCell (D.comp_id (D.comp v u)))))) = nf := by
    rw [hnc', hS3]
    simp only [D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.eqToCell _), eqToCell_trans]
    have hP1 : D.vcomp (D.hcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (G.map1 u)))) (D.id₂ (F.map1 (B.η.comp1 X))))
        (D.eqToCell (congrArg (fun x => D.comp x (F.map1 (B.η.comp1 X))) (D.assoc v (B.ε.comp1 Y) (F.map1 (G.map1 u))))) =
        D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X)))))
            (D.eqToCell (show D.comp (D.comp v (B.ε.comp1 Y)) (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X))) =
              D.comp (D.comp v (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u)))) (F.map1 (B.η.comp1 X)) by
                simp only [D.assoc]))) := by
      rw [← D.vcomp_assoc, ← hS1, D.vcomp_assoc, eqToCell_trans]
    have hP2 : D.vcomp (D.hcomp (D.hcomp (D.id₂ v) (B.ε.natInv u)) (D.id₂ (F.map1 (B.η.comp1 X))))
        (D.eqToCell (show D.comp (D.comp v (D.comp u (B.ε.comp1 (F.obj X)))) (F.map1 (B.η.comp1 X)) =
          D.comp v (D.comp u (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))) by rw [D.assoc, D.assoc])) =
        D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.vcomp (D.hcomp (D.id₂ v) (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X)))))
            (D.eqToCell (show D.comp v (D.comp (D.comp u (B.ε.comp1 (F.obj X))) (F.map1 (B.η.comp1 X))) =
              D.comp v (D.comp u (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))) by rw [D.assoc]))) := by
      rw [← D.vcomp_assoc, ← hS2, D.vcomp_assoc, eqToCell_trans]
    -- Reassociate and apply hP1, hP2
    calc D.vcomp (D.eqToCell _)
          (D.vcomp (D.hcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (G.map1 u)))) (D.id₂ (F.map1 (B.η.comp1 X))))
            (D.vcomp (D.eqToCell _)
              (D.vcomp (D.hcomp (D.hcomp (D.id₂ v) (B.ε.natInv u)) (D.id₂ (F.map1 (B.η.comp1 X))))
                (D.vcomp (D.eqToCell _) (D.vcomp (D.eqToCell _) (D.vcomp (D.eqToCell _)
                  (D.vcomp (D.hcomp (D.id₂ v) (D.hcomp (D.id₂ u) (B.α.cell X))) (D.eqToCell _))))))))
        = D.vcomp (D.eqToCell _)
            (D.vcomp (D.vcomp (D.hcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (G.map1 u)))) (D.id₂ (F.map1 (B.η.comp1 X)))) (D.eqToCell _))
              (D.vcomp (D.vcomp (D.hcomp (D.hcomp (D.id₂ v) (B.ε.natInv u)) (D.id₂ (F.map1 (B.η.comp1 X))))
                (D.eqToCell (show D.comp (D.comp v (D.comp u (B.ε.comp1 (F.obj X)))) (F.map1 (B.η.comp1 X)) =
                  D.comp v (D.comp u (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))) by rw [D.assoc, D.assoc])))
                (D.vcomp (D.hcomp (D.id₂ v) (D.hcomp (D.id₂ u) (B.α.cell X))) (D.eqToCell _)))) := by
          simp only [D.vcomp_assoc]
          congr 1; congr 1; congr 1; congr 1
          rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans,
              ← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
      _ = nf := by
          rw [hP1, hP2]
          simp only [D.vcomp_assoc]
          rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
          congr 1; congr 1
          rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
  have hRHS : D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 (D.comp v u)) (B.η.comp1 X))) =
        D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) by
          rw [G.map1_comp, C.assoc, F.map1_comp, D.assoc]))
      (D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (C.comp (G.map1 u) (B.η.comp1 X)))))
        (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.hcomp (D.id₂ v) (D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) =
            D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X)) by rw [F.map1_comp, D.assoc]))
            (D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X))))
              (D.vcomp (D.eqToCell (D.assoc _ _ _))
                (D.vcomp (D.hcomp (D.id₂ u) (B.α.cell X)) (D.eqToCell (D.comp_id u))))))))) = nf := by
    simp only [vcomp_hcomp_left, eqToCell_hcomp_right]
    rw [← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _)), eqToCell_trans]
    have hSwap : D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (C.comp (G.map1 u) (B.η.comp1 X)))))
        (D.eqToCell (show D.comp (D.comp v (B.ε.comp1 Y)) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) =
          D.comp v (D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X))) by
            rw [F.map1_comp, D.assoc, D.assoc])) =
        D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X))) =
          D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X))) by
            rw [F.map1_comp]))
          (D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X)))))
            (D.eqToCell (show D.comp (D.comp v (B.ε.comp1 Y)) (D.comp (F.map1 (G.map1 u)) (F.map1 (B.η.comp1 X))) =
              D.comp v (D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X))) by
                rw [D.assoc, D.assoc]))) := by
      rw [← D.vcomp_assoc, ← hStep, D.vcomp_assoc, eqToCell_trans]
    rw [← D.vcomp_assoc (D.hcomp (B.ε.natInv v) _), hSwap]
    simp only [D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.eqToCell _), eqToCell_trans]
  exact hLHS.trans hRHS.symm


/-- Right composition law for `σ`: `σ_{u ∘ F(w)}` factors through `η_w` and `σ_u * F(w)`. -/
private theorem sigma_comp_right {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X X' : C.Obj} {Y : D.Obj}
    (u : D.Hom (F.obj X') Y) (w : C.Hom X X') :
    sigmaCell B (D.comp u (F.map1 w)) =
      D.vcomp
        (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 (D.comp u (F.map1 w))) (B.η.comp1 X))) =
          D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)))) by
            rw [G.map1_comp, C.assoc]))
        (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (C.id₂ (G.map1 u)) (B.η.nat w))))
          (D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (C.comp (B.η.comp1 X') w))) =
              D.comp (D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X')))) (F.map1 w) by
                rw [← C.assoc, F.map1_comp, D.assoc]))
            (D.hcomp (sigmaCell B u) (D.id₂ (F.map1 w))))) := by
  -- Use sigma_comp_left on v = u, u' = F.map1 w, then apply α.mod_ax w!
  rw [sigma_comp_left B u (F.map1 w)]
  -- Step 1: Simplify `sigmaCell B (F.map1 w)` using `B.α.mod_ax w`!
  have hSigF : sigmaCell B (F.map1 w) =
      D.vcomp
        (D.eqToCell (show D.comp (B.ε.comp1 (F.obj X')) (F.map1 (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X))) =
          D.comp (B.ε.comp1 (F.obj X')) (F.map1 (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X))) from rfl))
        (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X'))) (F.map2 (B.η.nat w)))
          (D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 (F.obj X')) (F.map1 (C.comp (B.η.comp1 X') w)) =
              D.comp (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))) (F.map1 w) by
                rw [F.map1_comp, D.assoc]))
            (D.vcomp (D.hcomp (B.α.cell X') (D.id₂ (F.map1 w)))
              (D.eqToCell (D.id_comp (F.map1 w)))))) := by
    unfold sigmaCell
    rw [eqToCell_rfl, D.id₂_vcomp]
    have hmod := B.α.mod_ax w
    have h1 : D.vcomp (D.hcomp (D.id₂ (F.map1 w)) (B.α.cell X)) (D.eqToCell (D.comp_id (F.map1 w))) =
        D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
          (D.vcomp (D.hcomp (B.ε.nat (F.map1 w)) (D.id₂ (F.map1 (B.η.comp1 X))))
            (D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (G.map1 (F.map1 w)))) (F.map1 (B.η.comp1 X)) =
                D.comp (B.ε.comp1 (F.obj X')) (F.map1 (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X))) by
                  rw [D.assoc, F.map1_comp]))
              (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X'))) (F.map2 (B.η.nat w)))
                (D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 (F.obj X')) (F.map1 (C.comp (B.η.comp1 X') w)) =
                    D.comp (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))) (F.map1 w) by
                      rw [F.map1_comp, D.assoc]))
                  (D.vcomp (D.hcomp (B.α.cell X') (D.id₂ (F.map1 w)))
                    (D.eqToCell (D.id_comp (F.map1 w)))))))) := by
      have h0 := congrArg (fun c => D.vcomp c (D.eqToCell (D.id_comp (F.map1 w)))) hmod
      simp only [D.vcomp_assoc] at h0
      rw [eqToCell_trans] at h0
      exact h0
    rw [h1]
    rw [← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _)) (D.eqToCell _), eqToCell_symm_left, D.id₂_vcomp]
    rw [← D.vcomp_assoc (D.hcomp (B.ε.natInv (F.map1 w)) _), ← vcomp_hcomp_right,
        B.ε.nat_inv_right, D.hcomp_id₂, D.id₂_vcomp]
    rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_symm_left, D.id₂_vcomp]
  rw [hSigF, eqToCell_rfl, D.id₂_vcomp]
  -- Step 2: Expand RHS `sigmaCell B u` and commute `B.ε.natInv u` past `F.map2 (B.η.nat w)`!
  unfold sigmaCell
  have hF := F.map2_hcomp (C.id₂ (G.map1 u)) (B.η.nat w)
  rw [F.map2_id₂] at hF
  -- Both sides reduce to the same normal form:
  let nf := D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 (D.comp u (F.map1 w))) (B.η.comp1 X))) =
      D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X))) by
        rw [G.map1_comp, C.assoc, F.map1_comp, D.assoc]))
    (D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)))))
      (D.vcomp (D.hcomp (D.id₂ (D.comp u (B.ε.comp1 (F.obj X')))) (F.map2 (B.η.nat w)))
        (D.vcomp (D.eqToCell (show D.comp (D.comp u (B.ε.comp1 (F.obj X'))) (F.map1 (C.comp (B.η.comp1 X') w)) =
            D.comp (D.comp u (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X')))) (F.map1 w) by
              rw [F.map1_comp]; simp only [D.assoc]))
          (D.vcomp (D.hcomp (D.hcomp (D.id₂ u) (B.α.cell X')) (D.id₂ (F.map1 w)))
            (D.eqToCell (show D.comp (D.comp u (D.id (F.obj X'))) (F.map1 w) = D.comp u (F.map1 w) by
              rw [D.comp_id]))))))
  have hLHS : D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 (D.comp u (F.map1 w))) (B.η.comp1 X))) =
        D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X))) by
          rw [G.map1_comp, C.assoc, F.map1_comp, D.assoc]))
      (D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)))))
        (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.hcomp (D.id₂ u)
            (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X'))) (F.map2 (B.η.nat w)))
              (D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 (F.obj X')) (F.map1 (C.comp (B.η.comp1 X') w)) =
                D.comp (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))) (F.map1 w) by rw [F.map1_comp, D.assoc]))
                (D.vcomp (D.hcomp (B.α.cell X') (D.id₂ (F.map1 w))) (D.eqToCell (D.id_comp (F.map1 w))))))))) = nf := by
    simp only [vcomp_hcomp_left, eqToCell_hcomp_right]
    have hA1 : D.vcomp (D.eqToCell (D.assoc _ _ _))
        (D.hcomp (D.id₂ u) (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X'))) (F.map2 (B.η.nat w)))) =
        D.vcomp (D.hcomp (D.id₂ (D.comp u (B.ε.comp1 (F.obj X')))) (F.map2 (B.η.nat w)))
          (D.eqToCell (D.assoc _ _ _)) := by
      have ha := hcomp_assoc' D (D.id₂ u) (D.id₂ (B.ε.comp1 (F.obj X'))) (F.map2 (B.η.nat w))
      rw [D.hcomp_id₂] at ha
      exact ha.symm
    have hA2 : D.vcomp (D.hcomp (D.id₂ u) (D.hcomp (B.α.cell X') (D.id₂ (F.map1 w))))
        (D.eqToCell (congrArg (D.comp u) (D.id_comp (F.map1 w)))) =
        D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
          (D.vcomp (D.hcomp (D.hcomp (D.id₂ u) (B.α.cell X')) (D.id₂ (F.map1 w)))
            (D.eqToCell (show D.comp (D.comp u (D.id (F.obj X'))) (F.map1 w) = D.comp u (F.map1 w) by
              rw [D.comp_id]))) := by
      have ha := hcomp_assoc_symm D (D.id₂ u) (B.α.cell X') (D.id₂ (F.map1 w))
      rw [← D.vcomp_assoc, ha, D.vcomp_assoc, eqToCell_trans]
    rw [← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _)), hA1]
    simp only [D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _)) (D.eqToCell _), eqToCell_trans]
    rw [hA2]
    rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
  have hRHS : D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 (D.comp u (F.map1 w))) (B.η.comp1 X))) =
        D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)))) by
          rw [G.map1_comp, C.assoc]))
      (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (C.id₂ (G.map1 u)) (B.η.nat w))))
        (D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (C.comp (B.η.comp1 X') w))) =
            D.comp (D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X')))) (F.map1 w) by
              rw [← C.assoc, F.map1_comp, D.assoc]))
          (D.hcomp (D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (B.η.comp1 X'))) =
              D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X')) by rw [F.map1_comp, D.assoc]))
            (D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X'))))
              (D.vcomp (D.eqToCell (D.assoc _ _ _))
                (D.vcomp (D.hcomp (D.id₂ u) (B.α.cell X')) (D.eqToCell (D.comp_id u))))))
            (D.id₂ (F.map1 w))))) = nf := by
    simp only [vcomp_hcomp_right, eqToCell_hcomp_left]
    rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
    have hStep1 : D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (C.id₂ (G.map1 u)) (B.η.nat w))))
        (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (C.comp (B.η.comp1 X') w))) =
          D.comp (D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X'))) (F.map1 w) by
            rw [F.map1_comp, F.map1_comp, D.assoc, D.assoc])) =
        D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 u) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)))) =
            D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X))) by
              rw [F.map1_comp, D.assoc]))
          (D.vcomp (D.hcomp (D.id₂ (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u)))) (F.map2 (B.η.nat w)))
            (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (C.comp (B.η.comp1 X') w)) =
              D.comp (D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X'))) (F.map1 w) by
                rw [F.map1_comp]; simp only [D.assoc]))) := by
      have ha := hcomp_assoc_symm D (D.id₂ (B.ε.comp1 Y)) (D.id₂ (F.map1 (G.map1 u))) (F.map2 (B.η.nat w))
      rw [D.hcomp_id₂] at ha
      calc D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (C.id₂ (G.map1 u)) (B.η.nat w)))) (D.eqToCell _)
          = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (C.hcomp (C.id₂ (G.map1 u)) (B.η.nat w))))
              (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.eqToCell (F.map1_comp (G.map1 u) (C.comp (B.η.comp1 X') w))))
                (D.eqToCell (show D.comp (B.ε.comp1 Y) (D.comp (F.map1 (G.map1 u)) (F.map1 (C.comp (B.η.comp1 X') w))) = _ by
                  rw [F.map1_comp, D.assoc, D.assoc]))) := by
              rw [eqToCell_hcomp_right, eqToCell_trans]
        _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.vcomp (F.map2 (C.hcomp (C.id₂ (G.map1 u)) (B.η.nat w)))
                (D.eqToCell (F.map1_comp (G.map1 u) (C.comp (B.η.comp1 X') w)))))
              (D.eqToCell _) := by rw [← D.vcomp_assoc, ← vcomp_hcomp_left]
        _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.vcomp (D.eqToCell (F.map1_comp (G.map1 u) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X))))
                (D.hcomp (D.id₂ (F.map1 (G.map1 u))) (F.map2 (B.η.nat w)))))
              (D.eqToCell _) := by rw [hF]
        _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.eqToCell (F.map1_comp (G.map1 u) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)))))
              (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.hcomp (D.id₂ (F.map1 (G.map1 u))) (F.map2 (B.η.nat w))))
                (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
                  (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (C.comp (B.η.comp1 X') w)) = _ by
                    rw [F.map1_comp]; simp only [D.assoc])))) := by
              rw [vcomp_hcomp_left, D.vcomp_assoc, eqToCell_trans]
        _ = _ := by
              rw [← D.vcomp_assoc (D.hcomp (D.id₂ (B.ε.comp1 Y)) (D.hcomp _ _)), ← ha,
                  D.vcomp_assoc, ← D.vcomp_assoc (D.hcomp (D.id₂ (B.ε.comp1 Y)) _),
                  eqToCell_hcomp_right, eqToCell_trans]
    rw [← D.vcomp_assoc (D.hcomp (D.id₂ (B.ε.comp1 Y)) _), hStep1]
    simp only [D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
    have hSwap : D.vcomp (D.hcomp (D.id₂ (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u)))) (F.map2 (B.η.nat w)))
        (D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (C.comp (B.η.comp1 X') w)) =
            D.comp (D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (B.η.comp1 X'))) (F.map1 w) by
              rw [F.map1_comp]; simp only [D.assoc]))
          (D.hcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X')))) (D.id₂ (F.map1 w)))) =
        D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)))))
          (D.vcomp (D.hcomp (D.id₂ (D.comp u (B.ε.comp1 (F.obj X')))) (F.map2 (B.η.nat w)))
            (D.eqToCell (show D.comp (D.comp u (B.ε.comp1 (F.obj X'))) (F.map1 (C.comp (B.η.comp1 X') w)) =
              D.comp (D.comp (D.comp u (B.ε.comp1 (F.obj X'))) (F.map1 (B.η.comp1 X'))) (F.map1 w) by
                rw [F.map1_comp]; simp only [D.assoc]))) := by
      have ha := hcomp_assoc' D (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X'))) (D.id₂ (F.map1 w))
      rw [D.hcomp_id₂] at ha
      have hfm : D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (C.comp (B.η.comp1 X') w))))
          (D.eqToCell (show D.comp (D.comp u (B.ε.comp1 (F.obj X'))) (F.map1 (C.comp (B.η.comp1 X') w)) =
            D.comp (D.comp u (B.ε.comp1 (F.obj X'))) (D.comp (F.map1 (B.η.comp1 X')) (F.map1 w)) by rw [F.map1_comp])) =
          D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (C.comp (B.η.comp1 X') w)) =
            D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (D.comp (F.map1 (B.η.comp1 X')) (F.map1 w)) by rw [F.map1_comp]))
            (D.hcomp (B.ε.natInv u) (D.id₂ (D.comp (F.map1 (B.η.comp1 X')) (F.map1 w)))) := by
        rw [← eqToCell_hcomp_right D (D.comp u (B.ε.comp1 (F.obj X'))) (F.map1_comp (B.η.comp1 X') w),
            ← eqToCell_hcomp_right D (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1_comp (B.η.comp1 X') w),
            hcomp_swap]
      calc D.vcomp (D.hcomp (D.id₂ _) (F.map2 (B.η.nat w)))
            (D.vcomp (D.eqToCell _) (D.hcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X')))) (D.id₂ (F.map1 w))))
          = D.vcomp (D.hcomp (D.id₂ _) (F.map2 (B.η.nat w)))
              (D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (C.comp (B.η.comp1 X') w)) =
                  D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (D.comp (F.map1 (B.η.comp1 X')) (F.map1 w)) by rw [F.map1_comp]))
                (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
                  (D.hcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X')))) (D.id₂ (F.map1 w))))) := by
              rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
        _ = D.vcomp (D.hcomp (D.id₂ _) (F.map2 (B.η.nat w)))
              (D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 u))) (F.map1 (C.comp (B.η.comp1 X') w)) = _ by rw [F.map1_comp]))
                (D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (D.comp (F.map1 (B.η.comp1 X')) (F.map1 w))))
                  (D.eqToCell (D.assoc _ _ _).symm))) := by
              have ha' := hcomp_assoc_symm D (B.ε.natInv u) (D.id₂ (F.map1 (B.η.comp1 X'))) (D.id₂ (F.map1 w))
              rw [D.hcomp_id₂] at ha'
              rw [ha']
        _ = D.vcomp (D.hcomp (D.id₂ _) (F.map2 (B.η.nat w)))
              (D.vcomp (D.vcomp (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (C.comp (B.η.comp1 X') w))))
                (D.eqToCell (show D.comp (D.comp u (B.ε.comp1 (F.obj X'))) (F.map1 (C.comp (B.η.comp1 X') w)) = _ by rw [F.map1_comp])))
                (D.eqToCell (D.assoc _ _ _).symm)) := by
              rw [← D.vcomp_assoc (D.eqToCell _), ← hfm]
        _ = D.vcomp (D.vcomp (D.hcomp (D.id₂ _) (F.map2 (B.η.nat w)))
                (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 (C.comp (B.η.comp1 X') w)))))
              (D.eqToCell _) := by
              simp only [D.vcomp_assoc]; rw [eqToCell_trans]
        _ = _ := by
              rw [← hcomp_swap, D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.eqToCell _) (D.hcomp (D.hcomp (B.ε.natInv u) _) _),
        ← D.vcomp_assoc (D.hcomp (D.id₂ _) (F.map2 (B.η.nat w))), hSwap]
    simp only [D.vcomp_assoc]
    congr 1; congr 1; congr 1
    rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
  exact hLHS.trans hRHS.symm

/-- Second swallowtail equation expressed directly in terms of `psiMap` and `sigmaCell`. -/
private theorem second_swallowtail_iff_sigma {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (Y : D.Obj) :
    (D.vcomp
      (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 (B.ε.comp1 Y)))) (F.map1 (B.η.comp1 (G.obj Y))) =
        D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y)))) by
          rw [F.map1_comp, D.assoc]))
      (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (B.β.cell Y)))
        (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))) = B.ε.comp1 Y by
          rw [F.map1_id, D.comp_id]))) =
      D.vcomp (D.hcomp (B.ε.natInv (B.ε.comp1 Y)) (D.id₂ (F.map1 (B.η.comp1 (G.obj Y)))))
        (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (B.α.cell (G.obj Y)))
            (D.eqToCell (D.comp_id _))))) ↔
    D.vcomp (psiMap B (B.β.cell Y))
      (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))) = B.ε.comp1 Y by
        rw [F.map1_id, D.comp_id])) =
      sigmaCell B (B.ε.comp1 Y) := by
  unfold psiMap sigmaCell
  constructor
  · intro h
    apply vcomp_eqToCell_cancel_left D
      (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 (B.ε.comp1 Y)))) (F.map1 (B.η.comp1 (G.obj Y))) =
        D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y)))) by
          rw [F.map1_comp, D.assoc])
    rw [h, ← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_symm_left, D.id₂_vcomp]
  · intro h
    rw [h, ← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_symm_left, D.id₂_vcomp]

/-- First swallowtail equation expressed directly in terms of `phiMap` and `tauCell`. -/
private theorem first_swallowtail_iff_tau {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (X : C.Obj) :
    (C.vcomp
      (C.eqToCell (show C.comp (G.map1 (B.ε.comp1 (F.obj X))) (C.comp (G.map1 (F.map1 (B.η.comp1 X))) (B.η.comp1 X)) =
        C.comp (G.map1 (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))) (B.η.comp1 X) by
          rw [G.map1_comp, C.assoc]))
      (C.vcomp (C.hcomp (G.map2 (B.α.cell X)) (C.id₂ (B.η.comp1 X)))
        (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X) = B.η.comp1 X by
          rw [G.map1_id, C.id_comp]))) =
      C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 (F.obj X)))) (B.η.nat (B.η.comp1 X)))
        (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
          (C.vcomp (C.hcomp (B.β.cell (F.obj X)) (C.id₂ (B.η.comp1 X)))
            (C.eqToCell (C.id_comp _))))) ↔
    C.vcomp (phiMap B (B.α.cell X))
      (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X) = B.η.comp1 X by
        rw [G.map1_id, C.id_comp])) =
      tauCell B (B.η.comp1 X) := by
  unfold phiMap tauCell
  constructor
  · intro h
    apply vcomp_eqToCell_cancel_left C
      (show C.comp (G.map1 (B.ε.comp1 (F.obj X))) (C.comp (G.map1 (F.map1 (B.η.comp1 X))) (B.η.comp1 X)) =
        C.comp (G.map1 (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))) (B.η.comp1 X) by
          rw [G.map1_comp, C.assoc])
    rw [h, ← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_symm_left, C.id₂_vcomp]
  · intro h
    rw [h, ← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_symm_left, C.id₂_vcomp]

/-- Half-coherence (second swallowtail) implies full coherence (first swallowtail). -/
private theorem second_implies_first {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (h2 : SatisfiesSecondSwallowtail B) :
    SatisfiesFirstSwallowtail B := by
  intro X
  rw [first_swallowtail_iff_tau]
  apply psiMap_faithful B
  apply vcomp_cancel_right D (B.α.cell X) (B.α.inv X) (B.α.inv_left X)
  have hNat := sigma_nat B (B.α.cell X)
  have hId := sigma_id B X
  have hLHS : D.vcomp (psiMap B (C.vcomp (phiMap B (B.α.cell X))
      (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X) = B.η.comp1 X by
        rw [G.map1_id, C.id_comp])))) (B.α.cell X) =
      D.vcomp (psiMap B (phiMap B (B.α.cell X))) (sigmaCell B (D.id (F.obj X))) := by
    rw [psiMap_vcomp, D.vcomp_assoc, hId]
    unfold psiMap
    rw [map2_eqToCell, eqToCell_hcomp_right]
  rw [hLHS, hNat]
  -- Expand `sigmaCell B (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))` by `sigma_comp_right`
  rw [sigma_comp_right B (B.ε.comp1 (F.obj X)) (B.η.comp1 X)]
  have hSigEps := (second_swallowtail_iff_sigma B (F.obj X)).mp (h2 (F.obj X))
  rw [← hSigEps]
  -- Now compare with `psiMap B (tauCell B (B.η.comp1 X))`!
  congr 1
  unfold tauCell psiMap
  simp only [F.map2_vcomp, vcomp_hcomp_left, map2_eqToCell, eqToCell_hcomp_right,
      vcomp_hcomp_right, eqToCell_hcomp_left]
  -- Move `F.map2 (C.hcomp (B.β.cell (F.obj X)) (C.id₂ (B.η.comp1 X)))` via `F.map2_hcomp`
  have hF := F.map2_hcomp (B.β.cell (F.obj X)) (C.id₂ (B.η.comp1 X))
  rw [F.map2_id₂] at hF
  have hB : D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X))) (F.map2 (C.hcomp (B.β.cell (F.obj X)) (C.id₂ (B.η.comp1 X)))))
      (D.eqToCell (show D.comp (B.ε.comp1 (F.obj X)) (F.map1 (C.comp (C.id (G.obj (F.obj X))) (B.η.comp1 X))) =
        D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)) by rw [C.id_comp])) =
      D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 (F.obj X)) (F.map1 (C.comp (C.comp (G.map1 (B.ε.comp1 (F.obj X))) (B.η.comp1 (G.obj (F.obj X)))) (B.η.comp1 X))) =
          D.comp (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (C.comp (G.map1 (B.ε.comp1 (F.obj X))) (B.η.comp1 (G.obj (F.obj X)))))) (F.map1 (B.η.comp1 X)) by
            rw [F.map1_comp, D.assoc]))
        (D.vcomp (D.hcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X))) (F.map2 (B.β.cell (F.obj X)))) (D.id₂ (F.map1 (B.η.comp1 X))))
          (D.eqToCell (show D.comp (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (C.id (G.obj (F.obj X))))) (F.map1 (B.η.comp1 X)) =
            D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)) by rw [F.map1_id, D.comp_id]))) := by
    calc D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X))) (F.map2 (C.hcomp (B.β.cell (F.obj X)) (C.id₂ (B.η.comp1 X))))) (D.eqToCell _)
        = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X))) (F.map2 (C.hcomp (B.β.cell (F.obj X)) (C.id₂ (B.η.comp1 X)))))
            (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X))) (D.eqToCell (F.map1_comp (C.id (G.obj (F.obj X))) (B.η.comp1 X))))
              (D.eqToCell (show D.comp (B.ε.comp1 (F.obj X)) (D.comp (F.map1 (C.id (G.obj (F.obj X)))) (F.map1 (B.η.comp1 X))) = _ by
                rw [F.map1_id, D.id_comp]))) := by
            rw [eqToCell_hcomp_right, eqToCell_trans]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X)))
            (D.vcomp (F.map2 (C.hcomp (B.β.cell (F.obj X)) (C.id₂ (B.η.comp1 X))))
              (D.eqToCell (F.map1_comp (C.id (G.obj (F.obj X))) (B.η.comp1 X)))))
            (D.eqToCell _) := by rw [← D.vcomp_assoc, ← vcomp_hcomp_left]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X)))
            (D.vcomp (D.eqToCell (F.map1_comp (C.comp (G.map1 (B.ε.comp1 (F.obj X))) (B.η.comp1 (G.obj (F.obj X)))) (B.η.comp1 X)))
              (D.hcomp (F.map2 (B.β.cell (F.obj X))) (D.id₂ (F.map1 (B.η.comp1 X))))))
            (D.eqToCell _) := by rw [hF]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X))) (D.eqToCell _))
            (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X))) (D.hcomp (F.map2 (B.β.cell (F.obj X))) (D.id₂ (F.map1 (B.η.comp1 X)))))
              (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
                (D.eqToCell (show D.comp (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (C.id (G.obj (F.obj X))))) (F.map1 (B.η.comp1 X)) = _ by
                  rw [F.map1_id, D.comp_id])))) := by
            rw [vcomp_hcomp_left, D.vcomp_assoc, eqToCell_trans]
      _ = _ := by
            rw [← D.vcomp_assoc (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X))) (D.hcomp _ _)), ← hcomp_assoc_symm,
                D.vcomp_assoc, ← D.vcomp_assoc (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X))) _),
                eqToCell_hcomp_right, eqToCell_trans]
  rw [hB, ← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]


/-! ### Part 4A: Gurski's Coherence Theorem (Rectifying `β`) -/

private def targetBeta {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (Y : D.Obj) :
    D.Cell (psiObj B (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))))
           (psiObj B (C.id (G.obj Y))) :=
  D.vcomp (sigmaCell B (B.ε.comp1 Y))
    (D.eqToCell (show B.ε.comp1 Y = D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))) by
      rw [F.map1_id, D.comp_id]))

private def targetBetaInv {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (Y : D.Obj) :
    D.Cell (psiObj B (C.id (G.obj Y)))
           (psiObj B (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y)))) :=
  D.vcomp
    (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))) = B.ε.comp1 Y by
      rw [F.map1_id, D.comp_id]))
    (sigmaInvCell B (B.ε.comp1 Y))

private def betaRectCell {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (Y : D.Obj) :
    C.Cell (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))) (C.id (G.obj Y)) :=
  psiInv B (targetBeta B Y)

private def betaRectInv {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (Y : D.Obj) :
    C.Cell (C.id (G.obj Y)) (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))) :=
  psiInv B (targetBetaInv B Y)

private theorem psiMap_betaRectCell {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (Y : D.Obj) :
    D.vcomp (psiMap B (betaRectCell B Y))
      (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))) = B.ε.comp1 Y by
        rw [F.map1_id, D.comp_id])) =
      sigmaCell B (B.ε.comp1 Y) := by
  unfold betaRectCell targetBeta
  rw [psiMap_psiInv, D.vcomp_assoc, eqToCell_symm_right, D.vcomp_id₂]

private def rectifyBeta {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) : RightTriangleMod F G B.η B.ε where
  cell := betaRectCell B
  inv := betaRectInv B
  inv_left := fun Y => by
    apply psiMap_faithful B
    rw [psiMap_vcomp, psiMap_id₂]
    unfold betaRectCell betaRectInv targetBeta targetBetaInv
    rw [psiMap_psiInv, psiMap_psiInv]
    simp only [D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_symm_right, D.id₂_vcomp]
    exact sigma_inv_left B (B.ε.comp1 Y)
  inv_right := fun Y => by
    apply psiMap_faithful B
    rw [psiMap_vcomp, psiMap_id₂]
    unfold betaRectCell betaRectInv targetBeta targetBetaInv
    rw [psiMap_psiInv, psiMap_psiInv]
    simp only [D.vcomp_assoc]
    rw [← D.vcomp_assoc (sigmaInvCell B (B.ε.comp1 Y)), sigma_inv_right B (B.ε.comp1 Y), D.id₂_vcomp]
    exact eqToCell_symm_left D _
  mod_ax := fun {Y Y'} v => by
    apply psiMap_faithful B
    apply vcomp_eqToCell_cancel_right D
      (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (C.id (G.obj Y')) (G.map1 v))) =
        D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)) by rw [C.id_comp])
    -- RHS simplifies via `sigma_comp_right` and `sigma_nat B (B.ε.nat v)`!
    have hRHS : D.vcomp (psiMap B
        (C.vcomp (C.eqToCell (show C.comp (G.map1 v) (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))) =
            C.comp (G.map1 (D.comp v (B.ε.comp1 Y))) (B.η.comp1 (G.obj Y)) by rw [G.map1_comp, C.assoc]))
          (C.vcomp (C.hcomp (G.map2 (B.ε.nat v)) (C.id₂ (B.η.comp1 (G.obj Y))))
            (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)))) (B.η.comp1 (G.obj Y)) =
                C.comp (G.map1 (B.ε.comp1 Y')) (C.comp (G.map1 (F.map1 (G.map1 v))) (B.η.comp1 (G.obj Y))) by
                  rw [G.map1_comp, C.assoc]))
              (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y'))) (B.η.nat (G.map1 v)))
                (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
                  (C.hcomp (betaRectCell B Y') (C.id₂ (G.map1 v)))))))))
        (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (C.id (G.obj Y')) (G.map1 v))) =
          D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)) by rw [C.id_comp])) =
        D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 v) (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))))) =
            psiObj B (phiObj B (D.comp v (B.ε.comp1 Y))) by simp only [psiObj, phiObj, G.map1_comp, C.assoc]))
          (D.vcomp (sigmaCell B (D.comp v (B.ε.comp1 Y))) (B.ε.nat v)) := by
      have hNat := sigma_nat B (B.ε.nat v)
      have hSR := sigma_comp_right B (B.ε.comp1 Y') (G.map1 v)
      have hBR := psiMap_betaRectCell B Y'
      have hF := F.map2_hcomp (betaRectCell B Y') (C.id₂ (G.map1 v))
      rw [F.map2_id₂] at hF
      have hTail : D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (F.map2 (C.hcomp (betaRectCell B Y') (C.id₂ (G.map1 v)))))
          (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (C.id (G.obj Y')) (G.map1 v))) =
            D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)) by rw [C.id_comp])) =
          D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (C.comp (G.map1 (B.ε.comp1 Y')) (B.η.comp1 (G.obj Y'))) (G.map1 v))) =
              D.comp (D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 (B.ε.comp1 Y')) (B.η.comp1 (G.obj Y'))))) (F.map1 (G.map1 v)) by
                rw [F.map1_comp, D.assoc]))
            (D.hcomp (sigmaCell B (B.ε.comp1 Y')) (D.id₂ (F.map1 (G.map1 v)))) := by
        rw [← hBR, vcomp_hcomp_right, eqToCell_hcomp_left]
        unfold psiMap
        calc D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (F.map2 (C.hcomp (betaRectCell B Y') (C.id₂ (G.map1 v))))) (D.eqToCell _)
            = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (F.map2 (C.hcomp (betaRectCell B Y') (C.id₂ (G.map1 v)))))
                (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.eqToCell (F.map1_comp (C.id (G.obj Y')) (G.map1 v))))
                  (D.eqToCell (show D.comp (B.ε.comp1 Y') (D.comp (F.map1 (C.id (G.obj Y'))) (F.map1 (G.map1 v))) = _ by
                    rw [F.map1_id, D.id_comp]))) := by rw [eqToCell_hcomp_right, eqToCell_trans]
          _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.vcomp (F.map2 (C.hcomp (betaRectCell B Y') (C.id₂ (G.map1 v))))
                  (D.eqToCell (F.map1_comp (C.id (G.obj Y')) (G.map1 v))))) (D.eqToCell _) := by
                rw [← D.vcomp_assoc, ← vcomp_hcomp_left]
          _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.vcomp (D.eqToCell (F.map1_comp _ (G.map1 v)))
                  (D.hcomp (F.map2 (betaRectCell B Y')) (D.id₂ (F.map1 (G.map1 v)))))) (D.eqToCell _) := by rw [hF]
          _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.eqToCell _))
                (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.hcomp (F.map2 (betaRectCell B Y')) (D.id₂ (F.map1 (G.map1 v)))))
                  (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
                    (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y') (F.map1 (C.id (G.obj Y')))) (F.map1 (G.map1 v)) = _ by
                      rw [F.map1_id, D.comp_id])))) := by rw [vcomp_hcomp_left, D.vcomp_assoc, eqToCell_trans]
          _ = _ := by
                rw [← D.vcomp_assoc (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.hcomp _ _)), ← hcomp_assoc_symm,
                    D.vcomp_assoc, ← D.vcomp_assoc (D.hcomp (D.id₂ (B.ε.comp1 Y')) _),
                    eqToCell_hcomp_right, eqToCell_trans]
      simp only [psiMap_vcomp, D.vcomp_assoc]
      unfold psiMap
      simp only [map2_eqToCell, eqToCell_hcomp_right]
      rw [hTail, ← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
      have hMid : D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)))) (B.η.comp1 (G.obj Y)))) =
            D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 (B.ε.comp1 Y')) (C.comp (G.map1 (F.map1 (G.map1 v))) (B.η.comp1 (G.obj Y))))) by
              rw [G.map1_comp, C.assoc]))
          (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (F.map2 (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y'))) (B.η.nat (G.map1 v)))))
            (D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 (B.ε.comp1 Y')) (C.comp (B.η.comp1 (G.obj Y')) (G.map1 v)))) =
                D.comp (D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 (B.ε.comp1 Y')) (B.η.comp1 (G.obj Y'))))) (F.map1 (G.map1 v)) by
                  rw [← C.assoc, F.map1_comp, D.assoc]))
              (D.hcomp (sigmaCell B (B.ε.comp1 Y')) (D.id₂ (F.map1 (G.map1 v)))))) =
          sigmaCell B (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) := hSR.symm
      rw [hMid]
      exact congrArg (D.vcomp (D.eqToCell _)) hNat
    rw [hRHS, sigma_comp_left B v (B.ε.comp1 Y)]
    -- Now cancel `B.ε.natInv v` with `B.ε.nat v`!
    rw [← psiMap_betaRectCell B Y]
    unfold psiMap
    have hF := F.map2_hcomp (C.id₂ (G.map1 v)) (betaRectCell B Y)
    rw [F.map2_id₂] at hF
    simp only [F.map2_vcomp, vcomp_hcomp_left, map2_eqToCell, eqToCell_hcomp_right, D.vcomp_assoc]
    rw [← D.vcomp_assoc (D.eqToCell _) (D.eqToCell _), eqToCell_trans]
    -- Commute `B.ε.natInv v` past `F.map2 (betaRectCell B Y)` on the RHS
    have hComm : D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))))))
        (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.vcomp (D.hcomp (D.id₂ v) (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (betaRectCell B Y))))
            (D.vcomp (D.eqToCell (congrArg (D.comp v) (show D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))) = B.ε.comp1 Y by rw [F.map1_id, D.comp_id])))
              (B.ε.nat v)))) =
        D.vcomp (D.hcomp (D.id₂ (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)))) (F.map2 (betaRectCell B Y)))
          (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (C.id (G.obj Y))) =
            D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)) by rw [F.map1_id, D.comp_id])) := by
      have ha := hcomp_assoc' D (D.id₂ v) (D.id₂ (B.ε.comp1 Y)) (F.map2 (betaRectCell B Y))
      rw [D.hcomp_id₂] at ha
      calc D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ _))
            (D.vcomp (D.eqToCell (D.assoc _ _ _))
              (D.vcomp (D.hcomp (D.id₂ v) (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (betaRectCell B Y))))
                (D.vcomp (D.eqToCell _) (B.ε.nat v))))
          = D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ _))
              (D.vcomp (D.hcomp (D.id₂ (D.comp v (B.ε.comp1 Y))) (F.map2 (betaRectCell B Y)))
                (D.vcomp (D.eqToCell (show D.comp (D.comp v (B.ε.comp1 Y)) (F.map1 (C.id (G.obj Y))) = D.comp v (B.ε.comp1 Y) by
                    rw [F.map1_id, D.comp_id]))
                  (B.ε.nat v))) := by
              rw [← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _)), ← ha, D.vcomp_assoc,
                  ← D.vcomp_assoc (D.eqToCell (D.assoc _ _ _)) (D.eqToCell _), eqToCell_trans]
        _ = D.vcomp (D.hcomp (D.id₂ (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)))) (F.map2 (betaRectCell B Y)))
              (D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (C.id (G.obj Y)))))
                (D.vcomp (D.eqToCell (show D.comp (D.comp v (B.ε.comp1 Y)) (F.map1 (C.id (G.obj Y))) = D.comp v (B.ε.comp1 Y) by
                    rw [F.map1_id, D.comp_id]))
                  (B.ε.nat v))) := by
              rw [← D.vcomp_assoc, hcomp_swap, D.vcomp_assoc]
        _ = D.vcomp (D.hcomp (D.id₂ (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)))) (F.map2 (betaRectCell B Y)))
              (D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (C.id (G.obj Y))) =
                  D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)) by rw [F.map1_id, D.comp_id]))
                (D.vcomp (B.ε.natInv v) (B.ε.nat v))) := by
              have hid : D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (C.id (G.obj Y)))))
                  (D.eqToCell (show D.comp (D.comp v (B.ε.comp1 Y)) (F.map1 (C.id (G.obj Y))) = D.comp v (B.ε.comp1 Y) by
                    rw [F.map1_id, D.comp_id])) =
                  D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (C.id (G.obj Y))) =
                    D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)) by rw [F.map1_id, D.comp_id])) (B.ε.natInv v) := by
                calc D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (C.id (G.obj Y))))) (D.eqToCell _)
                    = D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (F.map1 (C.id (G.obj Y)))))
                        (D.vcomp (D.hcomp (D.id₂ (D.comp v (B.ε.comp1 Y))) (D.eqToCell (F.map1_id (G.obj Y))))
                          (D.eqToCell (D.comp_id _))) := by rw [eqToCell_hcomp_right, eqToCell_trans]
                  _ = D.vcomp (D.hcomp (D.id₂ (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)))) (D.eqToCell (F.map1_id (G.obj Y))))
                        (D.vcomp (D.hcomp (B.ε.natInv v) (D.id₂ (D.id (F.obj (G.obj Y))))) (D.eqToCell (D.comp_id _))) := by
                        rw [← D.vcomp_assoc, hcomp_swap, D.vcomp_assoc]
                  _ = _ := by rw [hcomp_id_right', ← D.vcomp_assoc, eqToCell_hcomp_right, eqToCell_trans]
              rw [← D.vcomp_assoc (D.hcomp (B.ε.natInv v) _), hid, D.vcomp_assoc]
        _ = _ := by rw [B.ε.nat_inv_right, D.vcomp_id₂]
    rw [hComm]
    -- Now reduce LHS via `hF` and `hcomp_assoc_symm`!
    rw [eqToCell_trans]
    calc D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (F.map2 (C.hcomp (C.id₂ (G.map1 v)) (betaRectCell B Y))))
            (D.eqToCell (show D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 v) (C.id (G.obj Y)))) =
              D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v)) by rw [C.comp_id]))
        = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (F.map2 (C.hcomp (C.id₂ (G.map1 v)) (betaRectCell B Y))))
            (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.eqToCell (F.map1_comp (G.map1 v) (C.id (G.obj Y)))))
              (D.eqToCell (show D.comp (B.ε.comp1 Y') (D.comp (F.map1 (G.map1 v)) (F.map1 (C.id (G.obj Y)))) = _ by
                rw [F.map1_id, D.comp_id]))) := by rw [eqToCell_hcomp_right, eqToCell_trans]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.vcomp (F.map2 (C.hcomp (C.id₂ (G.map1 v)) (betaRectCell B Y)))
              (D.eqToCell (F.map1_comp (G.map1 v) (C.id (G.obj Y)))))) (D.eqToCell _) := by
            rw [← D.vcomp_assoc, ← vcomp_hcomp_left]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.vcomp (D.eqToCell (F.map1_comp (G.map1 v) _))
              (D.hcomp (D.id₂ (F.map1 (G.map1 v))) (F.map2 (betaRectCell B Y))))) (D.eqToCell _) := by rw [hF]
      _ = D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.eqToCell _))
            (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.hcomp (D.id₂ (F.map1 (G.map1 v))) (F.map2 (betaRectCell B Y))))
              (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
                (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 v))) (F.map1 (C.id (G.obj Y))) = _ by
                  rw [F.map1_id, D.comp_id])))) := by rw [vcomp_hcomp_left, D.vcomp_assoc, eqToCell_trans]
      _ = _ := by
            have ha := hcomp_assoc_symm D (D.id₂ (B.ε.comp1 Y')) (D.id₂ (F.map1 (G.map1 v))) (F.map2 (betaRectCell B Y))
            rw [D.hcomp_id₂] at ha
            rw [← D.vcomp_assoc (D.hcomp (D.id₂ (B.ε.comp1 Y')) (D.hcomp _ _)), ← ha,
                D.vcomp_assoc, ← D.vcomp_assoc (D.hcomp (D.id₂ (B.ε.comp1 Y')) _),
                eqToCell_hcomp_right, eqToCell_trans]

private theorem rectifyBeta_second {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) :
    SatisfiesSecondSwallowtail ⟨B.η, B.ε, B.α, rectifyBeta B⟩ := by
  intro Y
  rw [second_swallowtail_iff_sigma]
  exact psiMap_betaRectCell B Y

private theorem rectifyBeta_coherent {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) :
    IsCoherentBiadjunction ⟨B.η, B.ε, B.α, rectifyBeta B⟩ :=
  ⟨second_implies_first ⟨B.η, B.ε, B.α, rectifyBeta B⟩ (rectifyBeta_second B), rectifyBeta_second B⟩

private theorem rectifyBeta_unique {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (β'' : RightTriangleMod F G B.η B.ε)
    (h2 : SatisfiesSecondSwallowtail ⟨B.η, B.ε, B.α, β''⟩) (Y : D.Obj) :
    β''.cell Y = (rectifyBeta B).cell Y := by
  apply psiMap_faithful B
  apply vcomp_eqToCell_cancel_right D
    (show D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))) = B.ε.comp1 Y by rw [F.map1_id, D.comp_id])
  have hA := (second_swallowtail_iff_sigma ⟨B.η, B.ε, B.α, β''⟩ Y).mp (h2 Y)
  have hB := psiMap_betaRectCell B Y
  exact hA.trans hB.symm


/-! ### Part 4B: Dual Composition Laws for `τ`, `first_implies_second`, and Dual Rectification (`α'`) -/

private theorem tau_id {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (Y : D.Obj) :
    tauCell B (C.id (G.obj Y)) =
      C.vcomp
        (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))))) (B.η.comp1 (G.obj Y)) =
          C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y)) by
            rw [F.map1_id, D.comp_id]))
        (B.β.cell Y) := by
  unfold tauCell
  rw [B.η.nat_id, eqToCell_hcomp_right]
  calc C.vcomp (C.eqToCell _) (C.vcomp (C.eqToCell _) (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
          (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ (C.id (G.obj Y)))) (C.eqToCell (C.id_comp (C.id (G.obj Y)))))))
      = C.vcomp (C.eqToCell _) (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ (C.id (G.obj Y))))
          (C.eqToCell (C.comp_id (C.id (G.obj Y))))) := by
        rw [← C.vcomp_assoc, eqToCell_trans, ← C.vcomp_assoc, eqToCell_trans]
    _ = C.vcomp (C.eqToCell _) (C.vcomp (C.eqToCell (C.comp_id _)) (B.β.cell Y)) := by
        rw [hcomp_id_right']
    _ = _ := by rw [← C.vcomp_assoc, eqToCell_trans]

/-- Right composition law for `τ`: `τ_{v ∘ w}` factors through `η_w` and `τ_v * w`. -/
private theorem tau_comp_right {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X X' : C.Obj} {Y : D.Obj}
    (v : C.Hom X' (G.obj Y)) (w : C.Hom X X') :
    tauCell B (C.comp v w) =
      C.vcomp
        (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 (C.comp v w)))) (B.η.comp1 X) =
          C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)) by
            rw [F.map1_comp, G.map1_comp, G.map1_comp, G.map1_comp]; simp only [C.assoc]))
        (C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v)))) (B.η.nat w))
          (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
            (C.hcomp (tauCell B v) (C.id₂ w)))) := by
  unfold tauCell
  have hnc := B.η.nat_comp v w
  have hnc' : C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat (C.comp v w)) =
      C.vcomp (C.eqToCell (show C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 (C.comp v w))) (B.η.comp1 X)) =
          C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X))) by
            rw [F.map1_comp, G.map1_comp, C.assoc]))
        (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (C.id₂ (G.map1 (F.map1 v))) (B.η.nat w)))
          (C.vcomp (C.eqToCell (congrArg (C.comp (G.map1 (B.ε.comp1 Y))) (C.assoc _ _ _).symm))
            (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (B.η.nat v) (C.id₂ w)))
              (C.eqToCell (show C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (C.comp (B.η.comp1 (G.obj Y)) v) w) =
                C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (B.η.comp1 (G.obj Y)) (C.comp v w)) by rw [C.assoc]))))) := by
    have h0 := congrArg (fun c => C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) c) hnc
    simp only [vcomp_hcomp_left, eqToCell_hcomp_right] at h0
    apply vcomp_eqToCell_cancel_left C (show C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X))) =
        C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 (C.comp v w))) (B.η.comp1 X)) by rw [F.map1_comp, G.map1_comp, C.assoc])
    apply vcomp_eqToCell_cancel_right C (show C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (B.η.comp1 (G.obj Y)) (C.comp v w)) =
        C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (C.comp (B.η.comp1 (G.obj Y)) v) w) by rw [C.assoc])
    calc C.vcomp (C.vcomp (C.eqToCell _) (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat (C.comp v w)))) (C.eqToCell _)
        = C.vcomp (C.eqToCell _) (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat (C.comp v w))) (C.eqToCell _)) := C.vcomp_assoc _ _ _
      _ = C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (C.id₂ (G.map1 (F.map1 v))) (B.η.nat w)))
            (C.vcomp (C.eqToCell _) (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (B.η.nat v) (C.id₂ w)))) := h0
      _ = _ := by
        simp only [C.vcomp_assoc]
        rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_symm_right, C.id₂_vcomp]
        rw [eqToCell_symm_left, C.vcomp_id₂]
  have hS1 : C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
      (C.hcomp (C.id₂ (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v)))) (B.η.nat w)) =
      C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (C.id₂ (G.map1 (F.map1 v))) (B.η.nat w)))
        (C.eqToCell (C.assoc _ _ _).symm) := by
    have ha := hcomp_assoc_symm C (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.id₂ (G.map1 (F.map1 v))) (B.η.nat w)
    rw [C.hcomp_id₂] at ha; exact ha
  have hS2 : C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (B.η.nat v) (C.id₂ w)))
      (C.eqToCell (C.assoc _ _ _).symm) =
      C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
        (C.hcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v)) (C.id₂ w)) :=
    (hcomp_assoc_symm C (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v) (C.id₂ w)).symm
  have hS3 : C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ (C.comp v w))) (C.eqToCell (C.id_comp (C.comp v w))) =
      C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
        (C.vcomp (C.hcomp (C.hcomp (B.β.cell Y) (C.id₂ v)) (C.id₂ w))
          (C.eqToCell (congrArg (fun x => C.comp x w) (C.id_comp v)))) := by
    have ha := hcomp_assoc_symm C (B.β.cell Y) (C.id₂ v) (C.id₂ w)
    rw [C.hcomp_id₂] at ha
    rw [← C.vcomp_assoc, ha, C.vcomp_assoc, eqToCell_trans]
  let nf := C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 (C.comp v w)))) (B.η.comp1 X) =
      C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v))) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)) by
        rw [F.map1_comp, G.map1_comp, G.map1_comp]; simp only [C.assoc]))
    (C.vcomp (C.hcomp (C.id₂ (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v)))) (B.η.nat w))
      (C.vcomp (C.eqToCell (show C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v))) (C.comp (B.η.comp1 X') w) =
          C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X'))) w by
            simp only [C.assoc]))
        (C.vcomp (C.hcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v)) (C.id₂ w))
          (C.vcomp (C.eqToCell (congrArg (fun x => C.comp x w) (C.assoc _ _ _).symm))
            (C.vcomp (C.hcomp (C.hcomp (B.β.cell Y) (C.id₂ v)) (C.id₂ w))
              (C.eqToCell (congrArg (fun x => C.comp x w) (C.id_comp v))))))))
  have hLHS : C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 (C.comp v w)))) (B.η.comp1 X) =
        C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 (C.comp v w))) (B.η.comp1 X)) by rw [G.map1_comp, C.assoc]))
      (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat (C.comp v w)))
        (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
          (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ (C.comp v w))) (C.eqToCell (C.id_comp (C.comp v w)))))) = nf := by
    rw [hnc', hS3]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
    have hP1 : C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (C.id₂ (G.map1 (F.map1 v))) (B.η.nat w)))
        (C.eqToCell (congrArg (C.comp (G.map1 (B.ε.comp1 Y))) (C.assoc _ _ _).symm)) =
        C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
          (C.vcomp (C.hcomp (C.id₂ (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v)))) (B.η.nat w))
            (C.eqToCell (show C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v))) (C.comp (B.η.comp1 X') w) =
              C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X')) w) by
                simp only [C.assoc]))) := by
      have ha := hcomp_assoc_symm C (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.id₂ (G.map1 (F.map1 v))) (B.η.nat w)
      rw [C.hcomp_id₂] at ha
      rw [← C.vcomp_assoc, ha, C.vcomp_assoc, eqToCell_trans]
    have hP2 : C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (B.η.nat v) (C.id₂ w)))
        (C.eqToCell (show C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (C.comp (B.η.comp1 (G.obj Y)) v) w) =
          C.comp (C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))) v) w by
            simp only [C.assoc])) =
        C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
          (C.vcomp (C.hcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v)) (C.id₂ w))
            (C.eqToCell (congrArg (fun x => C.comp x w) (C.assoc _ _ _).symm))) := by
      rw [← C.vcomp_assoc, ← hS2, C.vcomp_assoc, eqToCell_trans]
    calc C.vcomp (C.eqToCell _)
          (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (C.id₂ (G.map1 (F.map1 v))) (B.η.nat w)))
            (C.vcomp (C.eqToCell _)
              (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (B.η.nat v) (C.id₂ w)))
                (C.vcomp (C.eqToCell _) (C.vcomp (C.eqToCell _) (C.vcomp (C.eqToCell _)
                  (C.vcomp (C.hcomp (C.hcomp (B.β.cell Y) (C.id₂ v)) (C.id₂ w)) (C.eqToCell _))))))))
        = C.vcomp (C.eqToCell _)
            (C.vcomp (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (C.id₂ (G.map1 (F.map1 v))) (B.η.nat w))) (C.eqToCell _))
              (C.vcomp (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (B.η.nat v) (C.id₂ w)))
                (C.eqToCell (show C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (C.comp (B.η.comp1 (G.obj Y)) v) w) =
                  C.comp (C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))) v) w by simp only [C.assoc])))
                (C.vcomp (C.hcomp (C.hcomp (B.β.cell Y) (C.id₂ v)) (C.id₂ w)) (C.eqToCell _)))) := by
          simp only [C.vcomp_assoc]
          congr 1; congr 1; congr 1; congr 1
          rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans,
              ← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
      _ = nf := by
          rw [hP1, hP2]
          simp only [C.vcomp_assoc]
          rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
          congr 1; congr 1
          rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
  have hRHS : C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 (C.comp v w)))) (B.η.comp1 X) =
        C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)) by
          rw [F.map1_comp, G.map1_comp, G.map1_comp, G.map1_comp]; simp only [C.assoc]))
      (C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v)))) (B.η.nat w))
        (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
          (C.hcomp (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (B.η.comp1 X') =
            C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X')) by rw [G.map1_comp, C.assoc]))
            (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v))
              (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
                (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v)) (C.eqToCell (C.id_comp v))))))
            (C.id₂ w)))) = nf := by
    simp only [vcomp_hcomp_right, eqToCell_hcomp_left]
    rw [← C.vcomp_assoc (C.eqToCell (C.assoc _ _ _).symm) (C.eqToCell _), eqToCell_trans]
    have hStep : C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v)))) (B.η.nat w))
        (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (C.comp (B.η.comp1 X') w) =
          C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v))) (C.comp (B.η.comp1 X') w) by rw [G.map1_comp])) =
        C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)) =
          C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v))) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)) by rw [G.map1_comp]))
          (C.hcomp (C.id₂ (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v)))) (B.η.nat w)) := by
      rw [← eqToCell_hcomp_left C (G.map1_comp (B.ε.comp1 Y) (F.map1 v)) (C.comp (B.η.comp1 X') w),
          ← eqToCell_hcomp_left C (G.map1_comp (B.ε.comp1 Y) (F.map1 v)) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)),
          hcomp_swap]
    have hSwap : C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v)))) (B.η.nat w))
        (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (C.comp (B.η.comp1 X') w) =
          C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X'))) w by
            rw [G.map1_comp]; simp only [C.assoc])) =
        C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)) =
          C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v))) (C.comp (G.map1 (F.map1 w)) (B.η.comp1 X)) by rw [G.map1_comp]))
          (C.vcomp (C.hcomp (C.id₂ (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v)))) (B.η.nat w))
            (C.eqToCell (show C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (F.map1 v))) (C.comp (B.η.comp1 X') w) =
              C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X'))) w by
                simp only [C.assoc]))) := by
      rw [← C.vcomp_assoc, ← hStep, C.vcomp_assoc, eqToCell_trans]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ _) (B.η.nat w)), hSwap]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
  exact hLHS.trans hRHS.symm

/-- Left composition law for `τ`: `τ_{G(u) ∘ v}` factors through `ε_u⁻¹` and `G(u) * τ_v`. -/
private theorem tau_comp_left {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) {X : C.Obj} {Y Y' : D.Obj}
    (u : D.Hom Y Y') (v : C.Hom X (G.obj Y)) :
    tauCell B (C.comp (G.map1 u) v) =
      C.vcomp
        (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 u) v)))) (B.η.comp1 X) =
          C.comp (G.map1 (D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u))) (F.map1 v))) (B.η.comp1 X) by
            rw [F.map1_comp, D.assoc]))
        (C.vcomp (C.hcomp (G.map2 (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 v)))) (C.id₂ (B.η.comp1 X)))
          (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (D.comp u (B.ε.comp1 Y)) (F.map1 v))) (B.η.comp1 X) =
              C.comp (G.map1 u) (C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (B.η.comp1 X)) by
                rw [D.assoc, G.map1_comp, C.assoc]))
            (C.hcomp (C.id₂ (G.map1 u)) (tauCell B v)))) := by
  rw [tau_comp_right B (G.map1 u) v]
  have hTauG : tauCell B (G.map1 u) =
      C.vcomp
        (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u)))) (B.η.comp1 (G.obj Y)) =
          C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u)))) (B.η.comp1 (G.obj Y)) from rfl))
        (C.vcomp (C.hcomp (G.map2 (B.ε.natInv u)) (C.id₂ (B.η.comp1 (G.obj Y))))
          (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (B.η.comp1 (G.obj Y)) =
              C.comp (G.map1 u) (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))) by
                rw [G.map1_comp, C.assoc]))
            (C.vcomp (C.hcomp (C.id₂ (G.map1 u)) (B.β.cell Y))
              (C.eqToCell (C.comp_id (G.map1 u)))))) := by
    unfold tauCell
    rw [eqToCell_rfl, C.id₂_vcomp]
    have hmod := B.β.mod_ax u
    have h0 := congrArg (fun c => C.vcomp c (C.eqToCell (C.id_comp (G.map1 u)))) hmod
    simp only [C.vcomp_assoc] at h0
    rw [eqToCell_trans] at h0
    apply vcomp_cancel_left C
      (C.hcomp (G.map2 (B.ε.nat u)) (C.id₂ (B.η.comp1 (G.obj Y))))
      (C.hcomp (G.map2 (B.ε.natInv u)) (C.id₂ (B.η.comp1 (G.obj Y))))
      (by rw [← vcomp_hcomp_right, ← G.map2_vcomp, B.ε.nat_inv_right, G.map2_id₂, C.hcomp_id₂])
    apply vcomp_eqToCell_cancel_left C
      (show C.comp (G.map1 u) (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))) =
        C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (B.η.comp1 (G.obj Y)) by rw [G.map1_comp, C.assoc])
    calc C.vcomp (C.eqToCell _) (C.vcomp (C.hcomp (G.map2 (B.ε.nat u)) (C.id₂ (B.η.comp1 (G.obj Y))))
            (C.vcomp (C.eqToCell _) (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y'))) (B.η.nat (G.map1 u)))
              (C.vcomp (C.eqToCell (C.assoc _ _ _).symm) (C.vcomp (C.hcomp (B.β.cell Y') (C.id₂ (G.map1 u))) (C.eqToCell (C.id_comp (G.map1 u))))))))
        = C.vcomp (C.hcomp (C.id₂ (G.map1 u)) (B.β.cell Y)) (C.eqToCell (C.comp_id (G.map1 u))) := h0.symm
      _ = _ := by
        rw [← C.vcomp_assoc (C.hcomp (G.map2 (B.ε.nat u)) _), ← vcomp_hcomp_right,
            ← G.map2_vcomp, B.ε.nat_inv_left, G.map2_id₂, C.hcomp_id₂, C.id₂_vcomp,
            ← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_symm_left, C.id₂_vcomp]
  rw [hTauG, eqToCell_rfl, C.id₂_vcomp]
  unfold tauCell
  have hG := G.map2_hcomp (B.ε.natInv u) (D.id₂ (F.map1 v))
  rw [G.map2_id₂] at hG
  let nf := C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 u) v)))) (B.η.comp1 X) =
      C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u)))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) by
        rw [F.map1_comp, G.map1_comp, G.map1_comp, G.map1_comp]; simp only [C.assoc]))
    (C.vcomp (C.hcomp (G.map2 (B.ε.natInv u)) (C.id₂ (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X))))
      (C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp u (B.ε.comp1 Y)))) (B.η.nat v))
        (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (C.comp (B.η.comp1 (G.obj Y)) v) =
            C.comp (G.map1 u) (C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))) v) by
              rw [G.map1_comp]; simp only [C.assoc]))
          (C.vcomp (C.hcomp (C.id₂ (G.map1 u)) (C.hcomp (B.β.cell Y) (C.id₂ v)))
            (C.eqToCell (congrArg (C.comp (G.map1 u)) (C.id_comp v)))))))
  have hLHS : C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 u) v)))) (B.η.comp1 X) =
        C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u)))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) by
          rw [F.map1_comp, G.map1_comp, G.map1_comp, G.map1_comp]; simp only [C.assoc]))
      (C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u))))) (B.η.nat v))
        (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
          (C.hcomp (C.vcomp (C.hcomp (G.map2 (B.ε.natInv u)) (C.id₂ (B.η.comp1 (G.obj Y))))
            (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (B.η.comp1 (G.obj Y)) =
              C.comp (G.map1 u) (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y))) by rw [G.map1_comp, C.assoc])) (C.vcomp (C.hcomp (C.id₂ (G.map1 u)) (B.β.cell Y)) (C.eqToCell (C.comp_id (G.map1 u))))))
            (C.id₂ v)))) = nf := by
    simp only [vcomp_hcomp_right, eqToCell_hcomp_left]
    have hA1 : C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
        (C.hcomp (C.hcomp (G.map2 (B.ε.natInv u)) (C.id₂ (B.η.comp1 (G.obj Y)))) (C.id₂ v)) =
        C.vcomp (C.hcomp (G.map2 (B.ε.natInv u)) (C.id₂ (C.comp (B.η.comp1 (G.obj Y)) v)))
          (C.eqToCell (C.assoc _ _ _).symm) := by
      have ha := hcomp_assoc_symm C (G.map2 (B.ε.natInv u)) (C.id₂ (B.η.comp1 (G.obj Y))) (C.id₂ v)
      rw [C.hcomp_id₂] at ha; exact ha
    have hA2 : C.vcomp (C.hcomp (C.hcomp (C.id₂ (G.map1 u)) (B.β.cell Y)) (C.id₂ v))
        (C.eqToCell (congrArg (fun x => C.comp x v) (C.comp_id (G.map1 u)))) =
        C.vcomp (C.eqToCell (C.assoc _ _ _))
          (C.vcomp (C.hcomp (C.id₂ (G.map1 u)) (C.hcomp (B.β.cell Y) (C.id₂ v)))
            (C.eqToCell (congrArg (C.comp (G.map1 u)) (C.id_comp v)))) := by
      rw [← C.vcomp_assoc, ← hcomp_assoc', C.vcomp_assoc, eqToCell_trans]
    rw [← C.vcomp_assoc (C.eqToCell (C.assoc _ _ _).symm), hA1]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ _) (B.η.nat v)), ← hcomp_swap, C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToCell (C.assoc _ _ _).symm) (C.eqToCell _), eqToCell_trans]
    rw [hA2]
    rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
  have hRHS : C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (C.comp (G.map1 u) v)))) (B.η.comp1 X) =
        C.comp (G.map1 (D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u))) (F.map1 v))) (B.η.comp1 X) by
          rw [F.map1_comp, D.assoc]))
      (C.vcomp (C.hcomp (G.map2 (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 v)))) (C.id₂ (B.η.comp1 X)))
        (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (D.comp u (B.ε.comp1 Y)) (F.map1 v))) (B.η.comp1 X) =
            C.comp (G.map1 u) (C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (B.η.comp1 X)) by
              rw [D.assoc, G.map1_comp, C.assoc]))
          (C.hcomp (C.id₂ (G.map1 u))
            (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (F.map1 v))) (B.η.comp1 X) =
                C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) by rw [G.map1_comp, C.assoc]))
              (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v))
                (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
                  (C.vcomp (C.hcomp (B.β.cell Y) (C.id₂ v)) (C.eqToCell (C.id_comp v))))))))) = nf := by
    simp only [vcomp_hcomp_left, eqToCell_hcomp_right]
    rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
    have hStep1 : C.vcomp (C.hcomp (G.map2 (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 v)))) (C.id₂ (B.η.comp1 X)))
        (C.eqToCell (show C.comp (G.map1 (D.comp (D.comp u (B.ε.comp1 Y)) (F.map1 v))) (B.η.comp1 X) =
          C.comp (G.map1 u) (C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X))) by
            rw [G.map1_comp, G.map1_comp, C.assoc, C.assoc])) =
        C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u))) (F.map1 v))) (B.η.comp1 X) =
            C.comp (G.map1 (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u)))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) by
              rw [G.map1_comp, C.assoc]))
          (C.vcomp (C.hcomp (G.map2 (B.ε.natInv u)) (C.id₂ (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X))))
            (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) =
              C.comp (G.map1 u) (C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X))) by
                rw [G.map1_comp, C.assoc]))) := by
      have ha := hcomp_assoc' C (G.map2 (B.ε.natInv u)) (C.id₂ (G.map1 (F.map1 v))) (C.id₂ (B.η.comp1 X))
      rw [C.hcomp_id₂] at ha
      calc C.vcomp (C.hcomp (G.map2 (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 v)))) (C.id₂ (B.η.comp1 X))) (C.eqToCell _)
          = C.vcomp (C.hcomp (G.map2 (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 v)))) (C.id₂ (B.η.comp1 X)))
              (C.vcomp (C.hcomp (C.eqToCell (G.map1_comp (D.comp u (B.ε.comp1 Y)) (F.map1 v))) (C.id₂ (B.η.comp1 X)))
                (C.eqToCell (show C.comp (C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (G.map1 (F.map1 v))) (B.η.comp1 X) = _ by
                  rw [G.map1_comp, C.assoc, C.assoc]))) := by rw [eqToCell_hcomp_left, eqToCell_trans]
        _ = C.vcomp (C.hcomp (C.vcomp (G.map2 (D.hcomp (B.ε.natInv u) (D.id₂ (F.map1 v))))
                (C.eqToCell (G.map1_comp (D.comp u (B.ε.comp1 Y)) (F.map1 v)))) (C.id₂ (B.η.comp1 X)))
              (C.eqToCell _) := by rw [← C.vcomp_assoc, ← vcomp_hcomp_right]
        _ = C.vcomp (C.hcomp (C.vcomp (C.eqToCell (G.map1_comp (D.comp (B.ε.comp1 Y') (F.map1 (G.map1 u))) (F.map1 v)))
                (C.hcomp (G.map2 (B.ε.natInv u)) (C.id₂ (G.map1 (F.map1 v))))) (C.id₂ (B.η.comp1 X)))
              (C.eqToCell _) := by rw [hG]
        _ = C.vcomp (C.hcomp (C.eqToCell _) (C.id₂ (B.η.comp1 X)))
              (C.vcomp (C.hcomp (C.hcomp (G.map2 (B.ε.natInv u)) (C.id₂ (G.map1 (F.map1 v)))) (C.id₂ (B.η.comp1 X)))
                (C.vcomp (C.eqToCell (C.assoc _ _ _))
                  (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) = _ by
                    rw [G.map1_comp, C.assoc])))) := by rw [vcomp_hcomp_right, C.vcomp_assoc, eqToCell_trans]
        _ = _ := by
              rw [← C.vcomp_assoc (C.hcomp (C.hcomp _ _) _), ha,
                  C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.eqToCell _) _),
                  eqToCell_hcomp_left, eqToCell_trans]
    rw [← C.vcomp_assoc (C.hcomp (G.map2 _) _), hStep1]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
    have hSwap : C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) =
          C.comp (G.map1 u) (C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X))) by rw [G.map1_comp, C.assoc]))
        (C.hcomp (C.id₂ (G.map1 u)) (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v))) =
        C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp u (B.ε.comp1 Y)))) (B.η.nat v))
          (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (C.comp (B.η.comp1 (G.obj Y)) v) =
            C.comp (G.map1 u) (C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (B.η.comp1 (G.obj Y)) v)) by rw [G.map1_comp, C.assoc])) := by
      have ha := hcomp_assoc' C (C.id₂ (G.map1 u)) (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v)
      rw [C.hcomp_id₂] at ha
      have hgm : C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp u (B.ε.comp1 Y)))) (B.η.nat v))
          (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (C.comp (B.η.comp1 (G.obj Y)) v) =
            C.comp (C.comp (G.map1 u) (G.map1 (B.ε.comp1 Y))) (C.comp (B.η.comp1 (G.obj Y)) v) by rw [G.map1_comp])) =
          C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) =
            C.comp (C.comp (G.map1 u) (G.map1 (B.ε.comp1 Y))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) by rw [G.map1_comp]))
            (C.hcomp (C.id₂ (C.comp (G.map1 u) (G.map1 (B.ε.comp1 Y)))) (B.η.nat v)) := by
        rw [← eqToCell_hcomp_left C (G.map1_comp u (B.ε.comp1 Y)) _,
            ← eqToCell_hcomp_left C (G.map1_comp u (B.ε.comp1 Y)) _, hcomp_swap]
      calc C.vcomp (C.eqToCell _) (C.hcomp (C.id₂ (G.map1 u)) (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v)))
          = C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) =
                C.comp (C.comp (G.map1 u) (G.map1 (B.ε.comp1 Y))) (C.comp (G.map1 (F.map1 v)) (B.η.comp1 X)) by rw [G.map1_comp]))
              (C.vcomp (C.eqToCell (C.assoc _ _ _)) (C.hcomp (C.id₂ (G.map1 u)) (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (B.η.nat v)))) := by
            rw [← C.vcomp_assoc, eqToCell_trans]
        _ = C.vcomp (C.eqToCell _) (C.vcomp (C.hcomp (C.id₂ (C.comp (G.map1 u) (G.map1 (B.ε.comp1 Y)))) (B.η.nat v))
              (C.eqToCell (C.assoc _ _ _))) := by rw [← ha]
        _ = _ := by rw [← C.vcomp_assoc, ← hgm, C.vcomp_assoc, eqToCell_trans]
    rw [← C.vcomp_assoc (C.eqToCell (show C.comp (G.map1 (D.comp u (B.ε.comp1 Y))) _ = _ by rw [G.map1_comp, C.assoc])),
        hSwap, C.vcomp_assoc, ← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
  exact hLHS.trans hRHS.symm

/-- Half-coherence (first swallowtail) implies full coherence (second swallowtail). -/
private theorem first_implies_second {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (h1 : SatisfiesFirstSwallowtail B) :
    SatisfiesSecondSwallowtail B := by
  intro Y
  rw [second_swallowtail_iff_sigma]
  apply phiMap_faithful B
  apply vcomp_cancel_right C (B.β.cell Y) (B.β.inv Y) (B.β.inv_left Y)
  have hNat := tau_nat B (B.β.cell Y)
  have hId := tau_id B Y
  have hLHS : C.vcomp (phiMap B (D.vcomp (psiMap B (B.β.cell Y))
      (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))) = B.ε.comp1 Y by
        rw [F.map1_id, D.comp_id])))) (B.β.cell Y) =
      C.vcomp (phiMap B (psiMap B (B.β.cell Y))) (tauCell B (C.id (G.obj Y))) := by
    rw [phiMap_vcomp, C.vcomp_assoc, hId]
    unfold phiMap
    rw [map2_eqToCell, eqToCell_hcomp_left]
  rw [hLHS, hNat]
  rw [tau_comp_left B (B.ε.comp1 Y) (B.η.comp1 (G.obj Y))]
  have hTauEta := (first_swallowtail_iff_tau B (G.obj Y)).mp (h1 (G.obj Y))
  rw [← hTauEta]
  congr 1
  unfold sigmaCell phiMap
  simp only [G.map2_vcomp, vcomp_hcomp_right, map2_eqToCell, eqToCell_hcomp_left,
      vcomp_hcomp_left, eqToCell_hcomp_right]
  have hG := G.map2_hcomp (D.id₂ (B.ε.comp1 Y)) (B.α.cell (G.obj Y))
  rw [G.map2_id₂] at hG
  have hA : C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (B.α.cell (G.obj Y)))) (C.id₂ (B.η.comp1 (G.obj Y))))
      (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (D.id (F.obj (G.obj Y))))) (B.η.comp1 (G.obj Y)) =
        C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y)) by rw [D.comp_id])) =
      C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 Y) (D.comp (B.ε.comp1 (F.obj (G.obj Y))) (F.map1 (B.η.comp1 (G.obj Y)))))) (B.η.comp1 (G.obj Y)) =
          C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (D.comp (B.ε.comp1 (F.obj (G.obj Y))) (F.map1 (B.η.comp1 (G.obj Y))))) (B.η.comp1 (G.obj Y))) by
            rw [G.map1_comp, C.assoc]))
        (C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (C.hcomp (G.map2 (B.α.cell (G.obj Y))) (C.id₂ (B.η.comp1 (G.obj Y)))))
          (C.eqToCell (show C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (D.id (F.obj (G.obj Y)))) (B.η.comp1 (G.obj Y))) =
            C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y)) by rw [G.map1_id, C.id_comp]))) := by
    calc C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (B.α.cell (G.obj Y)))) (C.id₂ (B.η.comp1 (G.obj Y)))) (C.eqToCell _)
        = C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (B.α.cell (G.obj Y)))) (C.id₂ (B.η.comp1 (G.obj Y))))
            (C.vcomp (C.hcomp (C.eqToCell (G.map1_comp (B.ε.comp1 Y) (D.id (F.obj (G.obj Y))))) (C.id₂ (B.η.comp1 (G.obj Y))))
              (C.eqToCell (show C.comp (C.comp (G.map1 (B.ε.comp1 Y)) (G.map1 (D.id (F.obj (G.obj Y))))) (B.η.comp1 (G.obj Y)) = _ by
                rw [G.map1_id, C.comp_id]))) := by rw [eqToCell_hcomp_left, eqToCell_trans]
      _ = C.vcomp (C.hcomp (C.vcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 Y)) (B.α.cell (G.obj Y))))
              (C.eqToCell (G.map1_comp (B.ε.comp1 Y) (D.id (F.obj (G.obj Y)))))) (C.id₂ (B.η.comp1 (G.obj Y))))
            (C.eqToCell _) := by rw [← C.vcomp_assoc, ← vcomp_hcomp_right]
      _ = C.vcomp (C.hcomp (C.vcomp (C.eqToCell (G.map1_comp (B.ε.comp1 Y) _))
              (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (G.map2 (B.α.cell (G.obj Y))))) (C.id₂ (B.η.comp1 (G.obj Y))))
            (C.eqToCell _) := by rw [hG]
      _ = C.vcomp (C.hcomp (C.eqToCell _) (C.id₂ (B.η.comp1 (G.obj Y))))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 Y))) (G.map2 (B.α.cell (G.obj Y)))) (C.id₂ (B.η.comp1 (G.obj Y))))
              (C.vcomp (C.eqToCell (C.assoc _ _ _))
                (C.eqToCell (show C.comp (G.map1 (B.ε.comp1 Y)) (C.comp (G.map1 (D.id (F.obj (G.obj Y)))) (B.η.comp1 (G.obj Y))) = _ by
                  rw [G.map1_id, C.id_comp])))) := by rw [vcomp_hcomp_right, C.vcomp_assoc, eqToCell_trans]
      _ = _ := by
            rw [← C.vcomp_assoc (C.hcomp (C.hcomp _ _) _), hcomp_assoc',
                C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.eqToCell _) _),
                eqToCell_hcomp_left, eqToCell_trans]
  rw [hA, ← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]

private def targetAlpha {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (X : C.Obj) :
    C.Cell (phiObj B (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X))))
           (phiObj B (D.id (F.obj X))) :=
  C.vcomp (tauCell B (B.η.comp1 X))
    (C.eqToCell (show B.η.comp1 X = C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X) by
      rw [G.map1_id, C.id_comp]))

private def targetAlphaInv {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (X : C.Obj) :
    C.Cell (phiObj B (D.id (F.obj X)))
           (phiObj B (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))) :=
  C.vcomp
    (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X) = B.η.comp1 X by
      rw [G.map1_id, C.id_comp]))
    (tauInvCell B (B.η.comp1 X))

private def alphaRectCell {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (X : C.Obj) :
    D.Cell (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X))) (D.id (F.obj X)) :=
  phiInv B (targetAlpha B X)

private def alphaRectInv {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (X : C.Obj) :
    D.Cell (D.id (F.obj X)) (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X))) :=
  phiInv B (targetAlphaInv B X)

private theorem phiMap_alphaRectCell {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (X : C.Obj) :
    C.vcomp (phiMap B (alphaRectCell B X))
      (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X) = B.η.comp1 X by
        rw [G.map1_id, C.id_comp])) =
      tauCell B (B.η.comp1 X) := by
  unfold alphaRectCell targetAlpha
  rw [phiMap_phiInv, C.vcomp_assoc, eqToCell_symm_right, C.vcomp_id₂]

private def rectifyAlpha {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) : LeftTriangleMod F G B.η B.ε where
  cell := alphaRectCell B
  inv := alphaRectInv B
  inv_left := fun X => by
    apply phiMap_faithful B
    rw [phiMap_vcomp, phiMap_id₂]
    unfold alphaRectCell alphaRectInv targetAlpha targetAlphaInv
    rw [phiMap_phiInv, phiMap_phiInv]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_symm_right, C.id₂_vcomp]
    exact tau_inv_left B (B.η.comp1 X)
  inv_right := fun X => by
    apply phiMap_faithful B
    rw [phiMap_vcomp, phiMap_id₂]
    unfold alphaRectCell alphaRectInv targetAlpha targetAlphaInv
    rw [phiMap_phiInv, phiMap_phiInv]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (tauInvCell B (B.η.comp1 X)), tau_inv_right B (B.η.comp1 X), C.id₂_vcomp]
    exact eqToCell_symm_left C _
  mod_ax := fun {X X'} u => by
    apply phiMap_faithful B
    apply vcomp_eqToCell_cancel_right C
      (show C.comp (G.map1 (D.comp (D.id (F.obj X')) (F.map1 u))) (B.η.comp1 X) =
        C.comp (G.map1 (F.map1 u)) (B.η.comp1 X) by rw [D.id_comp])
    -- Prove by transforming RHS via `tau_comp_left`, `tau_nat B (B.η.nat u)`, and `tau_comp_right`!
    have hNat := tau_nat B (B.η.nat u)
    have hTR := tau_comp_right B (B.η.comp1 X') u
    have hAR' := phiMap_alphaRectCell B X'
    have hAR := phiMap_alphaRectCell B X
    -- Step 1: Simplify the RHS tail involving `alphaRectCell B X'` to `tauCell B (B.η.comp1 X') * u`
    have hG1 := G.map2_hcomp (alphaRectCell B X') (D.id₂ (F.map1 u))
    rw [G.map2_id₂] at hG1
    have hTailR : C.vcomp (C.hcomp (G.map2 (D.hcomp (alphaRectCell B X') (D.id₂ (F.map1 u)))) (C.id₂ (B.η.comp1 X)))
        (C.eqToCell (show C.comp (G.map1 (D.comp (D.id (F.obj X')) (F.map1 u))) (B.η.comp1 X) =
          C.comp (G.map1 (F.map1 u)) (B.η.comp1 X) by rw [D.id_comp])) =
        C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))) (F.map1 u))) (B.η.comp1 X) =
            C.comp (G.map1 (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X')))) (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X)) by
              rw [G.map1_comp, C.assoc]))
          (C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))))) (B.η.nat u))
            (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
              (C.vcomp (C.hcomp (tauCell B (B.η.comp1 X')) (C.id₂ u)) (B.η.natInv u)))) := by
      -- Commute `G.map2 (alphaRectCell B X')` past `B.η.nat u` and cancel `B.η.nat u` with `B.η.natInv u`!
      rw [← hAR']
      unfold phiMap
      have hComm : C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))))) (B.η.nat u))
          (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
            (C.vcomp (C.hcomp (C.vcomp (C.hcomp (G.map2 (alphaRectCell B X')) (C.id₂ (B.η.comp1 X')))
              (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X'))) (B.η.comp1 X') = B.η.comp1 X' by rw [G.map1_id, C.id_comp]))) (C.id₂ u))
              (B.η.natInv u))) =
          C.vcomp (C.hcomp (G.map2 (alphaRectCell B X')) (C.id₂ (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X))))
            (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X'))) (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X)) =
              C.comp (G.map1 (F.map1 u)) (B.η.comp1 X) by rw [G.map1_id, C.id_comp])) := by
        simp only [vcomp_hcomp_right, eqToCell_hcomp_left, C.vcomp_assoc]
        have ha := hcomp_assoc_symm C (G.map2 (alphaRectCell B X')) (C.id₂ (B.η.comp1 X')) (C.id₂ u)
        rw [C.hcomp_id₂] at ha
        calc C.vcomp (C.hcomp (C.id₂ _) (B.η.nat u))
              (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
                (C.vcomp (C.hcomp (C.hcomp (G.map2 (alphaRectCell B X')) (C.id₂ (B.η.comp1 X'))) (C.id₂ u))
                  (C.vcomp (C.eqToCell _) (B.η.natInv u))))
            = C.vcomp (C.hcomp (C.id₂ _) (B.η.nat u))
                (C.vcomp (C.hcomp (G.map2 (alphaRectCell B X')) (C.id₂ (C.comp (B.η.comp1 X') u)))
                  (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X'))) (C.comp (B.η.comp1 X') u) = C.comp (B.η.comp1 X') u by
                      rw [G.map1_id, C.id_comp]))
                    (B.η.natInv u))) := by
                rw [← C.vcomp_assoc (C.eqToCell (C.assoc _ _ _).symm), ha, C.vcomp_assoc,
                    ← C.vcomp_assoc (C.eqToCell (C.assoc _ _ _).symm) (C.eqToCell _), eqToCell_trans]
          _ = C.vcomp (C.hcomp (G.map2 (alphaRectCell B X')) (C.id₂ (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X))))
                (C.vcomp (C.hcomp (C.id₂ (G.map1 (D.id (F.obj X')))) (B.η.nat u))
                  (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X'))) (C.comp (B.η.comp1 X') u) = C.comp (B.η.comp1 X') u by
                      rw [G.map1_id, C.id_comp]))
                    (B.η.natInv u))) := by
                rw [← C.vcomp_assoc, ← hcomp_swap, C.vcomp_assoc]
          _ = C.vcomp (C.hcomp (G.map2 (alphaRectCell B X')) (C.id₂ (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X))))
                (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X'))) (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X)) =
                    C.comp (G.map1 (F.map1 u)) (B.η.comp1 X) by rw [G.map1_id, C.id_comp]))
                  (C.vcomp (B.η.nat u) (B.η.natInv u))) := by
                have hid : C.vcomp (C.hcomp (C.id₂ (G.map1 (D.id (F.obj X')))) (B.η.nat u))
                    (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X'))) (C.comp (B.η.comp1 X') u) = C.comp (B.η.comp1 X') u by
                      rw [G.map1_id, C.id_comp])) =
                    C.vcomp (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X'))) (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X)) =
                      C.comp (G.map1 (F.map1 u)) (B.η.comp1 X) by rw [G.map1_id, C.id_comp])) (B.η.nat u) := by
                  calc C.vcomp (C.hcomp (C.id₂ (G.map1 (D.id (F.obj X')))) (B.η.nat u)) (C.eqToCell _)
                      = C.vcomp (C.hcomp (C.id₂ (G.map1 (D.id (F.obj X')))) (B.η.nat u))
                          (C.vcomp (C.hcomp (C.eqToCell (G.map1_id (F.obj X'))) (C.id₂ (C.comp (B.η.comp1 X') u)))
                            (C.eqToCell (C.id_comp _))) := by rw [eqToCell_hcomp_left, eqToCell_trans]
                    _ = C.vcomp (C.hcomp (C.eqToCell (G.map1_id (F.obj X'))) (C.id₂ (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X))))
                          (C.vcomp (C.hcomp (C.id₂ (C.id (G.obj (F.obj X')))) (B.η.nat u)) (C.eqToCell (C.id_comp _))) := by
                          rw [← C.vcomp_assoc, ← hcomp_swap, C.vcomp_assoc]
                    _ = _ := by rw [hcomp_id_left', ← C.vcomp_assoc, eqToCell_hcomp_left, eqToCell_trans]
                rw [← C.vcomp_assoc (C.hcomp (C.id₂ _) (B.η.nat u)), hid, C.vcomp_assoc]
          _ = _ := by rw [B.η.nat_inv_left, C.vcomp_id₂]
      rw [hComm]
      calc C.vcomp (C.hcomp (G.map2 (D.hcomp (alphaRectCell B X') (D.id₂ (F.map1 u)))) (C.id₂ (B.η.comp1 X))) (C.eqToCell _)
          = C.vcomp (C.hcomp (G.map2 (D.hcomp (alphaRectCell B X') (D.id₂ (F.map1 u)))) (C.id₂ (B.η.comp1 X)))
              (C.vcomp (C.hcomp (C.eqToCell (G.map1_comp (D.id (F.obj X')) (F.map1 u))) (C.id₂ (B.η.comp1 X)))
                (C.eqToCell (show C.comp (C.comp (G.map1 (D.id (F.obj X'))) (G.map1 (F.map1 u))) (B.η.comp1 X) = _ by
                  rw [G.map1_id, C.id_comp]))) := by rw [eqToCell_hcomp_left, eqToCell_trans]
        _ = C.vcomp (C.hcomp (C.vcomp (G.map2 (D.hcomp (alphaRectCell B X') (D.id₂ (F.map1 u))))
                (C.eqToCell (G.map1_comp (D.id (F.obj X')) (F.map1 u)))) (C.id₂ (B.η.comp1 X))) (C.eqToCell _) := by
              rw [← C.vcomp_assoc, ← vcomp_hcomp_right]
        _ = C.vcomp (C.hcomp (C.vcomp (C.eqToCell (G.map1_comp _ (F.map1 u)))
                (C.hcomp (G.map2 (alphaRectCell B X')) (C.id₂ (G.map1 (F.map1 u))))) (C.id₂ (B.η.comp1 X)))
              (C.eqToCell _) := by rw [hG1]
        _ = C.vcomp (C.hcomp (C.eqToCell _) (C.id₂ (B.η.comp1 X)))
              (C.vcomp (C.hcomp (C.hcomp (G.map2 (alphaRectCell B X')) (C.id₂ (G.map1 (F.map1 u)))) (C.id₂ (B.η.comp1 X)))
                (C.vcomp (C.eqToCell (C.assoc _ _ _))
                  (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X'))) (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X)) = _ by
                    rw [G.map1_id, C.id_comp])))) := by rw [vcomp_hcomp_right, C.vcomp_assoc, eqToCell_trans]
        _ = _ := by
              rw [← C.vcomp_assoc (C.hcomp (C.hcomp _ _) _), hcomp_assoc', C.hcomp_id₂,
                  C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.eqToCell _) _),
                  eqToCell_hcomp_left, eqToCell_trans]
    -- Step 2: Now use `hTR`, `hNat`, `hTL` on RHS!
    have hRHS : C.vcomp (phiMap B
        (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
          (D.vcomp (D.hcomp (B.ε.nat (F.map1 u)) (D.id₂ (F.map1 (B.η.comp1 X))))
            (D.vcomp (D.eqToCell (show D.comp (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (G.map1 (F.map1 u)))) (F.map1 (B.η.comp1 X)) =
                D.comp (B.ε.comp1 (F.obj X')) (F.map1 (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X))) by rw [D.assoc, F.map1_comp]))
              (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X'))) (F.map2 (B.η.nat u)))
                (D.vcomp (D.eqToCell (show D.comp (B.ε.comp1 (F.obj X')) (F.map1 (C.comp (B.η.comp1 X') u)) =
                    D.comp (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))) (F.map1 u) by rw [F.map1_comp, D.assoc]))
                  (D.hcomp (alphaRectCell B X') (D.id₂ (F.map1 u)))))))))
        (C.eqToCell (show C.comp (G.map1 (D.comp (D.id (F.obj X')) (F.map1 u))) (B.η.comp1 X) =
          C.comp (G.map1 (F.map1 u)) (B.η.comp1 X) by rw [D.id_comp])) =
        C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (F.map1 u) (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X))))) (B.η.comp1 X) =
            C.comp (G.map1 (F.map1 u)) (C.comp (G.map1 (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))) (B.η.comp1 X)) by
              rw [G.map1_comp, C.assoc]))
          (C.hcomp (C.id₂ (G.map1 (F.map1 u))) (tauCell B (B.η.comp1 X))) := by
      simp only [phiMap_vcomp, C.vcomp_assoc]
      unfold phiMap
      simp only [map2_eqToCell, eqToCell_hcomp_left]
      rw [hTailR]
      -- Collapse the `tau_comp_right` part!
      have hMid : C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (C.comp (B.η.comp1 X') u)))) (B.η.comp1 X) =
            C.comp (G.map1 (D.comp (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))) (F.map1 u))) (B.η.comp1 X) by
              rw [F.map1_comp, D.assoc]))
          (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))) (F.map1 u))) (B.η.comp1 X) =
              C.comp (G.map1 (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X')))) (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X)) by
                rw [G.map1_comp, C.assoc]))
            (C.vcomp (C.hcomp (C.id₂ (G.map1 (D.comp (B.ε.comp1 (F.obj X')) (F.map1 (B.η.comp1 X'))))) (B.η.nat u))
              (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
                (C.vcomp (C.hcomp (tauCell B (B.η.comp1 X')) (C.id₂ u)) (B.η.natInv u))))) =
          C.vcomp (tauCell B (C.comp (B.η.comp1 X') u)) (B.η.natInv u) := by
        rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans, hTR]
        simp only [C.vcomp_assoc]
      rw [hMid]
      -- Now use `hNat : phiMap B (psiMap B (B.η.nat u)) ⬝ tauCell B (C.comp (B.η.comp1 X') u) = tauCell B (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X)) ⬝ B.η.nat u`!
      rw [← C.vcomp_assoc (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X'))) (F.map2 (B.η.nat u)))) _)]
      have hNat' : C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (B.ε.comp1 (F.obj X'))) (F.map2 (B.η.nat u)))) (C.id₂ (B.η.comp1 X)))
          (tauCell B (C.comp (B.η.comp1 X') u)) =
          C.vcomp (tauCell B (C.comp (G.map1 (F.map1 u)) (B.η.comp1 X))) (B.η.nat u) := hNat
      rw [hNat', C.vcomp_assoc, B.η.nat_inv_left, C.vcomp_id₂]
      -- Now use `hTL` (tau_comp_left for `F.map1 u` and `B.η.comp1 X`) and cancel `B.ε.nat (F.map1 u)` with `B.ε.natInv (F.map1 u)`!
      rw [tau_comp_left B (F.map1 u) (B.η.comp1 X)]
      rw [← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
      have hCanc : C.vcomp (C.hcomp (G.map2 (D.hcomp (B.ε.nat (F.map1 u)) (D.id₂ (F.map1 (B.η.comp1 X))))) (C.id₂ (B.η.comp1 X)))
          (C.vcomp (C.eqToCell rfl)
            (C.hcomp (G.map2 (D.hcomp (B.ε.natInv (F.map1 u)) (D.id₂ (F.map1 (B.η.comp1 X))))) (C.id₂ (B.η.comp1 X)))) =
          C.id₂ _ := by
        rw [eqToCell_rfl, C.id₂_vcomp, ← vcomp_hcomp_right, ← G.map2_vcomp,
            ← vcomp_hcomp_right, B.ε.nat_inv_left, D.hcomp_id₂, G.map2_id₂, C.hcomp_id₂]
      rw [← C.vcomp_assoc (C.eqToCell _) (C.hcomp (G.map2 (D.hcomp (B.ε.natInv (F.map1 u)) _)) _),
          ← C.vcomp_assoc (C.hcomp (G.map2 (D.hcomp (B.ε.nat (F.map1 u)) _)) _),
          hCanc, C.id₂_vcomp,
          ← C.vcomp_assoc (C.eqToCell _) (C.eqToCell _), eqToCell_trans]
    rw [hRHS, ← hAR]
    -- Finally, simplify LHS `phiMap B (D.hcomp (D.id₂ (F.map1 u)) (alphaRectCell B X))` using `G.map2_hcomp`!
    unfold phiMap
    have hG2 := G.map2_hcomp (D.id₂ (F.map1 u)) (alphaRectCell B X)
    rw [G.map2_id₂] at hG2
    simp only [G.map2_vcomp, vcomp_hcomp_right, map2_eqToCell, eqToCell_hcomp_left,
        vcomp_hcomp_left, eqToCell_hcomp_right, C.vcomp_assoc]
    rw [eqToCell_trans]
    calc C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (F.map1 u)) (alphaRectCell B X))) (C.id₂ (B.η.comp1 X)))
            (C.eqToCell (show C.comp (G.map1 (D.comp (F.map1 u) (D.id (F.obj X)))) (B.η.comp1 X) =
              C.comp (G.map1 (F.map1 u)) (B.η.comp1 X) by rw [D.comp_id]))
        = C.vcomp (C.hcomp (G.map2 (D.hcomp (D.id₂ (F.map1 u)) (alphaRectCell B X))) (C.id₂ (B.η.comp1 X)))
            (C.vcomp (C.hcomp (C.eqToCell (G.map1_comp (F.map1 u) (D.id (F.obj X)))) (C.id₂ (B.η.comp1 X)))
              (C.eqToCell (show C.comp (C.comp (G.map1 (F.map1 u)) (G.map1 (D.id (F.obj X)))) (B.η.comp1 X) = _ by
                rw [G.map1_id, C.comp_id]))) := by rw [eqToCell_hcomp_left, eqToCell_trans]
      _ = C.vcomp (C.hcomp (C.vcomp (G.map2 (D.hcomp (D.id₂ (F.map1 u)) (alphaRectCell B X)))
              (C.eqToCell (G.map1_comp (F.map1 u) (D.id (F.obj X))))) (C.id₂ (B.η.comp1 X))) (C.eqToCell _) := by
            rw [← C.vcomp_assoc, ← vcomp_hcomp_right]
      _ = C.vcomp (C.hcomp (C.vcomp (C.eqToCell (G.map1_comp (F.map1 u) _))
              (C.hcomp (C.id₂ (G.map1 (F.map1 u))) (G.map2 (alphaRectCell B X)))) (C.id₂ (B.η.comp1 X)))
            (C.eqToCell _) := by rw [hG2]
      _ = C.vcomp (C.hcomp (C.eqToCell _) (C.id₂ (B.η.comp1 X)))
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ (G.map1 (F.map1 u))) (G.map2 (alphaRectCell B X))) (C.id₂ (B.η.comp1 X)))
              (C.vcomp (C.eqToCell (C.assoc _ _ _))
                (C.eqToCell (show C.comp (G.map1 (F.map1 u)) (C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X)) = _ by
                  rw [G.map1_id, C.id_comp])))) := by rw [vcomp_hcomp_right, C.vcomp_assoc, eqToCell_trans]
      _ = _ := by
            rw [← C.vcomp_assoc (C.hcomp (C.hcomp _ _) _), hcomp_assoc',
                C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.eqToCell _) _),
                eqToCell_hcomp_left, eqToCell_trans]

private theorem rectifyAlpha_first {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) :
    SatisfiesFirstSwallowtail ⟨B.η, B.ε, rectifyAlpha B, B.β⟩ := by
  intro X
  rw [first_swallowtail_iff_tau]
  exact phiMap_alphaRectCell B X

private theorem rectifyAlpha_coherent {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) :
    IsCoherentBiadjunction ⟨B.η, B.ε, rectifyAlpha B, B.β⟩ :=
  ⟨rectifyAlpha_first B, first_implies_second ⟨B.η, B.ε, rectifyAlpha B, B.β⟩ (rectifyAlpha_first B)⟩

private theorem rectifyAlpha_unique {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) (α'' : LeftTriangleMod F G B.η B.ε)
    (h1 : SatisfiesFirstSwallowtail ⟨B.η, B.ε, α'', B.β⟩) (X : C.Obj) :
    α''.cell X = (rectifyAlpha B).cell X := by
  apply phiMap_faithful B
  apply vcomp_eqToCell_cancel_right C
    (show C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X) = B.η.comp1 X by rw [G.map1_id, C.id_comp])
  have hA := (first_swallowtail_iff_tau ⟨B.η, B.ε, α'', B.β⟩ X).mp (h1 X)
  have hB := phiMap_alphaRectCell B X
  exact hA.trans hB.symm

end OMA.P_mo_396019

theorem OMA.solution : type_of% @OMA.S_mo_396019.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D F G B
    exact ⟨OMA.P_mo_396019.first_implies_second B, OMA.P_mo_396019.second_implies_first B⟩
  · intro C D F G B
    exact ⟨OMA.P_mo_396019.rectifyBeta B,
      OMA.P_mo_396019.rectifyBeta_coherent B,
      OMA.P_mo_396019.rectifyBeta_unique B⟩
  · intro C D F G B
    exact ⟨OMA.P_mo_396019.rectifyAlpha B,
      OMA.P_mo_396019.rectifyAlpha_coherent B,
      OMA.P_mo_396019.rectifyAlpha_unique B⟩
  · intro C D F G B X Y u u'
    exact ⟨OMA.P_mo_396019.phiEquiv B X Y u u'⟩
  · exact ⟨OMA.P_mo_396019.z2Biadj false true, OMA.P_mo_396019.z2Biadj_incoherent⟩
  · exact ⟨OMA.P_mo_396019.z2Biadj true true, OMA.P_mo_396019.z2Biadj_coherent⟩

