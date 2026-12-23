import OMAStatements.S_mo_356715

/-!
# Proof of mo-356715: Abelian and Stabilized Versions of Straightening and Unstraightening

This file proves `OMA.S_mo_356715.main` from first principles with zero `sorry`
and zero extra axioms beyond `[propext, Classical.choice, Quot.sound]`.
-/

namespace OMA.S_mo_356715

/-! ### Section 1: Categorical, Adjunction, and Finite Product Lemmas -/

private theorem internalModHom_ext {S : RingObj} {C : Cat} {P : HasFiniteProd C}
    {A B : InternalModObj S C P} {f g : InternalModHom A B} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

private theorem spectrumHom_ext {C : SuspModelCat} {E F : SpectrumObj C}
    {f g : SpectrumHom E F} (h : ∀ n, f.map n = g.map n) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf; rfl

private theorem adj_rightAdj_leftAdj {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    adj.rightAdj (adj.leftAdj g) = g := by
  unfold Adjunction.rightAdj Adjunction.leftAdj
  rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat g, C.comp_assoc, adj.tri_right Y, C.comp_id]

private theorem adj_leftAdj_rightAdj {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) :
    adj.leftAdj (adj.rightAdj f) = f := by
  unfold Adjunction.rightAdj Adjunction.leftAdj
  rw [L.map_comp, D.comp_assoc, adj.counit_nat f, ← D.comp_assoc, adj.tri_left X, D.id_comp]

private theorem adj_rightAdj_comp {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y Z : D.Obj}
    (f : D.Hom (L.obj X) Y) (k : D.Hom Y Z) :
    adj.rightAdj (D.comp f k) = C.comp (adj.rightAdj f) (R.map k) := by
  unfold Adjunction.rightAdj
  rw [R.map_comp, ← C.comp_assoc]

private theorem adj_rightAdj_precomp {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {W X : C.Obj} {Y : D.Obj}
    (h : C.Hom W X) (f : D.Hom (L.obj X) Y) :
    adj.rightAdj (D.comp (L.map h) f) = C.comp h (adj.rightAdj f) := by
  unfold Adjunction.rightAdj
  rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat h, C.comp_assoc]

private theorem adj_leftAdj_comp {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y Z : D.Obj}
    (g : C.Hom X (R.obj Y)) (k : D.Hom Y Z) :
    adj.leftAdj (C.comp g (R.map k)) = D.comp (adj.leftAdj g) k := by
  unfold Adjunction.leftAdj
  rw [L.map_comp, D.comp_assoc, adj.counit_nat k, ← D.comp_assoc]

private theorem adj_leftAdj_precomp {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {W X : C.Obj} {Y : D.Obj}
    (h : C.Hom W X) (g : C.Hom X (R.obj Y)) :
    adj.leftAdj (C.comp h g) = D.comp (L.map h) (adj.leftAdj g) := by
  unfold Adjunction.leftAdj
  rw [L.map_comp, D.comp_assoc]

private theorem adj_rightAdj_inj {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} {f₁ f₂ : D.Hom (L.obj X) Y}
    (h : adj.rightAdj f₁ = adj.rightAdj f₂) : f₁ = f₂ := by
  rw [← adj_leftAdj_rightAdj adj f₁, ← adj_leftAdj_rightAdj adj f₂, h]

private theorem adj_leftAdj_inj {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} {g₁ g₂ : C.Hom X (R.obj Y)}
    (h : adj.leftAdj g₁ = adj.leftAdj g₂) : g₁ = g₂ := by
  rw [← adj_rightAdj_leftAdj adj g₁, ← adj_rightAdj_leftAdj adj g₂, h]

private def adjunctionComp {C D E : Cat}
    {L₁ : Functor C D} {R₁ : Functor D C} (adj₁ : Adjunction L₁ R₁)
    {L₂ : Functor D E} {R₂ : Functor E D} (adj₂ : Adjunction L₂ R₂) :
    Adjunction (functorComp L₁ L₂) (functorComp R₂ R₁) where
  unit := fun X => C.comp (adj₁.unit X) (R₁.map (adj₂.unit (L₁.obj X)))
  counit := fun Z => E.comp (L₂.map (adj₁.counit (R₂.obj Z))) (adj₂.counit Z)
  unit_nat := fun f => by
    dsimp [functorComp]
    rw [← C.comp_assoc, adj₁.unit_nat f, C.comp_assoc, C.comp_assoc]
    rw [← R₁.map_comp, ← R₁.map_comp, adj₂.unit_nat (L₁.map f)]
  counit_nat := fun g => by
    dsimp [functorComp]
    rw [← E.comp_assoc, ← L₂.map_comp, adj₁.counit_nat (R₂.map g), L₂.map_comp,
        E.comp_assoc, adj₂.counit_nat g, ← E.comp_assoc]
  tri_left := fun X => by
    dsimp [functorComp]
    rw [L₁.map_comp, L₂.map_comp, E.comp_assoc]
    have h1 : E.comp (L₂.map (L₁.map (R₁.map (adj₂.unit (L₁.obj X)))))
        (E.comp (L₂.map (adj₁.counit (R₂.obj (L₂.obj (L₁.obj X))))) (adj₂.counit (L₂.obj (L₁.obj X)))) =
        E.comp (L₂.map (adj₁.counit (L₁.obj X))) (E.comp (L₂.map (adj₂.unit (L₁.obj X))) (adj₂.counit (L₂.obj (L₁.obj X)))) := by
      rw [← E.comp_assoc, ← L₂.map_comp, adj₁.counit_nat (adj₂.unit (L₁.obj X)), L₂.map_comp, E.comp_assoc]
    rw [h1, adj₂.tri_left (L₁.obj X), E.comp_id, ← L₂.map_comp, adj₁.tri_left X, L₂.map_id]
  tri_right := fun Z => by
    dsimp [functorComp]
    rw [R₂.map_comp, R₁.map_comp, ← C.comp_assoc]
    have h1 : C.comp (C.comp (adj₁.unit (R₁.obj (R₂.obj Z))) (R₁.map (adj₂.unit (L₁.obj (R₁.obj (R₂.obj Z))))))
        (R₁.map (R₂.map (L₂.map (adj₁.counit (R₂.obj Z))))) =
        C.comp (adj₁.unit (R₁.obj (R₂.obj Z))) (C.comp (R₁.map (adj₁.counit (R₂.obj Z))) (R₁.map (adj₂.unit (R₂.obj Z)))) := by
      rw [C.comp_assoc, ← R₁.map_comp, ← adj₂.unit_nat (adj₁.counit (R₂.obj Z)), R₁.map_comp]
    rw [h1, ← C.comp_assoc, adj₁.tri_right (R₂.obj Z), C.id_comp, ← R₁.map_comp,
        adj₂.tri_right Z, R₁.map_id]

private def uniqueLeftAdjoint {C D : Cat} {L₁ L₂ : Functor C D} {R : Functor D C}
    (adj₁ : Adjunction L₁ R) (adj₂ : Adjunction L₂ R) : NatIso L₁ L₂ where
  app := fun X =>
    { fwd := adj₁.leftAdj (adj₂.unit X)
      bwd := adj₂.leftAdj (adj₁.unit X)
      fwd_bwd := by
        apply adj_rightAdj_inj adj₁
        rw [adj_rightAdj_comp, adj_rightAdj_leftAdj]
        change adj₂.rightAdj (adj₂.leftAdj (adj₁.unit X)) = adj₁.rightAdj (D.id (L₁.obj X))
        rw [adj_rightAdj_leftAdj]
        unfold Adjunction.rightAdj
        rw [R.map_id, C.comp_id]
      bwd_fwd := by
        apply adj_rightAdj_inj adj₂
        rw [adj_rightAdj_comp, adj_rightAdj_leftAdj]
        change adj₁.rightAdj (adj₁.leftAdj (adj₂.unit X)) = adj₂.rightAdj (D.id (L₂.obj X))
        rw [adj_rightAdj_leftAdj]
        unfold Adjunction.rightAdj
        rw [R.map_id, C.comp_id] }
  naturality := fun f => by
    apply adj_rightAdj_inj adj₁
    dsimp
    rw [adj_rightAdj_precomp, adj_rightAdj_comp, adj_rightAdj_leftAdj, adj_rightAdj_leftAdj]
    exact adj₂.unit_nat f

private def uniqueRightAdjoint {C D : Cat} {L : Functor C D} {R₁ R₂ : Functor D C}
    (adj₁ : Adjunction L R₁) (adj₂ : Adjunction L R₂) : NatIso R₁ R₂ where
  app := fun Y =>
    { fwd := adj₂.rightAdj (adj₁.counit Y)
      bwd := adj₁.rightAdj (adj₂.counit Y)
      fwd_bwd := by
        apply adj_leftAdj_inj adj₁
        rw [adj_leftAdj_precomp, adj_leftAdj_rightAdj]
        change adj₂.leftAdj (adj₂.rightAdj (adj₁.counit Y)) = adj₁.leftAdj (C.id (R₁.obj Y))
        rw [adj_leftAdj_rightAdj]
        unfold Adjunction.leftAdj
        rw [L.map_id, D.id_comp]
      bwd_fwd := by
        apply adj_leftAdj_inj adj₂
        rw [adj_leftAdj_precomp, adj_leftAdj_rightAdj]
        change adj₁.leftAdj (adj₁.rightAdj (adj₂.counit Y)) = adj₂.leftAdj (C.id (R₂.obj Y))
        rw [adj_leftAdj_rightAdj]
        unfold Adjunction.leftAdj
        rw [L.map_id, D.id_comp] }
  naturality := fun g => by
    apply adj_leftAdj_inj adj₂
    dsimp
    rw [adj_leftAdj_precomp, adj_leftAdj_rightAdj, adj_leftAdj_comp, adj_leftAdj_rightAdj]
    exact adj₁.counit_nat g

private theorem pair_ext {C : Cat} (P : HasFiniteProd C) {Z X Y : C.Obj}
    {h₁ h₂ : C.Hom Z (P.prod X Y)}
    (h1 : C.comp h₁ (P.proj1 X Y) = C.comp h₂ (P.proj1 X Y))
    (h2 : C.comp h₁ (P.proj2 X Y) = C.comp h₂ (P.proj2 X Y)) : h₁ = h₂ := by
  rw [P.pair_unique h₁, P.pair_unique h₂, h1, h2]

private theorem comp_pair {C : Cat} (P : HasFiniteProd C) {W Z X Y : C.Obj}
    (k : C.Hom W Z) (f : C.Hom Z X) (g : C.Hom Z Y) :
    C.comp k (P.pair f g) = P.pair (C.comp k f) (C.comp k g) := by
  apply pair_ext P
  · rw [C.comp_assoc, P.pair_proj1, P.pair_proj1]
  · rw [C.comp_assoc, P.pair_proj2, P.pair_proj2]

private theorem pair_prodMap {C : Cat} (P : HasFiniteProd C) {Z X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom Z X₁) (g : C.Hom Z X₂) (u : C.Hom X₁ Y₁) (v : C.Hom X₂ Y₂) :
    C.comp (P.pair f g) (prodMap P u v) = P.pair (C.comp f u) (C.comp g v) := by
  apply pair_ext P
  · unfold prodMap
    rw [C.comp_assoc, P.pair_proj1, ← C.comp_assoc, P.pair_proj1, P.pair_proj1]
  · unfold prodMap
    rw [C.comp_assoc, P.pair_proj2, ← C.comp_assoc, P.pair_proj2, P.pair_proj2]

private theorem prodMap_comp {C : Cat} (P : HasFiniteProd C) {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (g₁ : C.Hom Y₁ Z₁) (f₂ : C.Hom X₂ Y₂) (g₂ : C.Hom Y₂ Z₂) :
    C.comp (prodMap P f₁ f₂) (prodMap P g₁ g₂) = prodMap P (C.comp f₁ g₁) (C.comp f₂ g₂) := by
  apply pair_ext P
  · unfold prodMap
    rw [C.comp_assoc, P.pair_proj1, ← C.comp_assoc, P.pair_proj1, C.comp_assoc, P.pair_proj1]
  · unfold prodMap
    rw [C.comp_assoc, P.pair_proj2, ← C.comp_assoc, P.pair_proj2, C.comp_assoc, P.pair_proj2]

private def rightAdjPreservesFinProd {C D : Cat} (PC : HasFiniteProd C) (PD : HasFiniteProd D)
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R) :
    PreservesFinProd PD PC R where
  termIso :=
    { fwd := PC.toTerm (R.obj PD.term)
      bwd := adj.rightAdj (PD.toTerm (L.obj PC.term))
      fwd_bwd := by
        apply adj_leftAdj_inj adj
        apply PD.toTerm_unique
      bwd_fwd := PC.toTerm_unique _ _ }
  prodIso := fun X Y =>
    { fwd := PC.pair (R.map (PD.proj1 X Y)) (R.map (PD.proj2 X Y))
      bwd := adj.rightAdj (PD.pair
        (adj.leftAdj (PC.proj1 (R.obj X) (R.obj Y)))
        (adj.leftAdj (PC.proj2 (R.obj X) (R.obj Y))))
      fwd_bwd := by
        apply adj_leftAdj_inj adj
        apply pair_ext PD
        · rw [adj_leftAdj_precomp, adj_leftAdj_rightAdj, D.comp_assoc, PD.pair_proj1,
              ← adj_leftAdj_precomp, PC.pair_proj1]
          unfold Adjunction.leftAdj
          rw [L.map_id, D.id_comp]
          exact adj.counit_nat (PD.proj1 X Y)
        · rw [adj_leftAdj_precomp, adj_leftAdj_rightAdj, D.comp_assoc, PD.pair_proj2,
              ← adj_leftAdj_precomp, PC.pair_proj2]
          unfold Adjunction.leftAdj
          rw [L.map_id, D.id_comp]
          exact adj.counit_nat (PD.proj2 X Y)
      bwd_fwd := by
        apply pair_ext PC
        · rw [C.comp_assoc, PC.pair_proj1, ← adj_rightAdj_comp, PD.pair_proj1,
              adj_rightAdj_leftAdj, C.id_comp]
        · rw [C.comp_assoc, PC.pair_proj2, ← adj_rightAdj_comp, PD.pair_proj2,
              adj_rightAdj_leftAdj, C.id_comp] }
  prodIso_fwd_eq := fun _ _ => rfl

/-! ### Section 2: Ken Brown's Lemma and Quillen Equivalence Reflection -/

private theorem ken_brown_right {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {M : ModelStructure C PC} {N : ModelStructure D PD}
    {L : Functor C D} {R : Functor D C} (qa : QuillenAdjunction M N L R)
    {X Y : D.Obj} (hX : N.IsFibrant X) (hY : N.IsFibrant Y)
    {f : D.Hom X Y} (hf : N.W f) : M.W (R.map f) := by
  rcases N.factor_acof_fib (PD.pair (D.id X) f) with ⟨P, i, p, _, hi_w, hp_fib, hip⟩
  let p₁ : D.Hom P X := D.comp p (PD.proj1 X Y)
  let p₂ : D.Hom P Y := D.comp p (PD.proj2 X Y)
  have hp₁_fib : N.Fib p₁ := N.fib_comp hp_fib (N.fib_proj1_of_fib hY)
  have hp₂_fib : N.Fib p₂ := N.fib_comp hp_fib (N.fib_proj2_of_fib hX)
  have hip₁ : D.comp i p₁ = D.id X := by
    dsimp [p₁]
    rw [← D.comp_assoc, hip, PD.pair_proj1]
  have hip₂ : D.comp i p₂ = f := by
    dsimp [p₂]
    rw [← D.comp_assoc, hip, PD.pair_proj2]
  have hp₁_w : N.W p₁ := N.w_two_of_three_left hi_w (hip₁.symm ▸ N.w_id X)
  have hp₂_w : N.W p₂ := N.w_two_of_three_left hi_w (hip₂.symm ▸ hf)
  have hRp₁_w : M.W (R.map p₁) := qa.right_preserves_afib p₁ hp₁_fib hp₁_w
  have hRp₂_w : M.W (R.map p₂) := qa.right_preserves_afib p₂ hp₂_fib hp₂_w
  have hRi_w : M.W (R.map i) := by
    have hcomp : C.comp (R.map i) (R.map p₁) = C.id (R.obj X) := by
      rw [← R.map_comp, hip₁, R.map_id]
    exact M.w_two_of_three_right hRp₁_w (hcomp.symm ▸ M.w_id (R.obj X))
  have hRf : R.map f = C.comp (R.map i) (R.map p₂) := by
    rw [← R.map_comp, hip₂]
  rw [hRf]
  exact M.w_two_of_three_comp hRi_w hRp₂_w

private theorem qe_right_reflects_w_fibrant {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {M : ModelStructure C PC} {N : ModelStructure D PD}
    {L : Functor C D} {R : Functor D C} (qa : QuillenAdjunction M N L R)
    (hqe : IsQuillenEquivalence qa)
    {X Y : D.Obj} (hX : N.IsFibrant X) (hY : N.IsFibrant Y)
    {g : D.Hom X Y} (hRg : M.W (R.map g)) : N.W g := by
  rcases M.factor_cof_afib (M.fromInit (R.obj X)) with ⟨Q, i, q, hi_cof, _, hq_w, _⟩
  have hQ_cof : M.IsCofibrant Q := by
    unfold ModelStructure.IsCofibrant
    rw [← M.fromInit_unique i (M.fromInit Q)]
    exact hi_cof
  let εX : D.Hom (L.obj Q) X := qa.adj.leftAdj q
  have hεX_w : N.W εX := by
    rw [hqe hQ_cof hX εX]
    dsimp [εX]
    rw [adj_rightAdj_leftAdj]
    exact hq_w
  have hcomp_w : N.W (D.comp εX g) := by
    rw [hqe hQ_cof hY (D.comp εX g)]
    rw [adj_rightAdj_comp]
    dsimp [εX]
    rw [adj_rightAdj_leftAdj]
    exact M.w_two_of_three_comp hq_w hRg
  exact N.w_two_of_three_left hεX_w hcomp_w

/-! ### Section 3: Part 1 — Internal S-Module Lifting and Quillen Equivalence -/

private theorem pR_pair {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {R : Functor D C} (pR : PreservesFinProd PD PC R)
    {Z X Y : D.Obj} (f : D.Hom Z X) (g : D.Hom Z Y) :
    C.comp (PC.pair (R.map f) (R.map g)) (pR.prodIso X Y).bwd = R.map (PD.pair f g) := by
  have hfwd : C.comp (R.map (PD.pair f g)) (pR.prodIso X Y).fwd =
      PC.pair (R.map f) (R.map g) := by
    rw [pR.prodIso_fwd_eq X Y, comp_pair, ← R.map_comp, ← R.map_comp,
        PD.pair_proj1, PD.pair_proj2]
  rw [← hfwd, C.comp_assoc, (pR.prodIso X Y).fwd_bwd, C.comp_id]

private theorem pR_prodMap {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {R : Functor D C} (pR : PreservesFinProd PD PC R)
    {X₁ Y₁ X₂ Y₂ : D.Obj} (f : D.Hom X₁ Y₁) (g : D.Hom X₂ Y₂) :
    C.comp (prodMap PC (R.map f) (R.map g)) (pR.prodIso Y₁ Y₂).bwd =
    C.comp (pR.prodIso X₁ X₂).bwd (R.map (prodMap PD f g)) := by
  have h1 : C.comp (pR.prodIso X₁ X₂).fwd (C.comp (prodMap PC (R.map f) (R.map g)) (pR.prodIso Y₁ Y₂).bwd) =
      R.map (prodMap PD f g) := by
    rw [← C.comp_assoc, pR.prodIso_fwd_eq, pair_prodMap, ← R.map_comp, ← R.map_comp]
    exact pR_pair pR (D.comp (PD.proj1 X₁ X₂) f) (D.comp (PD.proj2 X₁ X₂) g)
  rw [← h1, ← C.comp_assoc, (pR.prodIso X₁ X₂).bwd_fwd, C.id_comp]

private theorem pR_swap {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {R : Functor D C} (pR : PreservesFinProd PD PC R) (X Y : D.Obj) :
    C.comp (swapMap PC (R.obj X) (R.obj Y)) (pR.prodIso Y X).bwd =
    C.comp (pR.prodIso X Y).bwd (R.map (swapMap PD X Y)) := by
  have h1 : C.comp (pR.prodIso X Y).fwd (C.comp (swapMap PC (R.obj X) (R.obj Y)) (pR.prodIso Y X).bwd) =
      R.map (swapMap PD X Y) := by
    rw [← C.comp_assoc, pR.prodIso_fwd_eq]
    unfold swapMap
    rw [comp_pair, PC.pair_proj2, PC.pair_proj1]
    exact pR_pair pR (PD.proj2 X Y) (PD.proj1 X Y)
  rw [← h1, ← C.comp_assoc, (pR.prodIso X Y).bwd_fwd, C.id_comp]

private theorem pR_toTerm {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {R : Functor D C} (pR : PreservesFinProd PD PC R) (X : D.Obj) :
    C.comp (PC.toTerm (R.obj X)) pR.termIso.bwd = R.map (PD.toTerm X) := by
  have h1 : C.comp (R.map (PD.toTerm X)) pR.termIso.fwd = PC.toTerm (R.obj X) :=
    PC.toTerm_unique _ _
  rw [← h1, C.comp_assoc, pR.termIso.fwd_bwd, C.comp_id]

private theorem pR_assoc {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {R : Functor D C} (pR : PreservesFinProd PD PC R) (X Y Z : D.Obj) :
    C.comp (assocMap PC (R.obj X) (R.obj Y) (R.obj Z))
      (C.comp (prodMap PC (C.id (R.obj X)) (pR.prodIso Y Z).bwd) (pR.prodIso X (PD.prod Y Z)).bwd) =
    C.comp (prodMap PC (pR.prodIso X Y).bwd (C.id (R.obj Z)))
      (C.comp (pR.prodIso (PD.prod X Y) Z).bwd (R.map (assocMap PD X Y Z))) := by
  have h1 : C.comp (pR.prodIso (PD.prod X Y) Z).fwd
      (C.comp (prodMap PC (pR.prodIso X Y).fwd (C.id (R.obj Z)))
        (C.comp (assocMap PC (R.obj X) (R.obj Y) (R.obj Z))
          (C.comp (prodMap PC (C.id (R.obj X)) (pR.prodIso Y Z).bwd) (pR.prodIso X (PD.prod Y Z)).bwd))) =
      R.map (assocMap PD X Y Z) := by
    have hfront : C.comp (pR.prodIso (PD.prod X Y) Z).fwd
        (prodMap PC (pR.prodIso X Y).fwd (C.id (R.obj Z))) =
        PC.pair (PC.pair (R.map (D.comp (PD.proj1 (PD.prod X Y) Z) (PD.proj1 X Y)))
                         (R.map (D.comp (PD.proj1 (PD.prod X Y) Z) (PD.proj2 X Y))))
                (R.map (PD.proj2 (PD.prod X Y) Z)) := by
      rw [pR.prodIso_fwd_eq, pair_prodMap, C.comp_id, pR.prodIso_fwd_eq, comp_pair,
          ← R.map_comp, ← R.map_comp]
    have hmid : C.comp (PC.pair (PC.pair (R.map (D.comp (PD.proj1 (PD.prod X Y) Z) (PD.proj1 X Y)))
                                         (R.map (D.comp (PD.proj1 (PD.prod X Y) Z) (PD.proj2 X Y))))
                                (R.map (PD.proj2 (PD.prod X Y) Z)))
        (assocMap PC (R.obj X) (R.obj Y) (R.obj Z)) =
        PC.pair (R.map (D.comp (PD.proj1 (PD.prod X Y) Z) (PD.proj1 X Y)))
                (PC.pair (R.map (D.comp (PD.proj1 (PD.prod X Y) Z) (PD.proj2 X Y)))
                         (R.map (PD.proj2 (PD.prod X Y) Z))) := by
      unfold assocMap
      rw [comp_pair, ← C.comp_assoc, PC.pair_proj1, PC.pair_proj1]
      rw [comp_pair, ← C.comp_assoc, PC.pair_proj1, PC.pair_proj2, PC.pair_proj2]
    rw [← C.comp_assoc, ← C.comp_assoc, hfront, hmid, ← C.comp_assoc, pair_prodMap, C.comp_id]
    rw [pR_pair pR (D.comp (PD.proj1 (PD.prod X Y) Z) (PD.proj2 X Y)) (PD.proj2 (PD.prod X Y) Z)]
    exact pR_pair pR (D.comp (PD.proj1 (PD.prod X Y) Z) (PD.proj1 X Y))
      (PD.pair (D.comp (PD.proj1 (PD.prod X Y) Z) (PD.proj2 X Y)) (PD.proj2 (PD.prod X Y) Z))
  have h2 : C.comp (pR.prodIso (PD.prod X Y) Z).bwd (R.map (assocMap PD X Y Z)) =
      C.comp (prodMap PC (pR.prodIso X Y).fwd (C.id (R.obj Z)))
        (C.comp (assocMap PC (R.obj X) (R.obj Y) (R.obj Z))
          (C.comp (prodMap PC (C.id (R.obj X)) (pR.prodIso Y Z).bwd) (pR.prodIso X (PD.prod Y Z)).bwd)) := by
    rw [← h1, ← C.comp_assoc, (pR.prodIso (PD.prod X Y) Z).bwd_fwd, C.id_comp]
  rw [h2, ← C.comp_assoc (prodMap PC (pR.prodIso X Y).bwd (C.id (R.obj Z))), prodMap_comp, (pR.prodIso X Y).bwd_fwd, C.comp_id]
  have hid : prodMap PC (C.id (PC.prod (R.obj X) (R.obj Y))) (C.id (R.obj Z)) =
      C.id (PC.prod (PC.prod (R.obj X) (R.obj Y)) (R.obj Z)) := by
    apply pair_ext PC
    · unfold prodMap; rw [PC.pair_proj1, C.comp_id, C.id_comp]
    · unfold prodMap; rw [PC.pair_proj2, C.comp_id, C.id_comp]
  rw [hid, C.id_comp]

private def liftModObj {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {R : Functor D C} (pR : PreservesFinProd PD PC R) (S : RingObj)
    (Y : InternalModObj S D PD) : InternalModObj S C PC where
  obj := R.obj Y.obj
  zeroMap := C.comp pR.termIso.bwd (R.map Y.zeroMap)
  addMap := C.comp (pR.prodIso Y.obj Y.obj).bwd (R.map Y.addMap)
  negMap := R.map Y.negMap
  smulMap := fun r => R.map (Y.smulMap r)
  add_assoc := by
    have hL : C.comp (prodMap PC (C.comp (pR.prodIso Y.obj Y.obj).bwd (R.map Y.addMap)) (C.id (R.obj Y.obj)))
        (C.comp (pR.prodIso Y.obj Y.obj).bwd (R.map Y.addMap)) =
        C.comp (prodMap PC (pR.prodIso Y.obj Y.obj).bwd (C.id (R.obj Y.obj)))
          (C.comp (pR.prodIso (PD.prod Y.obj Y.obj) Y.obj).bwd
            (R.map (D.comp (prodMap PD Y.addMap (D.id Y.obj)) Y.addMap))) := by
      have hsplit : prodMap PC (C.comp (pR.prodIso Y.obj Y.obj).bwd (R.map Y.addMap)) (C.id (R.obj Y.obj)) =
          C.comp (prodMap PC (pR.prodIso Y.obj Y.obj).bwd (C.id (R.obj Y.obj)))
            (prodMap PC (R.map Y.addMap) (R.map (D.id Y.obj))) := by
        rw [R.map_id, prodMap_comp, C.comp_id]
      rw [hsplit, C.comp_assoc, ← C.comp_assoc (prodMap PC (R.map Y.addMap) _),
          pR_prodMap pR Y.addMap (D.id Y.obj), C.comp_assoc, ← R.map_comp]
    have hR : C.comp (assocMap PC (R.obj Y.obj) (R.obj Y.obj) (R.obj Y.obj))
        (C.comp (prodMap PC (C.id (R.obj Y.obj)) (C.comp (pR.prodIso Y.obj Y.obj).bwd (R.map Y.addMap)))
          (C.comp (pR.prodIso Y.obj Y.obj).bwd (R.map Y.addMap))) =
        C.comp (prodMap PC (pR.prodIso Y.obj Y.obj).bwd (C.id (R.obj Y.obj)))
          (C.comp (pR.prodIso (PD.prod Y.obj Y.obj) Y.obj).bwd
            (R.map (D.comp (assocMap PD Y.obj Y.obj Y.obj)
              (D.comp (prodMap PD (D.id Y.obj) Y.addMap) Y.addMap)))) := by
      have hsplit : prodMap PC (C.id (R.obj Y.obj)) (C.comp (pR.prodIso Y.obj Y.obj).bwd (R.map Y.addMap)) =
          C.comp (prodMap PC (C.id (R.obj Y.obj)) (pR.prodIso Y.obj Y.obj).bwd)
            (prodMap PC (R.map (D.id Y.obj)) (R.map Y.addMap)) := by
        rw [R.map_id, prodMap_comp, C.comp_id]
      rw [hsplit, C.comp_assoc (prodMap PC (C.id (R.obj Y.obj)) _),
          ← C.comp_assoc (prodMap PC (R.map (D.id Y.obj)) _),
          pR_prodMap pR (D.id Y.obj) Y.addMap, C.comp_assoc, ← R.map_comp]
      rw [← C.comp_assoc (prodMap PC (C.id (R.obj Y.obj)) _),
          ← C.comp_assoc (assocMap PC _ _ _),
          pR_assoc pR Y.obj Y.obj Y.obj]
      rw [C.comp_assoc, C.comp_assoc, ← R.map_comp]
    rw [hL, hR, Y.add_assoc]
  add_comm := by
    rw [← C.comp_assoc, pR_swap pR Y.obj Y.obj, C.comp_assoc, ← R.map_comp, Y.add_comm]
  zero_add := by
    rw [← C.comp_assoc, ← C.comp_assoc (PC.toTerm (R.obj Y.obj)), pR_toTerm pR Y.obj,
        ← R.map_comp, ← R.map_id Y.obj, pR_pair pR, ← R.map_comp, Y.zero_add, R.map_id]
  add_zero := by
    rw [← C.comp_assoc, ← C.comp_assoc (PC.toTerm (R.obj Y.obj)), pR_toTerm pR Y.obj,
        ← R.map_comp, ← R.map_id Y.obj, pR_pair pR, ← R.map_comp, Y.add_zero, R.map_id]
  add_left_neg := by
    rw [← C.comp_assoc, ← R.map_id Y.obj, pR_pair pR, ← R.map_comp, Y.add_left_neg,
        R.map_comp, ← pR_toTerm pR Y.obj, C.comp_assoc]
  one_smul := by rw [Y.one_smul, R.map_id]
  mul_smul := fun r s => by rw [Y.mul_smul, R.map_comp]
  smul_add := fun r => by
    rw [C.comp_assoc, ← R.map_comp, Y.smul_add r, R.map_comp, ← C.comp_assoc,
        ← pR_prodMap pR (Y.smulMap r) (Y.smulMap r), C.comp_assoc]
  add_smul := fun r s => by
    rw [Y.add_smul r s, R.map_comp, ← pR_pair pR (Y.smulMap r) (Y.smulMap s), C.comp_assoc]

private def liftModFunctor {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {R : Functor D C} (pR : PreservesFinProd PD PC R) (S : RingObj) :
    Functor (internalModCat S D PD) (internalModCat S C PC) where
  obj := liftModObj pR S
  map := fun g =>
    { hom := R.map g.hom
      map_zero := by
        dsimp [liftModObj]
        rw [C.comp_assoc, ← R.map_comp, g.map_zero]
      map_add := by
        dsimp [liftModObj]
        rw [C.comp_assoc, ← R.map_comp, g.map_add, R.map_comp, ← C.comp_assoc,
            ← pR_prodMap pR g.hom g.hom, C.comp_assoc]
      map_neg := by
        dsimp [liftModObj]
        rw [← R.map_comp, g.map_neg, R.map_comp]
      map_smul := fun r => by
        dsimp [liftModObj]
        rw [← R.map_comp, g.map_smul r, R.map_comp] }
  map_id := fun Y => internalModHom_ext (R.map_id Y.obj)
  map_comp := fun f g => internalModHom_ext (R.map_comp f.hom g.hom)

private theorem rightAdj_beckChevalley {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {S : RingObj} {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {pR : PreservesFinProd PD PC R}
    {LS : Functor (internalModCat S C PC) (internalModCat S D PD)}
    (adjS : Adjunction LS (liftModFunctor pR S))
    {A : InternalModObj S C PC} {Y : InternalModObj S D PD}
    (f : InternalModHom (LS.obj A) Y) :
    (adjS.rightAdj f).hom =
    adj.rightAdj (D.comp (beckChevalleyMap adj adjS (fun _ => rfl) A) f.hom) := by
  unfold beckChevalleyMap
  rw [adj_rightAdj_comp, adj_rightAdj_leftAdj]
  rfl

private theorem part1 :
    ∀ (C D : Cat) (PC : HasFiniteProd C) (PD : HasFiniteProd D)
      (M : ModelStructure C PC) (N : ModelStructure D PD)
      (L : Functor C D) (R : Functor D C)
      (qa : QuillenAdjunction M N L R) (S : RingObj),
    Nonempty (PreservesFinProd PD PC R) ∧
    (∀ (_ : PreservesFinProd PD PC R),
      ∃ (RS : Functor (internalModCat S D PD) (internalModCat S C PC))
        (hobj : ∀ Y, (RS.obj Y).obj = R.obj Y.obj),
        (∀ {Y₁ Y₂} (g : InternalModHom Y₁ Y₂),
          (RS.map g).hom = (hobj Y₁).symm ▸ (hobj Y₂).symm ▸ R.map g.hom) ∧
        (∀ (TM : TransferredModModel S M) (TN : TransferredModModel S N)
            (LS : Functor (internalModCat S C PC) (internalModCat S D PD))
            (adjS : Adjunction LS RS)
            (_ : ∀ {A B} (i : InternalModHom A B), TM.model.Cof i → TN.model.Cof (LS.map i))
            (_ : ∀ {A B} (i : InternalModHom A B), TM.model.Cof i → TM.model.W i → TN.model.W (LS.map i))
            (_ : ∀ {A}, TM.model.IsCofibrant A → TN.model.IsCofibrant (LS.obj A)),
          ∃ (qaS : QuillenAdjunction TM.model TN.model LS RS),
            qaS.adj = adjS ∧
            (∀ (FM : Functor C (internalModCat S C PC))
                (FN : Functor D (internalModCat S D PD))
                (_ : Adjunction FM (forgetMod S C PC))
                (_ : Adjunction FN (forgetMod S D PD)),
              Nonempty (NatIso (functorComp FM LS) (functorComp L FN))) ∧
            (IsQuillenEquivalence qa →
              ∀ {A B : InternalModObj S D PD} (g : InternalModHom A B),
                TN.model.IsFibrant A → TN.model.IsFibrant B →
                TM.model.W (RS.map g) → TN.model.W g) ∧
            (IsQuillenEquivalence qa →
              (∀ (A : InternalModObj S C PC),
                TM.model.IsCofibrant A →
                M.IsCofibrant A.obj ∧
                N.W (beckChevalleyMap qa.adj adjS hobj A)) →
              IsQuillenEquivalence qaS))) := by
  intro C D PC PD M N L R qa S
  refine ⟨⟨rightAdjPreservesFinProd PC PD qa.adj⟩, fun pR => ?_⟩
  let RS := liftModFunctor pR S
  refine ⟨RS, fun _ => rfl, fun _ => rfl, ?_⟩
  intro TM TN LS adjS hlcof hlacof hlcobj
  let qaS : QuillenAdjunction TM.model TN.model LS RS :=
    { adj := adjS
      right_preserves_fib := fun p hp =>
        (TM.fib_iff (RS.map p)).2 (qa.right_preserves_fib p.hom ((TN.fib_iff p).1 hp))
      right_preserves_afib := fun p hp hpw =>
        (TM.w_iff (RS.map p)).2
          (qa.right_preserves_afib p.hom ((TN.fib_iff p).1 hp) ((TN.w_iff p).1 hpw))
      left_preserves_cof := fun i hi => hlcof i hi
      left_preserves_acof := fun i hi hiw => hlacof i hi hiw
      left_preserves_cofibrant := fun hA => hlcobj hA
      right_preserves_fibrant := fun hB =>
        (TM.fibrant_iff (RS.obj _)).2 (qa.right_preserves_fibrant ((TN.fibrant_iff _).1 hB)) }
  refine ⟨qaS, rfl, ?_, ?_, ?_⟩
  · intro FM FN adjM adjN
    have h1 : Adjunction (functorComp FM LS) (functorComp RS (forgetMod S C PC)) :=
      adjunctionComp adjM adjS
    have h2 : Adjunction (functorComp L FN) (functorComp (forgetMod S D PD) R) :=
      adjunctionComp qa.adj adjN
    have hR_eq : functorComp RS (forgetMod S C PC) = functorComp (forgetMod S D PD) R := rfl
    rw [hR_eq] at h1
    exact ⟨uniqueLeftAdjoint h1 h2⟩
  · intro hqe A B g hA hB hRg
    rw [TN.w_iff g]
    exact qe_right_reflects_w_fibrant qa hqe ((TN.fibrant_iff A).1 hA) ((TN.fibrant_iff B).1 hB)
      ((TM.w_iff (RS.map g)).1 hRg)
  · intro hqe hbc A Y hA hY f
    rcases hbc A hA with ⟨hA_cof, hβ_w⟩
    have hY_fib : N.IsFibrant Y.obj := (TN.fibrant_iff Y).1 hY
    rw [TN.w_iff f, TM.w_iff (qaS.adj.rightAdj f)]
    change N.W f.hom ↔ M.W (adjS.rightAdj f).hom
    rw [rightAdj_beckChevalley qa.adj adjS f]
    constructor
    · intro hf
      exact (hqe hA_cof hY_fib _).1 (N.w_two_of_three_comp hβ_w hf)
    · intro hradj
      exact N.w_two_of_three_left hβ_w ((hqe hA_cof hY_fib _).2 hradj)

/-! ### Section 4: Part 2 — Stabilization and Sequential Spectra -/

private def suspMateIso {C D : SuspModelCat}
    {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
    (adj : Adjunction L R)
    (α : NatIso (functorComp C.susp L) (functorComp L D.susp)) :
    NatIso (functorComp D.loop R) (functorComp R C.loop) :=
  let adj₁ : Adjunction (functorComp L D.susp) (functorComp D.loop R) :=
    adjunctionComp adj D.qa.adj
  let adj₂ : Adjunction (functorComp C.susp L) (functorComp R C.loop) :=
    adjunctionComp C.qa.adj adj
  let adj₁' : Adjunction (functorComp C.susp L) (functorComp D.loop R) :=
    { unit := fun X => C.cat.comp (adj₁.unit X) ((functorComp D.loop R).map (α.app X).bwd)
      counit := fun Y => D.cat.comp (α.app ((functorComp D.loop R).obj Y)).fwd (adj₁.counit Y)
      unit_nat := fun {X X'} f => by
        rw [← C.cat.comp_assoc, adj₁.unit_nat f, C.cat.comp_assoc, C.cat.comp_assoc]
        rw [← (functorComp D.loop R).map_comp, ← (functorComp D.loop R).map_comp]
        have hnat : D.cat.comp ((functorComp L D.susp).map f) (α.app X').bwd =
            D.cat.comp (α.app X).bwd ((functorComp C.susp L).map f) := by
          have h := α.naturality f
          calc D.cat.comp ((functorComp L D.susp).map f) (α.app X').bwd
              = D.cat.comp (D.cat.id _) (D.cat.comp ((functorComp L D.susp).map f) (α.app X').bwd) :=
                  (D.cat.id_comp _).symm
            _ = D.cat.comp (D.cat.comp (α.app X).bwd (α.app X).fwd)
                  (D.cat.comp ((functorComp L D.susp).map f) (α.app X').bwd) := by rw [(α.app X).bwd_fwd]
            _ = D.cat.comp (α.app X).bwd
                  (D.cat.comp (D.cat.comp (α.app X).fwd ((functorComp L D.susp).map f)) (α.app X').bwd) := by
                  rw [D.cat.comp_assoc, D.cat.comp_assoc]
            _ = D.cat.comp (α.app X).bwd
                  (D.cat.comp (D.cat.comp ((functorComp C.susp L).map f) (α.app X').fwd) (α.app X').bwd) := by
                  rw [← h]
            _ = D.cat.comp (α.app X).bwd ((functorComp C.susp L).map f) := by
                  rw [D.cat.comp_assoc, (α.app X').fwd_bwd, D.cat.comp_id]
        rw [hnat]
      counit_nat := fun g => by
        rw [← D.cat.comp_assoc, α.naturality ((functorComp D.loop R).map g),
            D.cat.comp_assoc, adj₁.counit_nat g, ← D.cat.comp_assoc]
      tri_left := fun X => by
        rw [(functorComp C.susp L).map_comp, D.cat.comp_assoc]
        have h1 : D.cat.comp ((functorComp C.susp L).map ((functorComp D.loop R).map (α.app X).bwd))
            (D.cat.comp (α.app ((functorComp D.loop R).obj ((functorComp C.susp L).obj X))).fwd
              (adj₁.counit ((functorComp C.susp L).obj X))) =
            D.cat.comp (α.app ((functorComp D.loop R).obj ((functorComp L D.susp).obj X))).fwd
              (D.cat.comp (adj₁.counit ((functorComp L D.susp).obj X)) (α.app X).bwd) := by
          rw [← D.cat.comp_assoc, α.naturality ((functorComp D.loop R).map (α.app X).bwd),
              D.cat.comp_assoc, adj₁.counit_nat (α.app X).bwd]
        rw [h1, ← D.cat.comp_assoc, ← D.cat.comp_assoc, α.naturality (adj₁.unit X),
            D.cat.comp_assoc (α.app X).fwd, adj₁.tri_left X, D.cat.comp_id, (α.app X).fwd_bwd]
      tri_right := fun Y => by
        rw [(functorComp D.loop R).map_comp, C.cat.comp_assoc,
            ← C.cat.comp_assoc ((functorComp D.loop R).map (α.app _).bwd),
            ← (functorComp D.loop R).map_comp, (α.app _).bwd_fwd,
            (functorComp D.loop R).map_id, C.cat.id_comp, adj₁.tri_right Y] }
  uniqueRightAdjoint adj₁' adj₂

private theorem suspMateIso_spec {C D : SuspModelCat}
    {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
    (adj : Adjunction L R)
    (α : NatIso (functorComp C.susp L) (functorComp L D.susp))
    {X : C.cat.Obj} {Y : D.cat.Obj} (f : D.cat.Hom (D.susp.obj (L.obj X)) Y) :
    C.qa.adj.rightAdj (adj.rightAdj (D.cat.comp (α.app X).fwd f)) =
    C.cat.comp (adj.rightAdj (D.qa.adj.rightAdj f)) ((suspMateIso adj α).app Y).fwd := by
  let adj₁ : Adjunction (functorComp L D.susp) (functorComp D.loop R) :=
    adjunctionComp adj D.qa.adj
  let adj₂ : Adjunction (functorComp C.susp L) (functorComp R C.loop) :=
    adjunctionComp C.qa.adj adj
  have hL : C.qa.adj.rightAdj (adj.rightAdj (D.cat.comp (α.app X).fwd f)) =
      adj₂.rightAdj (D.cat.comp (α.app X).fwd f) := by
    unfold Adjunction.rightAdj
    dsimp [adj₂, adjunctionComp, functorComp]
    rw [C.cat.comp_assoc, ← C.loop.map_comp]
  have hR : C.cat.comp (adj.rightAdj (D.qa.adj.rightAdj f)) ((suspMateIso adj α).app Y).fwd =
      adj₂.rightAdj (D.cat.comp (α.app X).fwd f) := by
    have hpre : adj₂.rightAdj (D.cat.comp ((functorComp C.susp L).map (adj.rightAdj (D.qa.adj.rightAdj f)))
        (D.cat.comp (α.app ((functorComp D.loop R).obj Y)).fwd (adj₁.counit Y))) =
        C.cat.comp (adj.rightAdj (D.qa.adj.rightAdj f)) ((suspMateIso adj α).app Y).fwd :=
      adj_rightAdj_precomp adj₂ (adj.rightAdj (D.qa.adj.rightAdj f))
        (D.cat.comp (α.app ((functorComp D.loop R).obj Y)).fwd (adj₁.counit Y))
    rw [← hpre]
    congr 1
    have hnat := α.naturality (adj.rightAdj (D.qa.adj.rightAdj f))
    have h_eq : adj.rightAdj (D.qa.adj.rightAdj f) = adj₁.rightAdj f := by
      unfold Adjunction.rightAdj
      dsimp [adj₁, adjunctionComp, functorComp]
      rw [R.map_comp, ← C.cat.comp_assoc]
    have hcou : D.cat.comp ((functorComp L D.susp).map (adj.rightAdj (D.qa.adj.rightAdj f))) (adj₁.counit Y) = f := by
      rw [h_eq]
      exact adj_leftAdj_rightAdj adj₁ f
    have c1 := (D.cat.comp_assoc ((functorComp C.susp L).map (adj.rightAdj (D.qa.adj.rightAdj f)))
        (α.app (R.obj (D.loop.obj Y))).fwd (adj₁.counit Y)).symm
    have c2 := congrArg (fun g => D.cat.comp g (adj₁.counit Y)) hnat
    have c3 := D.cat.comp_assoc (α.app X).fwd ((functorComp L D.susp).map (adj.rightAdj (D.qa.adj.rightAdj f))) (adj₁.counit Y)
    have c4 := congrArg (fun g => D.cat.comp (α.app X).fwd g) hcou
    exact Eq.trans c1 (Eq.trans c2 (Eq.trans c3 c4))
  rw [hL, hR]

private def spLeft {C D : SuspModelCat}
    {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
    (α : NatIso (functorComp C.susp L) (functorComp L D.susp))
    (_ : Adjunction L R) :
    Functor (spectrumCat C) (spectrumCat D) where
  obj := fun E =>
    { level := fun n => L.obj (E.level n)
      bond := fun n => D.cat.comp (α.app (E.level n)).bwd (L.map (E.bond n)) }
  map := fun {E₁ E₂} f =>
    { map := fun n => L.map (f.map n)
      comm := fun n => by
        have h := α.naturality (f.map n)
        have hnat_bwd : D.cat.comp (α.app (E₁.level n)).bwd (L.map (C.susp.map (f.map n))) =
            D.cat.comp (D.susp.map (L.map (f.map n))) (α.app (E₂.level n)).bwd := by
          have h1 : D.cat.comp (α.app (E₁.level n)).bwd ((functorComp C.susp L).map (f.map n)) =
              D.cat.comp ((functorComp L D.susp).map (f.map n)) (α.app (E₂.level n)).bwd := by
            calc D.cat.comp (α.app (E₁.level n)).bwd ((functorComp C.susp L).map (f.map n))
                = D.cat.comp (α.app (E₁.level n)).bwd (D.cat.comp ((functorComp C.susp L).map (f.map n))
                    (D.cat.comp (α.app (E₂.level n)).fwd (α.app (E₂.level n)).bwd)) := by
                      rw [(α.app (E₂.level n)).fwd_bwd, D.cat.comp_id]
              _ = D.cat.comp (α.app (E₁.level n)).bwd (D.cat.comp (D.cat.comp ((functorComp C.susp L).map (f.map n))
                    (α.app (E₂.level n)).fwd) (α.app (E₂.level n)).bwd) := by rw [D.cat.comp_assoc]
              _ = D.cat.comp (α.app (E₁.level n)).bwd (D.cat.comp (D.cat.comp (α.app (E₁.level n)).fwd
                    ((functorComp L D.susp).map (f.map n))) (α.app (E₂.level n)).bwd) := by rw [h]
              _ = D.cat.comp (D.cat.comp (D.cat.comp (α.app (E₁.level n)).bwd (α.app (E₁.level n)).fwd)
                    ((functorComp L D.susp).map (f.map n))) (α.app (E₂.level n)).bwd := by
                      rw [← D.cat.comp_assoc, ← D.cat.comp_assoc]
              _ = D.cat.comp ((functorComp L D.susp).map (f.map n)) (α.app (E₂.level n)).bwd := by
                      rw [(α.app (E₁.level n)).bwd_fwd, D.cat.id_comp]
          exact h1
        have s1 : D.cat.comp (D.cat.comp (α.app (E₁.level n)).bwd (L.map (E₁.bond n))) (L.map (f.map (n + 1))) =
            D.cat.comp (D.cat.comp (α.app (E₁.level n)).bwd (L.map (C.susp.map (f.map n)))) (L.map (E₂.bond n)) := by
          have a1 := D.cat.comp_assoc (α.app (E₁.level n)).bwd (L.map (E₁.bond n)) (L.map (f.map (n + 1)))
          have a2 : D.cat.comp (L.map (E₁.bond n)) (L.map (f.map (n + 1))) =
              D.cat.comp (L.map (C.susp.map (f.map n))) (L.map (E₂.bond n)) :=
            Eq.trans (L.map_comp _ _).symm (Eq.trans (congrArg L.map (f.comm n)) (L.map_comp _ _))
          have a3 := congrArg (fun u => D.cat.comp (α.app (E₁.level n)).bwd u) a2
          have a4 := (D.cat.comp_assoc (α.app (E₁.level n)).bwd (L.map (C.susp.map (f.map n))) (L.map (E₂.bond n))).symm
          exact Eq.trans a1 (Eq.trans a3 a4)
        have s2 := congrArg (fun g => D.cat.comp g (L.map (E₂.bond n))) hnat_bwd
        exact Eq.trans (Eq.trans s1 s2) (D.cat.comp_assoc _ _ _) }
  map_id := fun E => spectrumHom_ext (fun n => L.map_id (E.level n))
  map_comp := fun f g => spectrumHom_ext (fun n => L.map_comp (f.map n) (g.map n))

private def spRight {C D : SuspModelCat}
    {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
    (adj : Adjunction L R)
    (α : NatIso (functorComp C.susp L) (functorComp L D.susp)) :
    Functor (spectrumCat D) (spectrumCat C) where
  obj := fun F =>
    { level := fun n => R.obj (F.level n)
      bond := fun n =>
        C.qa.adj.leftAdj (C.cat.comp (R.map (F.adjBond n)) ((suspMateIso adj α).app (F.level (n + 1))).fwd) }
  map := fun {F₁ F₂} g =>
    { map := fun n => R.map (g.map n)
      comm := fun n => by
        apply adj_rightAdj_inj C.qa.adj
        dsimp
        rw [adj_rightAdj_comp, adj_rightAdj_precomp, adj_rightAdj_leftAdj, adj_rightAdj_leftAdj]
        have hnat := (suspMateIso adj α).naturality (g.map (n + 1))
        have hbond : D.cat.comp (F₁.adjBond n) (D.loop.map (g.map (n + 1))) =
            D.cat.comp (g.map n) (F₂.adjBond n) := by
          unfold SpectrumObj.adjBond
          rw [← adj_rightAdj_comp, g.comm n, adj_rightAdj_precomp]
        have hnat' : C.cat.comp ((suspMateIso adj α).app (F₁.level (n + 1))).fwd (C.loop.map (R.map (g.map (n + 1)))) =
            C.cat.comp (R.map (D.loop.map (g.map (n + 1)))) ((suspMateIso adj α).app (F₂.level (n + 1))).fwd := hnat.symm
        have s1 := C.cat.comp_assoc (R.map (F₁.adjBond n)) ((suspMateIso adj α).app (F₁.level (n + 1))).fwd (C.loop.map (R.map (g.map (n + 1))))
        have s2 := congrArg (fun u => C.cat.comp (R.map (F₁.adjBond n)) u) hnat'
        have s3 := (C.cat.comp_assoc (R.map (F₁.adjBond n)) (R.map (D.loop.map (g.map (n + 1)))) ((suspMateIso adj α).app (F₂.level (n + 1))).fwd).symm
        have s4 : C.cat.comp (R.map (F₁.adjBond n)) (R.map (D.loop.map (g.map (n + 1)))) =
            C.cat.comp (R.map (g.map n)) (R.map (F₂.adjBond n)) := by
          rw [← R.map_comp, hbond, R.map_comp]
        have s5 := congrArg (fun u => C.cat.comp u ((suspMateIso adj α).app (F₂.level (n + 1))).fwd) s4
        have s6 := C.cat.comp_assoc (R.map (g.map n)) (R.map (F₂.adjBond n)) ((suspMateIso adj α).app (F₂.level (n + 1))).fwd
        exact Eq.trans s1 (Eq.trans s2 (Eq.trans s3 (Eq.trans s5 s6))) }
  map_id := fun F => spectrumHom_ext (fun n => R.map_id (F.level n))
  map_comp := fun f g => spectrumHom_ext (fun n => R.map_comp (f.map n) (g.map n))

private def spAdjunction {C D : SuspModelCat}
    {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
    (adj : Adjunction L R)
    (α : NatIso (functorComp C.susp L) (functorComp L D.susp)) :
    Adjunction (spLeft α adj) (spRight adj α) where
  unit := fun E =>
    { map := fun n => adj.unit (E.level n)
      comm := fun n => by
        apply adj_rightAdj_inj C.qa.adj
        dsimp [spRight, spLeft]
        rw [adj_rightAdj_comp, adj_rightAdj_precomp, adj_rightAdj_leftAdj]
        dsimp [SpectrumObj.adjBond]
        have hspec := suspMateIso_spec adj α (D.cat.comp (α.app (E.level n)).bwd (L.map (E.bond n)))
        have hcancel : D.cat.comp (α.app (E.level n)).fwd (D.cat.comp (α.app (E.level n)).bwd (L.map (E.bond n))) =
            L.map (E.bond n) := by
          have c1 := (D.cat.comp_assoc (α.app (E.level n)).fwd (α.app (E.level n)).bwd (L.map (E.bond n))).symm
          have c2 := congrArg (fun u => D.cat.comp u (L.map (E.bond n))) (α.app (E.level n)).fwd_bwd
          exact Eq.trans c1 (Eq.trans c2 (D.cat.id_comp _))
        have hspec' : C.qa.adj.rightAdj (adj.rightAdj (L.map (E.bond n))) =
            C.cat.comp (adj.rightAdj (D.qa.adj.rightAdj (D.cat.comp (α.app (E.level n)).bwd (L.map (E.bond n)))))
              ((suspMateIso adj α).app (L.obj (E.level (n + 1)))).fwd :=
          Eq.trans (congrArg (fun u => C.qa.adj.rightAdj (adj.rightAdj u)) hcancel.symm) hspec
        have hRHS : C.cat.comp (adj.unit (E.level n))
            (C.cat.comp (R.map (D.qa.adj.rightAdj (D.cat.comp (α.app (E.level n)).bwd (L.map (E.bond n)))))
              ((suspMateIso adj α).app (L.obj (E.level (n + 1)))).fwd) =
            C.qa.adj.rightAdj (adj.rightAdj (L.map (E.bond n))) :=
          Eq.trans (C.cat.comp_assoc _ _ _).symm hspec'.symm
        have hLHS : C.cat.comp (C.qa.adj.rightAdj (E.bond n)) (C.loop.map (adj.unit (E.level (n + 1)))) =
            C.qa.adj.rightAdj (adj.rightAdj (L.map (E.bond n))) := by
          unfold Adjunction.rightAdj
          have u1 := C.cat.comp_assoc (C.qa.adj.unit (E.level n)) (C.loop.map (E.bond n)) (C.loop.map (adj.unit (E.level (n + 1))))
          have u2 : C.cat.comp (C.loop.map (E.bond n)) (C.loop.map (adj.unit (E.level (n + 1)))) =
              C.loop.map (C.cat.comp (adj.unit (C.susp.obj (E.level n))) (R.map (L.map (E.bond n)))) :=
            Eq.trans (C.loop.map_comp _ _).symm (congrArg C.loop.map (adj.unit_nat (E.bond n)))
          exact Eq.trans u1 (congrArg (fun w => C.cat.comp (C.qa.adj.unit (E.level n)) w) u2)
        exact Eq.trans hLHS hRHS.symm }
  counit := fun F =>
    { map := fun n => adj.counit (F.level n)
      comm := fun n => by
        apply adj_rightAdj_inj D.qa.adj
        dsimp [spLeft, spRight]
        let bnd := C.qa.adj.leftAdj (C.cat.comp (R.map (F.adjBond n)) ((suspMateIso adj α).app (F.level (n + 1))).fwd)
        have hL0 : D.qa.adj.rightAdj (D.cat.comp (D.cat.comp (α.app (R.obj (F.level n))).bwd
            (L.map bnd)) (adj.counit (F.level (n + 1)))) =
            D.qa.adj.rightAdj (D.cat.comp (α.app (R.obj (F.level n))).bwd
              (D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1))))) :=
          congrArg D.qa.adj.rightAdj (D.cat.comp_assoc _ _ _)
        rw [hL0, adj_rightAdj_precomp D.qa.adj (adj.counit (F.level n)) (F.bond n)]
        apply adj_rightAdj_inj adj
        have hspec := suspMateIso_spec adj α
          (D.cat.comp (α.app (R.obj (F.level n))).bwd
            (D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1)))))
        have hcancel0 : D.cat.comp (α.app (R.obj (F.level n))).fwd
            (D.cat.comp (α.app (R.obj (F.level n))).bwd
              (D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1))))) =
            D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1))) := by
          have c1 := (D.cat.comp_assoc (α.app (R.obj (F.level n))).fwd (α.app (R.obj (F.level n))).bwd
            (D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1))))).symm
          have c2 := congrArg (fun u => D.cat.comp u (D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1)))))
            (α.app (R.obj (F.level n))).fwd_bwd
          exact Eq.trans c1 (Eq.trans c2 (D.cat.id_comp _))
        have h2 : C.cat.comp (adj.rightAdj (D.qa.adj.rightAdj
            (D.cat.comp (α.app (R.obj (F.level n))).bwd
              (D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1)))))))
            ((suspMateIso adj α).app (F.level (n + 1))).fwd =
            C.cat.comp (R.map (F.adjBond n)) ((suspMateIso adj α).app (F.level (n + 1))).fwd := by
          have hspec0 : C.cat.comp (adj.rightAdj (D.qa.adj.rightAdj
              (D.cat.comp (α.app (R.obj (F.level n))).bwd
                (D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1)))))))
              ((suspMateIso adj α).app (F.level (n + 1))).fwd =
              C.qa.adj.rightAdj (adj.rightAdj (D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1))))) :=
            Eq.trans hspec.symm (congrArg (fun u => C.qa.adj.rightAdj (adj.rightAdj u)) hcancel0)
          have h3 : adj.rightAdj (D.cat.comp (L.map bnd) (adj.counit (F.level (n + 1)))) = bnd :=
            adj_rightAdj_leftAdj adj bnd
          exact Eq.trans hspec0 (Eq.trans (congrArg C.qa.adj.rightAdj h3) (adj_rightAdj_leftAdj C.qa.adj _))
        have hcancel : ∀ {u v : C.cat.Hom (R.obj (F.level n)) (R.obj (D.loop.obj (F.level (n + 1))))},
            C.cat.comp u ((suspMateIso adj α).app (F.level (n + 1))).fwd =
            C.cat.comp v ((suspMateIso adj α).app (F.level (n + 1))).fwd → u = v := by
          intro u v huv
          have h := congrArg (fun w => C.cat.comp w ((suspMateIso adj α).app (F.level (n + 1))).bwd) huv
          have hu : C.cat.comp (C.cat.comp u ((suspMateIso adj α).app (F.level (n + 1))).fwd)
              ((suspMateIso adj α).app (F.level (n + 1))).bwd = u :=
            Eq.trans (C.cat.comp_assoc _ _ _) (Eq.trans (congrArg (C.cat.comp u) ((suspMateIso adj α).app (F.level (n + 1))).fwd_bwd) (C.cat.comp_id u))
          have hv : C.cat.comp (C.cat.comp v ((suspMateIso adj α).app (F.level (n + 1))).fwd)
              ((suspMateIso adj α).app (F.level (n + 1))).bwd = v :=
            Eq.trans (C.cat.comp_assoc _ _ _) (Eq.trans (congrArg (C.cat.comp v) ((suspMateIso adj α).app (F.level (n + 1))).fwd_bwd) (C.cat.comp_id v))
          exact Eq.trans hu.symm (Eq.trans h hv)
        apply hcancel
        have hR : adj.rightAdj (D.cat.comp (adj.counit (F.level n)) (D.qa.adj.rightAdj (F.bond n))) =
            R.map (F.adjBond n) := by
          unfold Adjunction.rightAdj SpectrumObj.adjBond
          rw [R.map_comp, ← C.cat.comp_assoc, adj.tri_right (F.level n), C.cat.id_comp]
          rfl
        rw [hR]
        exact h2 }
  unit_nat := fun f => spectrumHom_ext (fun n => adj.unit_nat (f.map n))
  counit_nat := fun g => spectrumHom_ext (fun n => adj.counit_nat (g.map n))
  tri_left := fun E => spectrumHom_ext (fun n => adj.tri_left (E.level n))
  tri_right := fun F => spectrumHom_ext (fun n => adj.tri_right (F.level n))

private theorem spRight_adjBond_eq {C D : SuspModelCat}
    {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
    (adj : Adjunction L R)
    (α : NatIso (functorComp C.susp L) (functorComp L D.susp))
    (F : SpectrumObj D) (n : Nat) :
    ((spRight adj α).obj F).adjBond n =
    C.cat.comp (R.map (F.adjBond n)) ((suspMateIso adj α).app (F.level (n + 1))).fwd := by
  unfold SpectrumObj.adjBond
  dsimp [spRight]
  exact adj_rightAdj_leftAdj C.qa.adj _

private theorem spRight_preserves_omega {C D : SuspModelCat}
    {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
    (qa : QuillenAdjunction C.model D.model L R)
    (α : NatIso (functorComp C.susp L) (functorComp L D.susp))
    (F : SpectrumObj D) (hF : IsOmegaSpectrum F) :
    IsOmegaSpectrum ((spRight qa.adj α).obj F) := by
  refine ⟨fun n => qa.right_preserves_fibrant (hF.1 n), fun n => ?_⟩
  rw [spRight_adjBond_eq qa.adj α F n]
  have h1 : C.model.W (R.map (F.adjBond n)) :=
    ken_brown_right qa (hF.1 n) (D.qa.right_preserves_fibrant (hF.1 (n + 1))) (hF.2 n)
  exact C.model.w_two_of_three_comp h1 (C.model.w_iso ((suspMateIso qa.adj α).app (F.level (n + 1))))

private theorem spRight_reflects_omega {C D : SuspModelCat}
    {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
    (qa : QuillenAdjunction C.model D.model L R)
    (hqe : IsQuillenEquivalence qa)
    (α : NatIso (functorComp C.susp L) (functorComp L D.susp))
    (F : SpectrumObj D) (hFfib : LevelFibrant F)
    (hRF : IsOmegaSpectrum ((spRight qa.adj α).obj F)) :
    IsOmegaSpectrum F := by
  refine ⟨hFfib, fun n => ?_⟩
  have h1 : C.model.W (C.cat.comp (R.map (F.adjBond n)) ((suspMateIso qa.adj α).app (F.level (n + 1))).fwd) := by
    rw [← spRight_adjBond_eq qa.adj α F n]
    exact hRF.2 n
  have h2 : C.model.W (R.map (F.adjBond n)) :=
    C.model.w_two_of_three_right (C.model.w_iso ((suspMateIso qa.adj α).app (F.level (n + 1)))) h1
  exact qe_right_reflects_w_fibrant qa hqe (hFfib n) (D.qa.right_preserves_fibrant (hFfib (n + 1))) h2

private theorem omega_of_levelW_from_omega {C : SuspModelCat}
    {E F : SpectrumObj C} (f : SpectrumHom E F)
    (hE : IsOmegaSpectrum E) (hFfib : LevelFibrant F) (hf : LevelW f) :
    IsOmegaSpectrum F := by
  refine ⟨hFfib, fun n => ?_⟩
  have hsq : C.cat.comp (E.adjBond n) (C.loop.map (f.map (n + 1))) =
      C.cat.comp (f.map n) (F.adjBond n) := by
    unfold SpectrumObj.adjBond
    rw [← adj_rightAdj_comp, f.comm n, adj_rightAdj_precomp]
  have hloop : C.model.W (C.loop.map (f.map (n + 1))) :=
    ken_brown_right C.qa (hE.1 (n + 1)) (hFfib (n + 1)) (hf (n + 1))
  have hcomp : C.model.W (C.cat.comp (f.map n) (F.adjBond n)) := by
    rw [← hsq]
    exact C.model.w_two_of_three_comp (hE.2 n) hloop
  exact C.model.w_two_of_three_left (hf n) hcomp

private theorem part2 :
    ∀ (C D : SuspModelCat) (L : Functor C.cat D.cat)
      (R : Functor D.cat C.cat)
      (qa : QuillenAdjunction C.model D.model L R)
      (_ : NatIso (functorComp C.susp L) (functorComp L D.susp)),
    ∃ (SpL : Functor (spectrumCat C) (spectrumCat D))
      (SpR : Functor (spectrumCat D) (spectrumCat C))
      (spAdj : Adjunction SpL SpR),
      (∀ {E F} (p : SpectrumHom E F), LevelFib p → LevelFib (SpR.map p)) ∧
      (∀ {E F} (p : SpectrumHom E F), LevelFib p → LevelW p → LevelW (SpR.map p)) ∧
      (∀ E, IsOmegaSpectrum E → IsOmegaSpectrum (SpR.obj E)) ∧
      (IsQuillenEquivalence qa →
        (∀ {E F}, LevelCofibrant E → LevelFibrant F →
          ∀ (f : SpectrumHom (SpL.obj E) F), LevelW f ↔ LevelW (spAdj.rightAdj f)) ∧
        (∀ F, LevelFibrant F → IsOmegaSpectrum (SpR.obj F) → IsOmegaSpectrum F) ∧
        (∀ (SC : StableSpectrumModel C) (SD : StableSpectrumModel D)
            (sqa : QuillenAdjunction SC.model SD.model SpL SpR),
          sqa.adj = spAdj →
          IsQuillenEquivalence sqa)) := by
  intro C D L R qa α
  let SpL := spLeft α qa.adj
  let SpR := spRight qa.adj α
  let spAdj := spAdjunction qa.adj α
  refine ⟨SpL, SpR, spAdj, ?_, ?_, ?_, ?_⟩
  · intro _ _ p hp n
    exact qa.right_preserves_fib (p.map n) (hp n)
  · intro _ _ p hp hpw n
    exact qa.right_preserves_afib (p.map n) (hp n) (hpw n)
  · intro E hE
    exact spRight_preserves_omega qa α E hE
  · intro hqe
    have hlevQE : ∀ {E F}, LevelCofibrant E → LevelFibrant F →
        ∀ (f : SpectrumHom (SpL.obj E) F), LevelW f ↔ LevelW (spAdj.rightAdj f) := by
      intro E F hE hF f
      constructor
      · intro hf n
        exact (hqe (hE n) (hF n) (f.map n)).1 (hf n)
      · intro hrf n
        exact (hqe (hE n) (hF n) (f.map n)).2 (hrf n)
    refine ⟨hlevQE, fun F hFfib hRF => spRight_reflects_omega qa hqe α F hFfib hRF, ?_⟩
    intro SC SD sqa hadj E F hE_cof hF_fib f
    have hF_om : IsOmegaSpectrum F := (SD.fibrant_iff_omega F).1 hF_fib
    rcases SC.model.factor_acof_fib (SC.finProd.toTerm E) with ⟨EΩ, i, pTerm, hi_cof, hi_w, hpTerm_fib, _⟩
    have hEΩ_fib : SC.model.IsFibrant EΩ := by
      unfold ModelStructure.IsFibrant
      rw [← SC.finProd.toTerm_unique pTerm (SC.finProd.toTerm EΩ)]
      exact hpTerm_fib
    have hEΩ_om : IsOmegaSpectrum EΩ := (SC.fibrant_iff_omega EΩ).1 hEΩ_fib
    have hEΩ_cof : SC.model.IsCofibrant EΩ := by
      unfold ModelStructure.IsCofibrant
      rw [← SC.model.fromInit_unique ((spectrumCat C).comp (SC.model.fromInit E) i) (SC.model.fromInit EΩ)]
      exact SC.model.cof_comp hE_cof hi_cof
    have hEΩ_lcof : LevelCofibrant EΩ := SC.cofibrant_implies_levelCofibrant EΩ hEΩ_cof
    rcases SD.level_fib_repl (SpL.obj EΩ) with ⟨Z, q, hq_lcof, hq_lw, hZ_lfib⟩
    have hq_st : SD.model.Cof q ∧ SD.model.W q := SD.level_acof_is_stable_acof q hq_lcof hq_lw
    let j : SpectrumHom (SpL.obj E) Z := (spectrumCat D).comp (SpL.map i) q
    have hj_cof : SD.model.Cof j := SD.model.cof_comp (sqa.left_preserves_cof i hi_cof) hq_st.1
    have hj_w : SD.model.W j := SD.model.w_two_of_three_comp (sqa.left_preserves_acof i hi_cof hi_w) hq_st.2
    have hqtilde_lw : LevelW (spAdj.rightAdj q) := (hlevQE hEΩ_lcof hZ_lfib q).1 hq_lw
    have hRZ_lfib : LevelFibrant (SpR.obj Z) := fun n => qa.right_preserves_fibrant (hZ_lfib n)
    have hRZ_om : IsOmegaSpectrum (SpR.obj Z) :=
      omega_of_levelW_from_omega (spAdj.rightAdj q) hEΩ_om hRZ_lfib hqtilde_lw
    have hZ_om : IsOmegaSpectrum Z := spRight_reflects_omega qa hqe α Z hZ_lfib hRZ_om
    have hsq : (spectrumCat D).comp f (SD.finProd.toTerm F) =
        (spectrumCat D).comp j (SD.finProd.toTerm Z) := SD.finProd.toTerm_unique _ _
    rcases SD.model.lift_acof_fib j (SD.finProd.toTerm F) f (SD.finProd.toTerm Z) hj_cof hj_w hF_fib hsq with
      ⟨h, h_lift, _⟩
    have hradj_eq : sqa.adj.rightAdj f =
        (spectrumCat C).comp i ((spectrumCat C).comp (spAdj.rightAdj q) (SpR.map h)) := by
      rw [hadj, ← h_lift]
      dsimp [j]
      rw [(spectrumCat D).comp_assoc (SpL.map i) q h,
          adj_rightAdj_precomp spAdj i, adj_rightAdj_comp spAdj q h]
    have hRF_om : IsOmegaSpectrum (SpR.obj F) := spRight_preserves_omega qa α F hF_om
    have h1 : SD.model.W f ↔ SD.model.W h := by
      rw [← h_lift]
      exact ⟨fun hfh => SD.model.w_two_of_three_left hj_w hfh,
             fun hh => SD.model.w_two_of_three_comp hj_w hh⟩
    have h2 : SD.model.W h ↔ LevelW h := SD.stableW_iff_levelW_of_omega h hZ_om hF_om
    have h3 : LevelW h ↔ LevelW (SpR.map h) := by
      constructor
      · intro hh n
        exact ken_brown_right qa (hZ_om.1 n) (hF_om.1 n) (hh n)
      · intro hRh n
        exact qe_right_reflects_w_fibrant qa hqe (hZ_om.1 n) (hF_om.1 n) (hRh n)
    have h4 : LevelW (SpR.map h) ↔ SC.model.W (SpR.map h) :=
      (SC.stableW_iff_levelW_of_omega (SpR.map h) hRZ_om hRF_om).symm
    have h5 : SC.model.W (SpR.map h) ↔ SC.model.W (sqa.adj.rightAdj f) := by
      rw [hradj_eq]
      have hqtilde_st : SC.model.W (spAdj.rightAdj q) := SC.levelW_implies_stableW _ hqtilde_lw
      have hiq_st : SC.model.W ((spectrumCat C).comp i (spAdj.rightAdj q)) :=
        SC.model.w_two_of_three_comp hi_w hqtilde_st
      rw [← (spectrumCat C).comp_assoc]
      exact ⟨fun hRh => SC.model.w_two_of_three_comp hiq_st hRh,
             fun hcomp => SC.model.w_two_of_three_left hiq_st hcomp⟩
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-! ### Section 5: Part 3 — Concrete Non-Degenerate Realization -/

/-- Generic codiscrete Quillen model structure on any category `C` with finite
    products and an initial object: `W = all`, `Cof = isos`, `Fib = all`. -/
private def codiscreteModel (C : Cat) (P : HasFiniteProd C)
    (init : C.Obj) (fromInit : ∀ X, C.Hom init X)
    (fromInit_unique : ∀ {X} (f g : C.Hom init X), f = g) : ModelStructure C P where
  init := init
  fromInit := fromInit
  fromInit_unique := fromInit_unique
  W := fun _ => True
  Cof := fun {X Y} f => ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y
  Fib := fun _ => True
  w_id := fun _ => trivial
  w_iso := fun _ => trivial
  w_two_of_three_comp := fun _ _ => trivial
  w_two_of_three_left := fun _ _ => trivial
  w_two_of_three_right := fun _ _ => trivial
  cof_id := fun X => ⟨C.id X, C.id_comp _, C.id_comp _⟩
  cof_comp := fun {X Y Z} {f g} hf hg => by
    rcases hf with ⟨fi, h1, h2⟩
    rcases hg with ⟨gi, h3, h4⟩
    refine ⟨C.comp gi fi, ?_, ?_⟩
    · rw [C.comp_assoc, ← C.comp_assoc g gi fi, h3, C.id_comp, h1]
    · rw [C.comp_assoc, ← C.comp_assoc fi f g, h2, C.id_comp, h4]
  fib_id := fun _ => trivial
  fib_comp := fun _ _ => trivial
  fib_proj1_of_fib := fun _ => trivial
  fib_proj2_of_fib := fun _ => trivial
  factor_acof_fib := fun {X _} f => ⟨X, C.id X, f, ⟨C.id X, C.id_comp _, C.id_comp _⟩, trivial, trivial, C.id_comp f⟩
  factor_cof_afib := fun {X _} f => ⟨X, C.id X, f, ⟨C.id X, C.id_comp _, C.id_comp _⟩, trivial, trivial, C.id_comp f⟩
  lift_acof_fib := fun i p u v hi _ _ hsq => by
    rcases hi with ⟨ii, h1, h2⟩
    refine ⟨C.comp ii u, ?_, ?_⟩
    · rw [← C.comp_assoc, h1, C.id_comp]
    · rw [C.comp_assoc, hsq, ← C.comp_assoc, h2, C.id_comp]

private inductive SmallObj where
  | empty : SmallObj
  | unit : SmallObj
  | int : SmallObj
  | prod : SmallObj → SmallObj → SmallObj

private def decodeSmall : SmallObj → Type
  | SmallObj.empty => Empty
  | SmallObj.unit => Unit
  | SmallObj.int => Int
  | SmallObj.prod a b => decodeSmall a × decodeSmall b

private def smallSetCat : Cat where
  Obj := SmallObj
  Hom := fun a b => decodeSmall a → decodeSmall b
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private def smallSetFinProd : HasFiniteProd smallSetCat where
  term := SmallObj.unit
  toTerm := fun _ _ => ()
  toTerm_unique := fun _ _ => funext (fun _ => rfl)
  prod := SmallObj.prod
  proj1 := fun _ _ p => p.1
  proj2 := fun _ _ p => p.2
  pair := fun f g z => (f z, g z)
  pair_proj1 := fun _ _ => rfl
  pair_proj2 := fun _ _ => rfl
  pair_unique := fun _ => rfl

private def smallSetModel : ModelStructure smallSetCat smallSetFinProd :=
  codiscreteModel smallSetCat smallSetFinProd SmallObj.empty
    (fun _ e => Empty.elim e) (fun _ _ => funext (fun e => Empty.elim e))

private def idFunctor (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def smallSuspCat : SuspModelCat where
  cat := smallSetCat
  finProd := smallSetFinProd
  model := smallSetModel
  susp := idFunctor smallSetCat
  loop := idFunctor smallSetCat
  qa :=
    { adj :=
        { unit := fun X => smallSetCat.id X
          counit := fun Y => smallSetCat.id Y
          unit_nat := fun _ => rfl
          counit_nat := fun _ => rfl
          tri_left := fun _ => rfl
          tri_right := fun _ => rfl }
      right_preserves_fib := fun _ hp => hp
      right_preserves_afib := fun _ _ hpw => hpw
      left_preserves_cof := fun _ hi => hi
      left_preserves_acof := fun _ _ hiw => hiw
      left_preserves_cofibrant := fun hX => hX
      right_preserves_fibrant := fun hY => hY }

private def zeroSmallMod : InternalModObj intRing smallSetCat smallSetFinProd where
  obj := SmallObj.unit
  zeroMap := fun _ => ()
  addMap := fun _ => ()
  negMap := fun _ => ()
  smulMap := fun _ _ => ()
  add_assoc := rfl
  add_comm := rfl
  zero_add := rfl
  add_zero := rfl
  add_left_neg := rfl
  one_smul := rfl
  mul_smul := fun _ _ => rfl
  smul_add := fun _ => rfl
  add_smul := fun _ _ => rfl

private def prodSmallMod (A B : InternalModObj intRing smallSetCat smallSetFinProd) :
    InternalModObj intRing smallSetCat smallSetFinProd where
  obj := SmallObj.prod A.obj B.obj
  zeroMap := fun u => (A.zeroMap u, B.zeroMap u)
  addMap := fun p => (A.addMap (p.1.1, p.2.1), B.addMap (p.1.2, p.2.2))
  negMap := fun p => (A.negMap p.1, B.negMap p.2)
  smulMap := fun r p => (A.smulMap r p.1, B.smulMap r p.2)
  add_assoc := funext fun p => Prod.ext (congrFun A.add_assoc ((p.1.1.1, p.1.2.1), p.2.1))
    (congrFun B.add_assoc ((p.1.1.2, p.1.2.2), p.2.2))
  add_comm := funext fun p => Prod.ext (congrFun A.add_comm (p.1.1, p.2.1))
    (congrFun B.add_comm (p.1.2, p.2.2))
  zero_add := funext fun p => Prod.ext (congrFun A.zero_add p.1) (congrFun B.zero_add p.2)
  add_zero := funext fun p => Prod.ext (congrFun A.add_zero p.1) (congrFun B.add_zero p.2)
  add_left_neg := funext fun p => Prod.ext (congrFun A.add_left_neg p.1) (congrFun B.add_left_neg p.2)
  one_smul := funext fun p => Prod.ext (congrFun A.one_smul p.1) (congrFun B.one_smul p.2)
  mul_smul := fun r s => funext fun p => Prod.ext (congrFun (A.mul_smul r s) p.1)
    (congrFun (B.mul_smul r s) p.2)
  smul_add := fun r => funext fun p => Prod.ext (congrFun (A.smul_add r) (p.1.1, p.2.1))
    (congrFun (B.smul_add r) (p.1.2, p.2.2))
  add_smul := fun r s => funext fun p => Prod.ext (congrFun (A.add_smul r s) p.1)
    (congrFun (B.add_smul r s) p.2)

private def smallModFinProd : HasFiniteProd (internalModCat intRing smallSetCat smallSetFinProd) where
  term := zeroSmallMod
  toTerm := fun _ =>
    { hom := fun _ => ()
      map_zero := rfl
      map_add := rfl
      map_neg := rfl
      map_smul := fun _ => rfl }
  toTerm_unique := fun _ _ => internalModHom_ext (funext fun _ => rfl)
  prod := prodSmallMod
  proj1 := fun _ _ =>
    { hom := Prod.fst
      map_zero := rfl
      map_add := rfl
      map_neg := rfl
      map_smul := fun _ => rfl }
  proj2 := fun _ _ =>
    { hom := Prod.snd
      map_zero := rfl
      map_add := rfl
      map_neg := rfl
      map_smul := fun _ => rfl }
  pair := fun f g =>
    { hom := fun z => (f.hom z, g.hom z)
      map_zero := funext fun u => Prod.ext (congrFun f.map_zero u) (congrFun g.map_zero u)
      map_add := funext fun p => Prod.ext (congrFun f.map_add p) (congrFun g.map_add p)
      map_neg := funext fun z => Prod.ext (congrFun f.map_neg z) (congrFun g.map_neg z)
      map_smul := fun r => funext fun z => Prod.ext (congrFun (f.map_smul r) z) (congrFun (g.map_smul r) z) }
  pair_proj1 := fun _ _ => internalModHom_ext rfl
  pair_proj2 := fun _ _ => internalModHom_ext rfl
  pair_unique := fun _ => internalModHom_ext rfl

private def smallTransferredMod : TransferredModModel intRing smallSetModel where
  finProd := smallModFinProd
  model := codiscreteModel (internalModCat intRing smallSetCat smallSetFinProd) smallModFinProd
    zeroSmallMod
    (fun A =>
      { hom := A.zeroMap
        map_zero := rfl
        map_add := funext fun _ => (congrFun A.zero_add (A.zeroMap ())).symm
        map_neg := funext fun _ =>
          (congrFun A.add_left_neg (A.zeroMap ())).symm.trans (congrFun A.add_zero (A.negMap (A.zeroMap ())))
        map_smul := fun r => funext fun _ => by
          have h1 : A.smulMap r (A.addMap (A.zeroMap (), A.zeroMap ())) =
              A.addMap (A.smulMap r (A.zeroMap ()), A.smulMap r (A.zeroMap ())) :=
            congrFun (A.smul_add r) (A.zeroMap (), A.zeroMap ())
          have h2 : A.addMap (A.zeroMap (), A.zeroMap ()) = A.zeroMap () :=
            congrFun A.zero_add (A.zeroMap ())
          have h4 : A.addMap (A.smulMap r (A.zeroMap ()), A.smulMap r (A.zeroMap ())) =
              A.smulMap r (A.zeroMap ()) := by
            rw [h2] at h1
            exact h1.symm
          let z := A.smulMap r (A.zeroMap ())
          have hassoc : A.addMap (A.addMap (A.negMap z, z), z) =
              A.addMap (A.negMap z, A.addMap (z, z)) :=
            congrFun A.add_assoc ((A.negMap z, z), z)
          have hneg : A.addMap (A.negMap z, z) = A.zeroMap () := congrFun A.add_left_neg z
          have hza : A.addMap (A.zeroMap (), z) = z := congrFun A.zero_add z
          have hstep : A.addMap (A.negMap z, A.addMap (z, z)) = A.addMap (A.negMap z, z) :=
            congrArg (fun w => A.addMap (A.negMap z, w)) h4
          rw [hneg, hza] at hassoc
          exact (hassoc.trans (hstep.trans hneg)).symm })
    (fun f g => internalModHom_ext (funext fun u => by
      cases u
      exact (congrFun f.map_zero ()).trans (congrFun g.map_zero ()).symm))
  w_iff := fun _ => Iff.rfl
  fib_iff := fun _ => Iff.rfl
  fibrant_iff := fun _ => Iff.rfl

private def smallSpecFinProd : HasFiniteProd (spectrumCat smallSuspCat) where
  term := { level := fun _ => SmallObj.unit, bond := fun _ _ => () }
  toTerm := fun _ => { map := fun _ _ => (), comm := fun _ => rfl }
  toTerm_unique := fun _ _ => spectrumHom_ext (fun _ => funext fun _ => rfl)
  prod := fun E F =>
    { level := fun n => SmallObj.prod (E.level n) (F.level n)
      bond := fun n p => (E.bond n p.1, F.bond n p.2) }
  proj1 := fun _ _ => { map := fun _ => Prod.fst, comm := fun _ => rfl }
  proj2 := fun _ _ => { map := fun _ => Prod.snd, comm := fun _ => rfl }
  pair := fun f g =>
    { map := fun n z => (f.map n z, g.map n z)
      comm := fun n => funext fun z => Prod.ext (congrFun (f.comm n) z) (congrFun (g.comm n) z) }
  pair_proj1 := fun _ _ => spectrumHom_ext (fun _ => rfl)
  pair_proj2 := fun _ _ => spectrumHom_ext (fun _ => rfl)
  pair_unique := fun _ => spectrumHom_ext (fun _ => rfl)

private def smallStableSpec : StableSpectrumModel smallSuspCat where
  finProd := smallSpecFinProd
  model := codiscreteModel (spectrumCat smallSuspCat) smallSpecFinProd
    { level := fun _ => SmallObj.empty, bond := fun _ e => Empty.elim e }
    (fun _ => { map := fun _ e => Empty.elim e, comm := fun _ => funext (fun e => Empty.elim e) })
    (fun _ _ => spectrumHom_ext (fun _ => funext (fun e => Empty.elim e)))
  levelW_implies_stableW := fun _ _ => trivial
  stableW_iff_levelW_of_omega := fun _ _ _ => ⟨fun _ _ => trivial, fun _ => trivial⟩
  fibrant_iff_omega := fun _ => ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun _ => trivial⟩
  cofibrant_implies_levelCofibrant := fun E hE n => by
    rcases hE with ⟨g, _, h2⟩
    refine ⟨g.map n, funext (fun e => Empty.elim e), ?_⟩
    funext x
    exact congrArg (fun (h : SpectrumHom E E) => h.map n x) h2
  level_acof_is_stable_acof := fun {E F} f hcof _ => by
    refine ⟨?_, trivial⟩
    have hinv : ∀ n, ∃ g : smallSetCat.Hom (F.level n) (E.level n),
        smallSetCat.comp (f.map n) g = smallSetCat.id (E.level n) ∧
        smallSetCat.comp g (f.map n) = smallSetCat.id (F.level n) := hcof
    let gmap : ∀ n, smallSetCat.Hom (F.level n) (E.level n) := fun n => Classical.choose (hinv n)
    have hg1 : ∀ n, smallSetCat.comp (f.map n) (gmap n) = smallSetCat.id (E.level n) :=
      fun n => (Classical.choose_spec (hinv n)).1
    have hg2 : ∀ n, smallSetCat.comp (gmap n) (f.map n) = smallSetCat.id (F.level n) :=
      fun n => (Classical.choose_spec (hinv n)).2
    refine ⟨{ map := gmap
              comm := fun n => funext fun y => by
                have hc : f.map (n + 1) (E.bond n (gmap n y)) = F.bond n (f.map n (gmap n y)) :=
                  congrFun (f.comm n) (gmap n y)
                have hgy : f.map n (gmap n y) = y := congrFun (hg2 n) y
                have h1 : f.map (n + 1) (E.bond n (gmap n y)) = F.bond n y := by
                  rw [hgy] at hc
                  exact hc
                have h2 : gmap (n + 1) (f.map (n + 1) (E.bond n (gmap n y))) = gmap (n + 1) (F.bond n y) :=
                  congrArg (gmap (n + 1)) h1
                have h3 : gmap (n + 1) (f.map (n + 1) (E.bond n (gmap n y))) = E.bond n (gmap n y) :=
                  congrFun (hg1 (n + 1)) (E.bond n (gmap n y))
                exact h2.symm.trans h3 },
      spectrumHom_ext hg1, spectrumHom_ext hg2⟩
  level_fib_repl := fun E =>
    ⟨E, (spectrumCat smallSuspCat).id E,
     fun n => ⟨smallSetCat.id (E.level n), rfl, rfl⟩,
     fun _ => trivial, fun _ => trivial⟩

private def intSmallMod : InternalModObj intRing smallSetCat smallSetFinProd where
  obj := SmallObj.int
  zeroMap := fun _ => (0 : Int)
  addMap := fun p => Int.add p.1 p.2
  negMap := Int.neg
  smulMap := fun r x => Int.mul r x
  add_assoc := funext fun p => Int.add_assoc p.1.1 p.1.2 p.2
  add_comm := funext fun p => Int.add_comm p.2 p.1
  zero_add := funext fun x => Int.zero_add x
  add_zero := funext fun x => Int.add_zero x
  add_left_neg := funext fun x => Int.add_left_neg x
  one_smul := funext fun x => Int.one_mul x
  mul_smul := fun r s => funext fun x => Int.mul_assoc r s x
  smul_add := fun r => funext fun p => Int.mul_add r p.1 p.2
  add_smul := fun r s => funext fun x => Int.add_mul r s x

private def intOmegaSpectrum : SpectrumObj smallSuspCat where
  level := fun _ => SmallObj.int
  bond := fun _ x => x

private theorem part3 :
    ∃ (C : SuspModelCat) (_ : TransferredModModel intRing C.model)
      (_ : StableSpectrumModel C)
      (A : InternalModObj intRing C.cat C.finProd)
      (x y : C.cat.Hom C.finProd.term A.obj)
      (E : SpectrumObj C),
      x ≠ y ∧
      IsOmegaSpectrum E ∧
      ∃ (p q : C.cat.Hom C.finProd.term (E.level 0)), p ≠ q := by
  refine ⟨smallSuspCat, smallTransferredMod, smallStableSpec, intSmallMod,
    (fun _ => (0 : Int)), (fun _ => (1 : Int)), intOmegaSpectrum, ?_, ⟨fun _ => trivial, fun _ => trivial⟩,
    (fun _ => (0 : Int)), (fun _ => (1 : Int)), ?_⟩
  · intro h
    have h01 : (0 : Int) = 1 := congrFun h ()
    exact absurd h01 (by decide)
  · intro h
    have h01 : (0 : Int) = 1 := congrFun h ()
    exact absurd h01 (by decide)

/-! ### Section 6: Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_356715.main :=
  ⟨part1, part2, part3⟩

end OMA.S_mo_356715

theorem OMA.solution : type_of% @OMA.S_mo_356715.main :=
  OMA.S_mo_356715.main_proof
